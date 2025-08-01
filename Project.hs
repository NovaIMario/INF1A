module Project ( prove, proveCount ) where

import Sequent

a = Var "a"
b = Var "b"
c = Var "c"
d = Var "d"
e = Var "e"
f = Var "f"
p = Var "p"
q = Var "q"

--prove ([d,c,((Not c) :||: (f :||: b)),((a :||: d) :||: (b :||: b))] :|=: [f,(c :&&: e),(Not (a :||: c)),((Not e) :&&: (c :||: e)),e])
--prove ([a:->:b] :|=: [Not b :->: a])
-- prove ([Not c :||: (f :||: b), (a:||:d):||:(b:||:b)] :|=: [Not (d :||: b), Not c :||: (f :&&: e), (f :&&: b) :||: (c:&&:e), Not(a :||: c), Not e :&&: (c:||:e), e])

prove :: Sequent -> [Sequent]
prove xs = [x|x<-(simplify xs), x /= ([] :|=: [])]

simplify :: Sequent -> [Sequent]
simplify xs | result == [([] :|=: [])] = result
            | result == [xs] = result
            | otherwise = concat(map simplify result)
                    where
                        result = [ x | x <- identityRule xs ]

nubRule :: Sequent -> Sequent
nubRule (xs :|=: ys) = (nub xs :|=: nub ys)

nub :: Eq a => [a] -> [a]
nub [] = []
nub (x : xs) = x : nub [y | y <- xs, x /= y]

identityRule :: Sequent -> [Sequent]
identityRule xs = [identity x | x <- noRep xs]

noRep :: Sequent -> [Sequent]
noRep xs = [nubRule x | x <- rule (tSequent xs)]

identity :: Sequent -> Sequent
identity ([] :|=: xs) = ([] :|=: xs)
identity (xs :|=: []) = (xs :|=: [])
identity (xs :|=: ys)
  | or [x `elem` ys | x <- xs] = ([] :|=: [])
  | otherwise = (xs :|=: ys)

tSequent :: Sequent -> Sequent
tSequent (a :|=: b) = (noCommasL a) :|=: (noCommasR b)

noCommasL :: [Prop] -> [Prop]
noCommasL [] = []
noCommasL (x:a:b:xs) = noCommasL (x :&&: a :&&: b : xs)
noCommasL (a:b:xs) = (a :&&: b) : noCommasL xs
noCommasL a = a

noCommasR :: [Prop] -> [Prop]
noCommasR [] = []
noCommasR (x:a:b:xs) = noCommasR (x :||: a :||: b : xs)
noCommasR (a:b:xs) = (a :||: b) : noCommasR xs
noCommasR a = a


rule :: Sequent -> [Sequent]
-- Not
rule (ys :|=: x : (Not zs) : xs) = rule (zs : ys :|=: x : xs)
rule (ys :|=: (Not zs) : xs) = rule (zs : ys :|=: xs)

rule (x : (Not zs) : xs :|=: ys) = rule (x : xs :|=: zs : ys)
rule ((Not zs) : xs :|=: ys) = rule (xs :|=: zs : ys)

-- ->
rule (x : (zs:->:ws) : xs :|=: ys) = rule (x:xs :|=: zs: ys) ++ rule (x : ws : xs  :|=: ys)
rule ((zs:->:ws) : xs :|=: ys) = rule (xs :|=: zs: ys) ++ rule ( ws : xs  :|=: ys)

rule (ys :|=: x : (zs:->:ws) : xs) = rule (zs:ys :|=: x : ws: xs)
rule (ys :|=: (zs:->:ws) : xs) = rule (zs:ys :|=: ws: xs) 

-- <->
rule (x : (zs:<->:ws) : xs :|=: ys) = rule (x: (zs:->:ws) : (ws:->:zs) : xs :|=: ys)
rule ((zs:<->:ws) : xs :|=: ys) = rule ((zs:->:ws) : (ws:->:zs) : xs :|=: ys)

rule (ys :|=: x : (zs:<->:ws) : xs) = rule (ys :|=: x : (zs:->:ws): xs) ++ rule (ys :|=: x : (ws:->:zs): xs) 
rule (ys :|=: (zs:<->:ws) : xs) = rule (ys :|=: (zs:->:ws): xs) ++ rule (ys :|=: (ws:->:zs): xs) 

-- Right
rule (ys :|=: x : (a :&&: b) : xs) = rule (ys :|=: x : a : xs) ++ rule (ys :|=: x : b : xs)
rule (ys :|=: x : (a :||: b) : xs) = rule (ys :|=: x : a : b : xs)

rule (ys :|=: (a :&&: b) : xs) = rule (ys :|=: a : xs) ++ rule (ys :|=: b : xs)
rule (ys :|=: (a :||: b) : xs) = rule (ys :|=: a : b : xs)

-- Left
rule (x : (a :||: b) : xs :|=: ys) = rule (a : x : xs :|=: ys) ++ rule (b : x : xs :|=: ys)
rule (x : (a :&&: b) : xs :|=: ys) = rule (x : a : b : xs :|=: ys)

rule ((a :||: b) : xs :|=: ys) = rule (a : xs :|=: ys) ++ rule (b : xs :|=: ys)
rule ((a :&&: b) : xs :|=: ys) = rule (a : b : xs :|=: ys)

-- base
rule a = [a]



-- for challenge part
proveCount :: Sequent -> ([Sequent], Int)
proveCount = undefined 
