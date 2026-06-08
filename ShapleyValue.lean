/-!
A small Lean 4 model of the Shapley value for a three-player
profit-sharing game.

The game:
* Alice alone: 10
* Bob alone: 20
* Chen alone: 0
* Alice + Bob: 40
* Alice + Chen: 25
* Bob + Chen: 35
* Alice + Bob + Chen: 60
-/

inductive Player where
  | alice
  | bob
  | chen
deriving DecidableEq, Repr

open Player

abbrev Coalition := List Player

def contains (p : Player) : Coalition -> Bool
  | [] => false
  | q :: qs => if q = p then true else contains p qs

def worth (s : Coalition) : Rat :=
  match contains alice s, contains bob s, contains chen s with
  | false, false, false => 0
  | true,  false, false => 10
  | false, true,  false => 20
  | false, false, true  => 0
  | true,  true,  false => 40
  | true,  false, true  => 25
  | false, true,  true  => 35
  | true,  true,  true  => 60

def allOrders : List (List Player) :=
  [ [alice, bob, chen]
  , [alice, chen, bob]
  , [bob, alice, chen]
  , [bob, chen, alice]
  , [chen, alice, bob]
  , [chen, bob, alice]
  ]

def before (p : Player) : List Player -> List Player
  | [] => []
  | q :: qs => if q = p then [] else q :: before p qs

def marginalContribution (p : Player) (order : List Player) : Rat :=
  let previousCoalition := before p order
  worth (p :: previousCoalition) - worth previousCoalition

def sumRat (xs : List Rat) : Rat :=
  xs.foldl (fun total x => total + x) 0

def shapleyValue (p : Player) : Rat :=
  sumRat (allOrders.map (marginalContribution p)) / 6

#eval shapleyValue alice
#eval shapleyValue bob
#eval shapleyValue chen

theorem alice_shapley : shapleyValue alice = (115 : Rat) / 6 := by
  native_decide

theorem bob_shapley : shapleyValue bob = (175 : Rat) / 6 := by
  native_decide

theorem chen_shapley : shapleyValue chen = (35 : Rat) / 3 := by
  native_decide

theorem shapley_values_are_efficient :
    shapleyValue alice + shapleyValue bob + shapleyValue chen =
      worth [alice, bob, chen] := by
  native_decide
