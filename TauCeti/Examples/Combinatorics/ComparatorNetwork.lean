/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Data.Fin.Tuple.Reflection
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases
import TauCeti.Combinatorics.ComparatorNetwork.Primitive

/-!
# Examples of comparator networks

The network `(0, 1), (2, 3), (0, 2), (1, 3), (1, 2)` on four wires sorts every input of zeros and
ones, which a finite check confirms; by the zero-one principle it sorts every linear order. On the
input `(3, 1, 2, 0)` its output is `(0, 1, 2, 3)`.

A comparator puts the smaller value on its first wire, whatever the order of the two wires: the
comparator `(2, 0)` on three wires sends `(5, 6, 7)` to `(7, 6, 5)`. The single comparator
`(0, 2)` on three wires sends `(7, 6, 5)` to `(5, 6, 7)` and leaves `(0, 1, 0)` unchanged, but it
does not sort: its output on `(2, 0, 1)` is `(1, 0, 2)`, and the threshold at the value `1` gives
the input `(1, 0, 1)` of zeros and ones, which it leaves unchanged. On one wire the network
`(0, 0), (0, 0)` changes nothing, and the empty network on `n` wires sorts `Bool` exactly when
`n ≤ 1`.

The hypothesis of `TauCeti.ComparatorNetwork.apply_comp_of_monotone` is needed: negation on
`Bool` does not commute with the comparator `(0, 1)` on the input `(false, true)`.

Exchanges and inversions: the comparator `(0, 2)`, which is not primitive, sends `(2, 1, 0)` to
`(0, 1, 2)` with one exchange, while the input has three inversions, so the identity of
`TauCeti.ComparatorNetwork.IsPrimitive.exchanges_add_card_inversions` needs the network to be
primitive. Ties are neither exchanges nor inversions: on `(1, 1)` the comparator `(0, 1)` does not
exchange. On the input `(1, 0, 0)`, which has repeated values and two inversions, the primitive
network `(0, 1), (1, 2)` makes two exchanges. The bound
`TauCeti.ComparatorNetwork.IsPrimitive.choose_two_le_length` needs the network to be primitive:
the sorting network above on four wires has `5` comparators, fewer than `Nat.choose 4 2 = 6`.

De Bruijn's criterion `TauCeti.ComparatorNetwork.IsPrimitive.sorts_iff_monotone_apply_rev`: the
primitive network `(0, 1), (1, 2), (0, 1)` on three wires sends the decreasing input `(2, 1, 0)` to
`(0, 1, 2)`, so it sorts `Bool`. The primitive network `(0, 1), (1, 2)` sends `(2, 1, 0)` to
`(1, 0, 2)`, so it does not, and indeed it sends the input `(1, 1, 0)` of zeros and ones to
`(1, 0, 1)`. The criterion needs the network to be primitive: the comparator `(0, 2)` sorts the
decreasing input `(2, 1, 0)` but not the input `(1, 0, 1)` of zeros and ones.
-/

namespace TauCeti.Examples.ComparatorNetwork

open TauCeti ComparatorNetwork

example :
    ComparatorNetwork.apply ([(0, 1), (2, 3), (0, 2), (1, 3), (1, 2)] : ComparatorNetwork 4)
      ![(3 : ℕ), 1, 2, 0] = ![0, 1, 2, 3] := by
  funext k
  fin_cases k <;> simp [comparator_apply]

/-- The network sorts every input of zeros and ones, so by the zero-one principle it sorts the
natural numbers. -/
example : ComparatorNetwork.Sorts
    ([(0, 1), (2, 3), (0, 2), (1, 3), (1, 2)] : ComparatorNetwork 4) ℕ := by
  refine sorts_of_sorts_bool _ (sorts_iff.2 fun x i j hij => ?_) ℕ
  have key : ∀ a b c d : Bool, ∀ i j : Fin 4, i ≤ j →
      ComparatorNetwork.apply ([(0, 1), (2, 3), (0, 2), (1, 3), (1, 2)] : ComparatorNetwork 4)
          ![a, b, c, d] i ≤
        ComparatorNetwork.apply ([(0, 1), (2, 3), (0, 2), (1, 3), (1, 2)] : ComparatorNetwork 4)
          ![a, b, c, d] j := by
    simp only [apply_cons, apply_nil, comparator_apply]
    decide
  have hx : x = ![x 0, x 1, x 2, x 3] := (FinVec.etaExpand_eq x).symm
  rw [hx]
  exact key _ _ _ _ i j hij

example : comparator ((2, 0) : Fin 3 × Fin 3) ![(5 : ℕ), 6, 7] = ![7, 6, 5] := by
  funext k
  fin_cases k <;> simp [comparator_apply]

example : ComparatorNetwork.apply ([(0, 2)] : ComparatorNetwork 3) ![(7 : ℕ), 6, 5] =
    ![5, 6, 7] := by
  funext k
  fin_cases k <;> simp [comparator_apply]

example : ComparatorNetwork.apply ([(0, 2)] : ComparatorNetwork 3) ![(0 : ℕ), 1, 0] =
    ![0, 1, 0] := by
  funext k
  fin_cases k <;> simp [comparator_apply]

example : ComparatorNetwork.apply ([(0, 2)] : ComparatorNetwork 3) ![(2 : ℕ), 0, 1] =
    ![1, 0, 2] := by
  funext k
  fin_cases k <;> simp [comparator_apply]

example : ComparatorNetwork.apply ([(0, 2)] : ComparatorNetwork 3) ![true, false, true] =
    ![true, false, true] := by
  funext k
  fin_cases k <;> simp [comparator_apply]

/-- The network with the single comparator `(0, 2)` on three wires does not sort `Bool`. -/
example : ¬ComparatorNetwork.Sorts ([(0, 2)] : ComparatorNetwork 3) Bool := by
  intro h
  have := sorts_iff.1 h ![true, false, true] (by decide : (0 : Fin 3) ≤ 1)
  simp [comparator_apply, Bool.le_iff_imp] at this

example (x : Fin 1 → ℕ) : ComparatorNetwork.apply [((0 : Fin 1), (0 : Fin 1)), (0, 0)] x = x := by
  simp

/-- The empty network on `n` wires sorts `Bool` exactly when `n ≤ 1`. -/
example (n : ℕ) : ComparatorNetwork.Sorts ([] : ComparatorNetwork n) Bool ↔ n ≤ 1 := by
  refine ⟨fun h => ?_, fun hn => ?_⟩
  · by_contra hn
    have h2 : 1 < n := by omega
    have := sorts_iff.1 h (fun k => decide ((k : ℕ) = 0))
      (Fin.mk_le_mk.2 zero_le_one : (⟨0, by omega⟩ : Fin n) ≤ ⟨1, h2⟩)
    simp [Bool.le_iff_imp] at this
  · have : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.2 hn
    exact sorts_iff.2 fun x => Subsingleton.monotone _

/-- A map that is not monotone need not commute with a comparator. -/
example : comparator ((0, 1) : Fin 2 × Fin 2) (not ∘ ![false, true]) ≠
    not ∘ comparator (0, 1) ![false, true] := by
  intro h
  have := congrFun h 0
  simp [comparator_apply] at this

example : ComparatorNetwork.apply ([(0, 2)] : ComparatorNetwork 3) ![(2 : ℕ), 1, 0] =
    ![0, 1, 2] := by
  funext k
  fin_cases k <;> simp [comparator_apply]

example : exchanges ([(0, 2)] : ComparatorNetwork 3) ![(2 : ℕ), 1, 0] = 1 := by
  simp

example : (Finset.univ.inversions ![(2 : ℕ), 1, 0]).card = 3 := by
  rw [Finset.inversions_univ]
  decide

example : exchanges ([(0, 1)] : ComparatorNetwork 2) ![(1 : ℕ), 1] = 0 := by
  simp

example : (Finset.univ.inversions ![(1 : ℕ), 1]).card = 0 := by
  rw [Finset.inversions_univ]
  decide

example : IsPrimitive ([(0, 1), (1, 2)] : ComparatorNetwork 3) := by
  simp [isPrimitive_iff_val]

example : exchanges ([(0, 1), (1, 2)] : ComparatorNetwork 3) ![(1 : ℕ), 0, 0] = 2 := by
  simp [comparator_apply]

example : (Finset.univ.inversions ![(1 : ℕ), 0, 0]).card = 2 := by
  rw [Finset.inversions_univ]
  decide

/-- The sorting network on four wires above is not primitive, and has fewer than
`Nat.choose 4 2` comparators. -/
example : ¬IsPrimitive ([(0, 1), (2, 3), (0, 2), (1, 3), (1, 2)] : ComparatorNetwork 4) ∧
    ([(0, 1), (2, 3), (0, 2), (1, 3), (1, 2)] : ComparatorNetwork 4).length < Nat.choose 4 2 := by
  simp [isPrimitive_iff_val, Nat.choose]

/-- By de Bruijn's criterion, the primitive network `(0, 1), (1, 2), (0, 1)` sorts `Bool`: it
sorts the decreasing input. -/
example : ComparatorNetwork.Sorts ([(0, 1), (1, 2), (0, 1)] : ComparatorNetwork 3) Bool := by
  have hc : IsPrimitive ([(0, 1), (1, 2), (0, 1)] : ComparatorNetwork 3) := by
    simp [isPrimitive_iff_val]
  have h : ComparatorNetwork.apply ([(0, 1), (1, 2), (0, 1)] : ComparatorNetwork 3) Fin.rev =
      id := by
    funext k
    fin_cases k <;> simp [comparator_apply]
  rw [hc.sorts_iff_monotone_apply_rev, h]
  exact monotone_id

/-- By de Bruijn's criterion, the primitive network `(0, 1), (1, 2)` does not sort `Bool`: its
output on the decreasing input `(2, 1, 0)` is `(1, 0, 2)`. -/
example : ¬ComparatorNetwork.Sorts ([(0, 1), (1, 2)] : ComparatorNetwork 3) Bool := by
  rw [IsPrimitive.sorts_iff_monotone_apply_rev (by simp [isPrimitive_iff_val])]
  intro h
  have := h (by decide : (0 : Fin 3) ≤ 1)
  simp [comparator_apply] at this

example : ComparatorNetwork.apply ([(0, 1), (1, 2)] : ComparatorNetwork 3) ![true, true, false] =
    ![true, false, true] := by
  funext k
  fin_cases k <;> simp [comparator_apply]

end TauCeti.Examples.ComparatorNetwork
