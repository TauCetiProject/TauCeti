/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Pi
public import TauCeti.Combinatorics.CommunicationComplexity.FoolingSet
import Mathlib.Data.Fintype.BigOperators

/-!
# The communication complexity of equality

Alice and Bob hold `n`-bit strings `x` and `y` and want to learn whether `x = y`. For `n ≥ 1`
this needs `n + 1` bits: Alice sends her string and Bob announces the answer, and no protocol
does better. For the lower bound, the diagonal pairs `(x, x)` form a fooling set with value
`true` of `2 ^ n` pairs, and equality takes the value `false` off the diagonal, so
`2 ^ n < 2 ^ D(EQ_n)`. For `n = 0` there is a single string, equality is constantly `true`, and
its communication complexity is `0`.

## Main definitions

* `TauCeti.CommunicationComplexity.equality n`: equality of two `n`-bit strings.

## Main statements

* `TauCeti.CommunicationComplexity.isFoolingSet_equality_diag`: the diagonal is a fooling set of
  equality with value `true`.
* `TauCeti.CommunicationComplexity.commComplexity_equality`: `D(EQ_n) = n + 1` for `n ≥ 1`.
* `TauCeti.CommunicationComplexity.commComplexity_equality_zero`: `D(EQ_0) = 0`.

## References

* Troy Lee and Adi Shraibman, *Lower Bounds in Communication Complexity*, Foundations and Trends
  in Theoretical Computer Science 3(4), 2009, p. 2 and p. 44.
* Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*, draft of January
  2007, Chapter 12, Lemma 12.4, p. 12.3.
-/

public section

open Finset

namespace TauCeti.CommunicationComplexity

/-- Equality of two `n`-bit strings: `true` exactly when `x = y`. -/
def equality (n : ℕ) (x y : Fin n → Bool) : Bool :=
  decide (x = y)

/-- Equality of `x` and `y` is `true` exactly when `x = y`. -/
@[simp]
theorem equality_eq_true {n : ℕ} {x y : Fin n → Bool} : equality n x y = true ↔ x = y :=
  decide_eq_true_iff

/-- Equality of `x` and `y` is `false` exactly when `x ≠ y`. -/
@[simp]
theorem equality_eq_false {n : ℕ} {x y : Fin n → Bool} : equality n x y = false ↔ x ≠ y :=
  decide_eq_false_iff_not

/-- The diagonal pairs `(x, x)` form a fooling set of equality with value `true`: for `x ≠ x'`
the crossed pair `(x, x')` has value `false`. -/
theorem isFoolingSet_equality_diag (n : ℕ) :
    IsFoolingSet (equality n) true (univ : Finset (Fin n → Bool)).diag := by
  refine isFoolingSet_iff.2 ⟨fun q hq => equality_eq_true.2 (mem_diag.1 hq).2, ?_⟩
  rintro ⟨x, y⟩ hq ⟨x', y'⟩ hq' hne
  obtain rfl : x = y := (mem_diag.1 hq).2
  obtain rfl : x' = y' := (mem_diag.1 hq').2
  exact Or.inl (by simpa using fun h : x = x' => hne (h ▸ rfl))

/-- For `n ≥ 1`, the communication complexity of equality of `n`-bit strings is `n + 1`. -/
theorem commComplexity_equality {n : ℕ} (hn : n ≠ 0) : commComplexity (equality n) = n + 1 := by
  refine le_antisymm (commComplexity_le_add_one_of_card_le_two_pow _ (by simp)) ?_
  -- equality is `false` at the constant strings `false` and `true`, which differ at `0`
  have hne : ∃ x y, equality n x y = !true :=
    ⟨fun _ => false, fun _ => true, equality_eq_false.2 fun h =>
      Bool.false_ne_true (congrFun h ⟨0, Nat.pos_of_ne_zero hn⟩)⟩
  have h := card_lt_two_pow_commComplexity_of_isFoolingSet (isFoolingSet_equality_diag n) hne
  rw [diag_card, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h
  exact (Nat.pow_lt_pow_iff_right Nat.one_lt_two).1 h

/-- For `n = 0` there is a single string, equality is constantly `true`, and its communication
complexity is `0`. -/
@[simp]
theorem commComplexity_equality_zero : commComplexity (equality 0) = 0 := by
  have h : equality 0 = fun _ _ => true :=
    funext₂ fun x y => equality_eq_true.2 (Subsingleton.elim x y)
  rw [h, commComplexity_const]

end TauCeti.CommunicationComplexity
