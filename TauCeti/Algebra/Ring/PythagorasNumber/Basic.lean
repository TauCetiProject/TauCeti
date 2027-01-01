/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.SumsOfSquares
public import TauCeti.Data.ENat.LeastBound
import TauCeti.Algebra.Ring.SumsOfSquares

/-!
# The Pythagoras number of a ring

The *Pythagoras number* `p(R)` of a semiring `R` is the least `n` such that every sum of squares in
`R` is a sum of `n` squares, and `∞` if there is no such `n`.

It is `0` exactly for the zero ring, as `1` is not an empty sum in any other semiring. For a
nontrivial semiring it is `1` exactly when every sum of squares is a square.

## Main definitions

* `TauCeti.pythagorasNumber`: the Pythagoras number, with values in `ℕ∞`.

## Main results

* `TauCeti.pythagorasNumber_le_iff`: `p(R) ≤ n` exactly when every sum of squares is a sum of `n`
  squares.
* `TauCeti.pythagorasNumber_eq_zero_iff`, `TauCeti.pythagorasNumber_eq_one_iff`: the values `0`
  and `1`.
* `TauCeti.pythagorasNumber_le_of_surjective`: the number cannot increase under a surjective
  ring homomorphism.

## References

* J. Bochnak, M. Coste, M.-F. Roy, *Real Algebraic Geometry*, Springer, 1998, Definition 6.4.1 and
  Example 6.4.2, p. 114.
-/

public section

namespace TauCeti

section Semiring

variable {R : Type*} [Semiring R]

variable (R) in
/-- The **Pythagoras number** of a semiring: the least `n` such that every sum of squares is a sum
of `n` squares, and `⊤` if there is no such `n`. -/
noncomputable def pythagorasNumber : ℕ∞ :=
  leastENatBound fun n ↦ ∀ x : R, IsSumSq x → ∃ v : Fin n → R, x = ∑ i, v i ^ 2

variable (R) in
/-- The Pythagoras number as an infimum in `ℕ∞`. -/
theorem pythagorasNumber_def : pythagorasNumber R =
    ⨅ (n : ℕ) (_ : ∀ x : R, IsSumSq x → ∃ v : Fin n → R, x = ∑ i, v i ^ 2), (n : ℕ∞) :=
  leastENatBound_eq_iInf _

/-- The Pythagoras number is at most `n` exactly when every sum of squares is a sum of `n`
squares. -/
theorem pythagorasNumber_le_iff {n : ℕ} :
    pythagorasNumber R ≤ n ↔ ∀ x : R, IsSumSq x → ∃ v : Fin n → R, x = ∑ i, v i ^ 2 := by
  unfold pythagorasNumber
  apply leastENatBound_le_iff_of_monotone
  intro m k hmk hm x hx
  obtain ⟨v, rfl⟩ := hm x hx
  exact exists_sum_sq_eq_sum_sq_of_card_le (by simpa using hmk) v

/-- The Pythagoras number vanishes exactly for the zero ring. -/
@[simp]
theorem pythagorasNumber_eq_zero_iff : pythagorasNumber R = 0 ↔ Subsingleton R := by
  rw [← nonpos_iff_eq_zero, ← Nat.cast_zero, pythagorasNumber_le_iff]
  simp only [Finset.univ_eq_empty, Finset.sum_empty, exists_const]
  exact ⟨fun h ↦ subsingleton_of_zero_eq_one (h 1 .one).symm, fun _ x _ ↦ Subsingleton.elim x 0⟩

/-- The Pythagoras number of a nontrivial semiring is `1` exactly when every sum of squares is a
square. -/
theorem pythagorasNumber_eq_one_iff [Nontrivial R] :
    pythagorasNumber R = 1 ↔ ∀ x : R, IsSumSq x → IsSquare x := by
  have h1 : 1 ≤ pythagorasNumber R :=
    Order.one_le_iff_pos.2 <| pos_iff_ne_zero.2 fun h ↦
      not_subsingleton R (pythagorasNumber_eq_zero_iff.1 h)
  rw [← h1.ge_iff_eq', ← Nat.cast_one, pythagorasNumber_le_iff]
  refine forall₂_congr fun x _ ↦ ?_
  simp only [Finset.univ_unique, Finset.sum_singleton, isSquare_iff_exists_sq]
  exact ⟨fun ⟨v, hv⟩ ↦ ⟨_, hv⟩, fun ⟨r, hr⟩ ↦ ⟨fun _ ↦ r, hr⟩⟩

/-- A natural bound is strictly below the Pythagoras number exactly when some sum of squares
cannot be written as a sum of that many squares. -/
theorem lt_pythagorasNumber_iff {n : ℕ} :
    n < pythagorasNumber R ↔ ∃ x : R, IsSumSq x ∧ ¬ ∃ v : Fin n → R, x = ∑ i, v i ^ 2 := by
  rw [← not_le, pythagorasNumber_le_iff]
  simp only [not_forall, exists_prop]

/-- The Pythagoras number is infinite exactly when every finite bound has a counterexample. -/
theorem pythagorasNumber_eq_top_iff :
    pythagorasNumber R = ⊤ ↔
      ∀ n : ℕ, ∃ x : R, IsSumSq x ∧ ¬ ∃ v : Fin n → R, x = ∑ i, v i ^ 2 := by
  simp only [ENat.eq_top_iff_forall_gt, lt_pythagorasNumber_iff]

/-- A surjective ring homomorphism cannot increase the Pythagoras number. -/
theorem pythagorasNumber_le_of_surjective {S : Type*} [Semiring S] (f : R →+* S)
    (hf : Function.Surjective f) : pythagorasNumber S ≤ pythagorasNumber R := by
  apply leastENatBound_antitone
  intro n hn x hx
  obtain ⟨m, v, rfl⟩ := isSumSq_iff_exists_eq_sum_sq.mp hx
  choose w hw using fun i ↦ hf (v i)
  obtain ⟨u, hu⟩ := hn _ (isSumSq_iff_exists_eq_sum_sq.mpr ⟨m, w, rfl⟩)
  exact ⟨fun i ↦ f (u i), by simpa only [map_sum, map_pow, hw] using congrArg f hu⟩

/-- Isomorphic semirings have the same Pythagoras number. -/
theorem pythagorasNumber_congr {S : Type*} [Semiring S] (e : R ≃+* S) :
    pythagorasNumber R = pythagorasNumber S :=
  le_antisymm (pythagorasNumber_le_of_surjective e.symm.toRingHom e.symm.surjective)
    (pythagorasNumber_le_of_surjective e.toRingHom e.surjective)

end Semiring

end TauCeti
