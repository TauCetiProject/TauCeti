/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Matroid.CharacteristicPolynomial.Basic
public import TauCeti.Combinatorics.Matroid.TuttePolynomial
import TauCeti.Combinatorics.Matroid.Rank.ENat
import Mathlib.Tactic.Ring

/-!
# The characteristic polynomial as a Tutte evaluation

For a finite matroid of rank `r`, `Matroid.characteristicPolynomial_eq_tuttePolynomial` gives
`χ_M(X) = (-1)^r T_M(1 - X, 0)`. Thus contraction of a nonloop reverses the sign in the
Tutte recursion. A loop makes the characteristic polynomial vanish, so the difference of
deletion and contraction gives `χ_M` for **every** non-coloop in the ground set. A coloop
instead contributes a factor `X - 1`.

## References

* F. Ardila, *Algebraic and geometric methods in enumerative combinatorics*, arXiv:1409.2562v2,
  Theorem 7.6.1 and §7.7.1.
-/

public section

open Finset Polynomial

namespace Matroid

variable {α : Type*} (M : Matroid α) [M.Finite] {e : α}

/-- The characteristic polynomial is the specialization `(-1)^r T_M(1 - X, 0)` of the
Tutte polynomial, where `r` is the rank of the matroid. -/
theorem characteristicPolynomial_eq_tuttePolynomial :
    M.characteristicPolynomial =
      (-1) ^ M.eRank.toNat * MvPolynomial.aeval ![1 - X, 0] M.tuttePolynomial := by
  -- Identify the integer algebra in the generic evaluation formula with the one on ℤ[X].
  have heval := M.aeval_tuttePolynomial ![1 - (X : ℤ[X]), 0]
  rw [Subsingleton.elim (Ring.toIntAlgebra ℤ[X]) inferInstance] at heval
  rw [characteristicPolynomial_eq_sum, heval, mul_sum]
  refine sum_congr rfl fun A _ ↦ ?_
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_sub_cancel_left, zero_sub]
  rw [neg_pow (X : ℤ[X]), mul_right_comm _ (X ^ _), ← mul_assoc, ← pow_add, ← pow_add]
  -- The exponent of the sign on the right is |A| + 2(r - r(A)).
  have hcard := M.toNat_eRk_le_card A
  have hrank := M.toNat_eRk_le_toNat_eRank A
  refine congrArg (· * X ^ _) (neg_one_pow_congr ?_)
  simp only [Nat.even_iff]
  omega

/-- A matroid with a loop has zero characteristic polynomial. -/
theorem characteristicPolynomial_eq_zero_of_isLoop (he : M.IsLoop e) :
    M.characteristicPolynomial = 0 := by
  rw [characteristicPolynomial_eq_tuttePolynomial, M.tuttePolynomial_eq_X_one_mul_of_isLoop he]
  simp

/-- A matroid that is not loopless has zero characteristic polynomial. -/
theorem characteristicPolynomial_eq_zero_of_not_loopless (h : ¬ M.Loopless) :
    M.characteristicPolynomial = 0 := by
  rw [loopless_iff_forall_not_isLoop] at h
  push Not at h
  obtain ⟨e, -, he⟩ := h
  exact M.characteristicPolynomial_eq_zero_of_isLoop he

/-- **Deletion–contraction** for the characteristic polynomial at a non-coloop.
This includes loops, for which deletion and contraction coincide. -/
theorem characteristicPolynomial_eq_delete_sub_contract (he : e ∈ M.E) (hc : ¬ M.IsColoop e) :
    M.characteristicPolynomial =
      (M ＼ {e}).characteristicPolynomial - (M ／ {e}).characteristicPolynomial := by
  by_cases hl : M.IsLoop e
  · simp only [M.characteristicPolynomial_eq_zero_of_isLoop hl,
      contract_eq_delete_of_subset_loops (Set.singleton_subset_iff.mpr hl), sub_self]
  have hn := (M.isLoop_or_isNonloop e he).resolve_left hl
  simp only [characteristicPolynomial_eq_tuttePolynomial,
    M.tuttePolynomial_eq_delete_add_contract he hl hc, map_add, eRank_deleteElem_of_not_isColoop hc,
    hn.toNat_eRank, pow_succ]
  ring

/-- A coloop contributes a factor `X - 1` to the characteristic polynomial. -/
theorem characteristicPolynomial_eq_X_sub_one_mul_of_isColoop (he : M.IsColoop e) :
    M.characteristicPolynomial = (X - 1) * (M ／ {e}).characteristicPolynomial := by
  simp only [characteristicPolynomial_eq_tuttePolynomial,
    M.tuttePolynomial_eq_X_zero_mul_of_isColoop he, map_mul, MvPolynomial.aeval_X,
    Matrix.cons_val_zero, he.isNonloop.toNat_eRank, pow_succ]
  ring

end Matroid
