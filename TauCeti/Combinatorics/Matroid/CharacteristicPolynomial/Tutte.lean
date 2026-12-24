/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Matroid.CharacteristicPolynomial.Basic
public import TauCeti.Combinatorics.Matroid.TuttePolynomial
import TauCeti.Combinatorics.Matroid.Rank.ENat

/-!
# The characteristic polynomial as a Tutte evaluation

For a finite matroid `M` of rank `r`, the characteristic polynomial is the Tutte evaluation
`χ_M(q) = (-1)^r T_M(1 - q, 0)` (`Matroid.characteristicPolynomial_eq_tuttePolynomial`): the two
subset sums agree term by term, the summand of a set `A` carrying the sign
`(-1)^(r + (r - r(A)) + (|A| - r(A)))`, which has the parity of `|A|`.

Through this evaluation the deletion–contraction recursion of the Tutte polynomial becomes one
for `χ_M`. A loop forces `χ_M = 0` (`Matroid.characteristicPolynomial_eq_zero_of_isLoop`). An
element `e` that is not a coloop gives `χ_M = χ_(M ＼ e) - χ_(M ／ e)`
(`Matroid.characteristicPolynomial_eq_delete_sub_contract`), and a coloop gives
`χ_M = (q - 1) χ_(M ／ e)` (`Matroid.characteristicPolynomial_eq_X_sub_one_mul_of_isColoop`).
These recursions are what the induction behind Whitney's broken circuit theorem runs on.

## References

* F. Ardila, *Algebraic and geometric methods in enumerative combinatorics*, arXiv:1409.2562,
  §7.7.1.
-/

public section

open Finset Polynomial

namespace Matroid

variable {α : Type*} (M : Matroid α) [M.Finite] {e : α}

/-- The characteristic polynomial of a finite matroid of rank `r` is the Tutte evaluation
`χ_M(X) = (-1)^r T_M(1 - X, 0)`. -/
theorem characteristicPolynomial_eq_tuttePolynomial :
    M.characteristicPolynomial =
      (-1) ^ M.eRank.toNat * MvPolynomial.aeval ![1 - X, 0] M.tuttePolynomial := by
  -- Match the generic integer algebra in the evaluation formula with the one on `ℤ[X]`.
  have heval := M.aeval_tuttePolynomial ![1 - (X : ℤ[X]), 0]
  rw [Subsingleton.elim (Ring.toIntAlgebra ℤ[X]) inferInstance] at heval
  rw [characteristicPolynomial_eq_sum, heval, mul_sum]
  refine sum_congr rfl fun A _ ↦ ?_
  have hcard := M.toNat_eRk_le_card A
  have hrank := M.toNat_eRk_le_toNat_eRank A
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_sub_cancel_left, zero_sub]
  rw [neg_pow (X : ℤ[X]), mul_right_comm _ (X ^ _), ← mul_assoc, ← mul_assoc, ← pow_add,
    ← pow_add]
  -- The sign exponent is `|A| + 2 (r(E) - r(A))`.
  refine congrArg (· * _) (neg_one_pow_congr ?_)
  simp only [Nat.even_iff]
  omega

/-- A finite matroid with a loop has characteristic polynomial `0`. -/
theorem characteristicPolynomial_eq_zero_of_isLoop (he : M.IsLoop e) :
    M.characteristicPolynomial = 0 := by
  rw [characteristicPolynomial_eq_tuttePolynomial, tuttePolynomial_eq_X_one_mul_of_isLoop M he]
  simp

/-- **Deletion–contraction** for the characteristic polynomial: if `e ∈ E` is not a coloop, then
`χ_M = χ_(M ＼ {e}) - χ_(M ／ {e})`. For a loop `e` both sides vanish, since then
`M ／ {e} = M ＼ {e}`. -/
theorem characteristicPolynomial_eq_delete_sub_contract (he : e ∈ M.E) (hc : ¬ M.IsColoop e) :
    M.characteristicPolynomial =
      (M ＼ {e}).characteristicPolynomial - (M ／ {e}).characteristicPolynomial := by
  obtain hl | hn := M.isLoop_or_isNonloop e he
  · have hcd : M ／ {e} = M ＼ {e} :=
      contract_eq_delete_of_subset_loops (Set.singleton_subset_iff.2 hl)
    rw [characteristicPolynomial_eq_zero_of_isLoop M hl, eq_comm, sub_eq_zero]
    simp_rw [hcd]
  simp only [characteristicPolynomial_eq_tuttePolynomial,
    tuttePolynomial_eq_delete_add_contract M he hn.not_isLoop hc,
    eRank_deleteElem_of_not_isColoop hc, hn.toNat_eRank, map_add]
  ring

/-- If `e` is a coloop, then `χ_M = (X - 1) χ_(M ／ {e})`. -/
theorem characteristicPolynomial_eq_X_sub_one_mul_of_isColoop (he : M.IsColoop e) :
    M.characteristicPolynomial = (X - 1) * (M ／ {e}).characteristicPolynomial := by
  simp only [characteristicPolynomial_eq_tuttePolynomial,
    tuttePolynomial_eq_X_zero_mul_of_isColoop M he, he.isNonloop.toNat_eRank, map_mul,
    MvPolynomial.aeval_X, Matrix.cons_val_zero]
  ring

end Matroid
