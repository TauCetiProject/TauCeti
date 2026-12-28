/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Diagonalization by a triangular change of coordinates

For a partial order, diagonalization by an invertible lower triangular matrix determines
all entries outside the strict lower part, including entries at incomparable indices.
-/

public section

namespace Matrix

/-- If `P` is lower triangular for a partial order and carries `A` to a diagonal matrix,
then `A` agrees with that diagonal matrix outside the strict lower part. -/
theorem apply_eq_diagonal_of_mul_eq_diagonal_mul {ι R : Type*} [PartialOrder ι] [Fintype ι]
    [DecidableEq ι] [CommRing R] {P A : Matrix ι ι R} {d : ι → R}
    (hp : IsUnit P) (ht : ∀ i j, ¬ j ≤ i → P i j = 0)
    (ha : P * A = diagonal d * P) {i j : ι} (hji : ¬ j < i) :
    A i j = diagonal d i j := by
  have hdiag := (isUnit_iff_isUnit_det P).mp hp
  rw [det_eq_prod_diag_of_apply_eq_zero_of_not_le ht, IsUnit.prod_univ_iff] at hdiag
  have : WellFoundedLT ι := Finite.to_wellFoundedLT
  induction i using WellFoundedLT.induction with
  | _ i ih =>
    have h := congr_fun₂ ha i j
    rw [← col_apply (P * A), col_mul_eq_mulVec_col, diagonal_mul] at h
    rw [mulVec_apply_of_minimal ht (U := {k | ¬ k < i}) _ (fun _ hk hle ↦
      eq_of_le_of_not_lt hle hk), col_apply] at h
    · apply (hdiag i).mul_right_inj.mp
      rw [h]
      by_cases hij : i = j
      · subst j
        rw [diagonal_apply_eq, mul_comm]
      · rw [ht i j (fun hle ↦ hji (lt_of_le_of_ne hle (Ne.symm hij))), diagonal_apply_ne _ hij,
          mul_zero, mul_zero]
    · intro k hk
      have hlt : k < i := not_not.mp hk
      have hkj : k ≠ j := fun he ↦ hji (he ▸ hlt)
      rw [col_apply, ih k hlt (fun hjk ↦ hji (hjk.trans hlt)), diagonal_apply_ne _ hkj]

end Matrix
