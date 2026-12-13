/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.OperatorMonotone.Basic

/-!
# Functions that are not matrix convex

This file gives explicit `2 × 2` counterexamples to matrix convexity.

## Main statements

* `TauCeti.not_isMatrixConvexOn_cube`: the function `x ↦ x ^ 3` is not matrix convex of order two
  on `[0, ∞)`.

## References

* R. Bhatia, *Matrix Analysis*, Graduate Texts in Mathematics 169, Springer (1997), Section V.1.
-/

public section

open Matrix Set
open scoped MatrixOrder ComplexOrder

namespace TauCeti

/-- The function `x ↦ x ^ 3` is not matrix convex of order two on `[0, ∞)`. The matrices
`A = !![1, 1; 1, 1]` and `B = !![3, 1; 1, 1]` are positive semidefinite, and at `t = 1 / 2` the
gap `(A ^ 3 + B ^ 3) / 2 - ((A + B) / 2) ^ 3 = !![6, 1; 1, 0]` has determinant `-1`.
See Bhatia, *Matrix Analysis*, Example V.1.4. -/
theorem not_isMatrixConvexOn_cube : ¬ IsMatrixConvexOn 2 (fun x : ℝ ↦ x ^ 3) (Ici 0) := by
  intro hf
  let A : Matrix (Fin 2) (Fin 2) ℂ := vecMulVec 1 1
  let D : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![2, 0]
  have hA : A.PosSemidef := by
    simpa only [star_one] using posSemidef_vecMulVec_star_self (1 : Fin 2 → ℂ)
  have hD : D.PosSemidef := by simp [D, Fin.forall_fin_two]
  have hB : (A + D).PosSemidef := hA.add hD
  have hM : ((1 - 1 / 2 : ℝ) • A + (1 / 2 : ℝ) • (A + D)).IsHermitian :=
    (hA.isHermitian.smul (.all _)).add (hB.isHermitian.smul (.all _))
  have hcube : ((1 - 1 / 2 : ℝ) • A + (1 / 2 : ℝ) • (A + D)) ^ 3 ≤
      (1 - 1 / 2 : ℝ) • A ^ 3 + (1 / 2 : ℝ) • (A + D) ^ 3 := by
    simpa only [cfc_pow_id _ _ hM.isSelfAdjoint, cfc_pow_id _ _ hA.isHermitian.isSelfAdjoint,
      cfc_pow_id _ _ hB.isHermitian.isSelfAdjoint] using
      isMatrixConvexOn_iff.mp hf hA.isHermitian hB.isHermitian
        (fun _ hx ↦ spectrum_nonneg_of_nonneg hA.nonneg hx)
        (fun _ hx ↦ spectrum_nonneg_of_nonneg hB.nonneg hx)
        (show (1 / 2 : ℝ) ∈ Icc 0 1 by norm_num)
  have hgap : (1 - 1 / 2 : ℝ) • A ^ 3 + (1 / 2 : ℝ) • (A + D) ^ 3 -
      ((1 - 1 / 2 : ℝ) • A + (1 / 2 : ℝ) • (A + D)) ^ 3 = !![6, 1; 1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A, D, pow_succ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply,
        Matrix.vecMulVec_apply]
  have hdet : 0 ≤ (!![6, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ).det :=
    hgap ▸ (Matrix.le_iff.mp hcube).det_nonneg
  norm_num [Matrix.det_fin_two] at hdet

end TauCeti
