/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.OperatorMonotone.Basic
import TauCeti.Algebra.Algebra.Spectrum
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic

/-!
# Functions that are not matrix convex

This file gives explicit `2 × 2` counterexamples to matrix convexity.

## Main statements

* `TauCeti.not_isMatrixConvexOn_cube`: the function `x ↦ x ^ 3` is not matrix convex of order two
  on `[0, ∞)`.
* `TauCeti.not_isMatrixConvexOn_abs`: absolute value fails matrix convexity of order two on
  every neighbourhood of zero.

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
  have hM : ((1 / 2 : ℝ) • A + (1 / 2 : ℝ) • (A + D)).IsHermitian :=
    (hA.isHermitian.smul (.all _)).add (hB.isHermitian.smul (.all _))
  have hcube : ((1 / 2 : ℝ) • A + (1 / 2 : ℝ) • (A + D)) ^ 3 ≤
      (1 / 2 : ℝ) • A ^ 3 + (1 / 2 : ℝ) • (A + D) ^ 3 := by
    simpa only [sub_half, cfc_pow_id _ _ hM.isSelfAdjoint,
      cfc_pow_id _ _ hA.isHermitian.isSelfAdjoint,
      cfc_pow_id _ _ hB.isHermitian.isSelfAdjoint] using
      isMatrixConvexOn_iff.mp hf hA.isHermitian hB.isHermitian
        (fun _ hx ↦ spectrum_nonneg_of_nonneg hA.nonneg hx)
        (fun _ hx ↦ spectrum_nonneg_of_nonneg hB.nonneg hx)
        (show (1 / 2 : ℝ) ∈ Icc 0 1 by norm_num)
  have hgap : (1 / 2 : ℝ) • A ^ 3 + (1 / 2 : ℝ) • (A + D) ^ 3 -
      ((1 / 2 : ℝ) • A + (1 / 2 : ℝ) • (A + D)) ^ 3 = !![6, 1; 1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A, D, pow_succ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply,
        Matrix.vecMulVec_apply]
  have hdet : 0 ≤ (!![6, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ).det :=
    hgap ▸ (Matrix.le_iff.mp hcube).det_nonneg
  norm_num [Matrix.det_fin_two] at hdet

open Filter Topology

-- By homogeneity, midpoint convexity near zero would give the triangle inequality
-- in the Loewner order for every pair of Hermitian matrices.
private theorem abs_add_le_of_isMatrixConvexOn_abs {I : Set ℝ} (hI : I ∈ 𝓝 0)
    {n : ℕ} (hf : IsMatrixConvexOn n (fun x ↦ |x|) I)
    {A B : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    CFC.abs (A + B) ≤ CFC.abs A + CFC.abs B := by
  open scoped Matrix.Norms.L2Operator in
  have small (M : Matrix (Fin n) (Fin n) ℂ) : ∀ᶠ r in 𝓝[>] (0 : ℝ), spectrum ℝ (r • M) ⊆ I := by
    have ht : Tendsto (fun r : ℝ ↦ r • M) (𝓝[>] 0) (𝓝 0) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds
      have hc : Continuous (fun r : ℝ ↦ r • M) := by fun_prop
      simpa using hc.tendsto 0
    have hmem : I ∈ 𝓝ˢ (spectrum ℝ (0 : Matrix (Fin n) (Fin n) ℂ)) :=
      nhdsSet_mono spectrum.zero_subset (by simpa using hI)
    exact ht.eventually (((upperHemicontinuous_spectrum ℝ _).upperHemicontinuousAt 0 _
      hmem).mono fun _ h ↦ subset_of_mem_nhdsSet h)
  obtain ⟨r, hr, hAr, hBr⟩ := (eventually_mem_nhdsWithin.and ((small A).and (small B))).exists
  have hr' : 0 < r := hr
  have h := isMatrixConvexOn_iff.mp hf (hA.smul (.all r)) (hB.smul (.all r)) hAr hBr
    (show (1 / 2 : ℝ) ∈ Icc 0 1 by norm_num)
  simp only [sub_half, ← smul_add, ← Real.norm_eq_abs] at h
  rw [← CFC.abs_eq_cfc_norm _ (((hA.add hB).smul (.all r)).smul (.all _)).isSelfAdjoint,
    ← CFC.abs_eq_cfc_norm _ (hA.smul (.all r)).isSelfAdjoint,
    ← CFC.abs_eq_cfc_norm _ (hB.smul (.all r)).isSelfAdjoint] at h
  simpa only [CFC.abs_smul, Real.norm_of_nonneg hr'.le, Real.norm_of_nonneg (by norm_num :
    (0 : ℝ) ≤ 1 / 2), ← smul_add, smul_le_smul_iff_of_pos_left (by norm_num : (0 : ℝ) < 1 / 2),
    smul_le_smul_iff_of_pos_left hr'] using h

/-- Absolute value is not matrix convex of order two on any neighbourhood of zero.
The rank-one matrices formed from `(1, 2)` and `(1, -2)` have difference four times the
swap matrix, while their sum has first diagonal entry two.
See Bhatia, *Matrix Analysis*, Example V.1.11, for the failure on the whole line. -/
theorem not_isMatrixConvexOn_abs {I : Set ℝ} (hI : I ∈ 𝓝 0) :
    ¬ IsMatrixConvexOn 2 (fun x ↦ |x|) I := by
  intro hf
  let u : Fin 2 → ℂ := ![1, 2]
  let v : Fin 2 → ℂ := ![1, -2]
  let A := vecMulVec u (star u)
  let B := vecMulVec v (star v)
  have hA : A.PosSemidef := posSemidef_vecMulVec_self_star u
  have hB : B.PosSemidef := posSemidef_vecMulVec_self_star v
  have h := abs_add_le_of_isMatrixConvexOn_abs hI hf hA.isHermitian hB.isHermitian.neg
  have hdiff : A + -B = (4 : ℝ) • (Equiv.swap (0 : Fin 2) 1).permMatrix ℂ := by
    ext i j
    simp only [Matrix.add_apply, Matrix.neg_apply, A, B, vecMulVec_apply, Pi.star_apply]
    fin_cases i <;> fin_cases j <;>
      norm_num [u, v, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
  rw [hdiff, CFC.abs_smul, CFC.abs_of_mem_unitary (permMatrix_mem_unitary _),
    CFC.abs_neg, CFC.abs_of_nonneg A hA.nonneg, CFC.abs_of_nonneg B hB.nonneg] at h
  have hdiag := (Matrix.le_iff.mp h).diag_nonneg (i := 0)
  simp only [Matrix.sub_apply, Matrix.add_apply, A, B, vecMulVec_apply, Pi.star_apply] at hdiag
  norm_num [u, v] at hdiag

end TauCeti
