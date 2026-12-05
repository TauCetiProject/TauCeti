/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Order
public import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.WeightedGeometricMean

import TauCeti.Analysis.InnerProductSpace.Spectral.Commuting
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.Analysis.Matrix.Rpow
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.GroupWithZero.Units.Lemmas

/-!
# The weighted geometric mean of matrices

For a positive definite first argument and a positive semidefinite second argument, the
determinant of the weighted geometric mean is the weighted product of the determinants.

## Main results

* `Matrix.PosDef.wgm_eq_rpow_mul_rpow`: the usual product formula for commuting arguments.
* `Matrix.PosDef.det_wgm`: determinant of the weighted geometric mean.
-/

public section

open scoped ComplexOrder MatrixOrder
open Ring TauCeti

namespace Matrix

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] {A B : Matrix n n 𝕜}

open Function Module.End

private theorem toEuclideanLin_rpow_apply {X : Matrix n n 𝕜} (hX : 0 ≤ X) {μ : ℝ}
    {v : EuclideanSpace 𝕜 n} (hv : toEuclideanLin X v = (μ : 𝕜) • v) (t : ℝ) :
    toEuclideanLin (X ^ t) v = ((μ ^ t : ℝ) : 𝕜) • v := by
  rw [CFC.rpow_eq_cfc_real hX]
  exact (nonneg_iff_posSemidef.mp hX).isHermitian.toEuclideanLin_cfc_apply_of_apply_eq_smul _ hv

private theorem weighted_det_scalar (t : ℝ) {a b : ℝ} (ha : 0 < a) :
    a * (a⁻¹ * b) ^ t = a ^ (1 - t) * b ^ t := by
  simpa only [mul_one, Real.one_rpow, one_mul, mul_inv_cancel_left₀ ha.ne'] using
    (Real.mul_rpow_mul_mul_rpow_of_add_eq_one (x := 1) (y := a⁻¹ * b)
      (a := 1 - t) (b := t) ha.le (sub_add_cancel 1 t)).symm

private theorem rpow_sandwich (t : ℝ) {a b : ℝ} (ha : 0 < a) :
    a ^ (1 / 2 : ℝ) * (a ^ (-(1 / 2) : ℝ) * b * a ^ (-(1 / 2) : ℝ)) ^ t *
      a ^ (1 / 2 : ℝ) = a ^ (1 - t) * b ^ t := by
  have hn : a ^ (-(1 / 2) + -(1 / 2) : ℝ) = a⁻¹ := by norm_num [Real.rpow_neg_one]
  have hp : a ^ (1 / 2 + 1 / 2 : ℝ) = a := by norm_num
  rw [mul_right_comm (a ^ _ : ℝ) b, ← Real.rpow_add ha, hn,
    mul_right_comm, ← Real.rpow_add ha, hp, weighted_det_scalar t ha]

private theorem exists_joint_eigenbasis (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hAB : Commute A B) :
    ∃ (e : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)) (a b : n → ℝ),
      (∀ i, toEuclideanLin A (e i) = (a i : 𝕜) • e i) ∧
      ∀ i, toEuclideanLin B (e i) = (b i : 𝕜) • e i := by
  let T (k : Bool) : EuclideanSpace 𝕜 n →ₗ[𝕜] EuclideanSpace 𝕜 n :=
    cond k (toEuclideanLin B) (toEuclideanLin A)
  have hs (k : Bool) : (T k).IsSymmetric := by
    cases k <;> exact isSymmetric_toEuclideanLin_iff.mpr (by assumption)
  have hc : Pairwise (Commute on T) :=
    pairwise_on_bool.mpr (hAB.symm.map (Matrix.toLpLinAlgEquiv 2))
  obtain ⟨e, d, he⟩ :=
    LinearMap.IsSymmetric.exists_orthonormalBasis_apply_eq_smul_of_pairwise_commute
      hs hc finrank_euclideanSpace.symm
  have hre (k i) : ((RCLike.re (d k i) : ℝ) : 𝕜) = d k i :=
    RCLike.conj_eq_iff_re.mp <| (hs k).conj_eigenvalue_eq_self <|
      hasEigenvalue_of_hasEigenvector ⟨mem_eigenspace_iff.mpr (he k i), e.toBasis.ne_zero i⟩
  exact ⟨e, fun i => RCLike.re (d false i), fun i => RCLike.re (d true i),
    fun i => by rw [hre]; exact he false i, fun i => by rw [hre]; exact he true i⟩

/-- On commuting matrices the weighted mean is the product of the two real powers.
The second matrix may be singular, including at a negative weight. -/
theorem PosDef.wgm_eq_rpow_mul_rpow (hA : A.PosDef) (hB : B.PosSemidef)
    (hAB : Commute A B) (t : ℝ) : wgm t A B = A ^ (1 - t) * B ^ t := by
  obtain ⟨e, a, b, heA, heB⟩ := exists_joint_eigenbasis hA.isHermitian hB.isHermitian hAB
  apply toEuclideanLin.injective
  apply e.toBasis.ext
  intro i
  change toEuclideanLin (wgm t A B) (e i) = toEuclideanLin (A ^ (1 - t) * B ^ t) (e i)
  have ha : 0 < a i := by
    refine eigenvalue_pos_of_pos
      (hasEigenvalue_of_hasEigenvector ⟨mem_eigenspace_iff.mpr (heA i), e.toBasis.ne_zero i⟩) ?_
    intro v hv
    rw [inner_re_symm, re_inner_toEuclideanLin_self_eq_re_star_dotProduct_mulVec]
    exact hA.re_dotProduct_pos ((WithLp.ofLp_eq_zero 2).not.2 hv)
  let S := CFC.sqrt A
  let X := S⁻¹ʳ * B * S⁻¹ʳ
  have hX : 0 ≤ X := by
    simpa only [X, S, CFC.conjSqrt_apply, CFC.sqrt_ringInverse] using
      conjSqrt_nonneg A⁻¹ʳ hB.nonneg
  have hs : toEuclideanLin S (e i) = ((a i ^ (1 / 2 : ℝ) : ℝ) : 𝕜) • e i := by
    rw [show S = CFC.sqrt A from rfl, CFC.sqrt_eq_rpow]
    exact toEuclideanLin_rpow_apply hA.posSemidef.nonneg (heA i) _
  have hsi : toEuclideanLin S⁻¹ʳ (e i) = ((a i ^ (-(1 / 2) : ℝ) : ℝ) : 𝕜) • e i := by
    rw [show S = CFC.sqrt A from rfl, CFC.sqrt_eq_rpow, CFC.inverse_rpow _ _ hA.isStrictlyPositive]
    exact toEuclideanLin_rpow_apply hA.posSemidef.nonneg (heA i) _
  have hxe : toEuclideanLin X (e i) =
      ((a i ^ (-(1 / 2) : ℝ) * b i * a i ^ (-(1 / 2) : ℝ) : ℝ) : 𝕜) • e i := by
    rw [show X = S⁻¹ʳ * B * S⁻¹ʳ from rfl]
    simp only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply, hsi, map_smul, heB,
      smul_smul, RCLike.ofReal_mul]
    congr 1
    ring
  rw [wgm_eq_sqrt_mul_rpow_mul_sqrt t hB.nonneg]
  change toEuclideanLin (S * X ^ t * S) (e i) = _
  simp only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply, hs, map_smul,
    toEuclideanLin_rpow_apply hX hxe,
    toEuclideanLin_rpow_apply hA.posSemidef.nonneg (heA i),
    toEuclideanLin_rpow_apply hB.nonneg (heB i), smul_smul, ← RCLike.ofReal_mul]
  rw [← mul_assoc, rpow_sandwich t ha, mul_comm (a i ^ (1 - t))]

/-- The determinant of the weighted geometric mean is the weighted geometric product of the
determinants. The power is the real power of a nonnegative real number. -/
theorem PosDef.det_wgm (hA : A.PosDef) (hB : B.PosSemidef) (t : ℝ) :
    (wgm t A B).det = ((RCLike.re A.det ^ (1 - t) * RCLike.re B.det ^ t : ℝ) : 𝕜) := by
  let S := CFC.sqrt A
  let X := S⁻¹ʳ * B * S⁻¹ʳ
  have hX : X.PosSemidef := by
    apply nonneg_iff_posSemidef.mp
    simpa only [X, S, CFC.conjSqrt_apply, CFC.sqrt_ringInverse] using
      conjSqrt_nonneg A⁻¹ʳ hB.nonneg
  have hXdet : X.det = A.det⁻¹ * B.det := by
    have hAi : (A⁻¹ʳ).PosSemidef :=
      nonneg_iff_posSemidef.mp hA.isStrictlyPositive.ringInverse.nonneg
    rw [show X = CFC.sqrt A⁻¹ʳ * B * CFC.sqrt A⁻¹ʳ by simp only [X, S, CFC.sqrt_ringInverse],
      hAi.det_sqrt_mul_mul_sqrt, ← nonsing_inv_eq_ringInverse, det_nonsing_inv, Ring.inverse_eq_inv]
  have hAd : 0 < RCLike.re A.det := (RCLike.pos_iff.mp hA.det_pos).1
  have hAr := hA.isHermitian.ofReal_re_det
  have hBr := hB.isHermitian.ofReal_re_det
  have hXr : RCLike.re X.det = (RCLike.re A.det)⁻¹ * RCLike.re B.det := by
    rw [hXdet, ← hAr, ← hBr, ← RCLike.ofReal_inv, ← RCLike.ofReal_mul]
    simp only [RCLike.ofReal_re]
  rw [wgm_eq_sqrt_mul_rpow_mul_sqrt t hB.nonneg]
  change (S * X ^ t * S).det = _
  rw [hA.posSemidef.det_sqrt_mul_mul_sqrt, hX.det_rpow, hXr, ← hAr, ← RCLike.ofReal_mul]
  simp only [RCLike.ofReal_re]
  exact_mod_cast weighted_det_scalar t hAd

end Matrix
