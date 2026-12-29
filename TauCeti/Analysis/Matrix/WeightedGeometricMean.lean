/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.WeightedGeometricMean

import Mathlib.Analysis.SpecialFunctions.Exponential
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Exponential.Log
import TauCeti.Analysis.Matrix.Kronecker
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.Analysis.Matrix.Rpow
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.LinearAlgebra.Matrix.Kronecker.Basic

/-!
# The weighted geometric mean of matrices

For a positive definite first argument and a positive semidefinite second argument, the
determinant of the weighted geometric mean is the weighted product of the determinants. On the
commuting tensor pair `1 ⊗ₖ B`, `A ⊗ₖ 1`, the weighted geometric mean is the Kronecker product
of real powers `A ^ p ⊗ₖ B ^ (1 - p)`. A single congruence carries the real powers of
`A^(-1/2) B A^(-1/2)` to the weighted geometric means of `A` and `B` at all weights.

## Main results

* `Matrix.PosDef.wgm_eq_rpow_mul_rpow`: the usual product formula for commuting arguments.
* `Matrix.PosDef.det_wgm`: determinant of the weighted geometric mean.
* `Matrix.PosDef.exists_isUnit_conjTranspose_mul_mul_eq_wgm`: one congruence carries `P^(r - t)` to
  `A #ᵣ B` for every `r`, where `P = A^(-1/2) B A^(-1/2)`.
* `Matrix.PosDef.wgm_one_kronecker_kronecker_one`: the commuting pair `1 ⊗ₖ B` and `A ⊗ₖ 1` of
  positive definite matrices has weighted geometric mean `A ^ p ⊗ₖ B ^ (1 - p)`.
* `Matrix.PosSemidef.wgm_eq_conjTranspose_mul_rpow_mul`: `A #ᵣ B` is the congruence by `A^(1/2)`
  of the real power `P ^ r` of `P = A^(-1/2) B A^(-1/2)`.
* `Matrix.PosDef.wgm_eq_sqrt_mul_exp_smul_mul_sqrt` and `Matrix.PosDef.hasDerivAt_wgm`: for
  positive definite `A` and `B`, `A #ₜ B = S e^(t L) S` with `S = A^(1/2)` and `L = log P`, so
  `t ↦ A #ₜ B` has derivative `S e^(t L) L S`.
-/

public section

open scoped ComplexOrder MatrixOrder
open Ring TauCeti

namespace Matrix

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] {A B : Matrix n n 𝕜}

open Module.End

/-- On commuting matrices the weighted mean is the product of the two real powers.
The second matrix may be singular, including at a negative weight. -/
theorem PosDef.wgm_eq_rpow_mul_rpow (hA : A.PosDef) (hB : B.PosSemidef)
    (hAB : Commute A B) (t : ℝ) : wgm t A B = A ^ (1 - t) * B ^ t := by
  obtain ⟨e, a, b, heA, heB⟩ :=
    hA.isHermitian.exists_orthonormalBasis_toEuclideanLin_apply_eq_smul_of_commute
      hB.isHermitian hAB
  apply toEuclideanLin.injective
  apply e.toBasis.ext
  intro i
  rw [OrthonormalBasis.coe_toBasis]
  have ha : 0 < a i := by
    refine eigenvalue_pos_of_pos
      (hasEigenvalue_of_hasEigenvector ⟨mem_eigenspace_iff.mpr (heA i), e.toBasis.ne_zero i⟩) ?_
    intro v hv
    rw [inner_re_symm, re_inner_toEuclideanLin_self_eq_re_star_dotProduct_mulVec]
    exact hA.re_dotProduct_pos ((WithLp.ofLp_eq_zero 2).not.2 hv)
  set S := CFC.sqrt A with hS
  set X := CFC.conjSqrt A⁻¹ʳ B with hX
  have hs : toEuclideanLin S (e i) = ((a i ^ (1 / 2 : ℝ) : ℝ) : 𝕜) • e i := by
    rw [hS, CFC.sqrt_eq_rpow]
    exact toEuclideanLin_rpow_apply_of_apply_eq_smul hA.posSemidef.nonneg (heA i) _
  have hsi : toEuclideanLin S⁻¹ʳ (e i) = ((a i ^ (-(1 / 2) : ℝ) : ℝ) : 𝕜) • e i := by
    rw [hS, CFC.sqrt_eq_rpow, CFC.inverse_rpow _ _ hA.isStrictlyPositive]
    exact toEuclideanLin_rpow_apply_of_apply_eq_smul hA.posSemidef.nonneg (heA i) _
  have hxe : toEuclideanLin X (e i) =
      ((a i ^ (-(1 / 2) : ℝ) * b i * a i ^ (-(1 / 2) : ℝ) : ℝ) : 𝕜) • e i := by
    rw [hX, CFC.conjSqrt_apply, CFC.sqrt_ringInverse, ← hS]
    simp only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply, hsi, map_smul, heB,
      smul_smul, RCLike.ofReal_mul]
    congr 1
    ring
  have hXnonneg : 0 ≤ X := conjSqrt_nonneg A⁻¹ʳ hB.nonneg
  rw [wgm_def, opMean_def, ← hX, ← CFC.rpow_eq_cfc_real hXnonneg, CFC.conjSqrt_apply, ← hS]
  simp only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply, hs, map_smul,
    toEuclideanLin_rpow_apply_of_apply_eq_smul hXnonneg hxe,
    toEuclideanLin_rpow_apply_of_apply_eq_smul hA.posSemidef.nonneg (heA i),
    toEuclideanLin_rpow_apply_of_apply_eq_smul hB.nonneg (heB i), smul_smul, ← RCLike.ofReal_mul]
  have hcoef : a i ^ (1 / 2 : ℝ) *
      ((a i ^ (-(1 / 2) : ℝ) * b i * a i ^ (-(1 / 2) : ℝ)) ^ t * a i ^ (1 / 2 : ℝ)) =
      b i ^ t * a i ^ (1 - t) := by
    have hinv : a i ^ (-(1 / 2) : ℝ) * a i ^ (-(1 / 2) : ℝ) = (a i)⁻¹ := by
      norm_num [← Real.rpow_add ha, Real.rpow_neg_one]
    have hroot : a i ^ (1 / 2 : ℝ) * a i ^ (1 / 2 : ℝ) = a i := by
      norm_num [← Real.rpow_add ha]
    calc
      _ = (a i ^ (1 / 2 : ℝ) * a i ^ (1 / 2 : ℝ)) *
          ((a i ^ (-(1 / 2) : ℝ) * a i ^ (-(1 / 2) : ℝ) * b i) ^ t) := by ac_rfl
      _ = _ := by
        rw [hroot, hinv, Real.mul_inv_mul_rpow_eq_rpow_one_sub_mul_rpow t ha, mul_comm]
  rw [hcoef]

/-- The determinant of the weighted geometric mean is the weighted geometric product of the
determinants. The power is the real power of a nonnegative real number. -/
theorem PosDef.det_wgm (hA : A.PosDef) (hB : B.PosSemidef) (t : ℝ) :
    (wgm t A B).det = ((RCLike.re A.det ^ (1 - t) * RCLike.re B.det ^ t : ℝ) : 𝕜) := by
  set X := CFC.conjSqrt A⁻¹ʳ B with hX
  have hXpos : X.PosSemidef := nonneg_iff_posSemidef.mp (conjSqrt_nonneg A⁻¹ʳ hB.nonneg)
  have hXdet : X.det = A.det⁻¹ * B.det := by
    have hAi : (A⁻¹ʳ).PosSemidef :=
      nonneg_iff_posSemidef.mp hA.isStrictlyPositive.ringInverse.nonneg
    rw [hX, CFC.conjSqrt_apply,
      hAi.det_sqrt_mul_mul_sqrt, ← nonsing_inv_eq_ringInverse, det_nonsing_inv, Ring.inverse_eq_inv]
  have hAd : 0 < RCLike.re A.det := (RCLike.pos_iff.mp hA.det_pos).1
  have hAr := hA.isHermitian.ofReal_re_det
  have hBr := hB.isHermitian.ofReal_re_det
  have hXr : RCLike.re X.det = (RCLike.re A.det)⁻¹ * RCLike.re B.det := by
    rw [hXdet, ← hAr, ← hBr, ← RCLike.ofReal_inv, ← RCLike.ofReal_mul]
    simp only [RCLike.ofReal_re]
  rw [wgm_def, opMean_def, ← hX, ← CFC.rpow_eq_cfc_real hXpos.nonneg, CFC.conjSqrt_apply,
    hA.posSemidef.det_sqrt_mul_mul_sqrt, hXpos.det_rpow, hXr, ← hAr, ← RCLike.ofReal_mul]
  simp only [RCLike.ofReal_re]
  exact_mod_cast Real.mul_inv_mul_rpow_eq_rpow_one_sub_mul_rpow t hAd

/-- **Simultaneous congruence along the geodesic.** For positive definite `A` and `B`, every weight
`t` and `P = A^(-1/2) B A^(-1/2)`, there is an invertible matrix `Y` whose congruence
`X ↦ Yᴴ X Y` carries `P^(r - t)` to `A #ᵣ B` for every `r`. At `r = t`, `0` and `1` it carries
`1`, `P^(-t)` and `P^(1-t)` to `A #ₜ B`, `A` and `B`. -/
theorem PosDef.exists_isUnit_conjTranspose_mul_mul_eq_wgm (hA : A.PosDef) (hB : B.PosDef) (t : ℝ) :
    ∃ Y : Matrix n n 𝕜, IsUnit Y ∧ ∀ r : ℝ,
      Yᴴ * ((CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹) ^ (r - t) * Y = wgm r A B := by
  set S := CFC.sqrt A
  have hS : S.PosDef := isStrictlyPositive_iff_posDef.1 (hA.isStrictlyPositive.sqrt A)
  set P := S⁻¹ * B * S⁻¹
  have hPs := (hA.posDef_inv_sqrt_mul_mul_inv_sqrt hB).isStrictlyPositive
  set F := P ^ (t / 2)
  have hF : F.PosDef := isStrictlyPositive_iff_posDef.1 (hPs.rpow P _)
  have hYh : (F * S)ᴴ = S * F := by rw [conjTranspose_mul, hF.isHermitian.eq, hS.isHermitian.eq]
  refine ⟨F * S, hF.isUnit.mul hS.isUnit, fun r ↦ ?_⟩
  calc (F * S)ᴴ * P ^ (r - t) * (F * S) = S * (F * P ^ (r - t) * F) * S := by
        simp only [hYh, Matrix.mul_assoc]
    _ = S * P ^ r * S := by
        rw [← CFC.rpow_add hPs.isUnit, ← CFC.rpow_add hPs.isUnit,
          show t / 2 + (r - t) + t / 2 = r by ring]
    _ = wgm r A B := by
        rw [wgm_eq_sqrt_mul_rpow_mul_sqrt r hB.posSemidef.nonneg, ← nonsing_inv_eq_ringInverse]

open scoped Kronecker in
/-- **The commuting perspective at a tensor pair.** For positive definite `A` and `B`, the
weighted geometric mean of the commuting pair `1 ⊗ₖ B` and `A ⊗ₖ 1` is
`A ^ p ⊗ₖ B ^ (1 - p)`. -/
theorem PosDef.wgm_one_kronecker_kronecker_one {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {A : Matrix ι ι 𝕜} {B : Matrix κ κ 𝕜} (hA : A.PosDef)
    (hB : B.PosDef) (p : ℝ) :
    wgm p ((1 : Matrix ι ι 𝕜) ⊗ₖ B) (A ⊗ₖ (1 : Matrix κ κ 𝕜)) =
      cfc (fun x : ℝ ↦ x ^ p) A ⊗ₖ cfc (fun x : ℝ ↦ x ^ (1 - p)) B := by
  have hD : ((1 : Matrix ι ι 𝕜) ⊗ₖ B).PosDef := PosDef.one.kronecker hB
  have hC : (A ⊗ₖ (1 : Matrix κ κ 𝕜)).PosSemidef := (hA.kronecker PosDef.one).posSemidef
  rw [hD.wgm_eq_rpow_mul_rpow hC (commute_kronecker_one_one_kronecker A B).symm p,
    CFC.rpow_eq_cfc_real hD.posSemidef.nonneg, CFC.rpow_eq_cfc_real hC.nonneg, cfc_one_kronecker,
    cfc_kronecker_one, ← mul_kronecker_mul, one_mul, mul_one]


/-- The weighted geometric mean `A #ᵣ B` is the congruence by `A^(1/2)` of the real power `P ^ r`
of `P = A^(-1/2) B A^(-1/2)`. -/
theorem PosSemidef.wgm_eq_conjTranspose_mul_rpow_mul (hB : B.PosSemidef) (r : ℝ) :
    wgm r A B = (CFC.sqrt A)ᴴ * ((CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹) ^ r * CFC.sqrt A := by
  rw [wgm_eq_sqrt_mul_rpow_mul_sqrt r hB.nonneg,
    (LE.le.posSemidef (CFC.sqrt_nonneg A)).isHermitian.eq, nonsing_inv_eq_ringInverse]

section Exp

open NormedSpace
open scoped Matrix.Norms.Frobenius

/-- The weighted geometric means `A #ₜ B` are `S e^(t L) S` with `S = A^(1/2)` and
`L = log (A^(-1/2) B A^(-1/2))`. -/
theorem PosDef.wgm_eq_sqrt_mul_exp_smul_mul_sqrt (hA : A.PosDef) (hB : B.PosDef) (t : ℝ) :
    wgm t A B = CFC.sqrt A *
      exp (t • cfc Real.log ((CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹)) * CFC.sqrt A := by
  rw [hB.posSemidef.wgm_eq_conjTranspose_mul_rpow_mul,
    (hA.posDef_inv_sqrt_mul_mul_inv_sqrt hB).rpow_eq_exp_smul_cfc_log,
    (LE.le.posSemidef (CFC.sqrt_nonneg A)).isHermitian.eq]

/-- The derivative of `t ↦ A #ₜ B` is `S e^(t L) L S`, with `S` and `L` as in
`Matrix.PosDef.wgm_eq_sqrt_mul_exp_smul_mul_sqrt`. -/
theorem PosDef.hasDerivAt_wgm (hA : A.PosDef) (hB : B.PosDef) (t : ℝ) :
    HasDerivAt (fun s ↦ wgm s A B) (CFC.sqrt A *
      (exp (t • cfc Real.log ((CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹)) *
        cfc Real.log ((CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹)) * CFC.sqrt A) t := by
  simp only [hA.wgm_eq_sqrt_mul_exp_smul_mul_sqrt hB]
  exact ((hasDerivAt_exp_smul_const _ t).const_mul _).mul_const _

end Exp

end Matrix
