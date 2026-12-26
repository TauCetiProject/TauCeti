/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.ParabolicFourierODE.FourierRecovery
import TauCeti.Analysis.Normed.Group.Pi
import TauCeti.Analysis.Fourier.Monomial
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Topology.Algebra.Module.Matrix

/-!
# Differentiated parabolic Fourier recovery

This file transports the first two horizontal Fourier derivatives through the inverse gauge and
proves the coefficient differentiation formulas used by the matrix mode equation.  The vertical
coefficient identity is `IsRealAnalytic.integral_coordinate_eq` in the analytic module, and the
entry module combines it with these formulas in `IsRealAnalytic.modeCoeff_isModeSolution`.
-/

public section

noncomputable section

open Complex Filter Laplacian MeasureTheory Set
open scoped ContDiff Interval Matrix Matrix.Norms.Elementwise UpperHalfPlane

namespace TauCeti.ParabolicFourierODE

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- One differentiated positive matrix mode is the inverse common gauge applied to the sum of
the scalar Fourier derivative and the common matrix derivative. -/
theorem modeVelocity_modeMatrix_mulVec (w : ℝ) (A : Matrix ι ι ℂ) (n : ℤ)
    (x : ℝ) (u : ι → ℂ) :
    modeVelocity (modeMatrix w A n) x *ᵥ u =
      modeKernel (modeMatrix w A 0) x *ᵥ
        (AddCircle.fourier n (x : AddCircle (w - 0)) •
            ((2 * Real.pi * I * n / w : ℂ) • u) +
          AddCircle.fourier n (x : AddCircle (w - 0)) •
            ((2 * Real.pi * I : ℂ) • (modeMatrix w A 0 *ᵥ u))) := by
  let c : ℂ := 2 * (Real.pi : ℂ) * I
  have hB : c • modeMatrix w A n =
      (2 * (Real.pi : ℂ) * I * (n : ℂ) / (w : ℂ)) • 1 +
        c • modeMatrix w A 0 := by
    simp only [modeMatrix_def, Int.cast_zero, zero_smul, zero_add]
    dsimp only [c]
    module
  simp only [modeVelocity_def]
  rw [modeKernel_modeMatrix_eq w A n x]
  rw [← Matrix.mul_smul, show (2 * (Real.pi : ℂ) * I) = c by rfl, hB]
  rw [AddCircle.fourier_coe_apply]
  push_cast
  simp only [sub_zero, Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_add,
    Matrix.mulVec_smul, Matrix.mulVec_mulVec]
  module

/-- Two differentiations of a positive matrix mode split into the scalar Fourier acceleration,
the two cross terms, and the common matrix acceleration. -/
theorem modeAcceleration_modeMatrix_mulVec (w : ℝ) (A : Matrix ι ι ℂ) (n : ℤ)
    (x : ℝ) (u : ι → ℂ) :
    modeAcceleration (modeMatrix w A n) x *ᵥ u =
      modeKernel (modeMatrix w A 0) x *ᵥ
        (AddCircle.fourier n (x : AddCircle (w - 0)) •
              ((2 * Real.pi * I * n / w : ℂ) ^ 2 • u) +
          (AddCircle.fourier n (x : AddCircle (w - 0)) •
              (2 * Real.pi * I * n / w : ℂ) • (2 * Real.pi * I : ℂ) •
                (modeMatrix w A 0 *ᵥ u) +
            (AddCircle.fourier n (x : AddCircle (w - 0)) •
                (2 * Real.pi * I * n / w : ℂ) • (2 * Real.pi * I : ℂ) •
                  (modeMatrix w A 0 *ᵥ u) +
              AddCircle.fourier n (x : AddCircle (w - 0)) •
                (2 * Real.pi * I : ℂ) ^ 2 • ((modeMatrix w A 0) ^ 2 *ᵥ u)))) := by
  let c : ℂ := 2 * (Real.pi : ℂ) * I
  let d : ℂ := 2 * (Real.pi : ℂ) * I * (n : ℂ) / (w : ℂ)
  let B0 := modeMatrix w A 0
  have hB : c • modeMatrix w A n = d • 1 + c • B0 := by
    simp only [B0, modeMatrix_def, Int.cast_zero, zero_smul, zero_add]
    dsimp only [c, d]
    module
  have hBsq : c ^ 2 • (modeMatrix w A n) ^ 2 =
      (d • 1 + c • B0) * (d • 1 + c • B0) := by
    rw [pow_two, pow_two, ← smul_mul_smul_comm, hB]
  simp only [modeAcceleration_def]
  rw [modeKernel_modeMatrix_eq w A n x]
  rw [show (2 * (Real.pi : ℂ) * I) = c by rfl, ← Matrix.mul_smul, hBsq]
  rw [AddCircle.fourier_coe_apply]
  push_cast
  simp only [sub_zero, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, Matrix.one_mul, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_add,
    Matrix.mulVec_smul, Matrix.mulVec_mulVec, pow_two]
  dsimp [c, d, B0]
  module

/-- The termwise second derivatives of the positive matrix modes recover the actual horizontal
second derivative at every real horizontal coordinate. -/
theorem IsRealAnalytic.hasSum_modeAcceleration_mulVec_modeCoeff
    {F : ℍ → ι → ℂ} (hF : IsRealAnalytic F) {w : ℝ} (hw : 0 < w)
    {A : Matrix ι ι ℂ} (hcov : IsParabolicCovariant w A F) {y : ℝ} (hy : 0 < y)
    (x : ℝ) :
    HasSum (fun n : ℤ ↦ modeAcceleration (modeMatrix w A n) x *ᵥ
        modeCoeff w (modeMatrix w A n) F y)
      (horizontalSecondDerivative F y x) := by
  let B0 := modeMatrix w A 0
  let c : ℂ := 2 * (Real.pi : ℂ) * I
  let M : (ι → ℂ) →L[ℂ] (ι → ℂ) := (c • B0).mulVecCLM
  let M2 : (ι → ℂ) →L[ℂ] (ι → ℂ) := (c ^ 2 • B0 ^ 2).mulVecCLM
  have hzero := hF.hasSum_fourier_smul_modeCoeff hw hcov hy x
  have hone := hF.hasSum_fourier_smul_frequency_modeCoeff hw hcov hy x
  have htwo := hF.hasSum_fourier_smul_frequency_sq_modeCoeff hw hcov hy x
  have hadd := htwo.add ((hone.mapL M).add ((hone.mapL M).add (hzero.mapL M2)))
  let L : (ι → ℂ) →L[ℂ] (ι → ℂ) := (modeKernel B0 x).mulVecCLM
  have hmap := hadd.mapL L
  have hlimit : L (gaugeHorizontalSecondDerivative B0 F y x +
      (M (gaugeHorizontalDerivative B0 F y x) +
        (M (gaugeHorizontalDerivative B0 F y x) + M2 (gaugeIntegrand B0 F y x)))) =
      horizontalSecondDerivative F y x := by
    calc
      _ = modeKernel B0 x *ᵥ
          (gaugeHorizontalSecondDerivative B0 F y x +
            (c • (B0 *ᵥ gaugeHorizontalDerivative B0 F y x) +
              (c • (B0 *ᵥ gaugeHorizontalDerivative B0 F y x) +
                c ^ 2 • (B0 ^ 2 *ᵥ gaugeIntegrand B0 F y x)))) := by
            simp only [L, M, M2, Matrix.mulVecCLM_apply, Matrix.smul_mulVec]
      _ = modeKernel B0 x *ᵥ
          (gaugeKernel B0 x *ᵥ horizontalSecondDerivative F y x) := by
            simp only [gaugeHorizontalSecondDerivative_def, gaugeHorizontalDerivative_def,
              gaugeIntegrand_def]
            simp_rw [gaugeVelocity_mulVec, gaugeAcceleration_mulVec]
            have hcneg : (-2 * (Real.pi : ℂ) * I) = -c := by
              dsimp [c]
              ring
            rw [hcneg]
            simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
              pow_two, Matrix.mul_assoc]
            module
      _ = horizontalSecondDerivative F y x := by
            rw [Matrix.mulVec_mulVec, modeKernel_mul_gaugeKernel, Matrix.one_mulVec]
  rw [hlimit] at hmap
  refine hmap.congr_fun fun n ↦ ?_
  simp only [L, M, M2, B0, c, Matrix.mulVecCLM_apply, Matrix.mulVec_smul,
    Matrix.smul_mulVec]
  exact modeAcceleration_modeMatrix_mulVec w A n x _

/-- The termwise first derivatives of the positive matrix modes recover the actual horizontal
derivative at every real horizontal coordinate. -/
theorem IsRealAnalytic.hasSum_modeVelocity_mulVec_modeCoeff
    {F : ℍ → ι → ℂ} (hF : IsRealAnalytic F) {w : ℝ} (hw : 0 < w)
    {A : Matrix ι ι ℂ} (hcov : IsParabolicCovariant w A F) {y : ℝ} (hy : 0 < y)
    (x : ℝ) :
    HasSum (fun n : ℤ ↦ modeVelocity (modeMatrix w A n) x *ᵥ
        modeCoeff w (modeMatrix w A n) F y)
      (horizontalDerivative F y x) := by
  let B0 := modeMatrix w A 0
  let c : ℂ := 2 * (Real.pi : ℂ) * I
  have hzero := hF.hasSum_fourier_smul_modeCoeff hw hcov hy x
  have hone := hF.hasSum_fourier_smul_frequency_modeCoeff hw hcov hy x
  let M : (ι → ℂ) →L[ℂ] (ι → ℂ) := (c • B0).mulVecCLM
  have hadd := hone.add (hzero.mapL M)
  let L : (ι → ℂ) →L[ℂ] (ι → ℂ) := (modeKernel B0 x).mulVecCLM
  have hmap := hadd.mapL L
  have hlimit : L (gaugeHorizontalDerivative B0 F y x +
      M (gaugeIntegrand B0 F y x)) = horizontalDerivative F y x := by
    calc
      L (gaugeHorizontalDerivative B0 F y x + M (gaugeIntegrand B0 F y x)) =
          modeKernel B0 x *ᵥ (gaugeHorizontalDerivative B0 F y x +
            c • (B0 *ᵥ gaugeIntegrand B0 F y x)) := by
              simp only [L, M, Matrix.mulVecCLM_apply, Matrix.smul_mulVec]
      _ = modeKernel B0 x *ᵥ
          (gaugeKernel B0 x *ᵥ horizontalDerivative F y x) := by
            rw [gaugeHorizontalDerivative_def, gaugeVelocity_mulVec, gaugeIntegrand_def]
            have hcneg : (-2 * (Real.pi : ℂ) * I) = -c := by
              dsimp [c]
              ring
            rw [hcneg, neg_smul]
            abel_nf
      _ = horizontalDerivative F y x := by
            rw [Matrix.mulVec_mulVec, modeKernel_mul_gaugeKernel, Matrix.one_mulVec]
  rw [hlimit] at hmap
  refine hmap.congr_fun fun n ↦ ?_
  simp only [L, M, B0, c, Matrix.mulVecCLM_apply,
    Matrix.mulVec_smul, Matrix.smul_mulVec]
  exact modeVelocity_modeMatrix_mulVec w A n x _

private theorem continuousOn_swap_of_contDiffOn {g : ℝ × ℝ → ι → ℂ}
    (hg : ContDiffOn ℝ ∞ g (Ioi 0 ×ˢ (Set.univ : Set ℝ)))
    {a b c d : ℝ} (ha : 0 < a) :
    ContinuousOn (fun p : ℝ × ℝ ↦ g (p.2, p.1)) (Icc c d ×ˢ Icc a b) := by
  apply hg.continuousOn.comp continuous_swap.continuousOn
  rintro p ⟨_, hp⟩
  exact ⟨ha.trans_le hp.1, Set.mem_univ p.1⟩

/-- The actual termwise first horizontal derivatives converge uniformly on every closed
rectangle at positive height. -/
theorem IsRealAnalytic.hasSumUniformlyOn_modeVelocity_mulVec_modeCoeff_of_Icc
    {F : ℍ → ι → ℂ} (hF : IsRealAnalytic F) {w : ℝ} (hw : 0 < w)
    {A : Matrix ι ι ℂ} (hcov : IsParabolicCovariant w A F) {a b c₀ d₀ : ℝ} (ha : 0 < a) :
    HasSumUniformlyOn
      (fun (n : ℤ) (p : ℝ × ℝ) ↦ modeVelocity (modeMatrix w A n) p.1 *ᵥ
        modeCoeff w (modeMatrix w A n) F p.2)
      (fun p ↦ horizontalDerivative F p.2 p.1)
      (Icc c₀ d₀ ×ˢ Icc a b) := by
  let B := modeMatrix w A 0
  let c : ℂ := 2 * (Real.pi : ℂ) * I
  let M : (ι → ℂ) →L[ℂ] (ι → ℂ) := (c • B).mulVecCLM
  let L : ℝ × ℝ → ((ι → ℂ) × (ι → ℂ)) →L[ℂ] (ι → ℂ) := fun p ↦
    (modeKernel B p.1).mulVecCLM.comp ((ContinuousLinearMap.id ℂ (ι → ℂ)).coprod M)
  have hL : Continuous (fun q : (ℝ × ℝ) × ((ι → ℂ) × (ι → ℂ)) ↦ L q.1 q.2) := by
    have hP : Continuous (fun q : (ℝ × ℝ) × ((ι → ℂ) × (ι → ℂ)) ↦
        modeKernel B q.1.1 *ᵥ (q.2.1 + M q.2.2)) :=
      ((modeKernel_contDiff B).continuous.comp continuous_fst.fst).matrix_mulVec
        (continuous_snd.fst.add (M.continuous.comp continuous_snd.snd))
    simpa only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coprod_apply,
      ContinuousLinearMap.id_apply, Matrix.mulVecCLM_apply] using hP
  have hg0 := continuousOn_swap_of_contDiffOn (hF.gaugeIntegrand_contDiffOn_global B) (b := b) (c := c₀) (d := d₀) ha
  have hg1 := continuousOn_swap_of_contDiffOn
    (hF.gaugeHorizontalDerivative_contDiffOn_global B) (b := b) (c := c₀) (d := d₀) ha
  have hzero := hF.hasSumUniformlyOn_fourier_smul_modeCoeff_of_Icc
    (b := b) (c := c₀) (d := d₀) hw hcov ha
  have hone := hF.hasSumUniformlyOn_fourier_smul_frequency_modeCoeff_of_Icc
    (b := b) (c := c₀) (d := d₀) hw hcov ha
  have hmap := (hone.prodMk_same hzero).clm_apply_of_isCompact
    (isCompact_Icc.prod isCompact_Icc) hL (hg1.prodMk hg0)
  have hterms (n : ℤ) (p : ℝ × ℝ) :
      L p (AddCircle.fourier n (p.1 : AddCircle (w - 0)) •
        ((2 * Real.pi * I * n / w : ℂ) • modeCoeff w (modeMatrix w A n) F p.2),
        AddCircle.fourier n (p.1 : AddCircle (w - 0)) •
          modeCoeff w (modeMatrix w A n) F p.2) =
      modeVelocity (modeMatrix w A n) p.1 *ᵥ modeCoeff w (modeMatrix w A n) F p.2 := by
    rw [modeVelocity_modeMatrix_mulVec]
    simp only [L, M, B, c, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coprod_apply,
      ContinuousLinearMap.id_apply, Matrix.mulVecCLM_apply, Matrix.smul_mulVec,
      Matrix.mulVec_smul]
    module
  have hmap' := hmap.congr (.of_forall fun t p _ ↦ Finset.sum_congr rfl
    (fun n _ ↦ hterms n p))
  exact hmap'.congr_right fun p hp ↦
    (hmap'.hasSum hp).unique (hF.hasSum_modeVelocity_mulVec_modeCoeff hw hcov
      (ha.trans_le hp.2.1) p.1)

/-- The actual termwise second horizontal derivatives converge uniformly on every closed
rectangle at positive height. -/
theorem IsRealAnalytic.hasSumUniformlyOn_modeAcceleration_mulVec_modeCoeff_of_Icc
    {F : ℍ → ι → ℂ} (hF : IsRealAnalytic F) {w : ℝ} (hw : 0 < w)
    {A : Matrix ι ι ℂ} (hcov : IsParabolicCovariant w A F) {a b c₀ d₀ : ℝ} (ha : 0 < a) :
    HasSumUniformlyOn
      (fun (n : ℤ) (p : ℝ × ℝ) ↦ modeAcceleration (modeMatrix w A n) p.1 *ᵥ
        modeCoeff w (modeMatrix w A n) F p.2)
      (fun p ↦ horizontalSecondDerivative F p.2 p.1)
      (Icc c₀ d₀ ×ˢ Icc a b) := by
  let B := modeMatrix w A 0
  let c : ℂ := 2 * (Real.pi : ℂ) * I
  let M : (ι → ℂ) →L[ℂ] (ι → ℂ) := (c • B).mulVecCLM
  let M2 : (ι → ℂ) →L[ℂ] (ι → ℂ) := (c ^ 2 • B ^ 2).mulVecCLM
  let L : ℝ × ℝ → ((ι → ℂ) × ((ι → ℂ) × (ι → ℂ))) →L[ℂ] (ι → ℂ) := fun p ↦
    (modeKernel B p.1).mulVecCLM.comp
      ((ContinuousLinearMap.id ℂ (ι → ℂ)).coprod ((M + M).coprod M2))
  have hL : Continuous
      (fun q : (ℝ × ℝ) × ((ι → ℂ) × ((ι → ℂ) × (ι → ℂ))) ↦ L q.1 q.2) := by
    have hP : Continuous
        (fun q : (ℝ × ℝ) × ((ι → ℂ) × ((ι → ℂ) × (ι → ℂ))) ↦
          modeKernel B q.1.1 *ᵥ (q.2.1 + ((M + M) q.2.2.1 + M2 q.2.2.2))) :=
      ((modeKernel_contDiff B).continuous.comp continuous_fst.fst).matrix_mulVec
        (continuous_snd.fst.add (((M + M).continuous.comp continuous_snd.snd.fst).add
          (M2.continuous.comp continuous_snd.snd.snd)))
    simpa only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coprod_apply,
      ContinuousLinearMap.id_apply, Matrix.mulVecCLM_apply] using hP
  have hg0 := continuousOn_swap_of_contDiffOn (hF.gaugeIntegrand_contDiffOn_global B) (b := b) (c := c₀) (d := d₀) ha
  have hg1 := continuousOn_swap_of_contDiffOn
    (hF.gaugeHorizontalDerivative_contDiffOn_global B) (b := b) (c := c₀) (d := d₀) ha
  have hg2 := continuousOn_swap_of_contDiffOn
    (hF.gaugeHorizontalSecondDerivative_contDiffOn_global B) (b := b) (c := c₀) (d := d₀) ha
  have hzero := hF.hasSumUniformlyOn_fourier_smul_modeCoeff_of_Icc
    (b := b) (c := c₀) (d := d₀) hw hcov ha
  have hone := hF.hasSumUniformlyOn_fourier_smul_frequency_modeCoeff_of_Icc
    (b := b) (c := c₀) (d := d₀) hw hcov ha
  have htwo := hF.hasSumUniformlyOn_fourier_smul_frequency_sq_modeCoeff_of_Icc
    (b := b) (c := c₀) (d := d₀) hw hcov ha
  have hmap := (htwo.prodMk_same (hone.prodMk_same hzero)).clm_apply_of_isCompact
    (isCompact_Icc.prod isCompact_Icc) hL (hg2.prodMk (hg1.prodMk hg0))
  have hterms (n : ℤ) (p : ℝ × ℝ) :
      L p (AddCircle.fourier n (p.1 : AddCircle (w - 0)) •
        ((2 * Real.pi * I * n / w : ℂ) ^ 2 • modeCoeff w (modeMatrix w A n) F p.2),
        (AddCircle.fourier n (p.1 : AddCircle (w - 0)) •
          ((2 * Real.pi * I * n / w : ℂ) • modeCoeff w (modeMatrix w A n) F p.2),
          AddCircle.fourier n (p.1 : AddCircle (w - 0)) •
            modeCoeff w (modeMatrix w A n) F p.2)) =
      modeAcceleration (modeMatrix w A n) p.1 *ᵥ
        modeCoeff w (modeMatrix w A n) F p.2 := by
    rw [modeAcceleration_modeMatrix_mulVec]
    simp only [L, M, M2, B, c, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coprod_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.add_apply, Matrix.mulVecCLM_apply, Matrix.smul_mulVec,
      Matrix.mulVec_smul, Matrix.mulVec_add]
    module
  have hmap' := hmap.congr (.of_forall fun t p _ ↦ Finset.sum_congr rfl
    (fun n _ ↦ hterms n p))
  exact hmap'.congr_right fun p hp ↦
    (hmap'.hasSum hp).unique (hF.hasSum_modeAcceleration_mulVec_modeCoeff hw hcov
      (ha.trans_le hp.2.1) p.1)

/-- The integral formula for the first vertical derivative of a mode coefficient. -/
public def modeCoeffVertical (w : ℝ) (B : Matrix ι ι ℂ) (F : ℍ → ι → ℂ) (y : ℝ) : ι → ℂ :=
  ((w : ℂ)⁻¹) • ∫ x in (0 : ℝ)..w, gaugeVerticalDerivative B F y x

/-- Equation for the first vertical derivative of a mode coefficient. -/
theorem modeCoeffVertical_def
    (w : ℝ) (B : Matrix ι ι ℂ) (F : ℍ → ι → ℂ) (y : ℝ) :
    modeCoeffVertical w B F y =
      ((w : ℂ)⁻¹) • ∫ x in (0 : ℝ)..w, gaugeVerticalDerivative B F y x :=
  modeCoeffVertical.eq_def w B F y

/-- The integral formula for the second vertical derivative of a mode coefficient. -/
public def modeCoeffVerticalSecond
    (w : ℝ) (B : Matrix ι ι ℂ) (F : ℍ → ι → ℂ) (y : ℝ) : ι → ℂ :=
  ((w : ℂ)⁻¹) • ∫ x in (0 : ℝ)..w, gaugeVerticalSecondDerivative B F y x

/-- Equation for the second vertical derivative of a mode coefficient. -/
theorem modeCoeffVerticalSecond_def
    (w : ℝ) (B : Matrix ι ι ℂ) (F : ℍ → ι → ℂ) (y : ℝ) :
    modeCoeffVerticalSecond w B F y =
      ((w : ℂ)⁻¹) • ∫ x in (0 : ℝ)..w, gaugeVerticalSecondDerivative B F y x :=
  modeCoeffVerticalSecond.eq_def w B F y

/-- Joint smoothness of the gauged integrand gives smoothness of every coefficient function on
the positive-height half-line. -/
theorem modeCoeff_contDiffOn (w : ℝ) (B : Matrix ι ι ℂ) (F : ℍ → ι → ℂ)
    (h : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ gaugeIntegrand B F p.1 p.2)
      (Ioi 0 ×ˢ [[0, w]])) :
    ContDiffOn ℝ ∞ (modeCoeff w B F) (Ioi 0) := by
  -- Integrate the jointly smooth function over the fixed compact period interval.
  have hIntegral : ContDiffOn ℝ ∞
      (fun y ↦ ∫ x in (0 : ℝ)..w, gaugeIntegrand B F y x) (Ioi 0) :=
    h.parametric_intervalIntegral isOpen_Ioi
  have hCoeff : modeCoeff w B F =
      fun y ↦ ((w : ℂ)⁻¹) • ∫ x in (0 : ℝ)..w, gaugeIntegrand B F y x := by
    funext y
    rw [modeCoeff_def]
  rw [hCoeff]
  exact hIntegral.const_smul ((w : ℂ)⁻¹)

/-- For an actual real-analytic upper-half-plane function, every parabolic Fourier coefficient
is smooth on the positive-height half-line. -/
theorem IsRealAnalytic.modeCoeff_contDiffOn {F : ℍ → ι → ℂ} (hF : IsRealAnalytic F)
    (w : ℝ) (B : Matrix ι ι ℂ) : ContDiffOn ℝ ∞ (modeCoeff w B F) (Ioi 0) :=
  TauCeti.ParabolicFourierODE.modeCoeff_contDiffOn w B F
    (hF.gaugeIntegrand_contDiffOn B w)

/-- Differentiation of an actual coefficient under its defining period integral. -/
theorem IsRealAnalytic.hasDerivAt_modeCoeff {F : ℍ → ι → ℂ} (hF : IsRealAnalytic F)
    (w : ℝ) (B : Matrix ι ι ℂ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (modeCoeff w B F) (modeCoeffVertical w B F y) y := by
  have hG : ∀ x ∈ Set.uIcc (0 : ℝ) w,
      ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦ gaugeIntegrand B F p.1 p.2) (y, x) := by
    intro x _hx
    have hp : (y, x) ∈ Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ) :=
      ⟨hy, Set.mem_univ x⟩
    exact ((hF.gaugeIntegrand_contDiffOn_global B).contDiffAt
      ((isOpen_Ioi.prod isOpen_univ).mem_nhds hp)).of_le (by norm_num)
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) w,
      HasDerivAt (fun t : ℝ ↦ gaugeIntegrand B F t x)
        (gaugeKernel B x *ᵥ verticalDerivative F x y) y :=
    fun x _hx ↦ hF.hasDerivAt_gaugeIntegrand_vertical B x hy
  have hIntegral := hasDerivAt_intervalIntegral_of_contDiffAt hG hd
  convert hIntegral.const_smul ((w : ℂ)⁻¹) using 4
  · ext t i
    simp only [modeCoeff_def, Pi.smul_apply]
  · ext i
    rw [modeCoeffVertical_def]
    simp only [gaugeVerticalDerivative_def]

/-- Differentiation under the period integral a second time. -/
theorem IsRealAnalytic.hasDerivAt_modeCoeffVertical {F : ℍ → ι → ℂ}
    (hF : IsRealAnalytic F) (w : ℝ) (B : Matrix ι ι ℂ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (modeCoeffVertical w B F) (modeCoeffVerticalSecond w B F y) y := by
  have hG : ∀ x ∈ Set.uIcc (0 : ℝ) w,
      ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦ gaugeVerticalDerivative B F p.1 p.2) (y, x) := by
    intro x _hx
    exact hF.gaugeVerticalDerivative_contDiffAt B hy
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) w,
      HasDerivAt (fun t : ℝ ↦ gaugeVerticalDerivative B F t x)
        (gaugeVerticalSecondDerivative B F y x) y :=
    fun x _hx ↦ hF.hasDerivAt_gaugeVerticalDerivative B x hy
  have hIntegral := hasDerivAt_intervalIntegral_of_contDiffAt hG hd
  convert hIntegral.const_smul ((w : ℂ)⁻¹) using 4
  · ext t i
    simp only [modeCoeffVertical_def, Pi.smul_apply]
  · ext i
    rw [modeCoeffVerticalSecond_def]

/-- The ordinary first derivative of a mode coefficient is its differentiated integral. -/
theorem IsRealAnalytic.deriv_modeCoeff {F : ℍ → ι → ℂ} (hF : IsRealAnalytic F)
    (w : ℝ) (B : Matrix ι ι ℂ) {y : ℝ} (hy : 0 < y) :
    deriv (modeCoeff w B F) y = modeCoeffVertical w B F y :=
  (hF.hasDerivAt_modeCoeff w B hy).deriv

/-- The ordinary second derivative of a mode coefficient is its twice-differentiated
integral. -/
theorem IsRealAnalytic.second_deriv_modeCoeff {F : ℍ → ι → ℂ} (hF : IsRealAnalytic F)
    (w : ℝ) (B : Matrix ι ι ℂ) {y : ℝ} (hy : 0 < y) :
    deriv (deriv (modeCoeff w B F)) y = modeCoeffVerticalSecond w B F y := by
  have hev : deriv (modeCoeff w B F) =ᶠ[nhds y] modeCoeffVertical w B F := by
    filter_upwards [Ioi_mem_nhds hy] with t ht
    exact hF.deriv_modeCoeff w B ht
  rw [hev.deriv_eq]
  exact (hF.hasDerivAt_modeCoeffVertical w B hy).deriv

end TauCeti.ParabolicFourierODE
