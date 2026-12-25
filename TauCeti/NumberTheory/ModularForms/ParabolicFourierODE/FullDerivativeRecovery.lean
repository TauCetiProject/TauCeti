/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.ParabolicFourierODE.ModeRecovery
import TauCeti.Analysis.Calculus.Deriv.Matrix

/-!
# Full second-order parabolic Fourier recovery

This file recovers the vertical and mixed derivatives of an actual parabolically covariant
real-analytic function. Together with the horizontal results in `ModeRecovery`, these statements
give locally uniform recovery for every partial derivative of total order at most two.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped Interval Matrix Matrix.Norms.Elementwise UpperHalfPlane

namespace TauCeti.ParabolicFourierODE

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The vertical directional derivative, regarded again as an actual function on the upper
half-plane. -/
public def verticalField (F : ℍ → ι → ℂ) (τ : ℍ) : ι → ℂ :=
  fderiv ℝ (F ∘ UpperHalfPlane.ofComplex) (τ : ℂ) I

omit [Fintype ι] [DecidableEq ι] in
/-- Equation for the vertical directional derivative field. -/
theorem verticalField_def (F : ℍ → ι → ℂ) (τ : ℍ) :
    verticalField F τ = fderiv ℝ (F ∘ UpperHalfPlane.ofComplex) (τ : ℂ) I :=
  verticalField.eq_def F τ

omit [Fintype ι] [DecidableEq ι] in
/-- On an actual point of positive height, `verticalField` is the native vertical derivative. -/
theorem verticalField_ofComplex {F : ℍ → ι → ℂ} (x : ℝ) {y : ℝ} (hy : 0 < y) :
    verticalField F (UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * I)) =
      verticalDerivative F x y := by
  rw [verticalField_def, verticalDerivative_def,
    UpperHalfPlane.ofComplex_apply_of_im_pos (by simpa using hy)]

omit [DecidableEq ι] in
/-- A vertical derivative of a real-analytic actual function is again real analytic. -/
theorem IsRealAnalytic.verticalField_isRealAnalytic {F : ℍ → ι → ℂ}
    (hF : IsRealAnalytic F) :
    IsRealAnalytic (verticalField F) := by
  have hambient : AnalyticOnNhd ℝ
      (fun z : ℂ ↦ fderiv ℝ (F ∘ UpperHalfPlane.ofComplex) z I)
      UpperHalfPlane.upperHalfPlaneSet :=
    (ContinuousLinearMap.apply ℝ (ι → ℂ) I).comp_analyticOnNhd
      (isRealAnalytic_iff.mp hF).fderiv
  rw [isRealAnalytic_iff]
  intro z hz
  apply (hambient z hz).congr
  filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz] with u hu
  rw [Function.comp_apply, TauCeti.ParabolicFourierODE.verticalField_def,
    UpperHalfPlane.ofComplex_apply_of_im_pos]
  simpa [UpperHalfPlane.upperHalfPlaneSet] using hu

/-- Vertical differentiation preserves the prescribed parabolic covariance. -/
theorem IsParabolicCovariant.verticalField {F : ℍ → ι → ℂ} {w : ℝ}
    {A : Matrix ι ι ℂ} (hF : IsRealAnalytic F) (hcov : IsParabolicCovariant w A F) :
    IsParabolicCovariant w A (verticalField F) := by
  rw [isParabolicCovariant_iff] at hcov ⊢
  intro x y hy
  rw [verticalField_ofComplex (x + w) hy, verticalField_ofComplex x hy]
  have heq : (fun t : ℝ ↦ monodromy A *ᵥ
      F (UpperHalfPlane.ofComplex ((x : ℂ) + (t : ℂ) * I))) =ᶠ[nhds y]
      (fun t : ℝ ↦ F (UpperHalfPlane.ofComplex (((x + w : ℝ) : ℂ) + (t : ℂ) * I))) := by
    filter_upwards [Ioi_mem_nhds hy] with t ht
    exact (hcov x t ht).symm
  have hconst : ∀ i j, HasDerivAt (fun _t : ℝ ↦ monodromy A i j) 0 y :=
    fun i j ↦ hasDerivAt_const y (monodromy A i j)
  have hright := Matrix.hasDerivAt_mulVec_of_entries
    (A' := (0 : Matrix ι ι ℂ)) hconst (hF.hasDerivAt_sample_vertical x hy)
  have hright' : HasDerivAt
      (fun t : ℝ ↦ monodromy A *ᵥ
        F (UpperHalfPlane.ofComplex ((x : ℂ) + (t : ℂ) * I)))
      (monodromy A *ᵥ verticalDerivative F x y) y := by
    simpa only [Matrix.zero_mulVec, zero_add] using hright
  have hleft := hF.hasDerivAt_sample_vertical (x + w) hy
  exact ((hright'.congr_of_eventuallyEq heq.symm).unique hleft).symm

omit [DecidableEq ι] in
/-- Applying `verticalField` twice gives the native second vertical derivative. -/
theorem verticalField_verticalField_ofComplex {F : ℍ → ι → ℂ} (hF : IsRealAnalytic F)
    (x : ℝ) {y : ℝ} (hy : 0 < y) :
    verticalField (verticalField F)
        (UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * I)) =
      verticalSecondDerivative F x y := by
  rw [verticalField_ofComplex x hy]
  have heq : (fun t : ℝ ↦ verticalField F
      (UpperHalfPlane.ofComplex ((x : ℂ) + (t : ℂ) * I))) =ᶠ[nhds y]
      verticalDerivative F x := by
    filter_upwards [Ioi_mem_nhds hy] with t ht
    exact verticalField_ofComplex x ht
  exact ((hF.verticalField_isRealAnalytic.hasDerivAt_sample_vertical x hy).congr_of_eventuallyEq
    heq.symm).unique (hF.hasDerivAt_verticalDerivative x hy)

/-- The mixed horizontal-vertical derivative used in full second-order recovery. -/
public def mixedDerivative (F : ℍ → ι → ℂ) (y x : ℝ) : ι → ℂ :=
  horizontalDerivative (verticalField F) y x

omit [Fintype ι] [DecidableEq ι] in
/-- Equation for the mixed horizontal-vertical derivative. -/
theorem mixedDerivative_def (F : ℍ → ι → ℂ) (y x : ℝ) :
    mixedDerivative F y x = horizontalDerivative (verticalField F) y x :=
  mixedDerivative.eq_def F y x

/-- Coefficients of the vertical field are the differentiated coefficient integrals. -/
theorem modeCoeff_verticalField {F : ℍ → ι → ℂ} (w : ℝ) (B : Matrix ι ι ℂ)
    {y : ℝ} (hy : 0 < y) :
    modeCoeff w B (verticalField F) y = modeCoeffVertical w B F y := by
  rw [modeCoeff_def, modeCoeffVertical_def]
  apply congrArg (fun u : ι → ℂ ↦ ((w : ℂ)⁻¹) • u)
  apply intervalIntegral.integral_congr
  intro x _hx
  rw [gaugeIntegrand_def, gaugeVerticalDerivative_def, verticalField_ofComplex x hy]

/-- Coefficients of the twice-vertical field are the twice-differentiated coefficient
integrals. -/
theorem modeCoeff_verticalField_verticalField {F : ℍ → ι → ℂ} (hF : IsRealAnalytic F)
    (w : ℝ) (B : Matrix ι ι ℂ) {y : ℝ} (hy : 0 < y) :
    modeCoeff w B (verticalField (verticalField F)) y =
      modeCoeffVerticalSecond w B F y := by
  rw [modeCoeff_def, modeCoeffVerticalSecond_def]
  apply congrArg (fun u : ι → ℂ ↦ ((w : ℂ)⁻¹) • u)
  apply intervalIntegral.integral_congr
  intro x _hx
  rw [gaugeIntegrand_def, gaugeVerticalSecondDerivative_def,
    verticalField_verticalField_ofComplex hF x hy]

/-- The termwise first vertical derivatives recover the actual vertical derivative uniformly on
every closed positive-height strip over any closed horizontal interval. -/
theorem IsRealAnalytic.hasSumUniformlyOn_modeKernel_mulVec_modeCoeffVertical_of_Icc
    {F : ℍ → ι → ℂ} (hF : IsRealAnalytic F) {w : ℝ} (hw : 0 < w)
    {A : Matrix ι ι ℂ} (hcov : IsParabolicCovariant w A F) {a b c d : ℝ} (ha : 0 < a) :
    HasSumUniformlyOn
      (fun (n : ℤ) (p : ℝ × ℝ) ↦ modeKernel (modeMatrix w A n) p.1 *ᵥ
        modeCoeffVertical w (modeMatrix w A n) F p.2)
      (fun p ↦ verticalDerivative F p.1 p.2)
      (Icc c d ×ˢ Icc a b) := by
  have hV := hF.verticalField_isRealAnalytic
  have hcovV := hcov.verticalField hF
  have hseries := hV.hasSumUniformlyOn_modeKernel_mulVec_modeCoeff_of_Icc
    (b := b) (c := c) (d := d) hw hcovV ha
  refine (hseries.congr ?_).congr_right ?_
  · filter_upwards [] with s
    intro p hp
    apply Finset.sum_congr rfl
    intro n _hn
    rw [modeCoeff_verticalField w (modeMatrix w A n) (ha.trans_le hp.2.1)]
  · intro p hp
    exact verticalField_ofComplex p.1 (ha.trans_le hp.2.1)

/-- The mixed derivatives obtained by differentiating once horizontally and once vertically are
recovered uniformly on every closed positive-height strip. -/
theorem IsRealAnalytic.hasSumUniformlyOn_modeVelocity_mulVec_modeCoeffVertical_of_Icc
    {F : ℍ → ι → ℂ} (hF : IsRealAnalytic F) {w : ℝ} (hw : 0 < w)
    {A : Matrix ι ι ℂ} (hcov : IsParabolicCovariant w A F) {a b c d : ℝ} (ha : 0 < a) :
    HasSumUniformlyOn
      (fun (n : ℤ) (p : ℝ × ℝ) ↦ modeVelocity (modeMatrix w A n) p.1 *ᵥ
        modeCoeffVertical w (modeMatrix w A n) F p.2)
      (fun p ↦ mixedDerivative F p.2 p.1)
      (Icc c d ×ˢ Icc a b) := by
  have hV := hF.verticalField_isRealAnalytic
  have hcovV := hcov.verticalField hF
  have hseries := hV.hasSumUniformlyOn_modeVelocity_mulVec_modeCoeff_of_Icc
    (b := b) (c₀ := c) (d₀ := d) hw hcovV ha
  refine (hseries.congr ?_).congr_right ?_
  · filter_upwards [] with s
    intro p hp
    apply Finset.sum_congr rfl
    intro n _hn
    rw [modeCoeff_verticalField w (modeMatrix w A n) (ha.trans_le hp.2.1)]
  · intro p _hp
    exact (mixedDerivative_def F p.2 p.1).symm

/-- The termwise second vertical derivatives recover the actual second vertical derivative
uniformly on every closed positive-height strip. -/
theorem IsRealAnalytic.hasSumUniformlyOn_modeKernel_mulVec_modeCoeffVerticalSecond_of_Icc
    {F : ℍ → ι → ℂ} (hF : IsRealAnalytic F) {w : ℝ} (hw : 0 < w)
    {A : Matrix ι ι ℂ} (hcov : IsParabolicCovariant w A F) {a b c d : ℝ} (ha : 0 < a) :
    HasSumUniformlyOn
      (fun (n : ℤ) (p : ℝ × ℝ) ↦ modeKernel (modeMatrix w A n) p.1 *ᵥ
        modeCoeffVerticalSecond w (modeMatrix w A n) F p.2)
      (fun p ↦ verticalSecondDerivative F p.1 p.2)
      (Icc c d ×ˢ Icc a b) := by
  have hV := hF.verticalField_isRealAnalytic
  have hcovV := hcov.verticalField hF
  have hVV := hV.verticalField_isRealAnalytic
  have hcovVV := hcovV.verticalField hV
  have hseries := hVV.hasSumUniformlyOn_modeKernel_mulVec_modeCoeff_of_Icc
    (b := b) (c := c) (d := d) hw hcovVV ha
  refine (hseries.congr ?_).congr_right ?_
  · filter_upwards [] with s
    intro p hp
    apply Finset.sum_congr rfl
    intro n _hn
    rw [modeCoeff_verticalField_verticalField hF w (modeMatrix w A n)
      (ha.trans_le hp.2.1)]
  · intro p hp
    exact verticalField_verticalField_ofComplex hF p.1 (ha.trans_le hp.2.1)

end TauCeti.ParabolicFourierODE
