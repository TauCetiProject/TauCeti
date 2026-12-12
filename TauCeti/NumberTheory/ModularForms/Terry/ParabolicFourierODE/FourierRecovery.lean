/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Terry.ParabolicFourierODE.Analytic
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Fourier.FourierCoeffOn
import TauCeti.Analysis.Matrix.Exponential.ContDiff
import TauCeti.Analysis.Matrix.ContDiff
import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Analysis.Calculus.Deriv.Matrix
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Topology.Algebra.Module.Matrix

/-!
# Fourier recovery for the common parabolic gauge

This file proves coefficient decay and pointwise or locally uniform Fourier recovery for the
common periodic gauge and then transports the undifferentiated series back to the actual function.
-/

public section

noncomputable section

open Complex Filter Laplacian MeasureTheory Set
open scoped ContDiff Interval Matrix Matrix.Norms.Elementwise UpperHalfPlane

namespace TauCeti.ParabolicFourierODE

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Joint smoothness restricted to one period rectangle. -/
theorem IsRealAnalytic.gaugeIntegrand_contDiffOn {F : ℍ → ι → ℂ} (hF : IsRealAnalytic F)
    (B : Matrix ι ι ℂ) (w : ℝ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ gaugeIntegrand B F p.1 p.2)
      (Ioi 0 ×ˢ [[0, w]]) :=
  (hF.gaugeIntegrand_contDiffOn_global B).mono fun p hp ↦ ⟨hp.1, Set.mem_univ p.2⟩

/-- The width-normalized coefficient obtained by integrating one gauged period. -/
@[expose] public def modeCoeff (w : ℝ) (B : Matrix ι ι ℂ) (F : ℍ → ι → ℂ) (y : ℝ) : ι → ℂ :=
  ((w : ℂ)⁻¹) • ∫ x in (0 : ℝ)..w, gaugeIntegrand B F y x

/-- A shifted matrix-mode coefficient is the ordinary scalar Fourier coefficient of each
coordinate of the common zero-mode gauge. -/
theorem IsRealAnalytic.modeCoeff_apply_eq_fourierCoeffOn {F : ℍ → ι → ℂ}
    (hF : IsRealAnalytic F) {w : ℝ} (hw : 0 < w) (A : Matrix ι ι ℂ)
    {y : ℝ} (hy : 0 < y) (n : ℤ) (i : ι) :
    modeCoeff w (modeMatrix w A n) F y i =
      AddCircle.fourierCoeffOn hw
        (fun x : ℝ ↦ gaugeIntegrand (modeMatrix w A 0) F y x i) n := by
  rw [modeCoeff, AddCircle.fourierCoeffOn_eq_integral]
  simp only [Pi.smul_apply, smul_eq_mul]
  congr 1
  · norm_num
  let L := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) i
  have hint := (hF.gaugeIntegrand_contDiff (modeMatrix w A n) hy).continuous.intervalIntegrable
    (μ := MeasureTheory.volume) 0 w
  have hproj := L.intervalIntegral_comp_comm hint
  simp only [L, ContinuousLinearMap.proj_apply] at hproj
  rw [← hproj]
  apply intervalIntegral.integral_congr
  intro x _hx
  simp only
  rw [gaugeIntegrand, gaugeIntegrand, gaugeKernel_modeMatrix_eq, Matrix.smul_mulVec]
  simp only [Pi.smul_apply, smul_eq_mul, AddCircle.fourier_coe_apply, Int.cast_neg]
  congr 1
  push_cast
  ring_nf

/-- The Fourier coefficient of the first horizontal derivative of the common gauge is the
shifted coefficient multiplied by the scalar Fourier frequency. -/
theorem IsRealAnalytic.fourierCoeffOn_gaugeHorizontalDerivative_apply
    {F : ℍ → ι → ℂ} (hF : IsRealAnalytic F) {w : ℝ} (hw : 0 < w)
    {A : Matrix ι ι ℂ} (hcov : IsParabolicCovariant w A F) {y : ℝ} (hy : 0 < y)
    (n : ℤ) (i : ι) :
    AddCircle.fourierCoeffOn hw
        (fun x : ℝ ↦ gaugeHorizontalDerivative (modeMatrix w A 0) F y x i) n =
      (2 * Real.pi * I * n / w : ℂ) * modeCoeff w (modeMatrix w A n) F y i := by
  let p : ℝ → ℂ := fun x ↦ gaugeIntegrand (modeMatrix w A 0) F y x i
  have hp : Function.Periodic p w := fun x ↦ by
    exact congrFun (hcov.gaugeIntegrand_add_width hw.ne' 0 x y hy) i
  have hsmooth : ContDiff ℝ 1 p :=
    (contDiff_pi.1 (hF.gaugeIntegrand_contDiff (modeMatrix w A 0) hy) i).of_le (by simp)
  have hd : iteratedDeriv 1 p =
      fun x ↦ gaugeHorizontalDerivative (modeMatrix w A 0) F y x i := by
    funext x
    simp only [iteratedDeriv_one]
    have hi := (hasFDerivAt_apply (𝕜 := ℝ) i _).comp_hasDerivAt x
      (hF.hasDerivAt_gaugeIntegrand_horizontal (modeMatrix w A 0) hy x)
    change HasDerivAt (fun t : ℝ ↦ gaugeIntegrand (modeMatrix w A 0) F y t i)
      (gaugeHorizontalDerivative (modeMatrix w A 0) F y x i) x at hi
    simpa only [p] using hi.deriv
  have hrel := TauCeti.fourierCoeffOn_iteratedDeriv (hT := ⟨hw⟩)
    hsmooth hp 0 n (j := 1) le_rfl
  rw [hd] at hrel
  simpa only [zero_add, pow_one,
    hF.modeCoeff_apply_eq_fourierCoeffOn hw A hy n i] using hrel

/-- The Fourier coefficient of the second horizontal derivative of the common gauge is the
shifted coefficient multiplied by the square of the scalar Fourier frequency. -/
theorem IsRealAnalytic.fourierCoeffOn_gaugeHorizontalSecondDerivative_apply
    {F : ℍ → ι → ℂ} (hF : IsRealAnalytic F) {w : ℝ} (hw : 0 < w)
    {A : Matrix ι ι ℂ} (hcov : IsParabolicCovariant w A F) {y : ℝ} (hy : 0 < y)
    (n : ℤ) (i : ι) :
    AddCircle.fourierCoeffOn hw
        (fun x : ℝ ↦ gaugeHorizontalSecondDerivative (modeMatrix w A 0) F y x i) n =
      (2 * Real.pi * I * n / w : ℂ) ^ 2 * modeCoeff w (modeMatrix w A n) F y i := by
  let p : ℝ → ℂ := fun x ↦ gaugeIntegrand (modeMatrix w A 0) F y x i
  have hp : Function.Periodic p w := fun x ↦ by
    exact congrFun (hcov.gaugeIntegrand_add_width hw.ne' 0 x y hy) i
  have hsmooth : ContDiff ℝ 2 p :=
    (contDiff_pi.1 (hF.gaugeIntegrand_contDiff (modeMatrix w A 0) hy) i).of_le (by simp)
  have hd1 : deriv p =
      fun x ↦ gaugeHorizontalDerivative (modeMatrix w A 0) F y x i := by
    funext x
    have hi := (hasFDerivAt_apply (𝕜 := ℝ) i _).comp_hasDerivAt x
      (hF.hasDerivAt_gaugeIntegrand_horizontal (modeMatrix w A 0) hy x)
    change HasDerivAt (fun t : ℝ ↦ gaugeIntegrand (modeMatrix w A 0) F y t i)
      (gaugeHorizontalDerivative (modeMatrix w A 0) F y x i) x at hi
    simpa only [p] using hi.deriv
  have hd2 : iteratedDeriv 2 p =
      fun x ↦ gaugeHorizontalSecondDerivative (modeMatrix w A 0) F y x i := by
    funext x
    rw [show (2 : ℕ) = 1 + 1 by norm_num, iteratedDeriv_succ, iteratedDeriv_one, hd1]
    have hi := (hasFDerivAt_apply (𝕜 := ℝ) i _).comp_hasDerivAt x
      (hF.hasDerivAt_gaugeHorizontalDerivative (modeMatrix w A 0) hy x)
    exact hi.deriv
  have hrel := TauCeti.fourierCoeffOn_iteratedDeriv (hT := ⟨hw⟩)
    hsmooth hp 0 n (j := 2) le_rfl
  rw [hd2] at hrel
  simpa only [zero_add,
    hF.modeCoeff_apply_eq_fourierCoeffOn hw A hy n i] using hrel

/-- The frequency-weighted shifted coefficients recover the first horizontal derivative of the
common gauge on one closed width interval. -/
theorem IsRealAnalytic.hasSum_fourier_smul_frequency_modeCoeff_of_mem_Icc
    {F : ℍ → ι → ℂ} (hF : IsRealAnalytic F) {w : ℝ} (hw : 0 < w)
    {A : Matrix ι ι ℂ} (hcov : IsParabolicCovariant w A F) {y : ℝ} (hy : 0 < y)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) w) :
    HasSum (fun n : ℤ ↦ AddCircle.fourier n (x : AddCircle (w - 0)) •
        ((2 * Real.pi * I * n / w : ℂ) • modeCoeff w (modeMatrix w A n) F y))
      (gaugeHorizontalDerivative (modeMatrix w A 0) F y x) := by
  refine Pi.hasSum.2 fun i ↦ ?_
  let p : ℝ → ℂ := fun t ↦ gaugeHorizontalDerivative (modeMatrix w A 0) F y t i
  have hp : Function.Periodic p w := fun t ↦ by
    exact congrFun (hF.gaugeHorizontalDerivative_add_width hw.ne' hcov 0 t y hy) i
  have : Fact (0 < w) := ⟨hw⟩
  have hsmooth : ContDiff ℝ ∞ p :=
    contDiff_pi.1 (hF.gaugeHorizontalDerivative_contDiff (modeMatrix w A 0) hy) i
  have hlift : ContDiff ℝ 2 (fun t : ℝ ↦ hp.lift t) := by
    simpa only [Function.Periodic.lift_coe] using hsmooth.of_le (by simp)
  have hs : Summable (fun n : ℤ ↦ ‖AddCircle.fourierCoeffOn hw p n‖) := by
    refine (TauCeti.summable_fourierCoeff_of_contDiff hlift).norm.congr fun n ↦ ?_
    rw [TauCeti.fourierCoeff_eq_fourierCoeffOn 0]
    simp only [zero_add, Function.Periodic.lift_coe]
  have hseries := TauCeti.hasSum_fourier_smul_fourierCoeffOn hw
    hsmooth.continuous.continuousOn hs hx
  have hcoeff (n : ℤ) : AddCircle.fourierCoeffOn hw p n =
      (2 * Real.pi * I * n / w : ℂ) * modeCoeff w (modeMatrix w A n) F y i := by
    simpa only [p] using hF.fourierCoeffOn_gaugeHorizontalDerivative_apply hw hcov hy n i
  simpa only [Pi.smul_apply, smul_eq_mul, hcoeff, p] using hseries

/-- The square-frequency-weighted shifted coefficients recover the second horizontal derivative
of the common gauge on one closed width interval. -/
theorem IsRealAnalytic.hasSum_fourier_smul_frequency_sq_modeCoeff_of_mem_Icc
    {F : ℍ → ι → ℂ} (hF : IsRealAnalytic F) {w : ℝ} (hw : 0 < w)
    {A : Matrix ι ι ℂ} (hcov : IsParabolicCovariant w A F) {y : ℝ} (hy : 0 < y)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) w) :
    HasSum (fun n : ℤ ↦ AddCircle.fourier n (x : AddCircle (w - 0)) •
        ((2 * Real.pi * I * n / w : ℂ) ^ 2 • modeCoeff w (modeMatrix w A n) F y))
      (gaugeHorizontalSecondDerivative (modeMatrix w A 0) F y x) := by
  refine Pi.hasSum.2 fun i ↦ ?_
  let p : ℝ → ℂ := fun t ↦ gaugeHorizontalSecondDerivative (modeMatrix w A 0) F y t i
  have hp : Function.Periodic p w := fun t ↦ by
    exact congrFun (hF.gaugeHorizontalSecondDerivative_add_width hw.ne' hcov 0 t y hy) i
  have : Fact (0 < w) := ⟨hw⟩
  have hsmooth : ContDiff ℝ ∞ p :=
    contDiff_pi.1 (hF.gaugeHorizontalSecondDerivative_contDiff (modeMatrix w A 0) hy) i
  have hlift : ContDiff ℝ 2 (fun t : ℝ ↦ hp.lift t) := by
    simpa only [Function.Periodic.lift_coe] using hsmooth.of_le (by simp)
  have hs : Summable (fun n : ℤ ↦ ‖AddCircle.fourierCoeffOn hw p n‖) := by
    refine (TauCeti.summable_fourierCoeff_of_contDiff hlift).norm.congr fun n ↦ ?_
    rw [TauCeti.fourierCoeff_eq_fourierCoeffOn 0]
    simp only [zero_add, Function.Periodic.lift_coe]
  have hseries := TauCeti.hasSum_fourier_smul_fourierCoeffOn hw
    hsmooth.continuous.continuousOn hs hx
  have hcoeff (n : ℤ) : AddCircle.fourierCoeffOn hw p n =
      (2 * Real.pi * I * n / w : ℂ) ^ 2 * modeCoeff w (modeMatrix w A n) F y i := by
    simpa only [p] using hF.fourierCoeffOn_gaugeHorizontalSecondDerivative_apply hw hcov hy n i
  simpa only [Pi.smul_apply, smul_eq_mul, hcoeff, p] using hseries

/-- At every positive height, each coordinate of the shifted matrix-mode coefficients is
absolutely summable over the integer frequencies. -/
theorem IsRealAnalytic.summable_modeCoeff_apply {F : ℍ → ι → ℂ}
    (hF : IsRealAnalytic F) {w : ℝ} (hw : 0 < w) {A : Matrix ι ι ℂ}
    (hcov : IsParabolicCovariant w A F) {y : ℝ} (hy : 0 < y) (i : ι) :
    Summable (fun n : ℤ ↦ modeCoeff w (modeMatrix w A n) F y i) := by
  let p : ℝ → ℂ := fun x ↦ gaugeIntegrand (modeMatrix w A 0) F y x i
  have hp : Function.Periodic p w := fun x ↦ by
    exact congrFun (hcov.gaugeIntegrand_add_width hw.ne' 0 x y hy) i
  have : Fact (0 < w) := ⟨hw⟩
  have hsmooth : ContDiff ℝ ∞ p :=
    contDiff_pi.1 (hF.gaugeIntegrand_contDiff (modeMatrix w A 0) hy) i
  have hlift : ContDiff ℝ 2 (fun x : ℝ ↦ hp.lift x) := by
    simpa only [Function.Periodic.lift_coe] using hsmooth.of_le (by simp)
  have hs := TauCeti.summable_fourierCoeff_of_contDiff hlift
  refine hs.congr fun n ↦ ?_
  rw [TauCeti.fourierCoeff_eq_fourierCoeffOn 0]
  simpa only [zero_add, Function.Periodic.lift_coe, p] using
    (hF.modeCoeff_apply_eq_fourierCoeffOn hw A hy n i).symm

/-- The norms of the shifted matrix-mode coefficients are summable in every coordinate.  This
is the normal estimate obtained from two horizontal integrations by parts. -/
theorem IsRealAnalytic.summable_norm_modeCoeff_apply {F : ℍ → ι → ℂ}
    (hF : IsRealAnalytic F) {w : ℝ} (hw : 0 < w) {A : Matrix ι ι ℂ}
    (hcov : IsParabolicCovariant w A F) {y : ℝ} (hy : 0 < y) (i : ι) :
    Summable (fun n : ℤ ↦ ‖modeCoeff w (modeMatrix w A n) F y i‖) := by
  let p : ℝ → ℂ := fun x ↦ gaugeIntegrand (modeMatrix w A 0) F y x i
  have hp : Function.Periodic p w := fun x ↦ by
    exact congrFun (hcov.gaugeIntegrand_add_width hw.ne' 0 x y hy) i
  have : Fact (0 < w) := ⟨hw⟩
  have hsmooth : ContDiff ℝ ∞ p :=
    contDiff_pi.1 (hF.gaugeIntegrand_contDiff (modeMatrix w A 0) hy) i
  have hlift : ContDiff ℝ 2 (fun x : ℝ ↦ hp.lift x) := by
    simpa only [Function.Periodic.lift_coe] using hsmooth.of_le (by simp)
  obtain ⟨C, hC⟩ := TauCeti.exists_abs_pow_mul_norm_fourierCoeff_le hlift
  have hnorm : Summable (fun n : ℤ ↦ ‖AddCircle.fourierCoeff hp.lift n‖) := by
    refine ((Real.summable_one_div_int_pow.mpr one_lt_two).mul_left C).of_norm_bounded_eventually ?_
    filter_upwards [Filter.eventually_cofinite_ne 0] with n hn
    have hn2 : 0 < (n : ℝ) ^ 2 := by positivity
    have hnC := hC n
    rw [pow_abs, abs_of_pos hn2] at hnC
    simpa only [Real.norm_eq_abs, abs_norm, mul_one_div] using
      (show ‖AddCircle.fourierCoeff hp.lift n‖ ≤ C / (n : ℝ) ^ 2 by
        rwa [le_div_iff₀ hn2, mul_comm])
  refine hnorm.congr fun n ↦ ?_
  congr 1
  rw [fourierCoeff_eq_fourierCoeffOn 0]
  simpa only [zero_add, Function.Periodic.lift_coe, p] using
    (hF.modeCoeff_apply_eq_fourierCoeffOn hw A hy n i).symm

/-- On one closed width interval, the scalar Fourier series of the common zero-mode gauge
recovers each coordinate pointwise. -/
theorem IsRealAnalytic.hasSum_fourier_mul_modeCoeff_apply_of_mem_Icc {F : ℍ → ι → ℂ}
    (hF : IsRealAnalytic F) {w : ℝ} (hw : 0 < w) {A : Matrix ι ι ℂ}
    (hcov : IsParabolicCovariant w A F) {y : ℝ} (hy : 0 < y) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) w) (i : ι) :
    HasSum (fun n : ℤ ↦ AddCircle.fourier n (x : AddCircle (w - 0)) *
        modeCoeff w (modeMatrix w A n) F y i)
      (gaugeIntegrand (modeMatrix w A 0) F y x i) := by
  let p : ℝ → ℂ := fun t ↦ gaugeIntegrand (modeMatrix w A 0) F y t i
  have hsmooth : ContDiff ℝ ∞ p :=
    contDiff_pi.1 (hF.gaugeIntegrand_contDiff (modeMatrix w A 0) hy) i
  have hcoeff (n : ℤ) : AddCircle.fourierCoeffOn hw p n =
      modeCoeff w (modeMatrix w A n) F y i := by
    simpa only [p] using (hF.modeCoeff_apply_eq_fourierCoeffOn hw A hy n i).symm
  have hs : Summable (fun n : ℤ ↦ ‖AddCircle.fourierCoeffOn hw p n‖) :=
    (hF.summable_norm_modeCoeff_apply hw hcov hy i).congr fun n ↦ by rw [hcoeff]
  have hseries := TauCeti.hasSum_fourier_smul_fourierCoeffOn hw
    hsmooth.continuous.continuousOn hs hx
  simpa only [smul_eq_mul, hcoeff, p] using hseries

/-- Vector-valued gauged recovery on one closed width interval, assembled from the coordinate
Fourier series. -/
theorem IsRealAnalytic.hasSum_fourier_smul_modeCoeff_of_mem_Icc {F : ℍ → ι → ℂ}
    (hF : IsRealAnalytic F) {w : ℝ} (hw : 0 < w) {A : Matrix ι ι ℂ}
    (hcov : IsParabolicCovariant w A F) {y : ℝ} (hy : 0 < y) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) w) :
    HasSum (fun n : ℤ ↦ AddCircle.fourier n (x : AddCircle (w - 0)) •
        modeCoeff w (modeMatrix w A n) F y)
      (gaugeIntegrand (modeMatrix w A 0) F y x) := by
  refine Pi.hasSum.2 fun i ↦ ?_
  simpa only [Pi.smul_apply, smul_eq_mul] using
    hF.hasSum_fourier_mul_modeCoeff_apply_of_mem_Icc hw hcov hy hx i

/-- A common summable majorant for the shifted coefficients on a closed height interval upgrades
the pointwise gauged Fourier recovery to uniform recovery on the corresponding closed width
rectangle.  This is the M-test interface used after obtaining uniform coefficient decay from
joint smoothness on compact strips. -/
theorem IsRealAnalytic.hasSumUniformlyOn_fourier_smul_modeCoeff_of_norm_le
    {F : ℍ → ι → ℂ} (hF : IsRealAnalytic F) {w : ℝ} (hw : 0 < w)
    {A : Matrix ι ι ℂ} (hcov : IsParabolicCovariant w A F) {a b : ℝ} (ha : 0 < a)
    {q : ℤ → ℝ} (hq : Summable q)
    (hbound : ∀ n y, y ∈ Icc a b → ‖modeCoeff w (modeMatrix w A n) F y‖ ≤ q n) :
    HasSumUniformlyOn
      (fun (n : ℤ) (p : ℝ × ℝ) ↦
        AddCircle.fourier n (p.1 : AddCircle (w - 0)) •
          modeCoeff w (modeMatrix w A n) F p.2)
      (fun p ↦ gaugeIntegrand (modeMatrix w A 0) F p.2 p.1)
      (Icc (0 : ℝ) w ×ˢ Icc a b) := by
  refine (HasSumUniformlyOn.of_norm_le_summable hq fun n p hp ↦ ?_).congr_right
    fun p hp ↦ ?_
  · rw [norm_smul]
    simpa only [AddCircle.fourier_apply, Circle.norm_coe, one_mul] using hbound n p.2 hp.2
  · exact (hF.hasSum_fourier_smul_modeCoeff_of_mem_Icc hw hcov
      (ha.trans_le hp.2.1) hp.1).tsum_eq

/-- On every closed positive-height strip, the fourth-power weighted scalar mode coefficients
have one bound, uniform in the height, frequency, and coordinate.  The bound is obtained from the
joint fourth derivative on the compact width rectangle and four integrations by parts. -/
theorem IsRealAnalytic.exists_abs_pow_four_mul_norm_modeCoeff_apply_le
    {F : ℍ → ι → ℂ} (hF : IsRealAnalytic F) {w : ℝ} (hw : 0 < w)
    {A : Matrix ι ι ℂ} (hcov : IsParabolicCovariant w A F) {a b : ℝ}
    (ha : 0 < a) :
    ∃ C, 0 ≤ C ∧ ∀ y ∈ Icc a b, ∀ n : ℤ, ∀ i : ι,
      |(n : ℝ)| ^ 4 * ‖modeCoeff w (modeMatrix w A n) F y i‖ ≤ C := by
  have hK : IsCompact (Icc a b ×ˢ Icc (0 : ℝ) w) := isCompact_Icc.prod isCompact_Icc
  have hKW : Icc a b ×ˢ Icc (0 : ℝ) w ⊆ Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ) := by
    rintro p ⟨hp1, _⟩
    exact ⟨ha.trans_le hp1.1, Set.mem_univ p.2⟩
  have hsmooth : ∀ i : ι, ContDiffOn ℝ 4
      (fun p : ℝ × ℝ ↦ gaugeIntegrand (modeMatrix w A 0) F p.1 p.2 i)
      (Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ)) := fun i ↦
    (contDiffOn_pi.1 ((hF.gaugeIntegrand_contDiffOn_global (modeMatrix w A 0)).of_le
      (by simp)) i)
  choose M hM0 hM using fun i ↦
    (hsmooth i).exists_nonneg_bound_iteratedFDeriv_of_isOpen
      (isOpen_Ioi.prod isOpen_univ) hK hKW
  let S : ℝ := ∑ i, M i
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ hM0 i
  refine ⟨(w / (2 * Real.pi)) ^ 4 * S, mul_nonneg (by positivity) hS0, ?_⟩
  intro y hy n i
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [Int.cast_zero, abs_zero, zero_pow (by norm_num : (4 : ℕ) ≠ 0), zero_mul]
    exact mul_nonneg (by positivity) hS0
  let p : ℝ → ℂ := fun x ↦ gaugeIntegrand (modeMatrix w A 0) F y x i
  have hp : Function.Periodic p w := fun x ↦ by
    exact congrFun (hcov.gaugeIntegrand_add_width hw.ne' 0 x y (ha.trans_le hy.1)) i
  have hpi : ContDiff ℝ 4 p :=
    (contDiff_pi.1 (hF.gaugeIntegrand_contDiff (modeMatrix w A 0) (ha.trans_le hy.1)) i).of_le
      (by simp)
  have hderiv (x : ℝ) (hx : x ∈ Ioc (0 : ℝ) w) : ‖iteratedDeriv 4 p x‖ ≤ S := by
    have hxK : (y, x) ∈ Icc a b ×ˢ Icc (0 : ℝ) w :=
      ⟨hy, Set.Ioc_subset_Icc_self hx⟩
    have hMx := hM i 4 (by norm_num) (y, x) hxK
    have hjointAt := (hsmooth i).contDiffAt
      ((isOpen_Ioi.prod isOpen_univ).mem_nhds (hKW hxK))
    have hslice := hjointAt.norm_iteratedFDeriv_prod_right_le 4 le_rfl
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv] at hslice
    exact (show ‖iteratedDeriv 4 p x‖ ≤ _ by simpa only [p] using hslice).trans
      (hMx.trans (Finset.single_le_sum (fun j _ ↦ hM0 j) (Finset.mem_univ i)))
  have hfourier := TauCeti.norm_fourierCoeffOn_le hw hderiv n
  have hrel : AddCircle.fourierCoeffOn hw (iteratedDeriv 4 p) n =
      (2 * Real.pi * I * n / w) ^ 4 * AddCircle.fourierCoeffOn hw p n := by
    simpa only [zero_add] using
      (TauCeti.fourierCoeffOn_iteratedDeriv (hT := ⟨hw⟩) hpi hp 0 n (j := 4) le_rfl)
  rw [hrel, norm_mul, norm_pow] at hfourier
  have hnorm : ‖(2 * Real.pi * I * n / w : ℂ)‖ =
      2 * Real.pi * |(n : ℝ)| / w := by
    simp [abs_of_pos hw]
  rw [hnorm, div_pow, mul_pow] at hfourier
  have hw4 : 0 < w ^ 4 := pow_pos hw 4
  have hcoeff : AddCircle.fourierCoeffOn hw p n =
      modeCoeff w (modeMatrix w A n) F y i := by
    simpa only [p] using (hF.modeCoeff_apply_eq_fourierCoeffOn hw A
      (ha.trans_le hy.1) n i).symm
  rw [hcoeff] at hfourier
  calc
    |(n : ℝ)| ^ 4 * ‖modeCoeff w (modeMatrix w A n) F y i‖ =
        w ^ 4 / (2 * Real.pi) ^ 4 *
          ((2 * Real.pi) ^ 4 * |(n : ℝ)| ^ 4 / w ^ 4 *
            ‖modeCoeff w (modeMatrix w A n) F y i‖) := by field_simp
    _ ≤ w ^ 4 / (2 * Real.pi) ^ 4 * S := by gcongr
    _ = (w / (2 * Real.pi)) ^ 4 * S := by rw [div_pow]

/-- The gauged parabolic Fourier expansion converges uniformly on every closed positive-height
strip over one width interval.  Fourth-order compact-strip decay gives a summable inverse-fourth-
power majorant; the single zero frequency is harmless in the cofinite M-test. -/
theorem IsRealAnalytic.hasSumUniformlyOn_fourier_smul_modeCoeff_of_Icc
    {F : ℍ → ι → ℂ} (hF : IsRealAnalytic F) {w : ℝ} (hw : 0 < w)
    {A : Matrix ι ι ℂ} (hcov : IsParabolicCovariant w A F) {a b : ℝ} (ha : 0 < a) :
    HasSumUniformlyOn
      (fun (n : ℤ) (p : ℝ × ℝ) ↦
        AddCircle.fourier n (p.1 : AddCircle (w - 0)) •
          modeCoeff w (modeMatrix w A n) F p.2)
      (fun p ↦ gaugeIntegrand (modeMatrix w A 0) F p.2 p.1)
      (Icc (0 : ℝ) w ×ˢ Icc a b) := by
  obtain ⟨C, hC0, hC⟩ :=
    hF.exists_abs_pow_four_mul_norm_modeCoeff_apply_le hw hcov ha
  let q : ℤ → ℝ := fun n ↦ C / (n : ℝ) ^ 4
  have hq : Summable q := by
    simpa [q, div_eq_mul_inv] using
      (Real.summable_one_div_int_pow.mpr (by norm_num : 1 < 4)).mul_left
        C
  refine (HasSumUniformlyOn.of_norm_le_summable_eventually hq ?_).congr_right
    fun p hp ↦ ?_
  · filter_upwards [Filter.eventually_cofinite_ne 0] with n hn
    intro p hp
    rw [norm_smul]
    simp only [AddCircle.fourier_apply, Circle.norm_coe, one_mul]
    have hn4 : 0 < |(n : ℝ)| ^ 4 := by positivity
    calc
      ‖modeCoeff w (modeMatrix w A n) F p.2‖ ≤ C / |(n : ℝ)| ^ 4 := by
        refine (pi_norm_le_iff_of_nonneg (div_nonneg hC0 hn4.le)).2 fun i ↦ ?_
        exact (le_div_iff₀ hn4).2 (by simpa [mul_comm] using hC p.2 hp.2 n i)
      _ = q n := by
        simp only [q, pow_abs]
        rw [abs_of_pos (by positivity : 0 < (n : ℝ) ^ 4)]
  · exact (hF.hasSum_fourier_smul_modeCoeff_of_mem_Icc hw hcov
      (ha.trans_le hp.2.1) hp.1).tsum_eq

/-- The once horizontally differentiated gauged Fourier series converges uniformly on every
closed positive-height strip. -/
theorem IsRealAnalytic.hasSumUniformlyOn_fourier_smul_frequency_modeCoeff_of_Icc
    {F : ℍ → ι → ℂ} (hF : IsRealAnalytic F) {w : ℝ} (hw : 0 < w)
    {A : Matrix ι ι ℂ} (hcov : IsParabolicCovariant w A F) {a b : ℝ} (ha : 0 < a) :
    HasSumUniformlyOn
      (fun (n : ℤ) (p : ℝ × ℝ) ↦
        AddCircle.fourier n (p.1 : AddCircle (w - 0)) •
          ((2 * Real.pi * I * n / w : ℂ) • modeCoeff w (modeMatrix w A n) F p.2))
      (fun p ↦ gaugeHorizontalDerivative (modeMatrix w A 0) F p.2 p.1)
      (Icc (0 : ℝ) w ×ˢ Icc a b) := by
  obtain ⟨C, hC0, hC⟩ :=
    hF.exists_abs_pow_four_mul_norm_modeCoeff_apply_le hw hcov ha
  let R : ℝ := 2 * Real.pi / w
  have hR0 : 0 ≤ R := by positivity
  let q : ℤ → ℝ := fun n ↦ R * C / (n : ℝ) ^ 2
  have hq : Summable q := by
    simpa [q, div_eq_mul_inv] using
      (Real.summable_one_div_int_pow.mpr one_lt_two).mul_left (R * C)
  refine (HasSumUniformlyOn.of_norm_le_summable_eventually hq ?_).congr_right
    fun p hp ↦ ?_
  · filter_upwards [Filter.eventually_cofinite_ne 0] with n hn
    intro p hp
    have hn4 : 0 < |(n : ℝ)| ^ 4 := by positivity
    have hn2 : 0 < (n : ℝ) ^ 2 := by positivity
    have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
    have hcoeff : ‖modeCoeff w (modeMatrix w A n) F p.2‖ ≤ C / |(n : ℝ)| ^ 4 := by
      refine (pi_norm_le_iff_of_nonneg (div_nonneg hC0 hn4.le)).2 fun i ↦ ?_
      exact (le_div_iff₀ hn4).2 (by simpa [mul_comm] using hC p.2 hp.2 n i)
    have hfreq : ‖(2 * Real.pi * I * n / w : ℂ)‖ = R * |(n : ℝ)| := by
      simp only [R]
      simp [abs_of_pos hw]
      ring_nf
    rw [norm_smul, norm_smul, hfreq]
    simp only [AddCircle.fourier_apply, Circle.norm_coe, one_mul]
    calc
      R * |(n : ℝ)| * ‖modeCoeff w (modeMatrix w A n) F p.2‖ ≤
          R * |(n : ℝ)| * (C / |(n : ℝ)| ^ 4) := by gcongr
      _ = R * C / |(n : ℝ)| ^ 3 := by field_simp
      _ ≤ R * C / |(n : ℝ)| ^ 2 := by
        have hpow : |(n : ℝ)| ^ 2 ≤ |(n : ℝ)| ^ 3 := by
          calc
            |(n : ℝ)| ^ 2 ≤ |(n : ℝ)| ^ 2 * |(n : ℝ)| :=
              le_mul_of_one_le_right (sq_nonneg _) hn1
            _ = |(n : ℝ)| ^ 3 := by ring
        exact (div_le_div_iff₀ (by positivity : 0 < |(n : ℝ)| ^ 3)
          (by positivity : 0 < |(n : ℝ)| ^ 2)).2
            (mul_le_mul_of_nonneg_left hpow (mul_nonneg hR0 hC0))
      _ = q n := by
        simp only [q, pow_abs]
        rw [abs_of_pos hn2]
  · exact (hF.hasSum_fourier_smul_frequency_modeCoeff_of_mem_Icc hw hcov
      (ha.trans_le hp.2.1) hp.1).tsum_eq

/-- The twice horizontally differentiated gauged Fourier series converges uniformly on every
closed positive-height strip. -/
theorem IsRealAnalytic.hasSumUniformlyOn_fourier_smul_frequency_sq_modeCoeff_of_Icc
    {F : ℍ → ι → ℂ} (hF : IsRealAnalytic F) {w : ℝ} (hw : 0 < w)
    {A : Matrix ι ι ℂ} (hcov : IsParabolicCovariant w A F) {a b : ℝ} (ha : 0 < a) :
    HasSumUniformlyOn
      (fun (n : ℤ) (p : ℝ × ℝ) ↦
        AddCircle.fourier n (p.1 : AddCircle (w - 0)) •
          ((2 * Real.pi * I * n / w : ℂ) ^ 2 •
            modeCoeff w (modeMatrix w A n) F p.2))
      (fun p ↦ gaugeHorizontalSecondDerivative (modeMatrix w A 0) F p.2 p.1)
      (Icc (0 : ℝ) w ×ˢ Icc a b) := by
  obtain ⟨C, hC0, hC⟩ :=
    hF.exists_abs_pow_four_mul_norm_modeCoeff_apply_le hw hcov ha
  let R : ℝ := 2 * Real.pi / w
  let q : ℤ → ℝ := fun n ↦ R ^ 2 * C / (n : ℝ) ^ 2
  have hq : Summable q := by
    simpa [q, div_eq_mul_inv] using
      (Real.summable_one_div_int_pow.mpr one_lt_two).mul_left (R ^ 2 * C)
  refine (HasSumUniformlyOn.of_norm_le_summable_eventually hq ?_).congr_right
    fun p hp ↦ ?_
  · filter_upwards [Filter.eventually_cofinite_ne 0] with n hn
    intro p hp
    have hn4 : 0 < |(n : ℝ)| ^ 4 := by positivity
    have hn2 : 0 < (n : ℝ) ^ 2 := by positivity
    have hcoeff : ‖modeCoeff w (modeMatrix w A n) F p.2‖ ≤ C / |(n : ℝ)| ^ 4 := by
      refine (pi_norm_le_iff_of_nonneg (div_nonneg hC0 hn4.le)).2 fun i ↦ ?_
      exact (le_div_iff₀ hn4).2 (by simpa [mul_comm] using hC p.2 hp.2 n i)
    have hfreq : ‖(2 * Real.pi * I * n / w : ℂ)‖ = R * |(n : ℝ)| := by
      simp only [R]
      simp [abs_of_pos hw]
      ring
    rw [norm_smul, norm_smul, norm_pow, hfreq]
    simp only [AddCircle.fourier_apply, Circle.norm_coe, one_mul]
    calc
      (R * |(n : ℝ)|) ^ 2 * ‖modeCoeff w (modeMatrix w A n) F p.2‖ ≤
          (R * |(n : ℝ)|) ^ 2 * (C / |(n : ℝ)| ^ 4) := by gcongr
      _ = q n := by
        simp only [q, mul_pow, pow_abs]
        rw [abs_of_pos hn2]
        field_simp
        rw [abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) ^ 4)]
        ring
  · exact (hF.hasSum_fourier_smul_frequency_sq_modeCoeff_of_mem_Icc hw hcov
      (ha.trans_le hp.2.1) hp.1).tsum_eq

/-- The actual positive-exponential matrix-mode expansion converges uniformly to `F` on every
closed positive-height strip over one width interval. -/
theorem IsRealAnalytic.hasSumUniformlyOn_modeKernel_mulVec_modeCoeff_of_Icc
    {F : ℍ → ι → ℂ} (hF : IsRealAnalytic F) {w : ℝ} (hw : 0 < w)
    {A : Matrix ι ι ℂ} (hcov : IsParabolicCovariant w A F) {a b : ℝ} (ha : 0 < a) :
    HasSumUniformlyOn
      (fun (n : ℤ) (p : ℝ × ℝ) ↦ modeKernel (modeMatrix w A n) p.1 *ᵥ
        modeCoeff w (modeMatrix w A n) F p.2)
      (fun p ↦ F (UpperHalfPlane.ofComplex ((p.1 : ℂ) + (p.2 : ℂ) * I)))
      (Icc (0 : ℝ) w ×ˢ Icc a b) := by
  obtain ⟨C, hC0, hC⟩ :=
    hF.exists_abs_pow_four_mul_norm_modeCoeff_apply_le hw hcov ha
  have hL : Continuous (fun x : ℝ ↦ (modeKernel (modeMatrix w A 0) x).mulVecCLM) :=
    Matrix.continuous_mulVecCLM.comp (modeKernel_contDiff (modeMatrix w A 0)).continuous
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hL.continuousOn
  have hK0 : 0 ≤ K := (norm_nonneg
    ((modeKernel (modeMatrix w A 0) 0).mulVecCLM)).trans (hK 0 ⟨le_rfl, hw.le⟩)
  let q : ℤ → ℝ := fun n ↦ K * C / (n : ℝ) ^ 4
  have hq : Summable q := by
    simpa [q, div_eq_mul_inv] using
      (Real.summable_one_div_int_pow.mpr (by norm_num : 1 < 4)).mul_left (K * C)
  refine (HasSumUniformlyOn.of_norm_le_summable_eventually hq ?_).congr_right
    fun p hp ↦ ?_
  · filter_upwards [Filter.eventually_cofinite_ne 0] with n hn
    intro p hp
    have hn4 : 0 < |(n : ℝ)| ^ 4 := by positivity
    have hcoeff : ‖modeCoeff w (modeMatrix w A n) F p.2‖ ≤ C / |(n : ℝ)| ^ 4 := by
      refine (pi_norm_le_iff_of_nonneg (div_nonneg hC0 hn4.le)).2 fun i ↦ ?_
      exact (le_div_iff₀ hn4).2 (by simpa [mul_comm] using hC p.2 hp.2 n i)
    rw [modeKernel_modeMatrix_eq w A n p.1, Matrix.smul_mulVec, norm_smul]
    let z : ℂ := 2 * (Real.pi : ℂ) * I * (n : ℂ) * (p.1 : ℂ) / (w : ℂ)
    have hz : z.re = 0 := by
      simp [z, div_eq_mul_inv, mul_re]
    have hphase : ‖Complex.exp z‖ = 1 := by rw [Complex.norm_exp, hz, Real.exp_zero]
    rw [hphase, one_mul]
    let Lp : (ι → ℂ) →L[ℂ] (ι → ℂ) := (modeKernel (modeMatrix w A 0) p.1).mulVecCLM
    have hop : ‖Lp (modeCoeff w (modeMatrix w A n) F p.2)‖ ≤
        ‖Lp‖ * ‖modeCoeff w (modeMatrix w A n) F p.2‖ := Lp.le_opNorm _
    calc
      ‖modeKernel (modeMatrix w A 0) p.1 *ᵥ modeCoeff w (modeMatrix w A n) F p.2‖ ≤
          ‖(modeKernel (modeMatrix w A 0) p.1).mulVecCLM‖ *
            ‖modeCoeff w (modeMatrix w A n) F p.2‖ := by simpa [Lp] using hop
      _ ≤ K * (C / |(n : ℝ)| ^ 4) := by
        exact (mul_le_mul_of_nonneg_right (hK p.1 hp.1)
          (norm_nonneg _)).trans (mul_le_mul_of_nonneg_left hcoeff hK0)
      _ = q n := by
        simp only [q, pow_abs]
        rw [abs_of_pos (by positivity : 0 < (n : ℝ) ^ 4)]
        ring
  · have hseries := hF.hasSum_fourier_smul_modeCoeff_of_mem_Icc hw hcov
      (ha.trans_le hp.2.1) hp.1
    let L : (ι → ℂ) →L[ℂ] (ι → ℂ) :=
      LinearMap.toContinuousLinearMap (modeKernel (modeMatrix w A 0) p.1).mulVecLin
    have hmap := hseries.mapL L
    have hresult : L (gaugeIntegrand (modeMatrix w A 0) F p.2 p.1) =
        F (UpperHalfPlane.ofComplex ((p.1 : ℂ) + (p.2 : ℂ) * I)) := by
      simp only [L, LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, gaugeIntegrand,
        Matrix.mulVec_mulVec, modeKernel_mul_gaugeKernel, Matrix.one_mulVec]
    rw [hresult] at hmap
    have hactual : HasSum
        (fun n : ℤ ↦ modeKernel (modeMatrix w A n) p.1 *ᵥ
          modeCoeff w (modeMatrix w A n) F p.2)
        (F (UpperHalfPlane.ofComplex ((p.1 : ℂ) + (p.2 : ℂ) * I))) := by
      refine hmap.congr_fun fun n ↦ ?_
      simp only [L, LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply,
        Matrix.mulVec_smul]
      rw [modeKernel_modeMatrix_eq w A n p.1, Matrix.smul_mulVec]
      congr 1
      rw [AddCircle.fourier_coe_apply]
      push_cast
      ring_nf
    exact hactual.tsum_eq

/-- Multiplying the gauged Fourier series by the inverse gauge recovers the actual
parabolically covariant function on one closed width interval. -/
theorem IsRealAnalytic.hasSum_modeKernel_mulVec_modeCoeff_of_mem_Icc {F : ℍ → ι → ℂ}
    (hF : IsRealAnalytic F) {w : ℝ} (hw : 0 < w) {A : Matrix ι ι ℂ}
    (hcov : IsParabolicCovariant w A F) {y : ℝ} (hy : 0 < y) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) w) :
    HasSum (fun n : ℤ ↦ modeKernel (modeMatrix w A n) x *ᵥ
        modeCoeff w (modeMatrix w A n) F y)
      (F (UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * I))) := by
  have hseries := hF.hasSum_fourier_smul_modeCoeff_of_mem_Icc hw hcov hy hx
  let L : (ι → ℂ) →L[ℂ] (ι → ℂ) :=
    LinearMap.toContinuousLinearMap (modeKernel (modeMatrix w A 0) x).mulVecLin
  have hmap := hseries.mapL L
  have hresult : L (gaugeIntegrand (modeMatrix w A 0) F y x) =
      F (UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * I)) := by
    simp only [L, LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, gaugeIntegrand,
      Matrix.mulVec_mulVec, modeKernel_mul_gaugeKernel, Matrix.one_mulVec]
  rw [hresult] at hmap
  refine hmap.congr_fun fun n ↦ ?_
  simp only [L, LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply,
    Matrix.mulVec_smul]
  rw [modeKernel_modeMatrix_eq w A n x, Matrix.smul_mulVec]
  congr 1
  rw [AddCircle.fourier_coe_apply]
  push_cast
  ring_nf

end TauCeti.ParabolicFourierODE
