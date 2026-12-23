/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Outer.Unique
public import TauCeti.Analysis.Complex.UpperHalfPlane.Hardy.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley
import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.PositiveHarmonic
import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.VagueLimit
import TauCeti.Analysis.Complex.UpperHalfPlane.Nontangential.Limit
import TauCeti.Examples.Analysis.Complex.HardyChecks
import TauCeti.Analysis.Complex.UpperHalfPlane.Hardy.Cauchy
import TauCeti.Analysis.Complex.UpperHalfPlane.Hardy.Multiplier
import TauCeti.Analysis.SpecialFunctions.Log.Limits
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-!
# Checks for outer functions on the upper half-plane

Worked examples of outer functions `c O_h` (`TauCeti.upperHalfPlaneOuter`) with `h ∈ L¹(Π)`, of
functions that are not outer, and of outer multipliers of `H²(ℂ₊)`.

* *The exponentials.* For real `a ≠ 0`, `e^{iaz}` has boundary modulus `|e^{iax}| = 1`, but it is
  not outer (`not_exists_eqOn_cexp_mul_I_mul_upperHalfPlaneOuter`, with the cases `e^{iz}` and
  `e^{-iz}`). If `e^{iaz} = c O_h` on `ℂ₊`, then `|O_h(z)| = e^{-a Im z} / |c|` tends to `1 / |c|`
  nontangentially, so `e^{h} = 1 / |c|` almost everywhere by the boundary modulus of `O_h`. Then
  `P[h] = -log |c|`, so `|O_h| = 1 / |c|` is constant on `ℂ₊`, while `e^{-a Im z}` is not.
* *A Blaschke factor.* `(z - i) / (z + i)` vanishes at `i`, while outer functions are zero-free
  (`not_exists_eqOn_blaschke_mul_upperHalfPlaneOuter`).
* *The boundary log-modulus `h = log |x + i|`.* The function `log |z + i|` is positive and harmonic
  on `ℂ₊`, so it is `c Im z + P[ν]` for a Poisson-finite measure `ν`. Its growth along the
  imaginary axis gives `c = 0`, and its continuity up to the real axis identifies `ν`, the vague
  limit of the measures `log |x + iy + i| dx` as `y → 0`, with `log |x + i| dx`. Hence
  `P[h](z) = log |z + i|` (`integral_upperHalfPlanePoissonKernel_mul_logNormAddI`) and `h` is
  Poisson integrable. By uniqueness of outer functions `-i(z + i) = c O_h` with `|c| = 1`, and
  comparing the positive values at `i` gives `O_h(z) = -i(z + i)`
  (`upperHalfPlaneOuter_logNormAddI`), so `O_h(i) = 2`, `O_h(iy) = y + 1`, and
  `(1/π) ∫ log(1 + x²)/(1 + x²) dx = 2 log 2` (`integral_log_one_add_sq_div_one_add_sq`).
* *Outer multipliers.* For `F = 1/(z + i)²` and `G = O_h`, `FG = -i/(z + i)` lies in `H²(ℂ₊)` with
  `‖FG‖² = π`. The boundary condition `|F*| e^h ∈ L²(ℝ)` is needed: for `F = 1/(z + i)`,
  `|F*| e^h = 1` and `FG = -i` is not in `H²(ℂ₊)`.
* *Outerness is needed.* With `F = 1/(z + i) ∈ H²(ℂ₊)` and the zero-free, non-outer `e^{-iz}`,
  `∫ |F(x + iy) e^{-i(x + iy)}|² dx = π e^{2y}/(y + 1)` is unbounded, so `F e^{-iz}` is not in
  `H²(ℂ₊)` (`not_memUpperHalfPlaneHardy_two_inv_add_I_mul_cexp_neg_I`).
-/

public section

noncomputable section

namespace TauCeti.Examples.Outer

open Complex Filter _root_.MeasureTheory Set Topology
open scoped Real
open _root_.UpperHalfPlane (upperHalfPlaneSet)

/-! ### Functions that are not outer -/

/-- **`e^{iaz}` is not outer** for real `a ≠ 0`: it is not `c O_h` on `ℂ₊` for any constant `c`
and any `h ∈ L¹(Π)`, although its boundary modulus is `1`. -/
theorem not_exists_eqOn_cexp_mul_I_mul_upperHalfPlaneOuter {a : ℝ} (ha : a ≠ 0) :
    ¬ ∃ (c : ℂ) (h : ℝ → ℝ), Integrable h upperHalfPlanePoissonMeasure ∧
      EqOn (fun z ↦ cexp (a * I * z)) (fun z ↦ c * upperHalfPlaneOuter h z)
        upperHalfPlaneSet := by
  rintro ⟨c, h, hh, heq⟩
  have hI : I ∈ upperHalfPlaneSet := by simp
  have hc : c ≠ 0 := by
    rintro rfl
    simpa using heq hI
  have hc' : ‖c‖ ≠ 0 := norm_ne_zero_iff.2 hc
  have hnorm : ∀ z ∈ upperHalfPlaneSet,
      ‖upperHalfPlaneOuter h z‖ = Real.exp (-(a * z.im)) / ‖c‖ := fun z hz ↦ by
    have h1 := congrArg norm (heq hz)
    have hre : (a * I * z).re = -(a * z.im) := by simp
    simp only [norm_mul, norm_exp, hre] at h1
    rw [h1, mul_div_cancel_left₀ _ hc']
  have hae : ∀ᵐ x, h x = -Real.log ‖c‖ := by
    filter_upwards [ae_tendsto_nontangentialFilter_norm_upperHalfPlaneOuter hh] with x hx
    have := nontangentialFilter_neBot one_pos x
    have hlim : Tendsto (fun z ↦ ‖upperHalfPlaneOuter h z‖) (nontangentialFilter 1 x)
        (𝓝 (1 / ‖c‖)) := by
      simpa using (((Real.continuous_exp.tendsto _).comp
        ((tendsto_im_nontangentialFilter 1 x).const_mul a).neg).div_const ‖c‖).congr'
          ((eventually_nontangentialFilter_abs_re_sub_le 1 x one_pos).mono
            fun z hz ↦ (hnorm z hz.1).symm)
    simpa [Real.log_inv] using congrArg Real.log (tendsto_nhds_unique (hx 1) hlim)
  have hP : ∀ z ∈ upperHalfPlaneSet,
      ∫ x, upperHalfPlanePoissonKernel z x * h x = -Real.log ‖c‖ := fun z hz ↦ by
    rw [integral_congr_ae (g := fun x ↦ upperHalfPlanePoissonKernel z x * -Real.log ‖c‖)
      (hae.mono fun x hx ↦ by simp only [hx]), integral_mul_const,
      integral_upperHalfPlanePoissonKernel hz, one_mul]
  have h1 := hnorm I hI
  rw [norm_upperHalfPlaneOuter hh, hP I hI] at h1
  have : Real.exp (-(a * 1)) = 1 := by
    rw [Real.exp_neg, Real.exp_log (norm_pos_iff.2 hc)] at h1
    field_simp at h1
    simpa using h1.symm
  simp [ha] at this

/-- **`e^{iz}` is not outer**: it is not `c O_h` on `ℂ₊` for any constant `c` and any
`h ∈ L¹(Π)`, although its boundary modulus is `1`. -/
theorem not_exists_eqOn_cexp_I_mul_upperHalfPlaneOuter :
    ¬ ∃ (c : ℂ) (h : ℝ → ℝ), Integrable h upperHalfPlanePoissonMeasure ∧
      EqOn (fun z ↦ cexp (I * z)) (fun z ↦ c * upperHalfPlaneOuter h z) upperHalfPlaneSet :=
  fun ⟨c, h, hh, heq⟩ ↦ not_exists_eqOn_cexp_mul_I_mul_upperHalfPlaneOuter one_ne_zero
    ⟨c, h, hh, fun z hz ↦ by simpa using heq hz⟩

/-- **`e^{-iz}` is not outer**: it is zero-free with boundary modulus `1`, but it is not `c O_h`
on `ℂ₊` for any constant `c` and any `h ∈ L¹(Π)`. -/
theorem not_exists_eqOn_cexp_neg_I_mul_upperHalfPlaneOuter :
    ¬ ∃ (c : ℂ) (h : ℝ → ℝ), Integrable h upperHalfPlanePoissonMeasure ∧
      EqOn (fun z ↦ cexp (-I * z)) (fun z ↦ c * upperHalfPlaneOuter h z) upperHalfPlaneSet :=
  fun ⟨c, h, hh, heq⟩ ↦ not_exists_eqOn_cexp_mul_I_mul_upperHalfPlaneOuter
    (neg_ne_zero.2 one_ne_zero) ⟨c, h, hh, fun z hz ↦ by simpa using heq hz⟩

/-- **A Blaschke factor is not outer**: `(z - i) / (z + i)` vanishes at `i`, so it is not `c O_h`
on `ℂ₊` for any constant `c` and any `h`. -/
theorem not_exists_eqOn_blaschke_mul_upperHalfPlaneOuter :
    ¬ ∃ (c : ℂ) (h : ℝ → ℝ),
      EqOn (fun z ↦ (z - I) / (z + I)) (fun z ↦ c * upperHalfPlaneOuter h z) upperHalfPlaneSet := by
  rintro ⟨c, h, heq⟩
  have hI := heq (show I ∈ upperHalfPlaneSet by simp)
  simp only [sub_self, zero_div] at hI
  have hc : c = 0 := (mul_eq_zero.1 hI.symm).resolve_right (upperHalfPlaneOuter_ne_zero h I)
  have h2 := heq (show 2 * I ∈ upperHalfPlaneSet by simp)
  simp only [hc, zero_mul] at h2
  rw [div_eq_zero_iff] at h2
  rcases h2 with h2 | h2 <;>
  · have := congrArg im h2
    norm_num at this

/-! ### The outer function of `log |x + i|` -/

/-- The boundary log-modulus `h(x) = log |x + i|` of the Check. -/
def logNormAddI (x : ℝ) : ℝ := Real.log ‖(x : ℂ) + I‖

/-- Unfolding lemma for `TauCeti.Examples.Outer.logNormAddI`. -/
theorem logNormAddI_def (x : ℝ) : logNormAddI x = Real.log ‖(x : ℂ) + I‖ := (rfl)

/-- `log |x + i| ≥ 0`. -/
theorem logNormAddI_nonneg (x : ℝ) : 0 ≤ logNormAddI x :=
  Real.log_nonneg (one_le_norm_add_I_of_im_nonneg (by simp))

/-- `log |x + i|` is continuous. -/
theorem continuous_logNormAddI : Continuous logNormAddI :=
  (by fun_prop : Continuous fun x : ℝ ↦ ‖(x : ℂ) + I‖).log fun x ↦
    norm_ne_zero_iff.2 (add_I_ne_zero_of_im_nonneg (by simp))

/-- `log |x + i|` is even. -/
theorem logNormAddI_neg (x : ℝ) : logNormAddI (-x) = logNormAddI x := by
  rw [logNormAddI_def, logNormAddI_def, ← norm_conj, map_add, conj_ofReal, conj_I, ofReal_neg,
    ← neg_add, norm_neg]

/-- `h(x) = log |x + i|` is `log (1 + x²) / 2`. -/
theorem logNormAddI_eq_log_one_add_sq_div_two (x : ℝ) :
    logNormAddI x = Real.log (1 + x ^ 2) / 2 := by
  rw [logNormAddI_def, ← norm_ofReal_add_I_sq, Real.log_pow]
  push_cast
  ring

/-- `log |z + i|` is harmonic on the open upper half-plane. -/
theorem harmonicOnNhd_log_norm_add_I :
    InnerProductSpace.HarmonicOnNhd (fun z : ℂ ↦ Real.log ‖z + I‖) upperHalfPlaneSet :=
  fun _ hz ↦ (analyticAt_id.add analyticAt_const).harmonicAt_log_norm
    (add_I_ne_zero_of_im_nonneg hz.le)

/-- The integrals of a compactly supported continuous `φ` against `log |x + iy + i| dx` depend
continuously on `y` at `y = 0`. -/
theorem tendsto_integral_mul_log_norm_add_mul_I_add_I {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) :
    Tendsto (fun y : ℝ ↦ ∫ x, φ x * Real.log ‖(x : ℂ) + y * I + I‖) (𝓝[>] 0)
      (𝓝 (∫ x, φ x * logNormAddI x)) := by
  set B : ℝ → ℝ := fun x ↦ ‖φ x‖ * (Real.log (‖x‖ + 2) + Real.log 2)
  have hB : Integrable B := by
    refine Continuous.integrable_of_hasCompactSupport (by fun_prop
      (disch := exact fun x ↦ by positivity)) ?_
    exact (hφc.norm).mul_right
  have hcont : ContinuousAt (fun y : ℝ ↦ ∫ x, φ x * Real.log ‖(x : ℂ) + y * I + I‖) 0 := by
    refine continuousAt_of_dominated (bound := B) ?_ ?_ hB ?_
    · exact Eventually.of_forall fun y ↦
        (hφ.measurable.mul (Real.measurable_log.comp (by fun_prop))).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhds (show (-1 / 2 : ℝ) < 0 by norm_num)
        (show (0 : ℝ) < 1 / 2 by norm_num)] with y hy
      refine Eventually.of_forall fun x ↦ ?_
      have him : ((x : ℂ) + y * I + I).im = y + 1 := by simp
      have hw1 : 1 / 2 ≤ ‖(x : ℂ) + y * I + I‖ := by
        refine le_trans ?_ (abs_im_le_norm _)
        rw [him, abs_of_pos (by linarith [hy.1])]
        linarith [hy.1]
      have hw2 : ‖(x : ℂ) + y * I + I‖ ≤ ‖x‖ + 2 := by
        refine (norm_add₃_le).trans ?_
        simp only [norm_real, norm_mul, norm_I, mul_one, Real.norm_eq_abs] at *
        linarith [abs_lt.2 ⟨by linarith [hy.1], hy.2⟩]
      have hw0 : 0 < ‖(x : ℂ) + y * I + I‖ := by linarith
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have hlx : 0 ≤ Real.log (‖x‖ + 2) := Real.log_nonneg (by linarith [norm_nonneg x])
      rw [Real.norm_eq_abs, abs_le]
      constructor
      · have : Real.log (1 / 2) ≤ Real.log ‖(x : ℂ) + y * I + I‖ :=
          Real.log_le_log (by norm_num) hw1
        rw [one_div, Real.log_inv] at this
        linarith
      · have := Real.log_le_log hw0 hw2
        linarith
    · refine Eventually.of_forall fun x ↦ ContinuousAt.mul continuousAt_const ?_
      refine (Real.continuousAt_log ?_).comp (by fun_prop)
      simpa using add_I_ne_zero_of_im_nonneg (z := x) (by simp)
  have := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  simpa [logNormAddI_def] using this

/-- **The Poisson representation of `log |z + i|`**: on the upper half-plane, `log |z + i|` is
the Poisson integral of the measure `log |x + i| dx`. -/
theorem log_norm_add_I_eq_upperHalfPlanePoissonIntegral_withDensity_logNormAddI {z : ℂ}
    (hz : z ∈ upperHalfPlaneSet) :
    Real.log ‖z + I‖ =
      upperHalfPlanePoissonIntegral (volume.withDensity fun x ↦ ENNReal.ofReal (logNormAddI x))
        z := by
  obtain ⟨c, ν, -, hν, hrep⟩ := exists_eq_mul_im_add_upperHalfPlanePoissonIntegral
    harmonicOnNhd_log_norm_add_I fun z hz ↦ Real.log_nonneg (one_le_norm_add_I_of_im_nonneg hz.le)
  have hc : c = 0 := by
    refine tendsto_nhds_unique (tendsto_div_of_eq_mul_im_add_upperHalfPlanePoissonIntegral hrep)
      (Real.tendsto_log_add_one_div_atTop.congr' ?_)
    filter_upwards [eventually_gt_atTop 0] with y hy
    congr 1
    rw [show (y : ℂ) * I + I = ((y + 1 : ℝ) : ℂ) * I by push_cast; ring, norm_mul, norm_I,
      mul_one, norm_real, Real.norm_of_nonneg (by linarith)]
  subst hc
  set μ := volume.withDensity fun x ↦ ENNReal.ofReal (logNormAddI x)
  have hνμ : ν = μ := by
    have := hν.isFiniteMeasureOnCompacts
    have := IsLocallyFiniteMeasure.withDensity_ofReal (μ := volume) continuous_logNormAddI
    refine Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ ?_
    rw [TauCeti.MeasureTheory.integral_withDensity_ofReal continuous_logNormAddI.aemeasurable
      (.of_forall logNormAddI_nonneg)]
    refine tendsto_nhds_unique (tendsto_integral_mul_of_eq_mul_im_add_upperHalfPlanePoissonIntegral
      hν hrep f.continuous f.hasCompactSupport) ?_
    convert tendsto_integral_mul_log_norm_add_mul_I_add_I f.continuous f.hasCompactSupport
      using 2
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [smul_eq_mul, mul_comm, CompactlySupportedContinuousMap.coe_toContinuousMap]
  subst hνμ
  simpa using hrep z hz

/-- The measure `log |x + i| dx` is Poisson-finite. -/
theorem isPoissonFinite_withDensity_logNormAddI :
    IsPoissonFinite (volume.withDensity fun x ↦ ENNReal.ofReal (logNormAddI x)) := by
  refine (isPoissonFinite_iff_integrable_upperHalfPlanePoissonKernel (z := I) (by simp)).2 ?_
  by_contra h
  have h2 := log_norm_add_I_eq_upperHalfPlanePoissonIntegral_withDensity_logNormAddI
    (z := I) (by simp)
  rw [upperHalfPlanePoissonIntegral_def, integral_undef h, show I + I = (2 : ℝ) * I by
    push_cast; ring, norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg zero_le_two] at h2
  exact (Real.log_pos one_lt_two).ne' h2

/-- `h(x) = log |x + i|` is integrable for the Poisson measure `dx / (1 + x²)`. -/
theorem integrable_logNormAddI : Integrable logNormAddI upperHalfPlanePoissonMeasure := by
  have h := isPoissonFinite_withDensity_logNormAddI
  rw [isPoissonFinite_iff, TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff
    continuous_logNormAddI.aemeasurable (.of_forall logNormAddI_nonneg)] at h
  rw [integrable_upperHalfPlanePoissonMeasure_iff_integrable_smul]
  simpa only [smul_eq_mul, mul_comm] using h

/-- **`P[log |· + i|] = log |z + i|`** on the upper half-plane. -/
theorem integral_upperHalfPlanePoissonKernel_mul_logNormAddI {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    ∫ x, upperHalfPlanePoissonKernel z x * logNormAddI x = Real.log ‖z + I‖ := by
  rw [log_norm_add_I_eq_upperHalfPlanePoissonIntegral_withDensity_logNormAddI hz,
    upperHalfPlanePoissonIntegral_def,
    TauCeti.MeasureTheory.integral_withDensity_ofReal continuous_logNormAddI.aemeasurable
      (.of_forall logNormAddI_nonneg)]
  simp only [smul_eq_mul, mul_comm]

/-- **The outer function of `log |x + i|`** is `O_h(z) = -i(z + i)` on the upper half-plane. -/
theorem upperHalfPlaneOuter_logNormAddI :
    EqOn (upperHalfPlaneOuter logNormAddI) (fun z ↦ -I * (z + I)) upperHalfPlaneSet := by
  have hF : DifferentiableOn ℂ (fun z : ℂ ↦ -I * (z + I)) upperHalfPlaneSet := by fun_prop
  have hF0 : ∀ z ∈ upperHalfPlaneSet, -I * (z + I) ≠ 0 := fun z hz ↦
    mul_ne_zero (neg_ne_zero.2 I_ne_zero) (add_I_ne_zero_of_im_nonneg hz.le)
  obtain ⟨c, hc, heq⟩ := exists_eqOn_mul_upperHalfPlaneOuter_of_log integrable_logNormAddI hF hF0
    fun z hz ↦ by
      rw [integral_upperHalfPlanePoissonKernel_mul_logNormAddI hz, norm_mul, norm_neg, norm_I,
        one_mul]
  have hI : I ∈ upperHalfPlaneSet := by simp
  set r := ‖upperHalfPlaneOuter logNormAddI I‖
  have hOI : upperHalfPlaneOuter logNormAddI I = r := by
    simpa using upperHalfPlaneOuter_ofReal_mul_I_eq_norm logNormAddI_neg 1
  have hr : 0 < r := norm_pos_iff.2 (upperHalfPlaneOuter_ne_zero _ _)
  have h2 : (2 : ℂ) = c * r := by
    have := heq hI
    simp only [hOI] at this
    rw [← this]
    ring_nf
    simp
  have hc' : c = 1 := by
    have hcr : c = ((2 / r : ℝ) : ℂ) := by
      rw [ofReal_div, eq_div_iff (ofReal_ne_zero.2 hr.ne'), ← h2]
      norm_num
    rw [hcr, norm_real, Real.norm_of_nonneg (by positivity)] at hc
    rw [hcr, hc, ofReal_one]
  intro z hz
  rw [heq hz, hc']
  simp

/-- `O_h(i) = 2` for `h(x) = log |x + i|`. -/
theorem upperHalfPlaneOuter_logNormAddI_I : upperHalfPlaneOuter logNormAddI I = 2 := by
  rw [upperHalfPlaneOuter_logNormAddI (by simp : I ∈ upperHalfPlaneSet)]
  ring_nf
  simp

/-- `O_h(iy) = y + 1 > 0` on the imaginary axis, for `h(x) = log |x + i|`. -/
theorem upperHalfPlaneOuter_logNormAddI_ofReal_mul_I {y : ℝ} (hy : 0 < y) :
    upperHalfPlaneOuter logNormAddI (y * I) = y + 1 := by
  rw [upperHalfPlaneOuter_logNormAddI (by simpa using hy)]
  ring_nf
  simp only [I_sq]
  ring

/-- **`(1/π) ∫ log(1 + x²)/(1 + x²) dx = 2 log 2`**. -/
theorem integral_log_one_add_sq_div_one_add_sq :
    ∫ x : ℝ, Real.log (1 + x ^ 2) / (1 + x ^ 2) = 2 * π * Real.log 2 := by
  have h := integral_upperHalfPlanePoissonKernel_mul_logNormAddI (z := I) (by simp)
  simp only [upperHalfPlanePoissonKernel_I, logNormAddI_eq_log_one_add_sq_div_two] at h
  rw [show I + I = (2 : ℝ) * I by push_cast; ring, norm_mul, norm_I, mul_one, norm_real,
    Real.norm_of_nonneg zero_le_two] at h
  have : ∫ x : ℝ, (π * (1 + x ^ 2))⁻¹ * (Real.log (1 + x ^ 2) / 2) =
      (2 * π)⁻¹ * ∫ x : ℝ, Real.log (1 + x ^ 2) / (1 + x ^ 2) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only
    field_simp
  rw [this] at h
  field_simp at h
  linarith [h]

/-! ### Outer multipliers -/

/-- **The outer-multiplier Check.** For `F = 1/(z + i)²` and `G = O_h = -i(z + i)`,
`FG = -i/(z + i)` lies in `H²(ℂ₊)`. -/
theorem memUpperHalfPlaneHardy_two_inv_sq_mul_upperHalfPlaneOuter :
    MemUpperHalfPlaneHardy 2 (fun z ↦ ((z + I) ^ 2)⁻¹ * upperHalfPlaneOuter logNormAddI z) := by
  have hF : MemUpperHalfPlaneHardy 2 fun z : ℂ ↦ (z + I)⁻¹ := by
    simpa using memUpperHalfPlaneHardy_two_inv_sub (a := -I) (by simp)
  refine (memUpperHalfPlaneHardy_congr fun z hz ↦ ?_).2 (hF.const_smul (-I))
  have hz0 : z + I ≠ 0 := add_I_ne_zero_of_im_nonneg hz.le
  simp only [upperHalfPlaneOuter_logNormAddI hz, Pi.smul_apply, smul_eq_mul]
  field_simp

/-- In the outer-multiplier Check, `‖FG‖² = π`. -/
theorem upperHalfPlaneHardyNorm_two_inv_sq_mul_upperHalfPlaneOuter_sq :
    upperHalfPlaneHardyNorm 2 (fun z ↦ ((z + I) ^ 2)⁻¹ * upperHalfPlaneOuter logNormAddI z) ^ 2 =
      ENNReal.ofReal π := by
  rw [upperHalfPlaneHardyNorm_congr (G := (-I) • fun z : ℂ ↦ (z + I)⁻¹) fun z hz ↦ ?_,
    upperHalfPlaneHardyNorm_const_smul, eNorm_neg, eNorm_eq_nnNorm, nnNorm_I, ENNReal.coe_one,
    one_mul, Hardy.upperHalfPlaneHardyNorm_two_inv_add_I_sq]
  have hz0 : z + I ≠ 0 := add_I_ne_zero_of_im_nonneg hz.le
  simp only [upperHalfPlaneOuter_logNormAddI hz, Pi.smul_apply, smul_eq_mul]
  field_simp

/-- In the outer-multiplier Check, `‖F* e^h‖² = ∫ |x + i|² / |x + i|⁴ dx = π`. -/
theorem integral_norm_inv_sq_mul_exp_logNormAddI_sq :
    ∫ x : ℝ, (‖(((x : ℂ) + I) ^ 2)⁻¹‖ * Real.exp (logNormAddI x)) ^ 2 = π := by
  rw [← integral_univ_inv_one_add_sq]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  have h0 : 0 < ‖(x : ℂ) + I‖ := norm_pos_iff.2 (add_I_ne_zero_of_im_nonneg (by simp))
  simp only [logNormAddI_def, Real.exp_log h0, norm_inv, norm_pow]
  rw [← norm_ofReal_add_I_sq]
  field_simp

/-- For `F = 1/(z + i)` and `h(x) = log |x + i|`, `|F*(x)| e^{h(x)} = 1` for every real `x`
(so `|F*| e^h` is not in `L²(ℝ)`). -/
theorem norm_inv_mul_exp_logNormAddI_eq_one (x : ℝ) :
    ‖((x : ℂ) + I)⁻¹‖ * Real.exp (logNormAddI x) = 1 := by
  have h0 : 0 < ‖(x : ℂ) + I‖ := norm_pos_iff.2 (add_I_ne_zero_of_im_nonneg (by simp))
  rw [logNormAddI_def, Real.exp_log h0, norm_inv, inv_mul_cancel₀ h0.ne']

/-- **The boundary condition is needed**: `FG = -i` is not in `H²(ℂ₊)` for `F = 1/(z + i)` and
`G = O_h`. -/
theorem not_memUpperHalfPlaneHardy_two_inv_mul_upperHalfPlaneOuter :
    ¬ MemUpperHalfPlaneHardy 2 (fun z ↦ (z + I)⁻¹ * upperHalfPlaneOuter logNormAddI z) := by
  rw [memUpperHalfPlaneHardy_congr (G := fun _ ↦ -I) fun z hz ↦ ?_]
  · exact not_memUpperHalfPlaneHardy_const two_ne_zero ENNReal.ofNat_ne_top
      (neg_ne_zero.2 I_ne_zero)
  have hz0 : z + I ≠ 0 := add_I_ne_zero_of_im_nonneg hz.le
  simp only [upperHalfPlaneOuter_logNormAddI hz]
  field_simp

/-! ### Outerness is needed -/

/-- On the line `Im z = y`, `|e^{-iz}/(z + i)|` has `L²` norm `e^y √(π/(y + 1))`, that is
`∫ |F(x + iy) e^{-i(x + iy)}|² dx = π e^{2y}/(y + 1)` for `F = 1/(z + i)`. -/
theorem eLpNorm_inv_add_I_mul_cexp_neg_I {y : ℝ} (hy : 0 < y) :
    eLpNorm (fun x : ℝ ↦ ((x : ℂ) + y * I + I)⁻¹ * cexp (-I * (x + y * I))) 2 =
      ENNReal.ofReal (Real.exp y * √(π / (y + 1))) := by
  rw [eLpNorm_congr_norm_ae (g := (Real.exp y : ℂ) • fun x : ℝ ↦ ((x : ℂ) + y * I + I)⁻¹)
      (by fun_prop : Measurable _).aestronglyMeasurable
      (by fun_prop : Measurable _).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_),
    eLpNorm_const_smul, Hardy.eLpNorm_inv_add_I_add_mul_I hy,
    ← ofReal_norm, norm_real, Real.norm_of_nonneg (Real.exp_pos y).le,
    ← ENNReal.ofReal_mul (Real.exp_pos y).le]
  simp only [norm_mul, norm_exp, Pi.smul_apply, smul_eq_mul, norm_real,
    Real.norm_of_nonneg (Real.exp_pos y).le]
  rw [mul_comm]
  congr 2
  simp

/-- **Outerness is needed**: `F = 1/(z + i)` is in `H²(ℂ₊)` and `G = e^{-iz}` is zero-free with
`|G| = 1` on `ℝ`, so `|F*| |G*| ∈ L²(ℝ)`, but `FG` is not in `H²(ℂ₊)`: its `L²` norm on the line
`Im z = y` is `e^y √(π/(y + 1)) ≥ √(y + 1)`, unbounded in `y`. -/
theorem not_memUpperHalfPlaneHardy_two_inv_add_I_mul_cexp_neg_I :
    ¬ MemUpperHalfPlaneHardy 2 (fun z ↦ (z + I)⁻¹ * cexp (-I * z)) := by
  intro hF
  set N := upperHalfPlaneHardyNorm 2 (fun z ↦ (z + I)⁻¹ * cexp (-I * z))
  have hN : N ≠ ⊤ := hF.upperHalfPlaneHardyNorm_lt_top.ne
  have hbound : ∀ y : ℝ, 0 < y → √(y + 1) ≤ N.toReal := fun y hy ↦ by
    have hle := eLpNorm_le_upperHalfPlaneHardyNorm
      (F := fun z ↦ (z + I)⁻¹ * cexp (-I * z)) 2 hy
    rw [eLpNorm_inv_add_I_mul_cexp_neg_I hy] at hle
    refine le_trans ?_ ((ENNReal.ofReal_le_iff_le_toReal hN).1 hle)
    have hy1 : 0 < y + 1 := by linarith
    rw [show Real.exp y * √(π / (y + 1)) = √(Real.exp y ^ 2 * (π / (y + 1))) by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos y).le]]
    refine Real.sqrt_le_sqrt ?_
    rw [← mul_div_assoc, le_div_iff₀ hy1]
    have h1 : y + 1 ≤ Real.exp y := Real.add_one_le_exp y
    have h2 : (y + 1) * (y + 1) ≤ Real.exp y ^ 2 := by nlinarith
    nlinarith [Real.two_le_pi, sq_nonneg (Real.exp y)]
  have h := hbound (N.toReal ^ 2 + 1) (by positivity)
  have h' : N.toReal < √(N.toReal ^ 2 + 1 + 1) := by
    rw [Real.lt_sqrt ENNReal.toReal_nonneg]
    linarith
  linarith

end TauCeti.Examples.Outer
