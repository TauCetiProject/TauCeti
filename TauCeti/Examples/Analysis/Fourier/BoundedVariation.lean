/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.EMetricSpace.BoundedVariation
import TauCeti.Analysis.BoundedVariation.OneDimensional.Integrable
import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.Fourier
import TauCeti.Analysis.Fourier.BoundedVariation
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.Decay
import TauCeti.Analysis.Fourier.Interval
import TauCeti.Analysis.Fourier.Primitive
import TauCeti.Analysis.Spline.BSpline.Centered
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Checks for Fourier decay of functions of bounded variation

* *The indicator of `[0, 1]`* has total variation `2`, and at `ξ = 1 / 2` both sides of
  `‖𝓕 f ξ‖ ≤ V / (2π |ξ|)` are `2 / π`, so the constant is sharp. At `ξ = 0` the bound is false:
  `𝓕 f 0 = 1`, while `V / 0 = 0`.
* *The indicator of `[0, ∞)`* has total variation `1`, tends to `1` at `+∞` and is not integrable:
  integrability is needed for the limit `0`.
* *The tent* `max (1 - |x|) 0` is a primitive of `1_[-1, 0) - 1_[0, 1)`, of total variation `4`. At
  `ξ = 1 / 2` both sides of `‖𝓕 f ξ‖ ≤ V₁ / (2π |ξ|)²` are `4 / π²`.
* *The function* `(1 + t²)⁻¹` satisfies the hypotheses of
  `ContDiff.one_add_sq_mul_norm_fourier_le_of_norm_le` with `A = 2`, and its Fourier transform is
  `π exp (-2π |ξ|)`.
-/

public section

open MeasureTheory Set Filter Real
open scoped FourierTransform Topology

namespace TauCeti.Examples.FourierBoundedVariation

/-! ### The indicator of the unit interval -/

private theorem integrable_indicator_Icc : Integrable ((Icc 0 1).indicator (1 : ℝ → ℂ)) :=
  (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc

/-- The indicator of `[0, 1]` has total variation `2`. -/
theorem eVariationOn_indicator_Icc : eVariationOn ((Icc 0 1).indicator (1 : ℝ → ℂ)) univ = 2 := by
  have hle := (ordConnected_Icc (a := (0 : ℝ)) (b := 1)).eVariationOn_indicator_one_le_two
    (E := ℂ) univ
  have hbv : BoundedVariationOn ((Icc 0 1).indicator (1 : ℝ → ℂ)) univ :=
    ne_top_of_le_ne_top (by simp) hle
  refine le_antisymm hle ?_
  have h := hbv.two_mul_norm_le_eVariationOn_of_integrable integrable_indicator_Icc 0
  rw [← ENNReal.ofReal_le_iff_le_toReal hbv] at h
  simpa using h

/-- At `ξ = 1 / 2` the Fourier transform of the indicator of `[0, 1]` attains the bound
`V / (2π |ξ|) = 2 / π`. -/
theorem norm_fourier_indicator_Icc_half :
    ‖𝓕 ((Icc 0 1).indicator (1 : ℝ → ℂ)) (1 / 2)‖ = 2 / π ∧
      (eVariationOn ((Icc 0 1).indicator (1 : ℝ → ℂ)) univ).toReal / (2 * π * |1 / 2|) = 2 / π := by
  constructor
  · rw [norm_fourier_indicator_Icc_one zero_le_one, sinc_of_ne_zero (by simp [pi_ne_zero])]
    have : π * (1 - 0) * (1 / 2) = π / 2 := by ring
    rw [this, sin_pi_div_two, sub_zero, one_mul, abs_of_pos (by positivity), one_div_div]
  · rw [eVariationOn_indicator_Icc, abs_of_pos (by norm_num), ENNReal.toReal_ofNat]
    field_simp

/-- The bound `V / (2π |ξ|)` fails at `ξ = 0`, where Lean's division gives `0`. -/
theorem not_norm_fourier_indicator_Icc_zero_le :
    ¬ ‖𝓕 ((Icc 0 1).indicator (1 : ℝ → ℂ)) 0‖ ≤
      (eVariationOn ((Icc 0 1).indicator (1 : ℝ → ℂ)) univ).toReal / (2 * π * |0|) := by
  rw [norm_fourier_indicator_Icc_one zero_le_one]
  simp

/-! ### The indicator of a half-line -/

/-- The indicator of `[0, ∞)` tends to `1` at `+∞`. -/
theorem tendsto_indicator_Ici : Tendsto ((Ici 0).indicator (1 : ℝ → ℝ)) atTop (𝓝 1) :=
  tendsto_const_nhds.congr' <| by
    filter_upwards [Ici_mem_atTop 0] with x hx
    simp [indicator_of_mem hx]

/-- The indicator of `[0, ∞)` has total variation `1`. -/
theorem eVariationOn_indicator_Ici : eVariationOn ((Ici 0).indicator (1 : ℝ → ℝ)) univ = 1 := by
  refine le_antisymm ?_ ?_
  · have hmono : Monotone ((Ici 0).indicator (1 : ℝ → ℝ)) := fun x y hxy ↦ by
      by_cases hx : x ∈ Ici (0 : ℝ)
      · rw [indicator_of_mem hx, indicator_of_mem (mem_Ici.2 (hx.out.trans hxy))]
        simp
      · rw [indicator_of_notMem hx]
        exact indicator_nonneg (fun _ _ ↦ zero_le_one) y
    refine ((hmono.monotoneOn univ).eVariationOn_le_iSup_eNorm
      fun x _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) x).trans (iSup₂_le fun x _ ↦ ?_)
    by_cases hx : x ∈ Ici (0 : ℝ) <;> simp [hx]
  · simpa [edist_dist] using
      eVariationOn.edist_le ((Ici 0).indicator (1 : ℝ → ℝ)) (mem_univ 0) (mem_univ (-1))

/-- The indicator of `[0, ∞)` is not integrable, although it has bounded variation. -/
theorem not_integrable_indicator_Ici : ¬ Integrable ((Ici 0).indicator (1 : ℝ → ℝ)) := fun h ↦
  zero_ne_one <| tendsto_nhds_unique (BoundedVariationOn.tendsto_atTop_zero_of_integrable
    (by simp [BoundedVariationOn, eVariationOn_indicator_Ici]) h) tendsto_indicator_Ici

/-! ### The tent -/

/-- The tent `max (1 - |x|) 0`, as a complex-valued function. -/
noncomputable def tent (x : ℝ) : ℂ := (max (1 - |x|) 0 : ℝ)

/-- The defining formula of the tent. -/
theorem tent_apply (x : ℝ) : tent x = (max (1 - |x|) 0 : ℝ) := (rfl)

/-- The almost everywhere derivative `1_[-1, 0) - 1_[0, 1)` of the tent. -/
noncomputable def tentDeriv : ℝ → ℂ := (Ico (-1) 0).indicator 1 - (Ico 0 1).indicator 1

/-- The defining formula of the derivative of the tent. -/
theorem tentDeriv_def : tentDeriv = (Ico (-1) 0).indicator 1 - (Ico 0 1).indicator 1 := (rfl)

private theorem tent_eq : tent = fun x ↦ (centeredBSpline 1 x : ℂ) := by
  ext x
  rw [tent_apply, centeredBSpline_one_apply]

/-- The tent is integrable. -/
theorem integrable_tent : Integrable tent := by
  rw [tent_eq]
  exact (integrable_centeredBSpline 1).ofReal

/-- The derivative of the tent is integrable. -/
theorem integrable_tentDeriv : Integrable tentDeriv := by
  rw [tentDeriv_def]
  exact ((integrableOn_const (by simp)).integrable_indicator measurableSet_Ico).sub
    ((integrableOn_const (by simp)).integrable_indicator measurableSet_Ico)

/-- The tent is a primitive of its almost everywhere derivative. -/
theorem tent_eq_add_integral (x : ℝ) : tent x = tent 0 + ∫ t in 0..x, tentDeriv t := by
  have hB (a b : ℝ) : IntervalIntegrable (centeredBSpline 0) volume a b :=
    (integrable_centeredBSpline 0).intervalIntegrable
  -- The derivative is a difference of translates of the indicator of `[-1/2, 1/2)`.
  have hd (t : ℝ) : tentDeriv t =
      ((centeredBSpline 0 (t + 1 / 2) - centeredBSpline 0 (t - 1 / 2) : ℝ) : ℂ) := by
    have h1 : t + 1 / 2 ∈ Ico (-(1 / 2 : ℝ)) (1 / 2) ↔ t ∈ Ico (-1 : ℝ) 0 := by
      constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith
    have h2 : t - 1 / 2 ∈ Ico (-(1 / 2 : ℝ)) (1 / 2) ↔ t ∈ Ico (0 : ℝ) 1 := by
      constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith
    simp only [centeredBSpline_zero, tentDeriv_def, Pi.sub_apply, indicator_apply, h1, h2]
    split_ifs <;> simp
  have key : centeredBSpline 1 x - centeredBSpline 1 0 =
      ∫ t in 0..x, (centeredBSpline 0 (t + 1 / 2) - centeredBSpline 0 (t - 1 / 2)) := by
    rw [intervalIntegral.integral_sub
        ((integrable_centeredBSpline 0).comp_add_right (1 / 2)).intervalIntegrable
        ((integrable_centeredBSpline 0).comp_sub_right (1 / 2)).intervalIntegrable,
      intervalIntegral.integral_comp_add_right, intervalIntegral.integral_comp_sub_right,
      centeredBSpline_succ_apply, centeredBSpline_succ_apply,
      intervalIntegral.integral_interval_sub_interval_comm' (hB _ _) (hB _ _) (hB _ _)]
  simp_rw [hd]
  rw [intervalIntegral.integral_ofReal, ← key, tent_eq]
  push_cast
  ring

/-- The derivative of the tent has total variation `4`. -/
theorem eVariationOn_tentDeriv : eVariationOn tentDeriv univ = 4 := by
  refine le_antisymm ?_ ?_
  · rw [tentDeriv_def]
    calc _ ≤ 2 + 2 := eVariationOn.sub_le.trans
          (add_le_add (ordConnected_Ico.eVariationOn_indicator_one_le_two _)
            (ordConnected_Ico.eVariationOn_indicator_one_le_two _))
      _ = 4 := by norm_num
  · -- The values at `-2, -1, 0, 1` are `0, 1, -1, 0`.
    have h1 : edist (tentDeriv (-2)) (tentDeriv (-1)) = 1 := by
      norm_num [tentDeriv_def, indicator_apply, edist_dist]
    have h2 : edist (tentDeriv (-1)) (tentDeriv 0) = 2 := by
      norm_num [tentDeriv_def, indicator_apply, edist_dist, Complex.dist_eq]
    have h3 : edist (tentDeriv 0) (tentDeriv 1) = 1 := by
      norm_num [tentDeriv_def, indicator_apply, edist_dist]
    calc (4 : ENNReal) = 1 + 2 + 1 := by norm_num
      _ ≤ eVariationOn tentDeriv (Icc (-2) (-1)) + eVariationOn tentDeriv (Icc (-1) 0) +
          eVariationOn tentDeriv (Icc 0 1) := by
        refine add_le_add (add_le_add (h1.symm.trans_le ?_) (h2.symm.trans_le ?_))
          (h3.symm.trans_le ?_) <;>
        exact eVariationOn.edist_le _ (by simp) (by simp)
      _ = eVariationOn tentDeriv (Icc (-2) 1) :=
        eVariationOn.Icc_add_Icc_add_Icc (by norm_num) (by norm_num) (by norm_num)
      _ ≤ eVariationOn tentDeriv univ := eVariationOn.mono _ (subset_univ _)

/-- The Fourier transform of the tent is `(sin (πξ) / (πξ))²`. -/
theorem fourier_tent (ξ : ℝ) : 𝓕 tent ξ = (sinc (π * ξ) : ℂ) ^ 2 := by
  rw [tent_eq, fourier_centeredBSpline]

/-- At `ξ = 1 / 2` the Fourier transform of the tent attains the bound
`V₁ / (2π |ξ|)² = 4 / π²`. -/
theorem norm_fourier_tent_half : ‖𝓕 tent (1 / 2)‖ = 4 / π ^ 2 ∧
    (eVariationOn tentDeriv univ).toReal / (2 * π * |1 / 2|) ^ 2 = 4 / π ^ 2 := by
  constructor
  · rw [fourier_tent, mul_one_div, sinc_of_ne_zero (by positivity), sin_pi_div_two, norm_pow,
      Complex.norm_real, norm_of_nonneg (by positivity)]
    field_simp
    norm_num
  · rw [eVariationOn_tentDeriv, abs_of_pos (by norm_num), ENNReal.toReal_ofNat]
    field_simp

/-- At `ξ = 0` the uniform bound `(1 + ξ²) ‖𝓕 f ξ‖ ≤ ∫ ‖f‖ + V₁ / (4π²)` for the tent reads
`1 ≤ 1 + 1 / π²`. -/
theorem uniform_bound_tent_zero : (1 + 0 ^ 2) * ‖𝓕 tent 0‖ = 1 ∧
    (∫ x, ‖tent x‖) + (eVariationOn tentDeriv univ).toReal / (4 * π ^ 2) = 1 + 1 / π ^ 2 := by
  constructor
  · rw [fourier_tent]
    simp
  · have hnorm (x : ℝ) : ‖tent x‖ = centeredBSpline 1 x := by
      rw [tent_eq, Complex.norm_real, norm_of_nonneg (centeredBSpline_nonneg 1 x)]
    simp_rw [hnorm, integral_centeredBSpline, eVariationOn_tentDeriv, ENNReal.toReal_ofNat]
    field_simp

/-- The general bound, applied to the tent. -/
example {ξ : ℝ} (hξ : ξ ≠ 0) : ‖𝓕 tent ξ‖ ≤ 4 / (2 * π * |ξ|) ^ 2 := by
  have hbv : BoundedVariationOn tentDeriv univ := by
    simp [BoundedVariationOn, eVariationOn_tentDeriv]
  simpa [eVariationOn_tentDeriv] using hbv.norm_fourier_primitive_le tent_eq_add_integral hξ

/-- The transform of a primitive, applied to the tent. -/
example (ξ : ℝ) : 𝓕 tentDeriv ξ = (2 * π * Complex.I * ξ) • 𝓕 tent ξ :=
  integrable_tentDeriv.fourier_eq_smul_fourier_primitive integrable_tent tent_eq_add_integral ξ

/-! ### The Lorentzian -/

/-- The Lorentzian `(1 + t²)⁻¹`, as a complex-valued function. -/
noncomputable def lorentzian (t : ℝ) : ℂ := ((1 + t ^ 2)⁻¹ : ℝ)

/-- The defining formula of the Lorentzian. -/
theorem lorentzian_apply (t : ℝ) : lorentzian t = ((1 + t ^ 2)⁻¹ : ℝ) := (rfl)

/-- The Lorentzian is `C²`. -/
theorem contDiff_lorentzian : ContDiff ℝ 2 lorentzian := by
  rw [funext lorentzian_apply]
  exact Complex.ofRealCLM.contDiff.comp
    ((contDiff_const.add (contDiff_id.pow 2)).inv fun t ↦ (by positivity : 1 + t ^ 2 ≠ 0))

/-- The second derivative of `(1 + t²)⁻¹` is `(6 t² - 2) / (1 + t²)³`. -/
theorem iteratedDeriv_two_lorentzian (t : ℝ) :
    iteratedDeriv 2 lorentzian t = ((6 * t ^ 2 - 2) / (1 + t ^ 2) ^ 3 : ℝ) := by
  have h1 (t : ℝ) : HasDerivAt lorentzian ((-(2 * t) / (1 + t ^ 2) ^ 2 : ℝ) : ℂ) t := by
    have h := ((hasDerivAt_pow 2 t).const_add 1).fun_inv (by positivity)
    rw [funext lorentzian_apply]
    exact HasDerivAt.ofReal_comp (by simpa using h)
  have h2 : HasDerivAt (fun t : ℝ ↦ -(2 * t) / (1 + t ^ 2) ^ 2)
      ((6 * t ^ 2 - 2) / (1 + t ^ 2) ^ 3) t := by
    convert ((hasDerivAt_id' t).const_mul 2).fun_neg.fun_div
      (((hasDerivAt_pow 2 t).const_add 1).fun_pow 2) (by positivity) using 1
    field_simp
    ring
  rw [iteratedDeriv_succ, iteratedDeriv_one, funext fun t ↦ (h1 t).deriv]
  exact h2.ofReal_comp.deriv

/-- The first hypothesis of the `C²` bound, with `A = 2`. -/
theorem norm_lorentzian_le (t : ℝ) : ‖lorentzian t‖ ≤ 2 / (1 + t ^ 2) := by
  rw [lorentzian_apply, Complex.norm_real, norm_of_nonneg (by positivity), ← one_div]
  gcongr
  norm_num

/-- The second hypothesis of the `C²` bound, with `A = 2`. -/
theorem norm_iteratedDeriv_two_lorentzian_le (t : ℝ) :
    ‖iteratedDeriv 2 lorentzian t‖ ≤ 2 / (1 + t ^ 2) := by
  rw [iteratedDeriv_two_lorentzian, Complex.norm_real, norm_eq_abs, abs_div,
    abs_of_pos (by positivity : 0 < (1 + t ^ 2) ^ 3), div_le_div_iff₀ (by positivity)
      (by positivity)]
  have h : |6 * t ^ 2 - 2| ≤ 2 * (1 + t ^ 2) ^ 2 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg t, sq_nonneg (t ^ 2 - 1)]
  calc |6 * t ^ 2 - 2| * (1 + t ^ 2) ≤ 2 * (1 + t ^ 2) ^ 2 * (1 + t ^ 2) := by gcongr
    _ = 2 * (1 + t ^ 2) ^ 3 := by ring

/-- The derivative of the Lorentzian is integrable, by the two bounds with `A = 2`. -/
example : Integrable (deriv lorentzian) :=
  contDiff_lorentzian.integrable_deriv_of_norm_le_div_one_add_sq norm_lorentzian_le
    norm_iteratedDeriv_two_lorentzian_le

/-- The Fourier transform of `(1 + t²)⁻¹` is `π exp (-2π |ξ|)`. -/
theorem fourier_lorentzian (ξ : ℝ) : 𝓕 lorentzian ξ = (π * exp (-(2 * π * |ξ|)) : ℝ) := by
  -- `(1 + t²)⁻¹` is `π` times the Poisson kernel of the upper half-plane at height `1`.
  have hl : lorentzian =
      (π : ℂ) • fun t : ℝ ↦ (upperHalfPlanePoissonKernel ((1 : ℝ) * Complex.I) t : ℂ) := by
    ext t
    have h := upperHalfPlanePoissonKernel_add_mul_I_eq 0 1 t
    rw [Complex.ofReal_zero, zero_add] at h
    rw [lorentzian_apply, Pi.smul_apply, h, smul_eq_mul, ← Complex.ofReal_mul]
    congr 1
    field_simp
    ring
  rw [hl, Real.fourier_const_smul, Pi.smul_apply, fourier_upperHalfPlanePoissonKernel_mul_I one_pos]
  simp

/-- The bound for `C²` functions, applied to `(1 + t²)⁻¹` with `A = 2`. At `ξ = 0` it reads
`π ≤ 2 (π + 1 / (4π))`. -/
example (ξ : ℝ) : (1 + ξ ^ 2) * (π * exp (-(2 * π * |ξ|))) ≤ (π + 1 / (4 * π)) * 2 := by
  have h := contDiff_lorentzian.one_add_sq_mul_norm_fourier_le_of_norm_le norm_lorentzian_le
    norm_iteratedDeriv_two_lorentzian_le ξ
  rwa [fourier_lorentzian, Complex.norm_real, norm_of_nonneg (by positivity)] at h

end TauCeti.Examples.FourierBoundedVariation
