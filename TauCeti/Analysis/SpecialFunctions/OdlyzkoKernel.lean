/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.Analysis.PositiveDefinite.AddGroup
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.PositiveDefinite.Function.Convolution

/-!
# The Odlyzko kernel

The *Odlyzko kernel* is the even, compactly supported function

`g(x) = (1 - |x|) cos(π x) + sin(π |x|) / π` for `|x| ≤ 1`, and `g(x) = 0` for `|x| > 1`.

It is the classical kernel of the Weil–Odlyzko–Poitou explicit-formula method for lower bounds
on discriminants of number fields, where the test function is `F_b(x) = g(x / b) / cosh (x / 2)`.
This file records the properties of `g` that the method uses:

* `g = 2 (h ⋆ h)` for the half cosine arch `h(x) = cos (π x)` on `[-1/2, 1/2]`, zero elsewhere
  (`TauCeti.odlyzkoKernel_eq_two_mul_convolution`), so `g` is positive definite
  (`TauCeti.isPositiveDefiniteSub_odlyzkoKernel`);
* `g` is continuously differentiable, with `g'(x) = -π (1 - |x|) sin (π x)` on `[-1, 1]` and
  `g' = 0` outside (`TauCeti.hasDerivAt_odlyzkoKernel`, `TauCeti.contDiff_odlyzkoKernel`);
* `g(0) = 1`, `g` is even, strictly decreasing on `[0, 1]`, and its support is `(-1, 1)`, so
  `g ≥ 0` (`TauCeti.support_odlyzkoKernel`, `TauCeti.odlyzkoKernel_nonneg`);
* `∫₀^∞ g = 4 / π²` (`TauCeti.integral_Ioi_odlyzkoKernel`), which produces the pole term of the
  explicit formula.

## References

* A. M. Odlyzko, *Bounds for discriminants and related estimates for class numbers, regulators
  and zeros of zeta functions: a survey of recent results*, Sém. Théor. Nombres Bordeaux (2) 2
  (1990), 119–141, §2, (2.4)–(2.5).
-/

public section

open Real Set Function MeasureTheory ContinuousLinearMap
open scoped Convolution ENNReal

namespace TauCeti

/-! ### The kernel and its values -/

/-- The **Odlyzko kernel** `g(x) = (1 - |x|) cos (π x) + sin (π |x|) / π` on `[-1, 1]`, extended by
zero outside. -/
noncomputable def odlyzkoKernel (x : ℝ) : ℝ :=
  if |x| ≤ 1 then (1 - |x|) * cos (π * x) + sin (π * |x|) / π else 0

/-- The defining formula of the Odlyzko kernel on `[-1, 1]`. -/
theorem odlyzkoKernel_of_abs_le {x : ℝ} (hx : |x| ≤ 1) :
    odlyzkoKernel x = (1 - |x|) * cos (π * x) + sin (π * |x|) / π :=
  ite_eq_left hx

/-- The Odlyzko kernel vanishes for `|x| ≥ 1`; at `|x| = 1` both terms of the formula vanish. -/
theorem odlyzkoKernel_of_one_le_abs {x : ℝ} (hx : 1 ≤ |x|) : odlyzkoKernel x = 0 := by
  rcases hx.lt_or_eq with hx | hx
  · exact ite_eq_right hx.not_ge
  · rw [odlyzkoKernel_of_abs_le hx.ge, ← hx]
    simp

/-- The Odlyzko kernel is even. -/
@[simp]
theorem odlyzkoKernel_neg (x : ℝ) : odlyzkoKernel (-x) = odlyzkoKernel x := by
  simp [odlyzkoKernel]

@[simp]
theorem odlyzkoKernel_abs (x : ℝ) : odlyzkoKernel |x| = odlyzkoKernel x := by
  rcases abs_choice x with h | h <;> simp [h]

/-- The Odlyzko kernel is normalised by `g(0) = 1`. -/
@[simp]
theorem odlyzkoKernel_zero : odlyzkoKernel 0 = 1 := by
  simp [odlyzkoKernel]

/-- `g(1/2) = 1/π`: only the sine term contributes at `1/2`. -/
theorem odlyzkoKernel_one_half : odlyzkoKernel (1 / 2) = 1 / π := by
  rw [odlyzkoKernel_of_abs_le (by norm_num [abs_of_pos]), abs_of_pos (by norm_num),
    mul_one_div]
  simp

/-! ### Differentiability -/

/-- The profile `φ(y) = (1 - y) cos (π y) + sin (π y) / π`, truncated to zero for `y > 1`; the
kernel is `φ(|x|)`. -/
private noncomputable def profile (y : ℝ) : ℝ :=
  if y ≤ 1 then (1 - y) * cos (π * y) + sin (π * y) / π else 0

private theorem odlyzkoKernel_eq_profile_abs (x : ℝ) : odlyzkoKernel x = profile |x| := by
  have hcos : cos (π * x) = cos (π * |x|) := by
    rcases abs_choice x with h | h <;> simp [h]
  simp only [odlyzkoKernel, profile, hcos]

private theorem profile_of_one_le {y : ℝ} (hy : 1 ≤ y) : profile y = 0 := by
  rw [← abs_of_nonneg (zero_le_one.trans hy), ← odlyzkoKernel_eq_profile_abs]
  exact odlyzkoKernel_of_one_le_abs (hy.trans (le_abs_self y))

private theorem hasDerivAt_profile_aux (y : ℝ) :
    HasDerivAt (fun y => (1 - y) * cos (π * y) + sin (π * y) / π)
      (-(π * (1 - y) * sin (π * y))) y := by
  have h1 : HasDerivAt (fun y => π * y) π y := by
    simpa using (hasDerivAt_id y).const_mul π
  refine ((((hasDerivAt_id y).const_sub 1).mul h1.cos).add (h1.sin.div_const π)).congr_deriv ?_
  simp only [id]
  field_simp
  ring

private theorem hasDerivAt_profile (y : ℝ) :
    HasDerivAt profile (-(π * max (1 - y) 0 * sin (π * y))) y := by
  rcases lt_trichotomy y 1 with hy | rfl | hy
  · rw [max_eq_left (by linarith)]
    exact (hasDerivAt_profile_aux y).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iio_mem_nhds hy) fun z hz => ite_eq_left (le_of_lt hz))
  · have hl : HasDerivWithinAt profile 0 (Iic 1) 1 := by
      have := (hasDerivAt_profile_aux 1).hasDerivWithinAt (s := Iic 1)
      simp only [sub_self, mul_zero, zero_mul, neg_zero] at this
      exact this.congr (fun z hz => ite_eq_left hz) (ite_eq_left le_rfl)
    have hr : HasDerivWithinAt profile 0 (Ici 1) 1 :=
      (hasDerivWithinAt_const 1 (Ici 1) (0 : ℝ)).congr (fun z hz => profile_of_one_le hz)
        (profile_of_one_le le_rfl)
    have := hl.union hr
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at this
    simpa using this
  · rw [max_eq_right (by linarith)]
    simp only [mul_zero, zero_mul, neg_zero]
    exact (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds hy) fun z hz => ite_eq_right (not_le.2 hz))

/-- The derivative of the Odlyzko kernel: `g'(x) = -π (1 - |x|) sin (π x)` for `|x| ≤ 1` and
`g'(x) = 0` for `|x| ≥ 1`, written uniformly with `max (1 - |x|) 0`. -/
theorem hasDerivAt_odlyzkoKernel (x : ℝ) :
    HasDerivAt odlyzkoKernel (-(π * max (1 - |x|) 0 * sin (π * x))) x := by
  have hpos (x : ℝ) (hx : 0 ≤ x) : HasDerivWithinAt odlyzkoKernel
      (-(π * max (1 - |x|) 0 * sin (π * x))) (Ici 0) x := by
    rw [abs_of_nonneg hx]
    exact (hasDerivAt_profile x).hasDerivWithinAt.congr_of_mem
      (fun z hz => by rw [odlyzkoKernel_eq_profile_abs, abs_of_nonneg hz]) hx
  have hneg (x : ℝ) (hx : x ≤ 0) : HasDerivWithinAt odlyzkoKernel
      (-(π * max (1 - |x|) 0 * sin (π * x))) (Iic 0) x := by
    have := ((hasDerivAt_profile (-x)).scomp x (hasDerivAt_neg' x)).hasDerivWithinAt (s := Iic 0)
    rw [abs_of_nonpos hx]
    convert this.congr_of_mem (f₁ := odlyzkoKernel)
      (fun z hz => by rw [odlyzkoKernel_eq_profile_abs, abs_of_nonpos hz, comp_apply]) hx
      using 1
    simp [mul_neg, sin_neg]
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · exact (hneg x hx.le).hasDerivAt (Iic_mem_nhds hx)
  · have := (hneg 0 le_rfl).union (hpos 0 le_rfl)
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this
  · exact (hpos x hx.le).hasDerivAt (Ici_mem_nhds hx)

theorem deriv_odlyzkoKernel (x : ℝ) :
    deriv odlyzkoKernel x = -(π * max (1 - |x|) 0 * sin (π * x)) :=
  (hasDerivAt_odlyzkoKernel x).deriv

theorem differentiable_odlyzkoKernel : Differentiable ℝ odlyzkoKernel :=
  fun x => (hasDerivAt_odlyzkoKernel x).differentiableAt

/-- The Odlyzko kernel is continuously differentiable. -/
theorem contDiff_odlyzkoKernel : ContDiff ℝ 1 odlyzkoKernel := by
  rw [contDiff_one_iff_deriv]
  refine ⟨differentiable_odlyzkoKernel, ?_⟩
  rw [funext deriv_odlyzkoKernel]
  fun_prop

theorem continuous_odlyzkoKernel : Continuous odlyzkoKernel :=
  differentiable_odlyzkoKernel.continuous

/-! ### Sign and support -/

/-- The Odlyzko kernel is strictly decreasing on `[0, 1]`. -/
theorem strictAntiOn_odlyzkoKernel : StrictAntiOn odlyzkoKernel (Icc 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 1) continuous_odlyzkoKernel.continuousOn
    fun x hx => ?_
  rw [interior_Icc] at hx
  rw [deriv_odlyzkoKernel, abs_of_pos hx.1, max_eq_left (by linarith [hx.2])]
  have hsin : 0 < sin (π * x) :=
    sin_pos_of_pos_of_lt_pi (mul_pos pi_pos hx.1) (by nlinarith [pi_pos, hx.2])
  have h1 : 0 < 1 - x := by linarith [hx.2]
  have := pi_pos
  exact neg_neg_of_pos (by positivity)

/-- The Odlyzko kernel is positive on `(-1, 1)`. -/
theorem odlyzkoKernel_pos {x : ℝ} (hx : |x| < 1) : 0 < odlyzkoKernel x := by
  rw [← odlyzkoKernel_abs]
  calc 0 = odlyzkoKernel 1 := (odlyzkoKernel_of_one_le_abs (by simp)).symm
    _ < odlyzkoKernel |x| :=
      strictAntiOn_odlyzkoKernel ⟨abs_nonneg x, hx.le⟩ ⟨zero_le_one, le_rfl⟩ hx

/-- The Odlyzko kernel is nonnegative. -/
theorem odlyzkoKernel_nonneg (x : ℝ) : 0 ≤ odlyzkoKernel x := by
  rcases lt_or_ge |x| 1 with hx | hx
  · exact (odlyzkoKernel_pos hx).le
  · exact (odlyzkoKernel_of_one_le_abs hx).ge

theorem odlyzkoKernel_pos_iff {x : ℝ} : 0 < odlyzkoKernel x ↔ |x| < 1 :=
  ⟨fun h => not_le.1 fun hx => h.ne' (odlyzkoKernel_of_one_le_abs hx), odlyzkoKernel_pos⟩

theorem odlyzkoKernel_eq_zero_iff {x : ℝ} : odlyzkoKernel x = 0 ↔ 1 ≤ |x| := by
  rw [← not_lt, ← odlyzkoKernel_pos_iff, (odlyzkoKernel_nonneg x).lt_iff_ne', not_not]

/-- The Odlyzko kernel vanishes exactly outside `(-1, 1)`. -/
theorem support_odlyzkoKernel : support odlyzkoKernel = Ioo (-1) 1 := by
  ext x
  rw [mem_support, Ne, odlyzkoKernel_eq_zero_iff, not_le, mem_Ioo, ← abs_lt]

theorem tsupport_odlyzkoKernel : tsupport odlyzkoKernel = Icc (-1) 1 := by
  rw [tsupport, support_odlyzkoKernel, closure_Ioo (by norm_num)]

theorem hasCompactSupport_odlyzkoKernel : HasCompactSupport odlyzkoKernel := by
  rw [HasCompactSupport, tsupport_odlyzkoKernel]
  exact isCompact_Icc

theorem integrable_odlyzkoKernel : Integrable odlyzkoKernel :=
  continuous_odlyzkoKernel.integrable_of_hasCompactSupport hasCompactSupport_odlyzkoKernel

/-! ### The convolution square and positive definiteness -/

/-- The half cosine arch `h(x) = cos (π x)` on `[-1/2, 1/2]`, zero elsewhere. The Odlyzko kernel
is `2 (h ⋆ h)`. -/
noncomputable def odlyzkoKernelFactor : ℝ → ℝ :=
  (Icc (-(1 / 2)) (1 / 2)).indicator fun x => cos (π * x)

/-- The half cosine arch is `cos (π x)` on `[-1/2, 1/2]`. -/
theorem odlyzkoKernelFactor_of_abs_le {x : ℝ} (hx : |x| ≤ 1 / 2) :
    odlyzkoKernelFactor x = cos (π * x) :=
  indicator_of_mem (mem_Icc.2 (abs_le.1 hx)) _

/-- The half cosine arch vanishes for `|x| > 1/2`. -/
theorem odlyzkoKernelFactor_of_one_half_lt_abs {x : ℝ} (hx : 1 / 2 < |x|) :
    odlyzkoKernelFactor x = 0 :=
  indicator_of_notMem (fun h => hx.not_ge (abs_le.2 h)) _

/-- The half cosine arch is nonzero exactly on `(-1/2, 1/2)`; at `±1/2` the cosine vanishes. -/
theorem support_odlyzkoKernelFactor :
    support odlyzkoKernelFactor = Ioo (-(1 / 2)) (1 / 2) := by
  ext x
  rw [mem_support, mem_Ioo, ← abs_lt]
  rcases lt_or_ge (1 / 2) |x| with hx | hx
  · simpa [odlyzkoKernelFactor_of_one_half_lt_abs hx] using hx.le
  rw [odlyzkoKernelFactor_of_abs_le hx, ← cos_abs, abs_mul, abs_of_pos pi_pos]
  refine ⟨fun h => hx.lt_of_ne fun hx' => h ?_, fun h => (cos_pos_of_mem_Ioo ⟨?_, ?_⟩).ne'⟩
  · rw [hx', mul_one_div, cos_pi_div_two]
  · nlinarith [abs_nonneg x, pi_pos]
  · nlinarith [pi_pos]

theorem tsupport_odlyzkoKernelFactor :
    tsupport odlyzkoKernelFactor = Icc (-(1 / 2)) (1 / 2) := by
  rw [tsupport, support_odlyzkoKernelFactor, closure_Ioo (by norm_num)]

/-- The half cosine arch is even. -/
@[simp]
theorem odlyzkoKernelFactor_neg (x : ℝ) : odlyzkoKernelFactor (-x) = odlyzkoKernelFactor x := by
  simp only [odlyzkoKernelFactor, indicator_apply, mem_Icc, mul_neg, cos_neg]
  congr 1
  exact propext ⟨fun h => ⟨by linarith [h.2], by linarith [h.1]⟩,
    fun h => ⟨by linarith [h.2], by linarith [h.1]⟩⟩

/-- The half cosine arch is bounded with compact support, so it lies in every `Lᵖ`. -/
theorem memLp_odlyzkoKernelFactor (p : ℝ≥0∞) : MemLp odlyzkoKernelFactor p :=
  (memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).2 <|
    MemLp.of_bound (by fun_prop) 1 <| .of_forall fun x => by simpa using abs_cos_le_one _

/-- For `x ≥ 0`, the integrand of `h ⋆ h` at `x` is supported on `[x - 1/2, 1/2]`. -/
private theorem odlyzkoKernelFactor_mul_sub {x : ℝ} (hx : 0 ≤ x) (t : ℝ) :
    odlyzkoKernelFactor t * odlyzkoKernelFactor (x - t) =
      (Icc (x - 1 / 2) (1 / 2)).indicator (fun t => cos (π * t) * cos (π * (x - t))) t := by
  simp only [odlyzkoKernelFactor, indicator_apply, mem_Icc]
  split_ifs <;> grind

/-- The product-to-sum antiderivative computation behind `h ⋆ h`. -/
private theorem integral_cos_mul_cos_sub (x : ℝ) :
    ∫ t in (x - 1 / 2)..(1 / 2), cos (π * t) * cos (π * (x - t)) =
      ((1 - x) * cos (π * x) + sin (π * x) / π) / 2 := by
  have hderiv (t : ℝ) : HasDerivAt (fun t => t * cos (π * x) / 2 + sin (π * (2 * t - x)) / (4 * π))
      (cos (π * t) * cos (π * (x - t))) t := by
    have h1 : HasDerivAt (fun t => π * (2 * t - x)) (π * 2) t := by
      simpa using (((hasDerivAt_id t).const_mul 2).sub_const x).const_mul π
    refine ((((hasDerivAt_id t).mul_const (cos (π * x))).div_const 2).add
      (h1.sin.div_const (4 * π))).congr_deriv ?_
    have h := cos_add_cos (π * x) (π * (2 * t - x))
    rw [show (π * x + π * (2 * t - x)) / 2 = π * t by ring,
      show (π * x - π * (2 * t - x)) / 2 = π * (x - t) by ring] at h
    rw [show cos (π * (2 * t - x)) * (π * 2) / (4 * π) = cos (π * (2 * t - x)) / 2 by
      field_simp; ring]
    linear_combination h / 2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
    ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  rw [show π * (2 * (1 / 2) - x) = π - π * x by ring, sin_pi_sub,
    show π * (2 * (x - 1 / 2) - x) = π * x - π by ring, sin_sub_pi]
  field_simp
  ring

private theorem convolution_odlyzkoKernelFactor_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    (odlyzkoKernelFactor ⋆ odlyzkoKernelFactor) x = odlyzkoKernel x / 2 := by
  simp only [convolution_def, lsmul_apply, smul_eq_mul, odlyzkoKernelFactor_mul_sub hx]
  rw [integral_indicator measurableSet_Icc]
  rcases le_or_gt x 1 with hx1 | hx1
  · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
      integral_cos_mul_cos_sub, odlyzkoKernel_of_abs_le (by rwa [abs_of_nonneg hx]),
      abs_of_nonneg hx]
  · rw [Icc_eq_empty (by linarith), Measure.restrict_empty, integral_zero_measure,
      odlyzkoKernel_of_one_le_abs (by rw [abs_of_nonneg hx]; exact hx1.le), zero_div]

/-- The Odlyzko kernel is twice the convolution square of the half cosine arch
`odlyzkoKernelFactor`. -/
theorem odlyzkoKernel_eq_two_mul_convolution (x : ℝ) :
    odlyzkoKernel x = 2 * (odlyzkoKernelFactor ⋆ odlyzkoKernelFactor) x := by
  rcases le_total 0 x with hx | hx
  · rw [convolution_odlyzkoKernelFactor_of_nonneg hx]
    ring
  · rw [← neg_neg x, odlyzkoKernel_neg, convolution_neg_of_neg_eq (lsmul ℝ ℝ)
      (Filter.Eventually.of_forall odlyzkoKernelFactor_neg)
      (Filter.Eventually.of_forall odlyzkoKernelFactor_neg),
      convolution_odlyzkoKernelFactor_of_nonneg (neg_nonneg.2 hx)]
    ring

/-- The Odlyzko kernel is positive definite. -/
theorem isPositiveDefiniteSub_odlyzkoKernel :
    IsPositiveDefiniteSub fun x => (odlyzkoKernel x : ℂ) := by
  have h := (isPositiveDefiniteSub_convolution_comp_neg
    (memLp_odlyzkoKernelFactor 2)).real_smul zero_le_two
  rw [funext odlyzkoKernelFactor_neg] at h
  simpa [odlyzkoKernel_eq_two_mul_convolution, Complex.real_smul] using h

/-! ### The half-line integral -/

/-- The integral of the Odlyzko kernel over the positive half-line is `4 / π²`. -/
theorem integral_Ioi_odlyzkoKernel : ∫ x in Ioi 0, odlyzkoKernel x = 4 / π ^ 2 := by
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
      fun x hx => odlyzkoKernel_of_one_le_abs ?_, ← intervalIntegral.integral_of_le zero_le_one]
  swap
  · rw [mem_sdiff, mem_Ioi, mem_Ioc, not_and, not_le] at hx
    rw [abs_of_pos hx.1]
    exact (hx.2 hx.1).le
  have hderiv (x : ℝ) : HasDerivAt (fun x => (1 - x) * sin (π * x) / π - 2 * cos (π * x) / π ^ 2)
      ((1 - x) * cos (π * x) + sin (π * x) / π) x := by
    have h1 : HasDerivAt (fun y => π * y) π x := by
      simpa using (hasDerivAt_id x).const_mul π
    refine (((((hasDerivAt_id x).const_sub 1).mul h1.sin).div_const π).sub
      ((h1.cos.const_mul 2).div_const (π ^ 2))).congr_deriv ?_
    simp only [id]
    field_simp
    ring
  rw [intervalIntegral.integral_congr (g := fun x => (1 - x) * cos (π * x) + sin (π * x) / π)
      fun x hx => ?_, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x)
      ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  · simp only [sub_self, mul_one, sin_pi, mul_zero, zero_div, cos_pi, mul_neg, zero_sub, sub_zero,
      sin_zero, cos_zero, sub_neg_eq_add]
    field_simp
    ring
  · rw [uIcc_of_le zero_le_one] at hx
    rw [odlyzkoKernel_of_abs_le (by rw [abs_of_nonneg hx.1]; exact hx.2), abs_of_nonneg hx.1]

end TauCeti
