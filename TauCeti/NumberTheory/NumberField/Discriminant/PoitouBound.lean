/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Discriminant.OdlyzkoKernel
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.PositiveDefinite.Strip
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.MeasureTheory.Integral.Cosh
import TauCeti.MeasureTheory.Integral.Sinh

/-!
# Poitou's test function and lower bound for discriminants

For `b > 0`, Poitou's test function is `F_b(x) = g(x / b) / cosh (x / 2)`, where `g` is the
Odlyzko kernel `TauCeti.odlyzkoKernel`. It is even, continuously differentiable, nonnegative,
equal to `1` at the origin and supported in `[-b, b]`. In the explicit formula for the
discriminant of a number field, the zero sum has nonnegative real part because `g` is positive
definite: the transform `∫ F_b(x) exp ((s - 1/2) x) dx` has nonnegative real part throughout the
closed critical strip `0 ≤ Re s ≤ 1` (`TauCeti.re_integral_poitouTestFunction_mul_exp_nonneg`).
The prime sum is nonnegative because `F_b ≥ 0` (`TauCeti.poitouTestFunction_nonneg`). Dropping
both leaves Poitou's lower bound

`P(n, r₁, b) = r₁π/2 + n(γ + log 8π) - n I₁(b) - r₁ I₂(b) - 16b/π²`,

with `I₁(b) = ∫₀^∞ (1 - F_b(x)) / (2 sinh (x / 2)) dx` and
`I₂(b) = ∫₀^∞ (1 - F_b(x)) / (2 cosh (x / 2)) dx` (`TauCeti.poitouLowerBound`).

This file proves the analytic properties of `F_b` and of these integrals: integrability of both
archimedean integrands, the closed forms `-log (tanh (b / 4))` and `π - 2 arctan (exp (b / 2))`
of their tails beyond `b`, the value `16b / π²` of the pole term, and the monotonicity in the
degree of the normalized totally complex bound `P(n, 0, b) / n`. For `b > 0` this increase is
strict, and the limit is below `log (4π exp γ)` because `I₁(b) > log 2`. The global quadratic
bound on `1 - F_b(x)` controls the apparent singularity of the first integrand at zero.

## References

* A. M. Odlyzko, *Bounds for discriminants and related estimates for class numbers, regulators
  and zeros of zeta functions: a survey of recent results*, Sém. Théor. Nombres Bordeaux 2
  (1990), §2, (2.3)–(2.5); §1 attributes the unconditional form of the bound to Poitou.
-/

public section

open Filter MeasureTheory Set Real
open scoped Topology Asymptotics

namespace TauCeti

/-- Poitou's test function `F_b(x) = g(x / b) / cosh (x / 2)`, where `g` is the Odlyzko kernel.
For `b ≠ 0` it is supported in `[-|b|, |b|]`; division by `cosh (x / 2)` makes its bilateral
exponential transform nonnegative in real part on the whole closed critical strip. -/
noncomputable def poitouTestFunction (b x : ℝ) : ℝ := odlyzkoKernel (x / b) / cosh (x / 2)

/-- The defining formula of Poitou's test function. -/
theorem poitouTestFunction_def (b x : ℝ) :
    poitouTestFunction b x = odlyzkoKernel (x / b) / cosh (x / 2) :=
  (rfl)

/-- Normalization `F_b(0) = 1`, for every `b`. -/
@[simp]
theorem poitouTestFunction_apply_zero (b : ℝ) : poitouTestFunction b 0 = 1 := by
  simp [poitouTestFunction_def]

/-- Poitou's test function is even. -/
@[simp]
theorem poitouTestFunction_neg (b x : ℝ) : poitouTestFunction b (-x) = poitouTestFunction b x := by
  simp [poitouTestFunction_def, neg_div]

/-- Changing the sign of the dilation parameter leaves the test function unchanged. -/
@[simp]
theorem poitouTestFunction_neg_left (b x : ℝ) :
    poitouTestFunction (-b) x = poitouTestFunction b x := by
  simp [poitouTestFunction_def, div_neg]

/-- Taking the absolute value of the argument preserves the test function. -/
@[simp]
theorem poitouTestFunction_abs_right (b x : ℝ) :
    poitouTestFunction b |x| = poitouTestFunction b x := by
  rcases abs_choice x with h | h <;> simp [h]

/-- Only the absolute value of the dilation parameter matters. -/
@[simp]
theorem poitouTestFunction_abs_left (b x : ℝ) :
    poitouTestFunction |b| x = poitouTestFunction b x := by
  rcases abs_choice b with h | h <;> simp [h]

/-- Value at half the support radius. -/
@[simp]
theorem poitouTestFunction_half {b : ℝ} (hb : b ≠ 0) :
    poitouTestFunction b (b / 2) = 1 / (π * cosh (b / 4)) := by
  rw [poitouTestFunction_def, div_right_comm, div_self hb, one_div, odlyzkoKernel_inv_two,
    div_div, ← one_div π, div_div]
  norm_num

/-- Poitou's test function is nonnegative, so the prime-power terms of the explicit formula
are nonnegative. -/
theorem poitouTestFunction_nonneg (b x : ℝ) : 0 ≤ poitouTestFunction b x :=
  div_nonneg (odlyzkoKernel_nonneg _) (cosh_pos _).le

/-- Poitou's test function is bounded by its value `1` at the origin. -/
theorem poitouTestFunction_le_one (b x : ℝ) : poitouTestFunction b x ≤ 1 :=
  div_le_one_of_le₀ ((odlyzkoKernel_le_one _).trans (one_le_cosh _)) (cosh_pos _).le

/-- For `b ≠ 0`, `F_b` is positive exactly on the open interval `(-|b|, |b|)`. -/
@[simp]
theorem poitouTestFunction_pos_iff {b x : ℝ} (hb : b ≠ 0) :
    0 < poitouTestFunction b x ↔ |x| < |b| := by
  rw [poitouTestFunction_def, div_pos_iff_of_pos_right (cosh_pos _), odlyzkoKernel_pos_iff,
    abs_div, div_lt_one (abs_pos.mpr hb)]

/-- For `b ≠ 0`, `F_b` vanishes exactly outside `(-|b|, |b|)`. -/
@[simp]
theorem poitouTestFunction_eq_zero_iff {b x : ℝ} (hb : b ≠ 0) :
    poitouTestFunction b x = 0 ↔ |b| ≤ |x| := by
  rw [← not_lt, ← poitouTestFunction_pos_iff hb, not_lt]
  exact ⟨fun h ↦ h.le, fun h ↦ h.antisymm (poitouTestFunction_nonneg b x)⟩

/-- The support of `F_b` for `b ≠ 0`. -/
theorem support_poitouTestFunction {b : ℝ} (hb : b ≠ 0) :
    Function.support (poitouTestFunction b) = Ioo (-|b|) |b| := by
  ext x
  simp [Function.mem_support, hb, abs_lt]

/-- The topological support of `F_b` for `b ≠ 0` includes the two endpoints. -/
theorem tsupport_poitouTestFunction {b : ℝ} (hb : b ≠ 0) :
    tsupport (poitouTestFunction b) = Icc (-|b|) |b| := by
  have := abs_pos.mpr hb
  rw [tsupport, support_poitouTestFunction hb, closure_Ioo (by linarith)]

/-- For `b ≠ 0`, `F_b` has compact support, so the prime sum of the explicit formula is
finite. -/
theorem hasCompactSupport_poitouTestFunction {b : ℝ} (hb : b ≠ 0) :
    HasCompactSupport (poitouTestFunction b) := by
  rw [HasCompactSupport, tsupport_poitouTestFunction hb]
  exact isCompact_Icc

/-- Poitou's test function is continuously differentiable. -/
@[fun_prop]
theorem contDiff_poitouTestFunction (b : ℝ) : ContDiff ℝ 1 (poitouTestFunction b) := by
  have h : ContDiff ℝ 1 fun x ↦ odlyzkoKernel (x / b) :=
    contDiff_odlyzkoKernel.comp (contDiff_id.div_const b)
  exact h.div (by fun_prop) fun x ↦ (cosh_pos _).ne'

/-- Poitou's test function is continuous. -/
@[fun_prop]
theorem continuous_poitouTestFunction (b : ℝ) : Continuous (poitouTestFunction b) :=
  (contDiff_poitouTestFunction b).continuous

/-- For `b ≠ 0`, the bilateral exponential transform of `F_b` converges at every `z : ℂ`. -/
theorem integrable_poitouTestFunction_mul_exp {b : ℝ} (hb : b ≠ 0) (z : ℂ) :
    Integrable fun x : ℝ ↦ (poitouTestFunction b x : ℂ) * Complex.exp (z * x) := by
  refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
  exact ((hasCompactSupport_poitouTestFunction hb).comp_left Complex.ofReal_zero).mul_right

/-- **Positivity of the transform of `F_b` on the closed critical strip.** The transform
`Φ_b(s) = ∫ F_b(x) exp ((s - 1/2) x) dx` has nonnegative real part for `0 ≤ Re s ≤ 1`. This is
the sign that lets the zero sum of the explicit formula be dropped, whether or not the zeros lie
on the central line. -/
theorem re_integral_poitouTestFunction_mul_exp_nonneg (b : ℝ) {s : ℂ}
    (hs : s.re ∈ Icc (0 : ℝ) 1) :
    0 ≤ (∫ x : ℝ, (poitouTestFunction b x : ℂ) * Complex.exp ((s - 1 / 2) * x)).re := by
  have hp : IsPositiveDefiniteSub fun x : ℝ ↦ (odlyzkoKernel (b⁻¹ • x) : ℂ) :=
    isPositiveDefiniteSub_odlyzkoKernel.comp_smul b⁻¹
  have h := hp.re_integral_div_cosh_mul_exp_nonneg_of_re_mem_Icc (by fun_prop) hs
  simpa [poitouTestFunction_def, smul_eq_mul, inv_mul_eq_div] using h

/-- The pole integral: `∫₀^∞ F_b(x) cosh (x / 2) dx = 4b / π²` for `b > 0`, so the pole term
`-4 ∫₀^∞ F_b(x) cosh (x / 2) dx` of the explicit formula equals `-16b / π²`. At `b = 0` the
integrand is the constant `1`, so the integral diverges, and the identity `0 = 0` holds only by the
convention that a non-integrable function has integral `0`. -/
theorem integral_Ioi_poitouTestFunction_mul_cosh {b : ℝ} (hb : 0 ≤ b) :
    ∫ x in Ioi 0, poitouTestFunction b x * cosh (x / 2) = 4 * b / π ^ 2 := by
  -- At `b = 0` the integrand is the constant `1`, which is not integrable on `(0, ∞)`.
  rcases hb.eq_or_lt with rfl | hb
  · simp [poitouTestFunction_def, inv_mul_cancel₀ (cosh_pos _).ne', measureReal_def]
  have h (x : ℝ) : poitouTestFunction b x * cosh (x / 2) = odlyzkoKernel (x * b⁻¹) := by
    rw [poitouTestFunction_def, div_mul_cancel₀ _ (cosh_pos _).ne', div_eq_mul_inv]
  simp_rw [h]
  rw [integral_comp_mul_right_Ioi _ _ (inv_pos.mpr hb), zero_mul, integral_Ioi_odlyzkoKernel,
    inv_inv, smul_eq_mul]
  ring

/-- Poitou's test function is `C^n` for every `n` on `[0, b]`, including both endpoints when
`b > 0`. The interval is a singleton when `b = 0` and empty when `b < 0`. -/
theorem contDiffOn_poitouTestFunction_Icc (b : ℝ) {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (poitouTestFunction b) (Icc 0 b) := by
  let f (x : ℝ) := ((1 - x / b) * cos (π * (x / b)) + sin (π * (x / b)) / π) /
    cosh (x / 2)
  have hf : ContDiff ℝ n f := by
    unfold f
    exact ContDiff.div (by fun_prop) (by fun_prop) (fun _ ↦ (cosh_pos _).ne')
  refine hf.contDiffOn.congr fun x hx ↦ ?_
  have hb := hx.1.trans hx.2
  have hu := div_le_one_of_le₀ hx.2 hb
  rw [poitouTestFunction_def, odlyzkoKernel_of_mem_Icc ⟨div_nonneg hx.1 hb, hu⟩]

/-- A global quadratic bound for the numerator in the archimedean integrals. -/
theorem one_sub_poitouTestFunction_le (b x : ℝ) :
    1 - poitouTestFunction b x ≤ (π ^ 2 / (2 * b ^ 2) + 1 / 4) * x ^ 2 := by
  have ht : tanh (x / 2) ^ 2 ≤ (x / 2) ^ 2 := by
    rw [sq_le_sq]
    simpa using abs_tanh_sub_tanh_le (x / 2) 0
  have hc : 1 - tanh (x / 2) ^ 2 ≤ 1 / cosh (x / 2) := by
    rw [one_sub_tanh_sq]
    exact one_div_le_one_div_of_le (cosh_pos _) (le_self_pow₀ (one_le_cosh _) (by decide))
  have hg := odlyzkoKernel_le_one (x / b)
  rw [poitouTestFunction_def]
  calc
    _ ≤ 1 - odlyzkoKernel (x / b) + tanh (x / 2) ^ 2 := by
      rw [div_eq_mul_one_div]
      nlinarith [mul_le_mul_of_nonneg_left hc (odlyzkoKernel_nonneg (x / b)),
        mul_le_mul_of_nonneg_right hg (sq_nonneg (tanh (x / 2)))]
    _ ≤ π ^ 2 * (x / b) ^ 2 / 2 + (x / 2) ^ 2 :=
      add_le_add (one_sub_odlyzkoKernel_le _) ht
    _ = _ := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring

/-- The quadratic contact condition at zero in the discriminant explicit formula. -/
theorem isBigO_one_sub_poitouTestFunction (b : ℝ) :
    (fun x ↦ 1 - poitouTestFunction b x) =O[𝓝 0] (fun x ↦ x ^ 2) := by
  refine Asymptotics.IsBigO.of_bound (π ^ 2 / (2 * b ^ 2) + 1 / 4) (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sub_nonneg.mpr (poitouTestFunction_le_one b x)),
    Real.norm_of_nonneg (sq_nonneg x)]
  exact one_sub_poitouTestFunction_le b x

/-- The first archimedean integrand is at most linear as it approaches zero. -/
theorem one_sub_poitouTestFunction_div_sinh_le (b : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    (1 - poitouTestFunction b x) / (2 * sinh (x / 2)) ≤ (π ^ 2 / (2 * b ^ 2) + 1 / 4) * x := by
  have h : x ≤ 2 * sinh (x / 2) := by
    linarith [self_le_sinh_iff.mpr (div_nonneg hx zero_le_two)]
  refine div_le_of_le_mul₀ (hx.trans h) (by positivity) ?_
  refine (one_sub_poitouTestFunction_le b x).trans ?_
  rw [sq x, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left h (by positivity)

/-- `(1 - F_b(x)) / k` is dominated by `k⁻¹` when `k ≥ 0`. -/
private theorem norm_one_sub_poitouTestFunction_div_le (b x : ℝ) {k : ℝ} (hk : 0 ≤ k) :
    ‖(1 - poitouTestFunction b x) / k‖ ≤ k⁻¹ := by
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg hk, div_eq_mul_inv]
  exact mul_le_of_le_one_left (inv_nonneg.2 hk) (abs_sub_le_of_nonneg_of_le zero_le_one le_rfl
    (poitouTestFunction_nonneg b x) (poitouTestFunction_le_one b x))

/-- The integrand of `I₁(b) = ∫₀^∞ (1 - F_b(x)) / (2 sinh (x / 2)) dx` is integrable: the apparent
singularity at `0` is removable since `1 - F_b(x) = O(x²)`, and the tail decays exponentially. -/
theorem integrableOn_one_sub_poitouTestFunction_div_sinh (b : ℝ) :
    IntegrableOn (fun x ↦ (1 - poitouTestFunction b x) / (2 * sinh (x / 2))) (Ioi 0) := by
  have hm : AEStronglyMeasurable
      (fun x ↦ (1 - poitouTestFunction b x) / (2 * sinh (x / 2))) :=
    (by fun_prop : Measurable fun x ↦ (1 - poitouTestFunction b x) / (2 * sinh (x / 2)))
      |>.aestronglyMeasurable
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, integrableOn_union]
  constructor
  · have h : Continuous (fun x : ℝ ↦ (π ^ 2 / (2 * b ^ 2) + 1 / 4) * x) := by fun_prop
    refine h.integrableOn_Ioc.mono' hm.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [Real.norm_of_nonneg (div_nonneg (sub_nonneg.mpr (poitouTestFunction_le_one b x))
      (mul_nonneg zero_le_two (sinh_nonneg_iff.mpr (half_pos hx.1).le)))]
    exact one_sub_poitouTestFunction_div_sinh_le b hx.1.le
  · refine (integrableOn_Ioi_inv_two_mul_sinh_half one_pos).mono' hm.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have := sinh_pos_iff.2 (half_pos (zero_lt_one.trans hx))
    exact norm_one_sub_poitouTestFunction_div_le b x (by positivity)

/-- The integrand of `I₂(b) = ∫₀^∞ (1 - F_b(x)) / (2 cosh (x / 2)) dx` is integrable. -/
theorem integrableOn_one_sub_poitouTestFunction_div_cosh (b : ℝ) :
    IntegrableOn (fun x ↦ (1 - poitouTestFunction b x) / (2 * cosh (x / 2))) (Ioi 0) := by
  have hm : Measurable fun x ↦ (1 - poitouTestFunction b x) / (2 * cosh (x / 2)) := by fun_prop
  refine integrable_inv_two_mul_cosh_half.integrableOn.mono' hm.aestronglyMeasurable
    (.of_forall fun x ↦ ?_)
  have := cosh_pos (x / 2)
  exact norm_one_sub_poitouTestFunction_div_le b x (by positivity)

/-- Beyond the support radius the numerator is identically one. -/
private theorem integral_Ioi_poitou_tail {b : ℝ} (hb : 0 < b) (k : ℝ → ℝ) :
    ∫ x in Ioi b, (1 - poitouTestFunction b x) / k x = ∫ x in Ioi b, (k x)⁻¹ := by
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  rw [(poitouTestFunction_eq_zero_iff hb.ne').2 (abs_le_abs_of_nonneg hb.le hx.out.le), sub_zero,
    one_div]

/-- Outside the cutoff the first archimedean integral has a logarithmic tail. -/
theorem integral_Ioi_one_sub_poitouTestFunction_div_sinh_tail {b : ℝ} (hb : 0 < b) :
    (∫ x in Ioi b, (1 - poitouTestFunction b x) / (2 * sinh (x / 2))) =
      -log (tanh (b / 4)) := by
  rw [integral_Ioi_poitou_tail hb (fun x ↦ 2 * sinh (x / 2)), integral_Ioi_inv_two_mul_sinh_half hb]

/-- Outside the cutoff the real-place integral has an arctangent tail. -/
theorem integral_Ioi_one_sub_poitouTestFunction_div_cosh_tail {b : ℝ} (hb : 0 < b) :
    (∫ x in Ioi b, (1 - poitouTestFunction b x) / (2 * cosh (x / 2))) =
      π - 2 * arctan (exp (b / 2)) := by
  rw [integral_Ioi_poitou_tail hb (fun x ↦ 2 * cosh (x / 2)), integral_Ioi_inv_two_mul_cosh_half]

/-- **Tail identity for `I₁`.** For `b > 0` the integral over `(b, ∞)`, where `F_b` vanishes,
is `-log (tanh (b / 4))`. -/
theorem integral_Ioi_one_sub_poitouTestFunction_div_sinh {b : ℝ} (hb : 0 < b) :
    ∫ x in Ioi 0, (1 - poitouTestFunction b x) / (2 * sinh (x / 2)) =
      (∫ x in 0..b, (1 - poitouTestFunction b x) / (2 * sinh (x / 2))) - log (tanh (b / 4)) := by
  have hi := integrableOn_one_sub_poitouTestFunction_div_sinh b
  rw [← intervalIntegral.integral_interval_add_Ioi hi (hi.mono_set (Ioi_subset_Ioi hb.le)),
    integral_Ioi_one_sub_poitouTestFunction_div_sinh_tail hb, sub_eq_add_neg]

/-- **Tail identity for `I₂`.** For `b > 0` the integral over `(b, ∞)`, where `F_b` vanishes,
is `π - 2 arctan (exp (b / 2))`. -/
theorem integral_Ioi_one_sub_poitouTestFunction_div_cosh {b : ℝ} (hb : 0 < b) :
    ∫ x in Ioi 0, (1 - poitouTestFunction b x) / (2 * cosh (x / 2)) =
      (∫ x in 0..b, (1 - poitouTestFunction b x) / (2 * cosh (x / 2))) +
        (π - 2 * arctan (exp (b / 2))) := by
  have hi := integrableOn_one_sub_poitouTestFunction_div_cosh b
  rw [← intervalIntegral.integral_interval_add_Ioi hi (hi.mono_set (Ioi_subset_Ioi hb.le)),
    integral_Ioi_one_sub_poitouTestFunction_div_cosh_tail hb]

/-- For `b ≠ 0`, the first archimedean integral satisfies `I₁(b) > log 2`. Replacing `F_b(x)`
by its pointwise upper bound `1 / cosh (x / 2)` gives an integral of exactly `log 2`. -/
theorem log_two_lt_integral_Ioi_one_sub_poitouTestFunction_div_sinh {b : ℝ} (hb : b ≠ 0) :
    log 2 < ∫ x in Ioi 0, (1 - poitouTestFunction b x) / (2 * sinh (x / 2)) := by
  let f (c x : ℝ) := (1 - poitouTestFunction c x) / (2 * sinh (x / 2))
  -- At parameter zero, totalized division evaluates the kernel at its center everywhere.
  have h₀ : ∫ x in Ioi 0, f 0 x = log 2 := by
    let g (x : ℝ) := (1 - (cosh x)⁻¹) / sinh x
    have heq (x : ℝ) : f 0 x = g (x * 2⁻¹) / 2 := by
      simp only [f, g, poitouTestFunction_def, div_zero, odlyzkoKernel_zero, one_div]
      rw [div_div, ← div_eq_mul_inv, mul_comm (sinh _)]
    simp_rw [heq]
    rw [integral_div, ← inv_mul_eq_div, ← smul_eq_mul,
      integral_comp_mul_right_Ioi' g 0 (by norm_num : 0 < (2 : ℝ)⁻¹), zero_mul]
    simpa [one_add_one_eq_two] using integral_Ioi_one_sub_inv_cosh_div_sinh 0
  have hi (c : ℝ) : IntegrableOn (f c) (Ioi 0) :=
    integrableOn_one_sub_poitouTestFunction_div_sinh c
  have hp : 0 < ∫ x in Ioi 0, f b x - f 0 x := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ ((hi b).sub (hi 0))).mpr ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hs := sinh_pos_iff.mpr (half_pos hx)
      simp only [Pi.zero_apply, Pi.sub_apply, f, poitouTestFunction_def, div_zero,
        odlyzkoKernel_zero, sub_nonneg]
      gcongr
      exact odlyzkoKernel_le_one _
    · refine lt_of_lt_of_le (by simp : 0 < volume (Ioi |b|)) (measure_mono fun x hx ↦ ?_)
      have hx₀ := (abs_pos.mpr hb).trans hx
      refine ⟨?_, hx₀⟩
      rw [Function.mem_support, Pi.sub_apply, sub_ne_zero]
      unfold f
      rw [(poitouTestFunction_eq_zero_iff hb).mpr (hx.le.trans (le_abs_self _)),
        poitouTestFunction_def, div_zero, odlyzkoKernel_zero]
      exact ne_of_gt (div_lt_div_of_pos_right (sub_lt_sub_left (by positivity) _) (by positivity))
  rw [integral_sub (hi b) (hi 0), sub_pos, h₀] at hp
  exact hp

/-- Poitou's expression at real parameter `b`. For `b > 0` it gives the lower bound
`P(n, r₁, b) = r₁π/2 + n(γ + log 8π) - n I₁(b) - r₁ I₂(b) - 16b/π²`: the right side of the
explicit formula for a number field of degree `n` with `r₁` real places, tested against `F_b`,
after the zero and prime contributions are dropped. -/
noncomputable def poitouLowerBound (n r₁ : ℕ) (b : ℝ) : ℝ :=
  r₁ * π / 2 + n * (eulerMascheroniConstant + log (8 * π))
    - n * (∫ x in Ioi 0, (1 - poitouTestFunction b x) / (2 * sinh (x / 2)))
    - r₁ * (∫ x in Ioi 0, (1 - poitouTestFunction b x) / (2 * cosh (x / 2)))
    - 16 * b / π ^ 2

/-- The defining formula of Poitou's lower bound. -/
theorem poitouLowerBound_def (n r₁ : ℕ) (b : ℝ) :
    poitouLowerBound n r₁ b =
      r₁ * π / 2 + n * (eulerMascheroniConstant + log (8 * π))
        - n * (∫ x in Ioi 0, (1 - poitouTestFunction b x) / (2 * sinh (x / 2)))
        - r₁ * (∫ x in Ioi 0, (1 - poitouTestFunction b x) / (2 * cosh (x / 2)))
        - 16 * b / π ^ 2 :=
  (rfl)

/-- For `b > 0`, Poitou's lower bound is the archimedean and pole part of the explicit formula
for `F_b`, with the pole term written as the integral `-4 ∫₀^∞ F_b(x) cosh (x / 2) dx`. The
statement also holds at `b = 0`, but only because the divergent integral `∫₀^∞ 1 dx` is given the
value `0` by the convention for non-integrable functions. -/
theorem poitouLowerBound_eq_sub_integral_mul_cosh (n r₁ : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    poitouLowerBound n r₁ b =
      r₁ * π / 2 + n * (eulerMascheroniConstant + log (8 * π))
        - n * (∫ x in Ioi 0, (1 - poitouTestFunction b x) / (2 * sinh (x / 2)))
        - r₁ * (∫ x in Ioi 0, (1 - poitouTestFunction b x) / (2 * cosh (x / 2)))
        - 4 * ∫ x in Ioi 0, poitouTestFunction b x * cosh (x / 2) := by
  rw [poitouLowerBound_def, integral_Ioi_poitouTestFunction_mul_cosh hb]
  ring

/-- For totally complex signature, the bound normalized by the degree: only the pole term
depends on `n`. -/
theorem poitouLowerBound_zero_div {n : ℕ} (hn : n ≠ 0) (b : ℝ) :
    poitouLowerBound n 0 b / n =
      eulerMascheroniConstant + log (8 * π)
        - (∫ x in Ioi 0, (1 - poitouTestFunction b x) / (2 * sinh (x / 2)))
        - 16 * b / π ^ 2 / n := by
  have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [poitouLowerBound_def]
  field_simp
  ring

/-- For totally complex signature and `b ≥ 0`, the normalized bound `P(n, 0, b) / n` is
nondecreasing in the degree `n ≥ 1`, which carries a root-discriminant threshold from one degree
to all larger ones. -/
theorem poitouLowerBound_zero_div_le_div {b : ℝ} (hb : 0 ≤ b) {n m : ℕ} (hn : 0 < n)
    (hnm : n ≤ m) : poitouLowerBound n 0 b / n ≤ poitouLowerBound m 0 b / m := by
  rw [poitouLowerBound_zero_div hn.ne', poitouLowerBound_zero_div (hn.trans_le hnm).ne']
  gcongr

/-- At fixed positive radius the normalized totally complex bound strictly increases
with positive degree. -/
theorem strictMonoOn_poitouLowerBound_zero_div {b : ℝ} (hb : 0 < b) :
    StrictMonoOn (fun n : ℕ ↦ poitouLowerBound n 0 b / n) (Ioi 0) := by
  intro n hn m hm hnm
  dsimp only
  rw [mem_Ioi] at hn hm
  rw [poitouLowerBound_zero_div hn.ne', poitouLowerBound_zero_div hm.ne']
  exact sub_lt_sub_left (div_lt_div_of_pos_left (by positivity) (by exact_mod_cast hn)
    (by exact_mod_cast hnm)) _

/-- For totally complex signature, `P(n, 0, b) / n → γ + log 8π - I₁(b)` as `n → ∞`. -/
theorem tendsto_poitouLowerBound_zero_div (b : ℝ) :
    Tendsto (fun n : ℕ ↦ poitouLowerBound n 0 b / n) atTop
      (𝓝 (eulerMascheroniConstant + log (8 * π)
        - ∫ x in Ioi 0, (1 - poitouTestFunction b x) / (2 * sinh (x / 2)))) := by
  have h := (tendsto_const_div_atTop_nhds_zero_nat (16 * b / π ^ 2)).const_sub
    (eulerMascheroniConstant + log (8 * π)
      - ∫ x in Ioi 0, (1 - poitouTestFunction b x) / (2 * sinh (x / 2)))
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  rw [poitouLowerBound_zero_div hn]

/-- For `b ≠ 0`, the limit `γ + log (8π) - I₁(b)` of `P(n, 0, b) / n` as `n → ∞` is strictly
below `log (4π exp γ)`, the logarithm of the unconditional asymptotic root discriminant
bound for totally complex fields. -/
theorem eulerMascheroniConstant_add_log_sub_integral_lt_log {b : ℝ} (hb : b ≠ 0) :
    eulerMascheroniConstant + log (8 * π) -
      (∫ x in Ioi (0 : ℝ), (1 - poitouTestFunction b x) / (2 * sinh (x / 2))) <
      log (4 * π * exp eulerMascheroniConstant) := by
  rw [log_mul (show 4 * π ≠ 0 by positivity) (by positivity), log_exp,
    show 8 * π = 2 * (4 * π) by ring, log_mul (by norm_num) (by positivity)]
  linarith [log_two_lt_integral_Ioi_one_sub_poitouTestFunction_div_sinh hb]

end TauCeti
