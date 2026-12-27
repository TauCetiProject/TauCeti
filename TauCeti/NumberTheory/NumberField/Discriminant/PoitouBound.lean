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
import TauCeti.MeasureTheory.Integral.Cosh

/-!
# Poitou's test function and lower bound for discriminants

For `b > 0`, Poitou's test function is `F_b(x) = g(x / b) / cosh (x / 2)`, where `g` is the
Odlyzko kernel `TauCeti.odlyzkoKernel`. It is even, continuously differentiable, nonnegative,
equal to `1` at the origin and supported in `[-b, b]`. Because `g` is positive definite, the
transform `∫ F_b(x) exp ((s - 1/2) x) dx` has nonnegative real part throughout the closed
critical strip `0 ≤ Re s ≤ 1` (`TauCeti.re_integral_poitouTestFunction_mul_exp_nonneg`). In the
explicit formula for the discriminant of a number field the zero sum and the prime sum are
therefore nonnegative, and dropping them leaves Poitou's lower bound

`P(n, r₁, b) = r₁π/2 + n(γ + log 8π) - n I₁(b) - r₁ I₂(b) - 16b/π²`,

with `I₁(b) = ∫₀^∞ (1 - F_b(x)) / (2 sinh (x / 2)) dx` and
`I₂(b) = ∫₀^∞ (1 - F_b(x)) / (2 cosh (x / 2)) dx` (`TauCeti.poitouLowerBound`).

This file proves the analytic properties of `F_b` and of these integrals: integrability of both
archimedean integrands, the closed forms `-log (tanh (b / 4))` and `π - 2 arctan (exp (b / 2))`
of their tails beyond `b`, the value `16b / π²` of the pole term, and the monotonicity in the
degree of the normalized totally complex bound `P(n, 0, b) / n`.

## References

* A. M. Odlyzko, *Bounds for discriminants and related estimates for class numbers, regulators
  and zeros of zeta functions: a survey of recent results*, Sém. Théor. Nombres Bordeaux 2
  (1990), §2, (2.3)–(2.5); §1 attributes the unconditional form of the bound to Poitou.
-/

public section

open Filter MeasureTheory Set Real
open scoped Topology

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

/-- The pole integral: `∫₀^∞ F_b(x) cosh (x / 2) dx = 4b / π²` for `b ≥ 0`, so the pole term
`-4 ∫₀^∞ F_b(x) cosh (x / 2) dx` of the explicit formula equals `-16b / π²`. -/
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

-- The next four lemmas rescale the half-line integrals of `(sinh x)⁻¹` and `(cosh x)⁻¹` to the
-- archimedean kernels `(2 sinh (x / 2))⁻¹` and `(2 cosh (x / 2))⁻¹` of the explicit formula.
private theorem integrableOn_Ioi_inv_two_mul_sinh_half {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun x ↦ (2 * sinh (x / 2))⁻¹) (Ioi a) := by
  have h : IntegrableOn (fun y ↦ (2 * sinh y)⁻¹) (Ioi (a * 2⁻¹)) :=
    IntegrableOn.congr_fun ((integrableOn_Ioi_inv_sinh (by positivity)).const_mul 2⁻¹)
      (fun y _ ↦ (mul_inv 2 (sinh y)).symm) measurableSet_Ioi
  simpa only [div_eq_mul_inv] using
    (integrableOn_Ioi_comp_mul_right_iff _ a (by norm_num : (0 : ℝ) < 2⁻¹)).2 h

private theorem integral_Ioi_inv_two_mul_sinh_half {a : ℝ} (ha : 0 < a) :
    ∫ x in Ioi a, (2 * sinh (x / 2))⁻¹ = -log (tanh (a / 4)) := by
  have h := integral_comp_mul_right_Ioi (fun y ↦ (2 * sinh y)⁻¹) a (inv_pos.2 (two_pos (α := ℝ)))
  simp only [← div_eq_mul_inv, inv_inv, smul_eq_mul] at h
  rw [h, show (fun y ↦ (2 * sinh y)⁻¹) = fun y ↦ 2⁻¹ * (sinh y)⁻¹ from funext fun y ↦ mul_inv _ _,
    integral_const_mul, integral_Ioi_inv_sinh (half_pos ha), div_div]
  norm_num
  ring

private theorem integrableOn_Ioi_inv_two_mul_cosh_half (a : ℝ) :
    IntegrableOn (fun x ↦ (2 * cosh (x / 2))⁻¹) (Ioi a) := by
  have h : IntegrableOn (fun y ↦ (2 * cosh y)⁻¹) (Ioi (a * 2⁻¹)) :=
    IntegrableOn.congr_fun ((integrableOn_Ioi_inv_cosh _).const_mul 2⁻¹)
      (fun y _ ↦ (mul_inv 2 (cosh y)).symm) measurableSet_Ioi
  simpa only [div_eq_mul_inv] using
    (integrableOn_Ioi_comp_mul_right_iff _ a (by norm_num : (0 : ℝ) < 2⁻¹)).2 h

private theorem integral_Ioi_inv_two_mul_cosh_half (a : ℝ) :
    ∫ x in Ioi a, (2 * cosh (x / 2))⁻¹ = π - 2 * arctan (exp (a / 2)) := by
  have h := integral_comp_mul_right_Ioi (fun y ↦ (2 * cosh y)⁻¹) a (inv_pos.2 (two_pos (α := ℝ)))
  simp only [← div_eq_mul_inv, inv_inv, smul_eq_mul] at h
  rw [h, show (fun y ↦ (2 * cosh y)⁻¹) = fun y ↦ 2⁻¹ * (cosh y)⁻¹ from funext fun y ↦ mul_inv _ _,
    integral_const_mul, integral_Ioi_inv_cosh]
  ring

/-- On `[0, 1]`, `|1 - F_b(x)|` is at most a multiple of `x`, since `F_b` is `C¹` with
`F_b(0) = 1`. -/
private theorem exists_abs_one_sub_poitouTestFunction_le (b : ℝ) :
    ∃ K : NNReal, ∀ x ∈ Icc (0 : ℝ) 1, |1 - poitouTestFunction b x| ≤ K * x := by
  obtain ⟨K, hK⟩ := (contDiff_poitouTestFunction b).contDiffOn.exists_lipschitzOnWith
    one_ne_zero (convex_Icc (0 : ℝ) 1) isCompact_Icc
  refine ⟨K, fun x hx ↦ ?_⟩
  have h := hK.dist_le_mul 0 ⟨le_rfl, zero_le_one⟩ x hx
  rwa [poitouTestFunction_apply_zero, Real.dist_eq, Real.dist_eq, zero_sub, abs_neg,
    abs_of_nonneg hx.1] at h

/-- The integrand of `I₁(b) = ∫₀^∞ (1 - F_b(x)) / (2 sinh (x / 2)) dx` is integrable: the apparent
singularity at `0` is removable since `1 - F_b(x) = O(x)`, and the tail decays exponentially. -/
theorem integrableOn_one_sub_poitouTestFunction_div_sinh (b : ℝ) :
    IntegrableOn (fun x ↦ (1 - poitouTestFunction b x) / (2 * sinh (x / 2))) (Ioi 0) := by
  have hm : AEStronglyMeasurable
      (fun x ↦ (1 - poitouTestFunction b x) / (2 * sinh (x / 2))) :=
    (by fun_prop : Measurable fun x ↦ (1 - poitouTestFunction b x) / (2 * sinh (x / 2)))
      |>.aestronglyMeasurable
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, integrableOn_union]
  constructor
  · obtain ⟨K, hK⟩ := exists_abs_one_sub_poitouTestFunction_le b
    refine IntegrableOn.of_bound measure_Ioc_lt_top hm.restrict K ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hs : x ≤ 2 * sinh (x / 2) := by
      linarith [self_le_sinh_iff.2 (half_pos hx.1).le]
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (hx.1.trans_le hs), div_le_iff₀ (hx.1.trans_le hs)]
    calc _ ≤ K * x := hK x (Ioc_subset_Icc_self hx)
      _ ≤ K * (2 * sinh (x / 2)) := by gcongr
  · refine (integrableOn_Ioi_inv_two_mul_sinh_half one_pos).mono' hm.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hs : 0 < 2 * sinh (x / 2) := by
      have := sinh_pos_iff.2 (half_pos (zero_lt_one.trans hx))
      positivity
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hs, div_eq_mul_inv]
    refine mul_le_of_le_one_left (inv_pos.2 hs).le ?_
    rw [abs_le]
    constructor <;> linarith [poitouTestFunction_nonneg b x, poitouTestFunction_le_one b x]

/-- The integrand of `I₂(b) = ∫₀^∞ (1 - F_b(x)) / (2 cosh (x / 2)) dx` is integrable. -/
theorem integrableOn_one_sub_poitouTestFunction_div_cosh (b : ℝ) :
    IntegrableOn (fun x ↦ (1 - poitouTestFunction b x) / (2 * cosh (x / 2))) (Ioi 0) := by
  have hm : Measurable fun x ↦ (1 - poitouTestFunction b x) / (2 * cosh (x / 2)) := by fun_prop
  refine (integrableOn_Ioi_inv_two_mul_cosh_half 0).mono' hm.aestronglyMeasurable
    (.of_forall fun x ↦ ?_)
  have hc : 0 < 2 * cosh (x / 2) := by have := cosh_pos (x / 2); positivity
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hc, div_eq_mul_inv]
  refine mul_le_of_le_one_left (inv_pos.2 hc).le ?_
  rw [abs_le]
  constructor <;> linarith [poitouTestFunction_nonneg b x, poitouTestFunction_le_one b x]

/-- **Tail identity for `I₁`.** For `b > 0` the integral over `(b, ∞)`, where `F_b` vanishes,
is `-log (tanh (b / 4))`. -/
theorem integral_Ioi_one_sub_poitouTestFunction_div_sinh {b : ℝ} (hb : 0 < b) :
    ∫ x in Ioi 0, (1 - poitouTestFunction b x) / (2 * sinh (x / 2)) =
      (∫ x in 0..b, (1 - poitouTestFunction b x) / (2 * sinh (x / 2))) - log (tanh (b / 4)) := by
  have hi := integrableOn_one_sub_poitouTestFunction_div_sinh b
  rw [← Ioc_union_Ioi_eq_Ioi hb.le, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set (Ioi_subset_Ioi hb.le)),
    intervalIntegral.integral_of_le hb.le, sub_eq_add_neg,
    ← integral_Ioi_inv_two_mul_sinh_half hb]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  rw [(poitouTestFunction_eq_zero_iff hb.ne').2 (abs_le_abs_of_nonneg hb.le hx.out.le), sub_zero,
    one_div]

/-- **Tail identity for `I₂`.** For `b > 0` the integral over `(b, ∞)`, where `F_b` vanishes,
is `π - 2 arctan (exp (b / 2))`. -/
theorem integral_Ioi_one_sub_poitouTestFunction_div_cosh {b : ℝ} (hb : 0 < b) :
    ∫ x in Ioi 0, (1 - poitouTestFunction b x) / (2 * cosh (x / 2)) =
      (∫ x in 0..b, (1 - poitouTestFunction b x) / (2 * cosh (x / 2))) +
        (π - 2 * arctan (exp (b / 2))) := by
  have hi := integrableOn_one_sub_poitouTestFunction_div_cosh b
  rw [← Ioc_union_Ioi_eq_Ioi hb.le, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set (Ioi_subset_Ioi hb.le)),
    intervalIntegral.integral_of_le hb.le, ← integral_Ioi_inv_two_mul_cosh_half b]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  rw [(poitouTestFunction_eq_zero_iff hb.ne').2 (abs_le_abs_of_nonneg hb.le hx.out.le), sub_zero,
    one_div]

/-- Poitou's lower bound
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

/-- For `b ≥ 0`, Poitou's lower bound is the archimedean and pole part of the explicit formula
for `F_b`, with the pole term written as the integral `-4 ∫₀^∞ F_b(x) cosh (x / 2) dx`. -/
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

end TauCeti
