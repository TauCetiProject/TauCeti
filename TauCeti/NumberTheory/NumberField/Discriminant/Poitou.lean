/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.NumberTheory.NumberField.Discriminant.OdlyzkoKernel
public import TauCeti.MeasureTheory.Integral.Cosh
public import TauCeti.MeasureTheory.Integral.Hyperbolic
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import TauCeti.Analysis.PositiveDefinite.Strip
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Poitou's test function for discriminant bounds

`poitouTestFunction b x` divides the dilated Odlyzko kernel by the hyperbolic cosine.
Its transform has nonnegative real part on the entire critical strip. For positive radius
the test function has compact support. Its quadratic departure from one controls the
apparent singularity of the first archimedean integral at zero. We evaluate both tails
and the pole integral exactly.

`poitouLowerBound n r₁ b` consists of the terms left in the explicit formula after dropping
the prime and zero sums. In the totally complex case (`r₁ = 0`), we normalize by dividing
by the degree `n`. For fixed `b > 0`, the quotient increases strictly with positive degree
and tends to a limit below `log (4π exp γ)`. The number-field inequality
`poitouLowerBound n r₁ b ≤ log |d_K|` remains to be proved.

See A. M. Odlyzko, *Bounds for discriminants and related estimates for class numbers,
regulators and zeros of zeta functions*, §§1–2, pp. 121–123, especially (2.3)–(2.5).
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped Topology Asymptotics

namespace TauCeti

/-- Poitou's test function of radius `b`, in the normalization with `F(0) = 1`. -/
def poitouTestFunction (b x : ℝ) : ℝ := odlyzkoKernel (x / b) / cosh (x / 2)

/-- The dilation and hyperbolic weight defining Poitou's test function. -/
theorem poitouTestFunction_def (b x : ℝ) :
    poitouTestFunction b x = odlyzkoKernel (x / b) / cosh (x / 2) := (rfl)

/-- Normalization of the discriminant term. -/
@[simp]
theorem poitouTestFunction_zero (b : ℝ) : poitouTestFunction b 0 = 1 := by
  simp [poitouTestFunction_def]

/-- Poitou's test function is even. -/
@[simp]
theorem poitouTestFunction_neg_right (b x : ℝ) :
    poitouTestFunction b (-x) = poitouTestFunction b x := by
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

/-- The sign needed for each prime-power term in the explicit formula. -/
theorem poitouTestFunction_nonneg (b x : ℝ) : 0 ≤ poitouTestFunction b x := by
  rw [poitouTestFunction_def]
  exact div_nonneg (odlyzkoKernel_nonneg _) (cosh_pos _).le

/-- The test function is bounded above by its value at zero. -/
theorem poitouTestFunction_le_one (b x : ℝ) : poitouTestFunction b x ≤ 1 := by
  rw [poitouTestFunction_def, div_le_one (cosh_pos _)]
  exact (odlyzkoKernel_le_one _).trans (one_le_cosh _)

/-- Continuous differentiability, including at the endpoints of the support. -/
@[fun_prop]
theorem contDiff_poitouTestFunction (b : ℝ) : ContDiff ℝ 1 (poitouTestFunction b) := by
  rw [funext (poitouTestFunction_def b)]
  exact (contDiff_odlyzkoKernel.comp (by fun_prop)).div (by fun_prop) (fun _ ↦ (cosh_pos _).ne')

/-- Continuity of Poitou's test function. -/
@[fun_prop]
theorem continuous_poitouTestFunction (b : ℝ) : Continuous (poitouTestFunction b) :=
  (contDiff_poitouTestFunction b).continuous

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

/-- Nonnegative real part of the transform on the closed critical strip. At parameter
zero this includes the convention that a nonintegrable integrand has integral zero. -/
theorem re_integral_poitouTestFunction_mul_exp_nonneg (b : ℝ) {s : ℂ}
    (hs : s.re ∈ Icc (0 : ℝ) 1) :
    0 ≤ (∫ x : ℝ, (poitouTestFunction b x : ℂ) * Complex.exp ((s - 1 / 2) * x)).re := by
  have hp := isPositiveDefiniteSub_odlyzkoKernel.comp_smul b⁻¹
  simpa only [poitouTestFunction_def, Complex.ofReal_div, smul_eq_mul, inv_mul_eq_div] using
    hp.re_integral_div_cosh_mul_exp_nonneg_of_re_mem_Icc (by fun_prop) hs

variable {b : ℝ}

/-- Exact cutoff, including the two endpoints. -/
@[simp]
theorem poitouTestFunction_eq_zero_iff (hb : 0 < b) {x : ℝ} :
    poitouTestFunction b x = 0 ↔ b ≤ |x| := by
  rw [poitouTestFunction_def, div_eq_zero_iff, or_iff_left (cosh_pos _).ne',
    odlyzkoKernel_eq_zero_iff, abs_div, abs_of_pos hb, le_div_iff₀ hb, one_mul]

/-- The test function is strictly positive precisely inside the cutoff. -/
@[simp]
theorem poitouTestFunction_pos_iff (hb : 0 < b) {x : ℝ} :
    0 < poitouTestFunction b x ↔ |x| < b := by
  rw [poitouTestFunction_def, div_pos_iff_of_pos_right (cosh_pos _), odlyzkoKernel_pos_iff,
    abs_div, abs_of_pos hb, div_lt_one hb]

/-- Value at half the support radius. -/
theorem poitouTestFunction_half (hb : b ≠ 0) :
    poitouTestFunction b (b / 2) = 1 / (π * cosh (b / 4)) := by
  rw [poitouTestFunction_def, div_right_comm, div_self hb, one_div, odlyzkoKernel_inv_two,
    div_div, ← one_div π, div_div]
  norm_num

/-- The nonzero set is the open interval of radius `b`. -/
theorem support_poitouTestFunction (hb : 0 < b) :
    Function.support (poitouTestFunction b) = Ioo (-b) b := by
  ext x
  rw [Function.mem_support, ne_eq, poitouTestFunction_eq_zero_iff hb, not_le, abs_lt, mem_Ioo]

/-- Compact support for a nonzero dilation parameter. -/
theorem hasCompactSupport_poitouTestFunction (hb : b ≠ 0) :
    HasCompactSupport (poitouTestFunction b) := by
  rw [funext (poitouTestFunction_def b)]
  simpa only [Pi.mul_def, smul_eq_mul, inv_mul_eq_div, div_eq_mul_inv] using
    (hasCompactSupport_odlyzkoKernel.comp_smul (inv_ne_zero hb)).mul_right
      (f' := fun x ↦ (cosh (x / 2))⁻¹)

/-- The transform integral converges at every complex argument. -/
theorem integrable_poitouTestFunction_mul_exp (hb : b ≠ 0) (s : ℂ) :
    Integrable fun x : ℝ ↦ (poitouTestFunction b x : ℂ) * Complex.exp ((s - 1 / 2) * x) := by
  have hc : HasCompactSupport (fun x ↦ (poitouTestFunction b x : ℂ)) :=
    (hasCompactSupport_poitouTestFunction hb).comp_left Complex.ofReal_zero
  exact Continuous.integrable_of_hasCompactSupport (by fun_prop) hc.mul_right

/-- The positive half-line integral giving the pole contribution before multiplication by −4. -/
theorem integral_Ioi_zero_poitouTestFunction_mul_cosh (hb : 0 < b) :
    ∫ x in Ioi 0, poitouTestFunction b x * cosh (x / 2) = 4 * b / π ^ 2 := by
  simp_rw [poitouTestFunction_def, div_mul_cancel₀ _ (cosh_pos _).ne', div_eq_mul_inv]
  rw [integral_comp_mul_right_Ioi _ _ (inv_pos.mpr hb), zero_mul, integral_Ioi_odlyzkoKernel]
  simp [smul_eq_mul]
  ring

/-- On the positive half of the support one smooth formula extends to both endpoints. -/
theorem contDiffOn_poitouTestFunction_Icc (b : ℝ) {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (poitouTestFunction b) (Icc 0 b) := by
  let f (x : ℝ) := ((1 - x / b) * cos (π * (x / b)) + sin (π * (x / b)) / π) /
    cosh (x / 2)
  have hf : ContDiff ℝ n f := by
    unfold f
    exact ContDiff.div (by fun_prop) (by fun_prop) (fun _ ↦ (cosh_pos _).ne')
  refine hf.contDiffOn.congr fun x hx ↦ ?_
  have hb := hx.1.trans hx.2
  have hu : x / b ≤ 1 := by
    rcases hb.eq_or_lt with rfl | h
    · simp
    · exact (div_le_one h).mpr hx.2
  rw [poitouTestFunction_def, odlyzkoKernel_of_mem_Icc ⟨div_nonneg hx.1 hb, hu⟩]

/-! ## The archimedean terms -/

/-- The first archimedean integrand is at most linear as it approaches zero. -/
theorem one_sub_poitouTestFunction_div_two_mul_sinh_le (b : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    (1 - poitouTestFunction b x) / (2 * sinh (x / 2)) ≤ (π ^ 2 / (2 * b ^ 2) + 1 / 4) * x := by
  rcases hx.eq_or_lt with rfl | hx
  · simp
  have h : x ≤ 2 * sinh (x / 2) := by
    linarith [self_le_sinh_iff.mpr (half_pos hx).le]
  rw [div_le_iff₀ (hx.trans_le h)]
  refine (one_sub_poitouTestFunction_le b x).trans ?_
  rw [sq x, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left h (by positivity)

private theorem integral_Ioi_poitou_tail (hb : 0 < b) (f : ℝ → ℝ) :
    (∫ x in Ioi b, (1 - poitouTestFunction b x) / (2 * f (x / 2))) =
      ∫ x in Ioi (b / 2), 1 / f x := by
  calc
    _ = ∫ x in Ioi b, (1 / f (x * 2⁻¹)) / 2 := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
      rw [(poitouTestFunction_eq_zero_iff hb).mpr (le_trans hx.le (le_abs_self _)),
        sub_zero, div_eq_mul_inv x, div_div, mul_comm]
    _ = _ := by
      rw [integral_div,
        integral_comp_mul_right_Ioi (fun x ↦ 1 / f x) _ (by norm_num : 0 < (2 : ℝ)⁻¹),
        inv_inv, smul_eq_mul, mul_div_cancel_left₀ _ two_ne_zero, div_eq_mul_inv b]

/-- Outside the cutoff the first archimedean integral has a logarithmic tail. -/
theorem integral_Ioi_one_sub_poitouTestFunction_div_two_mul_sinh (hb : 0 < b) :
    (∫ x in Ioi b, (1 - poitouTestFunction b x) / (2 * sinh (x / 2))) =
      -log (tanh (b / 4)) := by
  rw [integral_Ioi_poitou_tail hb sinh, integral_Ioi_one_div_sinh (half_pos hb), div_div]
  norm_num

/-- Outside the cutoff the real-place integral has an arctangent tail. -/
theorem integral_Ioi_one_sub_poitouTestFunction_div_two_mul_cosh (hb : 0 < b) :
    (∫ x in Ioi b, (1 - poitouTestFunction b x) / (2 * cosh (x / 2))) =
      π - 2 * arctan (exp (b / 2)) := by
  rw [integral_Ioi_poitou_tail hb cosh, integral_Ioi_one_div_cosh]

private theorem integrableOn_poitou_of_integrableOn_one_div (b : ℝ) {a : ℝ} {f : ℝ → ℝ}
    (hf : Continuous f) (hp : ∀ x ∈ Ioi a, 0 < f (x / 2))
    (hi : IntegrableOn (fun x ↦ 1 / f x) (Ioi (a / 2))) :
    IntegrableOn (fun x ↦ (1 - poitouTestFunction b x) / (2 * f (x / 2))) (Ioi a) := by
  rw [div_eq_mul_inv a] at hi
  have h := (integrableOn_Ioi_comp_mul_right_iff (fun x ↦ 1 / f x) a
    (by norm_num : 0 < (2 : ℝ)⁻¹)).mpr hi
  refine (h.div_const 2).mono' (Measurable.aestronglyMeasurable
    ((continuous_const.sub (continuous_poitouTestFunction b)).measurable.div (by fun_prop))) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hd := mul_pos two_pos (hp x hx)
  rw [Real.norm_of_nonneg (div_nonneg (sub_nonneg.mpr (poitouTestFunction_le_one b x)) hd.le),
    div_div, ← div_eq_mul_inv, mul_comm (f _)]
  exact div_le_div_of_nonneg_right (sub_le_self _ (poitouTestFunction_nonneg _ _)) hd.le

/-- The first archimedean integral converges despite its vanishing denominator at zero. -/
theorem integrableOn_Ioi_zero_one_sub_poitouTestFunction_div_two_mul_sinh (b : ℝ) :
    IntegrableOn (fun x ↦ (1 - poitouTestFunction b x) / (2 * sinh (x / 2))) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, integrableOn_union]
  constructor
  · have h : Continuous (fun x : ℝ ↦ (π ^ 2 / (2 * b ^ 2) + 1 / 4) * x) := by fun_prop
    have hi : IntegrableOn _ (Ioc (0 : ℝ) 1) :=
      h.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    refine hi.mono' (Measurable.aestronglyMeasurable
      ((continuous_const.sub (continuous_poitouTestFunction b)).measurable.div (by fun_prop))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [Real.norm_of_nonneg (div_nonneg (sub_nonneg.mpr (poitouTestFunction_le_one b x))
      (mul_nonneg zero_le_two (sinh_nonneg_iff.mpr (half_pos hx.1).le)))]
    exact one_sub_poitouTestFunction_div_two_mul_sinh_le b hx.1.le
  · exact integrableOn_poitou_of_integrableOn_one_div b continuous_sinh
      (fun _ hx ↦ sinh_pos_iff.mpr (half_pos (zero_lt_one.trans hx)))
      (integrableOn_Ioi_one_div_sinh one_half_pos)

/-- The real-place integral converges on the positive half-line. -/
theorem integrableOn_Ioi_zero_one_sub_poitouTestFunction_div_two_mul_cosh (b : ℝ) :
    IntegrableOn (fun x ↦ (1 - poitouTestFunction b x) / (2 * cosh (x / 2))) (Ioi 0) :=
  integrableOn_poitou_of_integrableOn_one_div b continuous_cosh
    (fun _ _ ↦ cosh_pos _) (integrableOn_Ioi_one_div_cosh _)

/-- The first archimedean integral strictly exceeds the contribution of the hyperbolic
weight alone. This gives the limiting ceiling for the normalized discriminant bound. -/
theorem log_two_lt_integral_Ioi_zero_one_sub_poitouTestFunction_div_two_mul_sinh (hb : 0 < b) :
    log 2 < ∫ x in Ioi 0, (1 - poitouTestFunction b x) / (2 * sinh (x / 2)) := by
  let f (c x : ℝ) := (1 - poitouTestFunction c x) / (2 * sinh (x / 2))
  -- At parameter zero, totalized division evaluates the kernel at its center everywhere.
  have h₀ : ∫ x in Ioi 0, f 0 x = log 2 := by
    let g (x : ℝ) := (1 - (cosh x)⁻¹) / sinh x
    have heq (x : ℝ) : f 0 x = g (x * 2⁻¹) / 2 := by
      simp only [f, g, poitouTestFunction_def, div_zero, odlyzkoKernel_zero, one_div]
      rw [div_div, ← div_eq_mul_inv, mul_comm (sinh _)]
    simp_rw [heq]
    rw [integral_div, integral_comp_mul_right_Ioi g _ (by norm_num : 0 < (2 : ℝ)⁻¹),
      zero_mul, inv_inv, smul_eq_mul, mul_div_cancel_left₀ _ two_ne_zero]
    exact integral_Ioi_one_sub_inv_cosh_div_sinh
  have hi (c : ℝ) : IntegrableOn (f c) (Ioi 0) :=
    integrableOn_Ioi_zero_one_sub_poitouTestFunction_div_two_mul_sinh c
  have hp : 0 < ∫ x in Ioi 0, f b x - f 0 x := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ ((hi b).sub (hi 0))).mpr ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hs := sinh_pos_iff.mpr (half_pos hx)
      simp only [Pi.zero_apply, Pi.sub_apply, f, poitouTestFunction_def, div_zero,
        odlyzkoKernel_zero, sub_nonneg]
      gcongr
      exact odlyzkoKernel_le_one _
    · refine lt_of_lt_of_le (by simp : 0 < volume (Ioi b)) (measure_mono fun x hx ↦ ?_)
      have hx₀ := hb.trans hx
      refine ⟨?_, hx₀⟩
      rw [Function.mem_support, Pi.sub_apply, sub_ne_zero]
      unfold f
      rw [(poitouTestFunction_eq_zero_iff hb).mpr (hx.le.trans (le_abs_self _)),
        poitouTestFunction_def, div_zero, odlyzkoKernel_zero]
      exact ne_of_gt (div_lt_div_of_pos_right (sub_lt_sub_left (by positivity) _) (by positivity))
  rw [integral_sub (hi b) (hi 0), sub_pos, h₀] at hp
  exact hp

/-! ## The bound and its dependence on the degree -/

/-- Poitou's expression for the lower bound on the log absolute discriminant of a
degree-`n` field with `r₁` real places, at dilation parameter `b`. -/
def poitouLowerBound (n r₁ : ℕ) (b : ℝ) : ℝ :=
  r₁ * π / 2 + n * (eulerMascheroniConstant + log (8 * π))
    - n * (∫ x in Ioi (0 : ℝ), (1 - poitouTestFunction b x) / (2 * sinh (x / 2)))
    - r₁ * (∫ x in Ioi (0 : ℝ), (1 - poitouTestFunction b x) / (2 * cosh (x / 2)))
    - 16 * b / π ^ 2

/-- The archimedean integrals and the evaluated pole term in Poitou's expression. -/
theorem poitouLowerBound_def (n r₁ : ℕ) (b : ℝ) :
    poitouLowerBound n r₁ b =
      r₁ * π / 2 + n * (eulerMascheroniConstant + log (8 * π))
      - n * (∫ x in Ioi (0 : ℝ), (1 - poitouTestFunction b x) / (2 * sinh (x / 2)))
      - r₁ * (∫ x in Ioi (0 : ℝ), (1 - poitouTestFunction b x) / (2 * cosh (x / 2)))
      - 16 * b / π ^ 2 := (rfl)

/-- The terms of the explicit formula remaining after dropping the prime and zero sums,
with the pole contribution in integral form. -/
theorem poitouLowerBound_eq_integrals (n r₁ : ℕ) (hb : 0 < b) :
    poitouLowerBound n r₁ b =
      r₁ * π / 2 + n * (eulerMascheroniConstant + log (8 * π))
      - n * (∫ x in Ioi (0 : ℝ), (1 - poitouTestFunction b x) / (2 * sinh (x / 2)))
      - r₁ * (∫ x in Ioi (0 : ℝ), (1 - poitouTestFunction b x) / (2 * cosh (x / 2)))
      - 4 * (∫ x in Ioi 0, poitouTestFunction b x * cosh (x / 2)) := by
  rw [poitouLowerBound_def, integral_Ioi_zero_poitouTestFunction_mul_cosh hb]
  ring

/-- In the totally complex case only the normalized pole contribution depends on the degree. -/
theorem poitouLowerBound_div_of_pos {n : ℕ} (hn : 0 < n) (b : ℝ) :
    poitouLowerBound n 0 b / n =
      eulerMascheroniConstant + log (8 * π) -
        (∫ x in Ioi (0 : ℝ), (1 - poitouTestFunction b x) / (2 * sinh (x / 2))) -
        16 * b / π ^ 2 / n := by
  simp only [poitouLowerBound_def, Nat.cast_zero, zero_mul, zero_div, zero_add, sub_zero]
  field_simp

/-- At fixed positive radius the normalized totally complex bound strictly increases
with positive degree. -/
theorem strictMonoOn_poitouLowerBound_div (hb : 0 < b) :
    StrictMonoOn (fun n : ℕ ↦ poitouLowerBound n 0 b / n) (Ioi 0) := by
  intro n hn m hm hnm
  dsimp only
  rw [mem_Ioi] at hn hm
  rw [poitouLowerBound_div_of_pos hn, poitouLowerBound_div_of_pos hm]
  exact sub_lt_sub_left (div_lt_div_of_pos_left (by positivity) (by exact_mod_cast hn)
    (by exact_mod_cast hnm)) _

/-- Large-degree limit of the normalized totally complex bound. -/
theorem tendsto_poitouLowerBound_div (b : ℝ) :
    Tendsto (fun n : ℕ ↦ poitouLowerBound n 0 b / n) atTop
      (𝓝 (eulerMascheroniConstant + log (8 * π) -
        (∫ x in Ioi (0 : ℝ), (1 - poitouTestFunction b x) / (2 * sinh (x / 2))))) := by
  have ht := (tendsto_const_div_atTop_nhds_zero_nat (16 * b / π ^ 2)).const_sub
    (eulerMascheroniConstant + log (8 * π) -
      (∫ x in Ioi (0 : ℝ), (1 - poitouTestFunction b x) / (2 * sinh (x / 2))))
  rw [sub_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (poitouLowerBound_div_of_pos hn b).symm

/-- The limiting logarithmic bound for any fixed positive radius falls strictly
below the unconditional asymptotic constant. -/
theorem eulerMascheroniConstant_add_log_sub_integral_lt_log (hb : 0 < b) :
    eulerMascheroniConstant + log (8 * π) -
      (∫ x in Ioi (0 : ℝ), (1 - poitouTestFunction b x) / (2 * sinh (x / 2))) <
      log (4 * π * exp eulerMascheroniConstant) := by
  rw [log_mul (show 4 * π ≠ 0 by positivity) (by positivity), log_exp,
    show 8 * π = 2 * (4 * π) by ring, log_mul (by norm_num) (by positivity)]
  linarith [log_two_lt_integral_Ioi_zero_one_sub_poitouTestFunction_div_two_mul_sinh hb]

end TauCeti
