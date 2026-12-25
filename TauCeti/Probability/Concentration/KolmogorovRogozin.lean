/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.Independence.Basic
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.LevyConcentration

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Probability.Independence.CharacteristicFunction

/-!
# Esseen's inequality and the Kolmogorov–Rogozin concentration inequality

Building on the Lévy concentration function `MeasureTheory.ProbabilityMeasure.concentration`
(`Q(ν, δ) = sup_{u ∈ ℝ} ν.real (u - δ, u + δ)`), this file proves Esseen's Fourier-analytic upper
bound via the Fejér triangle kernel and the equal-radius Kolmogorov–Rogozin inequality for finite
sums of mutually independent real random variables.

## Main results

* `TauCeti.Probability.concentration_le_integral_norm_charFun`: Esseen's Fourier-analytic bound
  `ν.concentration δ ≤ (π * δ / 4) * ∫ t in (-π / δ)..(π / δ), ‖charFun (ν : Measure ℝ) t‖`
  for every real probability measure `ν` and every `δ : ℝ`.
* `TauCeti.Probability.concentration_finsetSum_mul_sqrt_le`: multiplicative equal-radius
  Kolmogorov–Rogozin inequality with explicit constant `π² √π / 2`, holding without positivity
  assumptions on `δ` or on the dispersion sum.
* `TauCeti.Probability.concentration_finsetSum_le`: division form of the equal-radius
  Kolmogorov–Rogozin inequality with explicit constant `π² √π / 2`.
* `TauCeti.Probability.kolmogorov_rogozin`: existential-constant form of the equal-radius real
  Kolmogorov–Rogozin inequality for finite mutually independent families of a.e. measurable real
  random variables.

## Implementation notes

The proof combines Esseen's Fejér-kernel inequality on `[-π / δ, π / δ]` with the pointwise bound
`|z| ≤ exp (-(1 - |z|²) / 2)` and convexity of `exp` (avoiding generalized Hölder inequalities and
compound Poisson laws). For each active summand `j` (`d j = 1 - Q(law (X j), δ) > 0`), expressing
`1 - ‖charFun μ t‖²` on `μ.prod μ`, applying Jensen's inequality on `{|x - y| ≥ δ}`, swapping
integrals by Fubini, and bounding the resulting `2π`-periodic exponential-cosine integral by a
Gaussian integral yields the uniform bound `2 π √π / (δ √D)`.

## References

* C.-G. Esseen, *On the Kolmogorov–Rogozin inequality for the concentration function*,
  Z. Wahrscheinlichkeitstheorie verw. Gebiete 5 (1966), 210–216.
* B. A. Rogozin, *An estimate for concentration functions*, Teor. Veroyatnost. i Primenen. 6
  (1961), 103–105.
* V. V. Petrov, *Sums of Independent Random Variables*, Springer, 1975, Chapter III, Section 2.
-/

public section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal

namespace TauCeti.Probability

section Esseen

private lemma integral_fejerKernel_cos_eq_two_mul {a : ℝ} (ha : 0 < a) (y : ℝ) :
    ∫ t in (-a)..a, (1 - |t| / a) * Real.cos (t * y) =
      2 * ∫ t in (0 : ℝ)..a, (1 - t / a) * Real.cos (t * y) := by
  let f : ℝ → ℝ := fun t ↦ (1 - |t| / a) * Real.cos (t * y)
  have hf : ∀ t, f (-t) = f t := fun t ↦ by simp [f, abs_neg, neg_mul, Real.cos_neg]
  have hcont : Continuous f := by fun_prop
  have hneg : ∫ t in (-a)..(0 : ℝ), f t = ∫ t in (0 : ℝ)..a, f t := by
    simpa [hf] using (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := a) (f := f)).symm
  rw [show ∫ t in (-a)..a, (1 - |t| / a) * Real.cos (t * y) = 2 * ∫ t in (0 : ℝ)..a, f t by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable _ _)
      (hcont.intervalIntegrable _ _), hneg, two_mul]]
  congr 1
  exact intervalIntegral.integral_congr fun t ht ↦ by
    rw [uIcc_of_le ha.le] at ht; simp [f, abs_of_nonneg ht.left]

private lemma integral_fejerKernel_cos_zero {a : ℝ} (ha : 0 < a) :
    ∫ t in (-a)..a, (1 - |t| / a) * Real.cos (t * 0) = a := by
  rw [integral_fejerKernel_cos_eq_two_mul ha 0]
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) a,
      HasDerivAt (fun s ↦ s - s ^ 2 / (2 * a)) ((1 - t / a) * Real.cos (t * 0)) t := fun t _ ↦ by
    have h : HasDerivAt (fun s : ℝ ↦ s - s ^ 2 / (2 * a)) (1 - ↑2 * t ^ (2 - 1) / (2 * a)) t :=
      (hasDerivAt_id t).sub ((hasDerivAt_pow 2 t).div_const (2 * a))
    convert h using 1
    rw [mul_zero, Real.cos_zero, mul_one]; simp only [Nat.add_one_sub_one, pow_one]
    field_simp [ha.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 a)]
  field_simp [ha.ne']; ring

private lemma hasDerivAt_fejerAntideriv {a y : ℝ} (ha : a ≠ 0) (hy : y ≠ 0) (t : ℝ) :
    HasDerivAt (fun s ↦ (1 - s / a) * Real.sin (s * y) / y - Real.cos (s * y) / (a * y ^ 2))
      ((1 - t / a) * Real.cos (t * y)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ 1 - s / a) (0 - 1 / a) t :=
    (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).div_const a)
  have hmul : HasDerivAt (fun s : ℝ ↦ s * y) (1 * y) t := (hasDerivAt_id t).mul_const y
  have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (s * y)) (Real.cos (t * y) * (1 * y)) t := by
    simpa [Function.comp_def] using (Real.hasDerivAt_sin (t * y)).comp t hmul
  have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (s * y)) (-Real.sin (t * y) * (1 * y)) t := by
    simpa [Function.comp_def] using (Real.hasDerivAt_cos (t * y)).comp t hmul
  convert ((hlin.mul hsin).div_const y).sub (hcos.div_const (a * y ^ 2)) using 1
  field_simp [ha, hy]; ring

private lemma integral_fejerKernel_cos_ne_zero {a y : ℝ} (ha : 0 < a) (hy : y ≠ 0) :
    ∫ t in (-a)..a, (1 - |t| / a) * Real.cos (t * y) =
      4 * Real.sin (a * y / 2) ^ 2 / (a * y ^ 2) := by
  rw [integral_fejerKernel_cos_eq_two_mul ha y, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hasDerivAt_fejerAntideriv ha.ne' hy t)
    (Continuous.intervalIntegrable (by fun_prop) 0 a)]
  have htrig : 1 - Real.cos (a * y) = 2 * Real.sin (a * y / 2) ^ 2 := by
    have h := Real.sin_sq_eq_half_sub (a * y / 2)
    rw [show 2 * (a * y / 2) = a * y by ring] at h; linarith
  simp only [div_self ha.ne', sub_self, zero_mul, zero_div, zero_sub, Real.sin_zero, Real.cos_zero]
  rw [show 2 * (-(Real.cos (a * y) / (a * y ^ 2)) - ((1 - 0) * 0 / y - 1 / (a * y ^ 2))) =
    2 * (1 - Real.cos (a * y)) / (a * y ^ 2) by ring, htrig]; ring

private lemma fejerKernel_cos_nonneg {a : ℝ} (ha : 0 < a) (y : ℝ) :
    0 ≤ ∫ t in (-a)..a, (1 - |t| / a) * Real.cos (t * y) := by
  rcases eq_or_ne y 0 with rfl | hy
  · rw [integral_fejerKernel_cos_zero ha]; exact ha.le
  · rw [integral_fejerKernel_cos_ne_zero ha hy]; positivity

private lemma fejerKernel_cos_ge_of_abs_lt {a y : ℝ} (ha : 0 < a) (hy : |y| < Real.pi / a) :
    4 * a / Real.pi ^ 2 ≤ ∫ t in (-a)..a, (1 - |t| / a) * Real.cos (t * y) := by
  rcases eq_or_ne y 0 with rfl | hy0
  · rw [integral_fejerKernel_cos_zero ha, div_le_iff₀ (sq_pos_of_pos Real.pi_pos)]
    nlinarith [show (4 : ℝ) ≤ Real.pi ^ 2 by nlinarith [Real.two_le_pi]]
  · rw [integral_fejerKernel_cos_ne_zero ha hy0]
    have hay : |a * y / 2| ≤ Real.pi / 2 := by
      rw [abs_div, abs_mul, abs_of_pos ha, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [(lt_div_iff₀' ha).1 hy]
    have hsq : a ^ 2 * y ^ 2 / Real.pi ^ 2 ≤ Real.sin (a * y / 2) ^ 2 := by
      have h1 := pow_le_pow_left₀ (by positivity) (Real.mul_abs_le_abs_sin hay) 2
      rw [mul_pow, sq_abs, sq_abs] at h1
      linarith [show (2 / Real.pi) ^ 2 * (a * y / 2) ^ 2 = a ^ 2 * y ^ 2 / Real.pi ^ 2 by ring]
    have hpi : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
    rw [div_le_div_iff₀ hpi (by positivity)]
    have hmul : 4 * (a ^ 2 * y ^ 2) / Real.pi ^ 2 ≤ 4 * Real.sin (a * y / 2) ^ 2 := by
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hsq (by norm_num)
    nlinarith [(div_le_iff₀ hpi).1 hmul]

private lemma integral_cos_sub_le_norm_charFun (μ : Measure ℝ) [IsProbabilityMeasure μ] (t u : ℝ) :
    ∫ x, Real.cos (t * (x - u)) ∂μ ≤ ‖charFun μ t‖ := by
  have hint : Integrable (fun x : ℝ ↦ Complex.exp (↑(t * (x - u)) * Complex.I)) μ :=
    Integrable.mono' (integrable_const (1 : ℝ)) (by fun_prop)
      (ae_of_all _ fun _ ↦ by rw [Complex.norm_exp_ofReal_mul_I])
  have hre : ∫ x, Real.cos (t * (x - u)) ∂μ =
      (∫ x, Complex.exp (↑(t * (x - u)) * Complex.I) ∂μ).re := by
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by
      dsimp only; rw [Complex.reCLM_apply, Complex.exp_ofReal_mul_I_re])
  have hshift : ∫ x, Complex.exp (↑(t * (x - u)) * Complex.I) ∂μ =
      Complex.exp (↑(-(t * u)) * Complex.I) * charFun μ t := by
    rw [charFun_apply_real, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by
      dsimp only; rw [← Complex.exp_add]; congr 1; push_cast; ring)
  rw [hre, hshift]
  exact (Complex.re_le_norm _).trans (by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul])

private lemma integrable_fejerKernel_cos_prod (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {a : ℝ} (ha : 0 < a) (u : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦ (1 - |p.snd| / a) * Real.cos (p.snd * (p.fst - u)))
      (μ.prod (volume.restrict (Ioc (-a) a))) := by
  refine Integrable.mono' (integrable_const (1 : ℝ))
    (by fun_prop : Continuous fun p : ℝ × ℝ ↦ _).aestronglyMeasurable ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)]
    with p hp
  have h0 : 0 ≤ 1 - |p.snd| / a :=
    sub_nonneg.2 ((div_le_one ha).2 (abs_le.2 ⟨hp.left.le, hp.right⟩))
  have h1 : 1 - |p.snd| / a ≤ 1 := sub_le_self _ (div_nonneg (abs_nonneg _) ha.le)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
  exact (mul_le_mul h1 (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)

private lemma integral_fejerKernel_cos_le (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {a : ℝ} (ha : 0 < a) (u : ℝ) :
    ∫ x, (∫ t in (-a)..a, (1 - |t| / a) * Real.cos (t * (x - u))) ∂μ ≤
      ∫ t in (-a)..a, ‖charFun μ t‖ := by
  simp_rw [intervalIntegral.integral_of_le (by linarith : -a ≤ a)]
  rw [MeasureTheory.integral_integral_swap (integrable_fejerKernel_cos_prod μ ha u)]
  refine integral_mono_ae (integrable_fejerKernel_cos_prod μ ha u).integral_prod_right
    (intervalIntegrable_charFun (μ := μ) (a := -a) (b := a)).norm.left ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [integral_const_mul]
  have h0 : 0 ≤ 1 - |t| / a := sub_nonneg.2 ((div_le_one ha).2 (abs_le.2 ⟨ht.left.le, ht.right⟩))
  have h1 : 1 - |t| / a ≤ 1 := sub_le_self _ (div_nonneg (abs_nonneg _) ha.le)
  exact ((mul_le_mul_of_nonneg_left (integral_cos_sub_le_norm_charFun μ t u) h0).trans
    (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))).trans_eq (one_mul _)

/-- **Esseen's concentration inequality** (Fejér kernel form): for every real probability measure
`ν` and every radius `δ : ℝ`,
`ν.concentration δ ≤ (π * δ / 4) * ∫ t in (-π / δ)..(π / δ), ‖charFun (ν : Measure ℝ) t‖`. -/
theorem concentration_le_integral_norm_charFun (ν : ProbabilityMeasure ℝ) (δ : ℝ) :
    ν.concentration δ ≤
      (Real.pi * δ / 4) * ∫ t in (-Real.pi / δ)..(Real.pi / δ), ‖charFun (ν : Measure ℝ) t‖ := by
  rcases le_or_gt δ 0 with hδ | hδ
  · rw [ν.concentration_of_nonpos hδ]
    rcases hδ.eq_or_lt with rfl | hlt
    · simp
    · rw [intervalIntegral.integral_symm, mul_neg]
      have hle : Real.pi / δ ≤ -Real.pi / δ := by
        rw [neg_div]; linarith [div_neg_of_pos_of_neg Real.pi_pos hlt]
      have hint : 0 ≤ ∫ t in (Real.pi / δ)..(-Real.pi / δ), ‖charFun (ν : Measure ℝ) t‖ :=
        intervalIntegral.integral_nonneg hle fun _ _ ↦ norm_nonneg _
      exact neg_nonneg.2 (mul_nonpos_of_nonpos_of_nonneg (by nlinarith [Real.pi_pos]) hint)
  set a : ℝ := Real.pi / δ
  have ha : 0 < a := div_pos Real.pi_pos hδ
  rw [show -Real.pi / δ = -a by simp [a, neg_div]]
  refine ProbabilityMeasure.concentration_le_of_forall fun u ↦ ?_
  have hint_f : Integrable (fun x : ℝ ↦ ∫ t in (-a)..a, (1 - |t| / a) * Real.cos (t * (x - u)))
      (ν : Measure ℝ) := by
    simpa only [intervalIntegral.integral_of_le (by linarith : -a ≤ a)] using
      (integrable_fejerKernel_cos_prod (ν : Measure ℝ) ha u).integral_prod_left
  have hstep1 : (4 * a / Real.pi ^ 2) * (ν : Measure ℝ).real (Ioo (u - δ) (u + δ)) ≤
      ∫ x in Ioo (u - δ) (u + δ),
        (∫ t in (-a)..a, (1 - |t| / a) * Real.cos (t * (x - u))) ∂(ν : Measure ℝ) := by
    rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
    refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ _))
      hint_f.integrableOn measurableSet_Ioo fun x hx ↦ fejerKernel_cos_ge_of_abs_lt ha ?_
    rw [show Real.pi / a = δ by simp [a, div_div_cancel₀ Real.pi_pos.ne'], abs_lt]
    exact ⟨by linarith [hx.left], by linarith [hx.right]⟩
  have hcomb : (4 / (Real.pi * δ)) * (ν : Measure ℝ).real (Ioo (u - δ) (u + δ)) ≤
      ∫ t in (-a)..a, ‖charFun (ν : Measure ℝ) t‖ := by
    rw [show 4 / (Real.pi * δ) = 4 * a / Real.pi ^ 2 by simp only [a]; field_simp [Real.pi_pos.ne']]
    exact hstep1.trans ((setIntegral_le_integral (s := Ioo (u - δ) (u + δ)) hint_f
      (ae_of_all _ fun _ ↦ fejerKernel_cos_nonneg ha _)).trans
      (integral_fejerKernel_cos_le (ν : Measure ℝ) ha u))
  exact ((le_div_iff₀' (by positivity)).2 hcomb).trans_eq
    (by field_simp [Real.pi_pos.ne', hδ.ne'])

end Esseen

section PeriodicGaussian

private lemma integral_exp_neg_one_sub_cos_le {β : ℝ} (hβ : 0 < β) :
    ∫ s in (-Real.pi)..Real.pi, Real.exp (-β * (1 - Real.cos s)) ≤
      Real.pi * Real.sqrt Real.pi / Real.sqrt (2 * β) := by
  have hle : ∫ s in (-Real.pi)..Real.pi, Real.exp (-β * (1 - Real.cos s)) ≤
      ∫ s in (-Real.pi)..Real.pi, Real.exp (-(2 * β / Real.pi ^ 2) * s ^ 2) := by
    refine intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun s hs ↦ Real.exp_le_exp.2 ?_
    have hmul : β * (2 / Real.pi ^ 2 * s ^ 2) ≤ β * (1 - Real.cos s) :=
      mul_le_mul_of_nonneg_left (by linarith [Real.cos_le_one_sub_mul_cos_sq (abs_le.2 hs)]) hβ.le
    linarith [show -(2 * β / Real.pi ^ 2) * s ^ 2 = -(β * (2 / Real.pi ^ 2 * s ^ 2)) by ring]
  have hgauss : ∫ s in (-Real.pi)..Real.pi, Real.exp (-(2 * β / Real.pi ^ 2) * s ^ 2) ≤
      Real.sqrt (Real.pi / (2 * β / Real.pi ^ 2)) := by
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), ← integral_gaussian]
    exact setIntegral_le_integral (integrable_exp_neg_mul_sq (by positivity))
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
  refine (hle.trans hgauss).trans_eq ?_
  rw [show Real.pi / (2 * β / Real.pi ^ 2) = (Real.pi ^ 2 * Real.pi) / (2 * β) by
      field_simp [Real.pi_pos.ne', hβ.ne'],
    Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq Real.pi_pos.le]

private lemma integral_periodic_neg_mul_pi {g : ℝ → ℝ}
    (hg_per : Function.Periodic g (2 * Real.pi)) (hg_cont : Continuous g) (m : ℕ) :
    ∫ s in (-((m : ℝ) * Real.pi))..((m : ℝ) * Real.pi), g s =
      (m : ℝ) * ∫ s in (-Real.pi)..Real.pi, g s := by
  have htop : -((m : ℝ) * Real.pi) + (m : ℤ) • (2 * Real.pi) = (m : ℝ) * Real.pi := by
    simp [zsmul_eq_mul]; ring
  nth_rw 2 [← htop]
  rw [hg_per.intervalIntegral_add_zsmul_eq (m : ℤ) (-((m : ℝ) * Real.pi))
    (fun t₁ t₂ ↦ hg_cont.intervalIntegrable t₁ t₂), zsmul_eq_mul, Int.cast_natCast,
    hg_per.intervalIntegral_add_eq (-((m : ℝ) * Real.pi)) (-Real.pi)]
  congr 2; ring

private lemma integral_exp_neg_one_sub_cos_mul_le {a β y : ℝ} (ha : 0 < a) (hβ : 0 < β)
    (hy : Real.pi ≤ a * |y|) :
    ∫ t in (-a)..a, Real.exp (-β * (1 - Real.cos (t * y))) ≤
      2 * a * Real.sqrt Real.pi / Real.sqrt (2 * β) := by
  have hy_pos : 0 < |y| := pos_of_mul_pos_right (lt_of_lt_of_le Real.pi_pos hy) ha.le
  let g : ℝ → ℝ := fun s ↦ Real.exp (-β * (1 - Real.cos s))
  have hg_per : Function.Periodic g (2 * Real.pi) := fun s ↦ by simp [g, Real.cos_add_two_pi]
  have hg_cont : Continuous g := by fun_prop
  have hsub : ∫ t in (-a)..a, Real.exp (-β * (1 - Real.cos (t * y))) =
      |y|⁻¹ * ∫ s in (-(a * |y|))..(a * |y|), g s := by
    rw [intervalIntegral.integral_congr (g := fun t ↦ g (|y| * t)) fun t _ ↦ by
      rcases le_or_gt 0 y with h | h <;>
        simp [g, h, abs_of_nonneg, abs_of_neg, mul_comm, Real.cos_neg],
      intervalIntegral.integral_comp_mul_left g hy_pos.ne']
    simp [smul_eq_mul, mul_comm]
  set m : ℕ := Nat.floor (a * |y| / Real.pi) + 1
  have hm_ge : a * |y| ≤ (m : ℝ) * Real.pi :=
    ((div_lt_iff₀ Real.pi_pos).1 (by push_cast [m]; exact Nat.lt_floor_add_one _)).le
  have hm_le : (m : ℝ) ≤ 2 * (a * |y| / Real.pi) := by
    push_cast [m]
    linarith [(one_le_div Real.pi_pos).2 hy,
      (Nat.floor_le (by positivity) : (Nat.floor (a * |y| / Real.pi) : ℝ) ≤ a * |y| / Real.pi)]
  have henlarge : ∫ s in (-(a * |y|))..(a * |y|), g s ≤
      (m : ℝ) * ∫ s in (-Real.pi)..Real.pi, g s := by
    rw [← integral_periodic_neg_mul_pi hg_per hg_cont m,
      intervalIntegral.integral_of_le (by nlinarith),
      intervalIntegral.integral_of_le (by nlinarith)]
    exact setIntegral_mono_set hg_cont.integrableOn_Ioc (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
      (Eventually.of_forall (Ioc_subset_Ioc (by linarith) hm_ge))
  have hpi_nonneg : 0 ≤ ∫ s in (-Real.pi)..Real.pi, g s :=
    intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun _ _ ↦ (Real.exp_pos _).le
  rw [hsub]
  calc |y|⁻¹ * ∫ s in (-(a * |y|))..(a * |y|), g s
      ≤ |y|⁻¹ * ((m : ℝ) * ∫ s in (-Real.pi)..Real.pi, g s) := by gcongr
    _ ≤ |y|⁻¹ *
          ((2 * (a * |y| / Real.pi)) * (Real.pi * Real.sqrt Real.pi / Real.sqrt (2 * β))) := by
        gcongr; exact integral_exp_neg_one_sub_cos_le hβ
    _ = 2 * a * Real.sqrt Real.pi / Real.sqrt (2 * β) := by
        field_simp [hy_pos.ne', Real.pi_pos.ne']

end PeriodicGaussian

section SingleVariable

private def farDiag (δ : ℝ) : Set (ℝ × ℝ) := {p : ℝ × ℝ | δ ≤ |p.fst - p.snd|}

private lemma measurableSet_farDiag (δ : ℝ) : MeasurableSet (farDiag δ) :=
  (isClosed_le continuous_const
    (continuous_abs.comp (continuous_fst.sub continuous_snd))).measurableSet

private lemma one_sub_norm_sq_charFun_eq_integral_prod (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (t : ℝ) :
    1 - ‖charFun μ t‖ ^ 2 = ∫ p : ℝ × ℝ, (1 - Real.cos (t * (p.fst - p.snd))) ∂(μ.prod μ) := by
  have hmul : charFun μ t * starRingEnd ℂ (charFun μ t) =
      ∫ p : ℝ × ℝ, Complex.exp (↑(t * (p.fst - p.snd)) * Complex.I) ∂(μ.prod μ) := by
    rw [← charFun_neg, charFun_apply_real, charFun_apply_real, ← integral_prod_mul]
    exact integral_congr_ae (ae_of_all _ fun p ↦ by
      dsimp only; rw [← Complex.exp_add]; congr 1; push_cast; ring)
  have hint_c : Integrable (fun p : ℝ × ℝ ↦ Complex.exp (↑(t * (p.fst - p.snd)) * Complex.I))
      (μ.prod μ) :=
    Integrable.mono' (integrable_const (1 : ℝ)) (by fun_prop)
      (ae_of_all _ fun _ ↦ by rw [Complex.norm_exp_ofReal_mul_I])
  have hnorm : ‖charFun μ t‖ ^ 2 = ∫ p : ℝ × ℝ, Real.cos (t * (p.fst - p.snd)) ∂(μ.prod μ) := by
    have h1 : (‖charFun μ t‖ ^ 2 : ℝ) = (charFun μ t * starRingEnd ℂ (charFun μ t)).re := by
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [h1, hmul, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_c]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by
      dsimp only; rw [Complex.reCLM_apply, Complex.exp_ofReal_mul_I_re])
  rw [hnorm, integral_sub (integrable_const (1 : ℝ))
    (Integrable.mono' (integrable_const (1 : ℝ)) (by fun_prop)
      (ae_of_all _ fun _ ↦ by simpa using Real.abs_cos_le_one _)),
    integral_const, smul_eq_mul, probReal_univ, one_mul]

private lemma one_sub_concentration_le_prod_measureReal (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (δ : ℝ) :
    1 - μ.toProbabilityMeasure.concentration δ ≤ (μ.prod μ).real (farDiag δ) := by
  have hA := measurableSet_farDiag δ
  have hcompl :
      (μ.prod μ) (farDiag δ)ᶜ ≤ ENNReal.ofReal (μ.toProbabilityMeasure.concentration δ) := by
    rw [Measure.prod_apply hA.compl]
    refine (lintegral_mono (g := fun _ ↦ ENNReal.ofReal (μ.toProbabilityMeasure.concentration δ))
      fun x ↦ ?_).trans_eq (by simp)
    have hpre : Prod.mk x ⁻¹' (farDiag δ)ᶜ = Ioo (x - δ) (x + δ) := by
      ext y
      simp only [farDiag, mem_preimage, mem_compl_iff, mem_ofPred_eq, not_le, mem_Ioo, abs_lt]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith [h1], by linarith [h2]⟩,
        fun ⟨h1, h2⟩ ↦ ⟨by linarith [h1], by linarith [h2]⟩⟩
    rw [hpre, ← ENNReal.ofReal_toReal (measure_ne_top μ _)]
    exact ENNReal.ofReal_le_ofReal
      (ProbabilityMeasure.measureReal_Ioo_le_concentration μ.toProbabilityMeasure x δ)
  have hreal : (μ.prod μ).real (farDiag δ)ᶜ ≤ μ.toProbabilityMeasure.concentration δ :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hcompl).trans_eq
      (ENNReal.toReal_ofReal (μ.toProbabilityMeasure.concentration_nonneg _))
  linarith [probReal_compl_eq_one_sub (μ := μ.prod μ) hA]

private lemma exp_neg_one_sub_norm_sq_charFun_le_setAverage (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {δ D : ℝ} (hD : 0 < D) (hd : 0 < 1 - μ.toProbabilityMeasure.concentration δ) (t : ℝ) :
    Real.exp (-(D / (2 * (1 - μ.toProbabilityMeasure.concentration δ))) *
        (1 - ‖charFun μ t‖ ^ 2)) ≤
      ((μ.prod μ).real (farDiag δ))⁻¹ *
        ∫ p in farDiag δ, Real.exp
          (-((D / (2 * (1 - μ.toProbabilityMeasure.concentration δ))) *
              (μ.prod μ).real (farDiag δ)) *
            (1 - Real.cos (t * (p.fst - p.snd)))) ∂(μ.prod μ) := by
  set d : ℝ := 1 - μ.toProbabilityMeasure.concentration δ
  set β : ℝ := (D / (2 * d)) * (μ.prod μ).real (farDiag δ)
  have hp_pos : 0 < (μ.prod μ).real (farDiag δ) :=
    lt_of_lt_of_le hd (one_sub_concentration_le_prod_measureReal μ δ)
  have hA0 : (μ.prod μ) (farDiag δ) ≠ 0 := fun h0 ↦ by simp [Measure.real, h0] at hp_pos
  have hint_f : Integrable (fun p : ℝ × ℝ ↦ 1 - Real.cos (t * (p.fst - p.snd))) (μ.prod μ) :=
    Integrable.mono' (integrable_const (2 : ℝ)) (by fun_prop) (ae_of_all _ fun p ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 (Real.cos_le_one _))]
      linarith [Real.neg_one_le_cos (t * (p.fst - p.snd))])
  have hrestrict : ∫ p in farDiag δ, (1 - Real.cos (t * (p.fst - p.snd))) ∂(μ.prod μ) ≤
      1 - ‖charFun μ t‖ ^ 2 := by
    rw [one_sub_norm_sq_charFun_eq_integral_prod]
    exact setIntegral_le_integral hint_f (ae_of_all _ fun _ ↦ sub_nonneg.2 (Real.cos_le_one _))
  have havg_eq : -β * ⨍ p in farDiag δ, (1 - Real.cos (t * (p.fst - p.snd))) ∂(μ.prod μ) =
      -(D / (2 * d)) * ∫ p in farDiag δ, (1 - Real.cos (t * (p.fst - p.snd))) ∂(μ.prod μ) := by
    rw [setAverage_eq, smul_eq_mul]
    simp only [β, Measure.real] at hp_pos ⊢; field_simp [hp_pos.ne']
  have hstep1 : Real.exp (-(D / (2 * d)) * (1 - ‖charFun μ t‖ ^ 2)) ≤
      Real.exp (-β * ⨍ p in farDiag δ, (1 - Real.cos (t * (p.fst - p.snd))) ∂(μ.prod μ)) := by
    have hcoeff : 0 ≤ D / (2 * d) := by positivity
    rw [havg_eq]; exact Real.exp_le_exp.2 (by nlinarith)
  have hconv : ConvexOn ℝ univ (fun u : ℝ ↦ Real.exp (-β * u)) := by
    simpa [Function.comp_def] using convexOn_exp.comp_linearMap (LinearMap.mul ℝ ℝ (-β))
  have hjensen := hconv.map_set_average_le (by fun_prop) isClosed_univ hA0 (measure_ne_top _ _)
    (ae_of_all _ fun _ ↦ mem_univ _) hint_f.integrableOn
    (Integrable.mono' (integrable_const (1 : ℝ)) (by fun_prop) (ae_of_all _ fun _ ↦ by
      dsimp only [Function.comp_apply]; rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (by positivity))
        (sub_nonneg.2 (Real.cos_le_one _)))))
  simpa only [setAverage_eq, smul_eq_mul, Measure.real] using hstep1.trans hjensen

private lemma intervalIntegrable_exp_neg_one_sub_norm_sq (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {c a b : ℝ} (hc : 0 ≤ c) :
    IntervalIntegrable (fun t ↦ Real.exp (-c * (1 - ‖charFun μ t‖ ^ 2))) volume a b :=
  IntervalIntegrable.mono_fun' (g := fun _ ↦ (1 : ℝ)) (by simp)
    (Continuous.comp_aestronglyMeasurable (g := fun r : ℝ ↦ Real.exp (-c * (1 - r ^ 2)))
      (by fun_prop) (stronglyMeasurable_charFun (μ := μ)).norm.aestronglyMeasurable)
    (ae_of_all _ fun t ↦ by
      dsimp only; rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have hle1 : ‖charFun μ t‖ ^ 2 ≤ 1 := by
        simpa using pow_le_pow_left₀ (norm_nonneg _) (norm_charFun_le_one (μ := μ) t) 2
      exact Real.exp_le_one_iff.2
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hc) (sub_nonneg.2 hle1)))

private lemma integrable_exp_neg_cos_prod (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {a β δ : ℝ} (hβ : 0 ≤ β) :
    Integrable
      (fun q : ℝ × (ℝ × ℝ) ↦ Real.exp (-β * (1 - Real.cos (q.fst * (q.snd.fst - q.snd.snd)))))
      ((volume.restrict (Ioc (-a) a)).prod ((μ.prod μ).restrict (farDiag δ))) :=
  Integrable.mono' (integrable_const (1 : ℝ)) (by fun_prop) (ae_of_all _ fun _ ↦ by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hβ)
      (sub_nonneg.2 (Real.cos_le_one _))))

private lemma integral_setIntegral_exp_neg_cos_le (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {δ β D : ℝ} (hδ : 0 < δ) (hβ : 0 < β) (hD : 0 < D) (h2β : D ≤ 2 * β)
    (hp_pos : 0 < (μ.prod μ).real (farDiag δ)) :
    let a : ℝ := Real.pi / δ
    ((μ.prod μ).real (farDiag δ))⁻¹ * ∫ t in Ioc (-a) a,
        (∫ p in farDiag δ, Real.exp (-β * (1 - Real.cos (t * (p.fst - p.snd)))) ∂(μ.prod μ)) ≤
      2 * a * Real.sqrt Real.pi / Real.sqrt D := by
  intro a
  have ha : 0 < a := div_pos Real.pi_pos hδ
  have hprod_int := integrable_exp_neg_cos_prod μ (a := a) (δ := δ) hβ.le
  rw [MeasureTheory.integral_integral_swap hprod_int]
  have hbound : ∀ p ∈ farDiag δ,
      ∫ t in Ioc (-a) a, Real.exp (-β * (1 - Real.cos (t * (p.fst - p.snd)))) ≤
        2 * a * Real.sqrt Real.pi / Real.sqrt D := fun p hp ↦ by
    rw [← intervalIntegral.integral_of_le (by linarith)]
    have hay : Real.pi ≤ a * |p.fst - p.snd| :=
      (show Real.pi = a * δ by simp [a, div_mul_cancel₀ _ hδ.ne']).trans_le
        (mul_le_mul_of_nonneg_left hp ha.le)
    exact (integral_exp_neg_one_sub_cos_mul_le ha hβ hay).trans
      (div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.2 hD) (Real.sqrt_le_sqrt h2β))
  have hle := setIntegral_mono_on hprod_int.integral_prod_right
    (integrableOn_const (hs := measure_ne_top _ _)) (measurableSet_farDiag δ) hbound
  rw [setIntegral_const, smul_eq_mul] at hle
  exact (mul_le_mul_of_nonneg_left hle (inv_nonneg.2 hp_pos.le)).trans_eq
    (inv_mul_cancel_left₀ hp_pos.ne' _)

private lemma integral_exp_neg_one_sub_norm_sq_charFun_le (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {δ D : ℝ} (hδ : 0 < δ) (hD : 0 < D)
    (hd : 0 < 1 - μ.toProbabilityMeasure.concentration δ) :
    ∫ t in (-Real.pi / δ)..(Real.pi / δ),
        Real.exp (-(D / (2 * (1 - μ.toProbabilityMeasure.concentration δ))) *
          (1 - ‖charFun μ t‖ ^ 2)) ≤
      2 * Real.pi * Real.sqrt Real.pi / (δ * Real.sqrt D) := by
  set a : ℝ := Real.pi / δ
  set d : ℝ := 1 - μ.toProbabilityMeasure.concentration δ
  set β : ℝ := (D / (2 * d)) * (μ.prod μ).real (farDiag δ)
  have ha : 0 < a := div_pos Real.pi_pos hδ
  have hp_pos : 0 < (μ.prod μ).real (farDiag δ) :=
    lt_of_lt_of_le hd (one_sub_concentration_le_prod_measureReal μ δ)
  have h2β : D ≤ 2 * β := by
    have h1 : D / 2 ≤ β :=
      (show D / 2 = (D / (2 * d)) * d by field_simp [hd.ne']).trans_le
        (mul_le_mul_of_nonneg_left (one_sub_concentration_le_prod_measureReal μ δ) (by positivity))
    linarith
  have hβ_pos : 0 < β := by linarith
  rw [show -Real.pi / δ = -a by simp [a, neg_div], intervalIntegral.integral_of_le (by linarith)]
  have hstep1 : ∫ t in Ioc (-a) a, Real.exp (-(D / (2 * d)) * (1 - ‖charFun μ t‖ ^ 2)) ≤
      ((μ.prod μ).real (farDiag δ))⁻¹ * ∫ t in Ioc (-a) a,
        (∫ p in farDiag δ, Real.exp (-β * (1 - Real.cos (t * (p.fst - p.snd)))) ∂(μ.prod μ)) := by
    rw [← integral_const_mul]
    exact integral_mono
      (intervalIntegrable_exp_neg_one_sub_norm_sq μ (a := -a) (b := a) (by positivity)).left
      ((integrable_exp_neg_cos_prod μ (a := a) (δ := δ) hβ_pos.le).integral_prod_left.const_mul _)
      fun t ↦ exp_neg_one_sub_norm_sq_charFun_le_setAverage μ hD hd t
  exact (hstep1.trans (integral_setIntegral_exp_neg_cos_le μ hδ hβ_pos hD h2β hp_pos)).trans_eq
    (by ring)

end SingleVariable

section KolmogorovRogozin

private lemma norm_le_exp_neg_one_sub_sq_div_two {r : ℝ} (hr0 : 0 ≤ r) :
    r ≤ Real.exp (-(1 - r ^ 2) / 2) := by
  have h2 := Real.sqrt_le_sqrt (by linarith [Real.add_one_le_exp (r ^ 2 - 1)] :
    r ^ 2 ≤ Real.exp (r ^ 2 - 1))
  rw [Real.sqrt_sq hr0, ← Real.exp_half] at h2
  convert h2 using 2; ring

private lemma sum_filter_pos_div_eq_one {ι : Type*} (s : Finset ι) (d : ι → ℝ)
    (hd : ∀ j ∈ s, 0 ≤ d j) (hD : 0 < ∑ j ∈ s, d j) :
    open scoped Classical in ∑ j ∈ s.filter (fun j ↦ 0 < d j), d j / (∑ k ∈ s, d k) = 1 := by
  classical
  have hsplit := Finset.sum_filter_add_sum_filter_not s (fun j ↦ 0 < d j) d
  have hzero : ∑ j ∈ s.filter (fun j ↦ ¬0 < d j), d j = 0 :=
    Finset.sum_eq_zero fun j hj ↦
      le_antisymm (not_lt.1 (Finset.mem_filter.1 hj).right) (hd j (Finset.mem_filter.1 hj).left)
  rw [← Finset.sum_div, show ∑ j ∈ s.filter (fun j ↦ 0 < d j), d j = ∑ j ∈ s, d j by linarith,
    div_self hD.ne']

private lemma prod_norm_charFun_le_sum_exp {ι : Type*} (s : Finset ι) (μ : ι → Measure ℝ)
    [∀ j, IsProbabilityMeasure (μ j)] {δ : ℝ}
    (hD : 0 < ∑ j ∈ s, (1 - (μ j).toProbabilityMeasure.concentration δ)) (t : ℝ) :
    open scoped Classical in
    ∏ j ∈ s, ‖charFun (μ j) t‖ ≤
      ∑ j ∈ s.filter (fun j ↦ 0 < 1 - (μ j).toProbabilityMeasure.concentration δ),
        ((1 - (μ j).toProbabilityMeasure.concentration δ) /
          ∑ k ∈ s, (1 - (μ k).toProbabilityMeasure.concentration δ)) *
        Real.exp (-((∑ k ∈ s, (1 - (μ k).toProbabilityMeasure.concentration δ)) /
            (2 * (1 - (μ j).toProbabilityMeasure.concentration δ))) *
          (1 - ‖charFun (μ j) t‖ ^ 2)) := by
  classical
  set d := fun j ↦ 1 - (μ j).toProbabilityMeasure.concentration δ
  set D := ∑ j ∈ s, d j
  set sPos := s.filter fun j ↦ 0 < d j
  have hsum_w : ∑ j ∈ sPos, d j / D = 1 :=
    sum_filter_pos_div_eq_one s d
      (fun j _ ↦ sub_nonneg.2 ((μ j).toProbabilityMeasure.concentration_le_one _)) hD
  have hdrop : ∏ j ∈ s, ‖charFun (μ j) t‖ ≤ ∏ j ∈ sPos, ‖charFun (μ j) t‖ := by
    rw [← Finset.prod_filter_mul_prod_filter_not s (fun j ↦ 0 < d j)]
    exact mul_le_of_le_one_right (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
      (Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ norm_charFun_le_one t))
  have hexp : ∏ j ∈ sPos, ‖charFun (μ j) t‖ ≤
      Real.exp (∑ j ∈ sPos, (d j / D) * (-(D / (2 * d j)) * (1 - ‖charFun (μ j) t‖ ^ 2))) := by
    calc ∏ j ∈ sPos, ‖charFun (μ j) t‖
        ≤ ∏ j ∈ sPos, Real.exp (-(1 - ‖charFun (μ j) t‖ ^ 2) / 2) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
            (fun _ _ ↦ norm_le_exp_neg_one_sub_sq_div_two (norm_nonneg _))
      _ = Real.exp (∑ j ∈ sPos, -(1 - ‖charFun (μ j) t‖ ^ 2) / 2) := (Real.exp_sum _ _).symm
      _ = Real.exp (∑ j ∈ sPos, (d j / D) * (-(D / (2 * d j)) * (1 - ‖charFun (μ j) t‖ ^ 2))) :=
          congrArg Real.exp <| Finset.sum_congr rfl fun j hj ↦ by
            have hdj : d j ≠ 0 := (Finset.mem_filter.1 hj).right.ne'
            have hD0 : D ≠ 0 := hD.ne'
            field_simp [hD0, hdj]
  exact (hdrop.trans hexp).trans (convexOn_exp.map_sum_le (t := sPos) (w := fun j ↦ d j / D)
    (p := fun j ↦ -(D / (2 * d j)) * (1 - ‖charFun (μ j) t‖ ^ 2))
    (fun j hj ↦ div_nonneg (Finset.mem_filter.1 hj).right.le hD.le) hsum_w (fun _ _ ↦ mem_univ _))

private lemma intervalIntegrable_prod_norm_charFun {ι : Type*} (s : Finset ι)
    (μ : ι → Measure ℝ) [∀ j, IsProbabilityMeasure (μ j)] (a b : ℝ) :
    IntervalIntegrable (fun t ↦ ∏ j ∈ s, ‖charFun (μ j) t‖) volume a b :=
  IntervalIntegrable.mono_fun' (g := fun _ ↦ (1 : ℝ)) (by simp)
    ((Finset.stronglyMeasurable_prod s fun j _ ↦
      (stronglyMeasurable_charFun (μ := μ j)).norm).aestronglyMeasurable.congr
      (ae_of_all _ fun t ↦ Finset.prod_apply t s _))
    (ae_of_all _ fun t ↦ by
      dsimp only
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)]
      exact Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ norm_charFun_le_one t))

private lemma integral_prod_norm_charFun_le {ι : Type*} (s : Finset ι) (μ : ι → Measure ℝ)
    [∀ j, IsProbabilityMeasure (μ j)] {δ : ℝ} (hδ : 0 < δ)
    (hD : 0 < ∑ j ∈ s, (1 - (μ j).toProbabilityMeasure.concentration δ)) :
    ∫ t in (-Real.pi / δ)..(Real.pi / δ), ∏ j ∈ s, ‖charFun (μ j) t‖ ≤
      2 * Real.pi * Real.sqrt Real.pi /
        (δ * Real.sqrt (∑ j ∈ s, (1 - (μ j).toProbabilityMeasure.concentration δ))) := by
  classical
  set d := fun j ↦ 1 - (μ j).toProbabilityMeasure.concentration δ
  set D := ∑ j ∈ s, d j
  set sPos := s.filter fun j ↦ 0 < d j
  have hsum_w : ∑ j ∈ sPos, d j / D = 1 :=
    sum_filter_pos_div_eq_one s d
      (fun j _ ↦ sub_nonneg.2 ((μ j).toProbabilityMeasure.concentration_le_one _)) hD
  have hint_term : ∀ j ∈ sPos, IntervalIntegrable
      (fun t ↦ (d j / D) * Real.exp (-(D / (2 * d j)) * (1 - ‖charFun (μ j) t‖ ^ 2))) volume
      (-Real.pi / δ) (Real.pi / δ) := fun j hj ↦
    (intervalIntegrable_exp_neg_one_sub_norm_sq (μ j)
      (div_nonneg hD.le (by linarith [(Finset.mem_filter.1 hj).right]))).const_mul _
  have hint_sum : IntervalIntegrable
      (fun t ↦ ∑ j ∈ sPos, (d j / D) * Real.exp (-(D / (2 * d j)) * (1 - ‖charFun (μ j) t‖ ^ 2)))
      volume (-Real.pi / δ) (Real.pi / δ) := by
    convert IntervalIntegrable.sum sPos hint_term using 1; ext t; simp
  calc ∫ t in (-Real.pi / δ)..(Real.pi / δ), ∏ j ∈ s, ‖charFun (μ j) t‖
      ≤ ∫ t in (-Real.pi / δ)..(Real.pi / δ),
          ∑ j ∈ sPos, (d j / D) * Real.exp (-(D / (2 * d j)) * (1 - ‖charFun (μ j) t‖ ^ 2)) :=
        intervalIntegral.integral_mono_on (by rw [neg_div]; linarith [div_pos Real.pi_pos hδ])
          (intervalIntegrable_prod_norm_charFun s μ _ _) hint_sum
          fun t _ ↦ prod_norm_charFun_le_sum_exp s μ hD t
    _ = ∑ j ∈ sPos, (d j / D) * ∫ t in (-Real.pi / δ)..(Real.pi / δ),
          Real.exp (-(D / (2 * d j)) * (1 - ‖charFun (μ j) t‖ ^ 2)) := by
        rw [intervalIntegral.integral_finsetSum hint_term]
        exact Finset.sum_congr rfl fun _ _ ↦ intervalIntegral.integral_const_mul _ _
    _ ≤ ∑ j ∈ sPos, (d j / D) * (2 * Real.pi * Real.sqrt Real.pi / (δ * Real.sqrt D)) :=
        Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left
          (integral_exp_neg_one_sub_norm_sq_charFun_le (μ j) hδ hD (Finset.mem_filter.1 hj).right)
          (div_nonneg (Finset.mem_filter.1 hj).right.le hD.le)
    _ = 2 * Real.pi * Real.sqrt Real.pi / (δ * Real.sqrt D) := by
        rw [← Finset.sum_mul, hsum_w, one_mul]

/-- **Kolmogorov–Rogozin inequality** (multiplicative form with explicit constant): for any finite
family of mutually independent a.e. measurable real random variables `X j` (`j ∈ s`) and any real
radius `δ`,
`Q(law (∑ j ∈ s, X j), δ) * √(∑ j ∈ s, (1 - Q(law (X j), δ))) ≤ π² √π / 2`.
Because the square root is multiplied on the left, this holds without positivity assumptions on
`δ` or on the dispersion sum. -/
theorem concentration_finsetSum_mul_sqrt_le
    {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {s : Finset ι} {X : ι → Ω → ℝ}
    (hX_meas : ∀ j ∈ s, AEMeasurable (X j) P)
    (hX_indep : iIndepFun (s.restrict X) P) (δ : ℝ) :
    (P.map (fun ω ↦ ∑ j ∈ s, X j ω)).toProbabilityMeasure.concentration δ *
        Real.sqrt (∑ j ∈ s, (1 - (P.map (X j)).toProbabilityMeasure.concentration δ)) ≤
      Real.pi ^ 2 * Real.sqrt Real.pi / 2 := by
  rcases le_or_gt δ 0 with hδ | hδ
  · rw [ProbabilityMeasure.concentration_of_nonpos _ hδ, zero_mul]; positivity
  set D := ∑ j ∈ s, (1 - (P.map (X j)).toProbabilityMeasure.concentration δ)
  have hD_nonneg : 0 ≤ D := Finset.sum_nonneg fun j _ ↦
    sub_nonneg.2 ((P.map (X j)).toProbabilityMeasure.concentration_le_one _)
  rcases hD_nonneg.eq_or_lt with hD0 | hD
  · rw [← hD0, Real.sqrt_zero, mul_zero]; positivity
  have hcf : ∀ t : ℝ, ‖charFun (P.map (fun ω ↦ ∑ j ∈ s, X j ω)) t‖ =
      ∏ j ∈ s, ‖charFun (P.map (X j)) t‖ := fun t ↦ by
    rw [hX_indep.charFun_map_fun_finsetSum_eq_prod hX_meas, Finset.prod_apply, norm_prod]
  have hess := concentration_le_integral_norm_charFun
    (P.map (fun ω ↦ ∑ j ∈ s, X j ω)).toProbabilityMeasure δ
  simp_rw [Measure.coe_toProbabilityMeasure, hcf] at hess
  refine (le_div_iff₀ (Real.sqrt_pos.2 hD)).1 (hess.trans <|
    (mul_le_mul_of_nonneg_left (integral_prod_norm_charFun_le s (fun j ↦ P.map (X j)) hδ hD)
      (by positivity)).trans_eq ?_)
  change (Real.pi * δ / 4) * (2 * Real.pi * Real.sqrt Real.pi / (δ * Real.sqrt D)) = _
  field_simp [hδ.ne', (Real.sqrt_pos.2 hD).ne']; ring

/-- **Kolmogorov–Rogozin inequality** (explicit constant `π² √π / 2`): for any finite family of
mutually independent a.e. measurable real random variables `X j` (`j ∈ s`), any real radius `δ`,
and positive dispersion `D = ∑ j ∈ s, (1 - Q(law (X j), δ)) > 0`,
`Q(law (∑ j ∈ s, X j), δ) ≤ (π² √π / 2) / √D`. -/
theorem concentration_finsetSum_le
    {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {s : Finset ι} {X : ι → Ω → ℝ}
    (hX_meas : ∀ j ∈ s, AEMeasurable (X j) P)
    (hX_indep : iIndepFun (s.restrict X) P) (δ : ℝ)
    (hD : 0 < ∑ j ∈ s, (1 - (P.map (X j)).toProbabilityMeasure.concentration δ)) :
    (P.map (fun ω ↦ ∑ j ∈ s, X j ω)).toProbabilityMeasure.concentration δ ≤
      (Real.pi ^ 2 * Real.sqrt Real.pi / 2) /
        Real.sqrt (∑ j ∈ s, (1 - (P.map (X j)).toProbabilityMeasure.concentration δ)) :=
  (le_div_iff₀ (Real.sqrt_pos.2 hD)).2 (concentration_finsetSum_mul_sqrt_le hX_meas hX_indep δ)

/-- **Kolmogorov–Rogozin inequality** (existential constant form): there exists an absolute
constant `C > 0` such that for every finite mutually independent family of a.e. measurable real
random variables `X j` (`j ∈ s`) on a probability space, every radius `δ : ℝ`, and positive total
dispersion `D = ∑ j ∈ s, (1 - Q(law (X j), δ)) > 0`, `Q(law (∑ j ∈ s, X j), δ) ≤ C / √D`.
For `D = 0`, see the separate trivial bound `ProbabilityMeasure.concentration_le_one`. -/
theorem kolmogorov_rogozin.{u, v} :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type u} {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {s : Finset ι} {X : ι → Ω → ℝ},
      (∀ j ∈ s, AEMeasurable (X j) P) →
      iIndepFun (s.restrict X) P →
      ∀ (δ : ℝ),
      0 < ∑ j ∈ s, (1 - (P.map (X j)).toProbabilityMeasure.concentration δ) →
      (P.map (fun ω ↦ ∑ j ∈ s, X j ω)).toProbabilityMeasure.concentration δ ≤
        C / Real.sqrt (∑ j ∈ s, (1 - (P.map (X j)).toProbabilityMeasure.concentration δ)) :=
  ⟨Real.pi ^ 2 * Real.sqrt Real.pi / 2, by positivity,
    fun hX_meas hX_indep δ hD ↦ concentration_finsetSum_le hX_meas hX_indep δ hD⟩

end KolmogorovRogozin

section Examples

private noncomputable def twoAtomMeasure : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ)

private instance : IsProbabilityMeasure twoAtomMeasure :=
  ⟨by simp [twoAtomMeasure, ENNReal.inv_two_add_inv_two]⟩

private lemma concentration_twoAtomMeasure_half :
    twoAtomMeasure.toProbabilityMeasure.concentration (1 / 2) = 1 / 2 := by
  have hmeas : ∀ u : ℝ, (twoAtomMeasure.toProbabilityMeasure : Measure ℝ).real
      (Ioo (u - 1 / 2) (u + 1 / 2)) =
      (if (0 : ℝ) ∈ Ioo (u - 1 / 2) (u + 1 / 2) then (1 / 2 : ℝ) else 0) +
      (if (1 : ℝ) ∈ Ioo (u - 1 / 2) (u + 1 / 2) then (1 / 2 : ℝ) else 0) := fun u ↦ by
    simp only [Measure.coe_toProbabilityMeasure, twoAtomMeasure, Measure.real, FunLike.coe_add,
      FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ measurableSet_Ioo, indicator_apply]
    split_ifs <;> simp [ENNReal.toReal_add]
  refine le_antisymm (ProbabilityMeasure.concentration_le_of_forall fun u ↦ ?_) ?_
  · rw [hmeas]
    split_ifs with h0 h1
    · exfalso; linarith [h0.left, h1.right]
    all_goals norm_num
  · have hle := ProbabilityMeasure.measureReal_Ioo_le_concentration
      twoAtomMeasure.toProbabilityMeasure 0 (1 / 2)
    rw [hmeas] at hle; norm_num at hle; exact hle

private noncomputable def fairBoolMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true

private instance : IsProbabilityMeasure fairBoolMeasure :=
  ⟨by simp [fairBoolMeasure, ENNReal.inv_two_add_inv_two]⟩

private lemma map_boolIndicator_fairBoolMeasure :
    fairBoolMeasure.map (fun b : Bool ↦ if b then (1 : ℝ) else 0) = twoAtomMeasure := by
  have hm : Measurable (fun b : Bool ↦ if b then (1 : ℝ) else 0) := Measurable.of_discrete
  unfold fairBoolMeasure twoAtomMeasure
  rw [Measure.map_add _ _ hm, Measure.map_smul, Measure.map_smul, Measure.map_dirac' hm,
    Measure.map_dirac' hm]
  · simp only [Bool.false_eq_true, ↓reduceIte]
  all_goals exact hm.aemeasurable

/-- Check: the symmetric two-atom law on `{0, 1}` has concentration `1 / 2` at radius `1 / 2`
(whereas closed intervals would give `1`). -/
example : twoAtomMeasure.toProbabilityMeasure.concentration (1 / 2) = 1 / 2 :=
  concentration_twoAtomMeasure_half

/-- Sharpness of `0 < D` in `concentration_finsetSum_le`: for a single constant random variable
`X 0 = 0` at radius `δ = 1`, `D = 0`, so `C / √D = 0 < 1 = Q(law (∑ X), 1)` for every `C`
(while `ProbabilityMeasure.concentration_le_one` provides the separate `≤ 1` bound). -/
example (C : ℝ) :
    let P : Measure Unit := Measure.dirac ()
    let X : Fin 1 → Unit → ℝ := fun _ _ ↦ 0
    ∑ j ∈ (Finset.univ : Finset (Fin 1)),
        (1 - (P.map (X j)).toProbabilityMeasure.concentration 1) = 0 ∧
      C / Real.sqrt (∑ j ∈ (Finset.univ : Finset (Fin 1)),
        (1 - (P.map (X j)).toProbabilityMeasure.concentration 1)) <
        (P.map (fun ω ↦ ∑ j ∈ (Finset.univ : Finset (Fin 1)),
          X j ω)).toProbabilityMeasure.concentration 1 := by
  intro P X
  have hdirac : (Measure.dirac (0 : ℝ)).toProbabilityMeasure = diracProba 0 := rfl
  simp [P, X, hdirac, ProbabilityMeasure.concentration_diracProba_of_pos 0 zero_lt_one]

/-- Sharpness of independence in `kolmogorov_rogozin`: without `iIndepFun`, no constant `C` can
bound `Q(law (∑ j ∈ s, X j), δ)` by `C / √D` — taking `n` identical copies of a fair `{0, 1}`
random variable at radius `δ = 1 / 2` gives `D = n / 2` while the sum still has concentration at
least `1 / 2`. -/
example (C : ℝ) :
    ∃ (n : ℕ) (P : Measure Bool) (_ : IsProbabilityMeasure P) (X : Fin n → Bool → ℝ),
      (∀ j ∈ (Finset.univ : Finset (Fin n)), AEMeasurable (X j) P) ∧
      0 < ∑ j ∈ (Finset.univ : Finset (Fin n)),
        (1 - (P.map (X j)).toProbabilityMeasure.concentration (1 / 2)) ∧
      C / Real.sqrt (∑ j ∈ (Finset.univ : Finset (Fin n)),
        (1 - (P.map (X j)).toProbabilityMeasure.concentration (1 / 2))) <
        (P.map (fun ω ↦ ∑ j ∈ (Finset.univ : Finset (Fin n)),
          X j ω)).toProbabilityMeasure.concentration (1 / 2) := by
  let n : ℕ := Nat.floor (8 * C ^ 2) + 1
  let X : Fin n → Bool → ℝ := fun _ b ↦ if b then 1 else 0
  have hD : ∑ j ∈ (Finset.univ : Finset (Fin n)),
      (1 - (fairBoolMeasure.map (X j)).toProbabilityMeasure.concentration (1 / 2)) =
        (n : ℝ) / 2 := by
    simp only [X, map_boolIndicator_fairBoolMeasure, concentration_twoAtomMeasure_half]; simp; ring
  have hQ_ge : (1 / 2 : ℝ) ≤ (fairBoolMeasure.map
      (fun ω ↦ ∑ j ∈ (Finset.univ : Finset (Fin n)), X j ω)).toProbabilityMeasure.concentration
        (1 / 2) := by
    refine le_trans ?_ (ProbabilityMeasure.measureReal_Ioo_le_concentration _ 0 (1 / 2))
    simp only [Measure.coe_toProbabilityMeasure, Measure.real,
      Measure.map_apply Measurable.of_discrete measurableSet_Ioo]
    have hsub : ({false} : Set Bool) ⊆ (fun ω ↦ ∑ j ∈ (Finset.univ : Finset (Fin n)), X j ω) ⁻¹'
        Ioo ((0 : ℝ) - 1 / 2) (0 + 1 / 2) := fun b hb ↦ by simp [Set.mem_singleton_iff.1 hb, X]
    exact le_trans (by simp [fairBoolMeasure])
      (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub))
  refine ⟨n, fairBoolMeasure, inferInstance, X, fun _ _ ↦ Measurable.of_discrete.aemeasurable,
    by rw [hD]; positivity, ?_⟩
  rw [hD]
  have hlt : 8 * C ^ 2 < (n : ℝ) := by push_cast [n]; exact Nat.lt_floor_add_one (8 * C ^ 2)
  have hsq : C < (1 / 2) * Real.sqrt ((n : ℝ) / 2) := by
    rcases le_or_gt C 0 with hC | hC
    · exact hC.trans_lt (by positivity)
    · rw [← Real.sqrt_sq hC.le, show (1 / 2 : ℝ) * Real.sqrt ((n : ℝ) / 2) =
        Real.sqrt ((n : ℝ) / 8) by
          rw [show (n : ℝ) / 8 = (1 / 2) ^ 2 * ((n : ℝ) / 2) by ring,
            Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (sq_nonneg C) (by linarith)
  exact ((div_lt_iff₀ (Real.sqrt_pos.2 (by positivity))).2 hsq).trans_le hQ_ge

end Examples

end TauCeti.Probability
