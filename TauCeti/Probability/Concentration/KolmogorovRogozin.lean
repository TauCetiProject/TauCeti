/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Probability.Independence.Basic
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.LevyConcentration

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.Analysis.Bochner.CharFun.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.Esseen
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.Modulus

/-!
# The Kolmogorov–Rogozin concentration inequality

Building on the Lévy concentration function `MeasureTheory.ProbabilityMeasure.concentration`
(`Q(ν, δ) = sup_{u ∈ ℝ} ν.real (u - δ, u + δ)`) and Esseen's Fourier-analytic concentration
inequality `MeasureTheory.ProbabilityMeasure.concentration_le_integral_norm_charFun`, this file
proves the equal-radius Kolmogorov–Rogozin inequality for finite sums of mutually independent real
random variables.

## Main results

* `TauCeti.Probability.concentration_finsetSum_mul_sqrt_le`: multiplicative equal-radius
  Kolmogorov–Rogozin inequality with explicit constant `π² √π / 2`, holding without positivity
  assumptions on `δ` or on the dispersion sum.
* `TauCeti.Probability.concentration_finsetSum_le`: division form of the equal-radius
  Kolmogorov–Rogozin inequality with explicit constant `π² √π / 2`.
* `TauCeti.Probability.kolmogorov_rogozin`: existential-constant form of the equal-radius real
  Kolmogorov–Rogozin inequality for finite mutually independent families of a.e. measurable real
  random variables.

## Implementation notes

The proof combines Esseen's Fejér-kernel inequality on `[-π / δ, π / δ]` with the elementary bound
`r ≤ exp (-(1 - r²) / 2)` and convexity of `exp` (avoiding generalized Hölder inequalities and
compound Poisson laws). For each active summand `j` (`d j = 1 - Q(law (X j), δ) > 0`), applying the
exponential conditioning bound `Finset.exp_neg_mul_sum_one_sub_norm_charFun_sq_le_setAverage` on
`{w | δ ≤ |w|}` for the symmetrized law, swapping integrals by Fubini, and bounding the resulting
`2π`-periodic exponential-cosine integral by a Gaussian integral yields the uniform bound
`2 π √π / (δ √D)`.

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

private lemma integral_exp_neg_one_sub_cos_mul_le {a β y : ℝ} (hβ : 0 < β)
    (hy : Real.pi ≤ a * |y|) :
    ∫ t in (-a)..a, Real.exp (-β * (1 - Real.cos (t * y))) ≤
      2 * a * Real.sqrt Real.pi / Real.sqrt (2 * β) := by
  have ha : 0 < a := pos_of_mul_pos_left (Real.pi_pos.trans_le hy) (abs_nonneg y)
  have hy_pos : 0 < |y| := pos_of_mul_pos_right (Real.pi_pos.trans_le hy) ha.le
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
  have hper_m : ∫ s in (-((m : ℝ) * Real.pi))..((m : ℝ) * Real.pi), g s =
      (m : ℝ) * ∫ s in (-Real.pi)..Real.pi, g s := by
    have htop : -((m : ℝ) * Real.pi) + (m : ℤ) • (2 * Real.pi) = (m : ℝ) * Real.pi := by
      simp [zsmul_eq_mul]; ring
    nth_rw 2 [← htop]
    rw [hg_per.intervalIntegral_add_zsmul_eq' (m : ℤ) (-((m : ℝ) * Real.pi)), zsmul_eq_mul,
      Int.cast_natCast, hg_per.intervalIntegral_add_eq (-((m : ℝ) * Real.pi)) (-Real.pi)]
    congr 2; ring
  have henlarge : ∫ s in (-(a * |y|))..(a * |y|), g s ≤
      (m : ℝ) * ∫ s in (-Real.pi)..Real.pi, g s := by
    rw [← hper_m, intervalIntegral.integral_of_le (by nlinarith),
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

private lemma integrable_exp_neg_one_sub_cos_mul_prod (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (a β : ℝ) :
    Integrable (fun q : ℝ × ℝ ↦ Real.exp (-β * (1 - Real.cos (q.fst * q.snd))))
      ((volume.restrict (Ioc (-a) a)).prod ρ) :=
  Integrable.of_bound (by fun_prop : Continuous _).aestronglyMeasurable (Real.exp (2 * |β|))
    (ae_of_all _ fun q ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
      have h0 : 0 ≤ 1 - Real.cos (q.fst * q.snd) := sub_nonneg.2 (Real.cos_le_one _)
      have h2 : 1 - Real.cos (q.fst * q.snd) ≤ 2 := by
        linarith [Real.neg_one_le_cos (q.fst * q.snd)]
      nlinarith [neg_le_abs β, le_abs_self β])

private lemma integral_setIntegral_exp_neg_cos_le (ρ : Measure ℝ) {δ β D : ℝ}
    (hδ : 0 ≤ δ) (hD : 0 < D) (h2β : D ≤ 2 * β) :
    (ρ.real {w | δ ≤ |w|})⁻¹ * ∫ t in Ioc (-(Real.pi / δ)) (Real.pi / δ),
        (∫ w in {w | δ ≤ |w|}, Real.exp (-β * (1 - Real.cos (t * w))) ∂ρ) ≤
      2 * (Real.pi / δ) * Real.sqrt Real.pi / Real.sqrt D := by
  rcases hδ.eq_or_lt with rfl | hδ
  · simp
  set A : Set ℝ := {w | δ ≤ |w|}
  rcases measureReal_nonneg (μ := ρ) (s := A).eq_or_lt with hA0 | hp_pos
  · rw [← hA0, inv_zero, zero_mul]; positivity
  have hA_ne_top : ρ A ≠ ⊤ := fun htop ↦ by simp [Measure.real, htop] at hp_pos
  have : IsFiniteMeasure (ρ.restrict A) := ⟨by simpa using hA_ne_top.lt_top⟩
  set a : ℝ := Real.pi / δ
  have ha : 0 < a := div_pos Real.pi_pos hδ
  have hβ : 0 < β := by linarith
  have hA : MeasurableSet A := measurableSet_le measurable_const continuous_abs.measurable
  have hprod_int := integrable_exp_neg_one_sub_cos_mul_prod (ρ.restrict A) a β
  rw [MeasureTheory.integral_integral_swap hprod_int]
  have hbound : ∀ w ∈ A, ∫ t in Ioc (-a) a, Real.exp (-β * (1 - Real.cos (t * w))) ≤
      2 * a * Real.sqrt Real.pi / Real.sqrt D := fun w hw ↦ by
    rw [← intervalIntegral.integral_of_le (by linarith)]
    have hay : Real.pi ≤ a * |w| :=
      (show Real.pi = a * δ by simp [a, div_mul_cancel₀ _ hδ.ne']).trans_le
        (mul_le_mul_of_nonneg_left hw ha.le)
    exact (integral_exp_neg_one_sub_cos_mul_le hβ hay).trans
      (div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.2 hD) (Real.sqrt_le_sqrt h2β))
  have hle := setIntegral_mono_on hprod_int.integral_prod_right
    (integrableOn_const (hs := hA_ne_top)) hA hbound
  rw [setIntegral_const, smul_eq_mul] at hle
  exact (mul_le_mul_of_nonneg_left hle (inv_nonneg.2 hp_pos.le)).trans_eq
    (inv_mul_cancel_left₀ hp_pos.ne' _)

private lemma integral_exp_neg_one_sub_norm_sq_charFun_le (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {δ D : ℝ} (hδ : 0 ≤ δ) (hD : 0 < D)
    (hd : 0 < 1 - μ.toProbabilityMeasure.concentration δ) :
    ∫ t in (-Real.pi / δ)..(Real.pi / δ),
        Real.exp (-(D / (2 * (1 - μ.toProbabilityMeasure.concentration δ))) *
          (1 - ‖charFun μ t‖ ^ 2)) ≤
      2 * Real.pi * Real.sqrt Real.pi / (δ * Real.sqrt D) := by
  rcases hδ.eq_or_lt with rfl | hδ
  · simp
  set ρ := (μ.prod μ).map fun p : ℝ × ℝ ↦ p.1 - p.2
  set A : Set ℝ := {w | δ ≤ |w|}
  set a : ℝ := Real.pi / δ
  set d : ℝ := 1 - μ.toProbabilityMeasure.concentration δ
  set β : ℝ := (D / (2 * d)) * ρ.real A
  have ha : 0 < a := div_pos Real.pi_pos hδ
  have hρ_ge : d ≤ ρ.real A := TauCeti.le_measureReal_map_sub_prod_setOf_le_abs fun v ↦ by
    rw [Real.ball_eq_Ioo, sub_sub_cancel]
    exact ProbabilityMeasure.measureReal_Ioo_le_concentration μ.toProbabilityMeasure v δ
  have hp_pos : 0 < ρ.real A := lt_of_lt_of_le hd hρ_ge
  have hρA : ρ A ≠ 0 := fun h0 ↦ by simp [Measure.real, h0] at hp_pos
  have h2β : D ≤ 2 * β := by
    have h1 : D / 2 ≤ β :=
      (show D / 2 = (D / (2 * d)) * d by field_simp [hd.ne']).trans_le
        (mul_le_mul_of_nonneg_left hρ_ge (by positivity))
    linarith
  have hprod_int := integrable_exp_neg_one_sub_cos_mul_prod (ρ.restrict A) a β
  rw [show -Real.pi / δ = -a by simp [a, neg_div], intervalIntegral.integral_of_le (by linarith)]
  have hstep1 : ∫ t in Ioc (-a) a, Real.exp (-(D / (2 * d)) * (1 - ‖charFun μ t‖ ^ 2)) ≤
      (ρ.real A)⁻¹ * ∫ t in Ioc (-a) a,
        (∫ w in A, Real.exp (-β * (1 - Real.cos (t * w))) ∂ρ) := by
    rw [← integral_const_mul]
    refine integral_mono (by fun_prop : Continuous _).integrableOn_Ioc
      (hprod_int.integral_prod_left.const_mul _) fun t ↦ ?_
    simpa [setAverage_eq, smul_eq_mul, neg_mul, ρ, A, β] using
      ({()} : Finset Unit).exp_neg_mul_sum_one_sub_norm_charFun_sq_le_setAverage (μ := μ)
        (fun _ ↦ t) (a := D / (2 * d)) (by positivity) (A := A) hρA
  exact (hstep1.trans (integral_setIntegral_exp_neg_cos_le ρ hδ.le hD h2β)).trans_eq (by ring)

end SingleVariable

section KolmogorovRogozin

private lemma sum_filter_pos_div_eq_one {ι : Type*} (s : Finset ι) (d : ι → ℝ)
    (hd : ∀ j ∈ s, 0 ≤ d j) (hD : ∑ j ∈ s, d j ≠ 0) :
    open scoped Classical in ∑ j ∈ s.filter (fun j ↦ 0 < d j), d j / (∑ k ∈ s, d k) = 1 := by
  classical
  rw [← Finset.sum_div, Finset.sum_filter_of_ne fun j hj h ↦ (hd j hj).lt_of_ne' h, div_self hD]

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
      (fun j _ ↦ sub_nonneg.2 ((μ j).toProbabilityMeasure.concentration_le_one _)) hD.ne'
  have hdrop : ∏ j ∈ s, ‖charFun (μ j) t‖ ≤ ∏ j ∈ sPos, ‖charFun (μ j) t‖ := by
    rw [← Finset.prod_filter_mul_prod_filter_not s (fun j ↦ 0 < d j)]
    exact mul_le_of_le_one_right (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
      (Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ norm_charFun_le_one t))
  have hexp : ∏ j ∈ sPos, ‖charFun (μ j) t‖ ≤
      Real.exp (∑ j ∈ sPos, (d j / D) * (-(D / (2 * d j)) * (1 - ‖charFun (μ j) t‖ ^ 2))) := by
    calc ∏ j ∈ sPos, ‖charFun (μ j) t‖
        ≤ ∏ j ∈ sPos, Real.exp (-(1 - ‖charFun (μ j) t‖ ^ 2) / 2) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ by
            nlinarith [Real.add_one_le_exp (-(1 - ‖charFun (μ j) t‖ ^ 2) / 2),
              sq_nonneg (‖charFun (μ j) t‖ - 1)]
      _ = Real.exp (∑ j ∈ sPos, -(1 - ‖charFun (μ j) t‖ ^ 2) / 2) := (Real.exp_sum _ _).symm
      _ = Real.exp (∑ j ∈ sPos, (d j / D) * (-(D / (2 * d j)) * (1 - ‖charFun (μ j) t‖ ^ 2))) :=
          congrArg Real.exp <| Finset.sum_congr rfl fun j hj ↦ by
            have hdj : d j ≠ 0 := (Finset.mem_filter.1 hj).right.ne'
            have hD0 : D ≠ 0 := hD.ne'
            field_simp [hD0, hdj]
  exact (hdrop.trans hexp).trans (convexOn_exp.map_sum_le (t := sPos) (w := fun j ↦ d j / D)
    (p := fun j ↦ -(D / (2 * d j)) * (1 - ‖charFun (μ j) t‖ ^ 2))
    (fun j hj ↦ div_nonneg (Finset.mem_filter.1 hj).right.le hD.le) hsum_w (fun _ _ ↦ mem_univ _))

private lemma integral_prod_norm_charFun_le {ι : Type*} (s : Finset ι) (μ : ι → Measure ℝ)
    [∀ j, IsProbabilityMeasure (μ j)] {δ : ℝ} (hδ : 0 ≤ δ)
    (hD : 0 < ∑ j ∈ s, (1 - (μ j).toProbabilityMeasure.concentration δ)) :
    ∫ t in (-Real.pi / δ)..(Real.pi / δ), ∏ j ∈ s, ‖charFun (μ j) t‖ ≤
      2 * Real.pi * Real.sqrt Real.pi /
        (δ * Real.sqrt (∑ j ∈ s, (1 - (μ j).toProbabilityMeasure.concentration δ))) := by
  classical
  rcases hδ.eq_or_lt with rfl | hδ
  · simp
  set d := fun j ↦ 1 - (μ j).toProbabilityMeasure.concentration δ
  set D := ∑ j ∈ s, d j
  set sPos := s.filter fun j ↦ 0 < d j
  have hsum_w : ∑ j ∈ sPos, d j / D = 1 :=
    sum_filter_pos_div_eq_one s d
      (fun j _ ↦ sub_nonneg.2 ((μ j).toProbabilityMeasure.concentration_le_one _)) hD.ne'
  have hint_term : ∀ j ∈ sPos, IntervalIntegrable
      (fun t ↦ (d j / D) * Real.exp (-(D / (2 * d j)) * (1 - ‖charFun (μ j) t‖ ^ 2))) volume
      (-Real.pi / δ) (Real.pi / δ) := fun j _ ↦ (by fun_prop : Continuous _).intervalIntegrable _ _
  calc ∫ t in (-Real.pi / δ)..(Real.pi / δ), ∏ j ∈ s, ‖charFun (μ j) t‖
      ≤ ∫ t in (-Real.pi / δ)..(Real.pi / δ),
          ∑ j ∈ sPos, (d j / D) * Real.exp (-(D / (2 * d j)) * (1 - ‖charFun (μ j) t‖ ^ 2)) :=
        intervalIntegral.integral_mono_on (by rw [neg_div]; linarith [div_pos Real.pi_pos hδ])
          ((by fun_prop : Continuous _).intervalIntegrable _ _)
          ((by fun_prop : Continuous _).intervalIntegrable _ _)
          fun t _ ↦ prod_norm_charFun_le_sum_exp s μ hD t
    _ = ∑ j ∈ sPos, (d j / D) * ∫ t in (-Real.pi / δ)..(Real.pi / δ),
          Real.exp (-(D / (2 * d j)) * (1 - ‖charFun (μ j) t‖ ^ 2)) := by
        rw [intervalIntegral.integral_finsetSum hint_term]
        exact Finset.sum_congr rfl fun _ _ ↦ intervalIntegral.integral_const_mul _ _
    _ ≤ ∑ j ∈ sPos, (d j / D) * (2 * Real.pi * Real.sqrt Real.pi / (δ * Real.sqrt D)) :=
        Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left
          (integral_exp_neg_one_sub_norm_sq_charFun_le (μ j) hδ.le hD
            (Finset.mem_filter.1 hj).right)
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
  have hess := (P.map (fun ω ↦ ∑ j ∈ s, X j ω)).toProbabilityMeasure
    |>.concentration_le_integral_norm_charFun δ
  simp_rw [Measure.coe_toProbabilityMeasure, hcf] at hess
  have hI : ∫ t in (-Real.pi / δ)..(Real.pi / δ), ∏ j ∈ s, ‖charFun (P.map (X j)) t‖ ≤
      2 * Real.pi * Real.sqrt Real.pi / (δ * Real.sqrt D) :=
    integral_prod_norm_charFun_le s (fun j ↦ P.map (X j)) hδ.le hD
  refine (le_div_iff₀ (Real.sqrt_pos.2 hD)).1 (hess.trans <|
    (mul_le_mul_of_nonneg_left hI (by positivity)).trans_eq ?_)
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

end TauCeti.Probability
