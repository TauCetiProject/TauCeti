/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomizedSmoothing.MonteCarlo
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.SpecialFunctions.Gaussian.DecimalBounds

/-!
# Checks for Monte Carlo certification

With no samples the hit count and the Clopper–Pearson bound are `0`, so nothing is certified.
For a constant classifier every sample is a hit, the bound is `α ^ (1 / N)`, and the certificate
is true. At level `α = 0` the bound is `0`, so the failure event is empty. A constant selection
rule reduces the selection stage to a fixed class, and with an empty selection sample every rule
is constant. The selection sample must be independent of the estimation sample: with one sample at
level `3 / 4`, reading the class from the estimation sample itself makes a half-space classifier
with `x` on its boundary fail with probability `1`, while the same rule applied to an independent
sample fails with probability at most `3 / 4`. With one sample at level `3 / 4` the largest radius
is `σ Φ⁻¹ (3 / 4)`, and at level `1 / 2` no radius is returned. Two-point halfspace samples also
check the requested class and the convention at the decision boundary. With `100000` samples at
level `1 / 1000` the cap `Φ⁻¹ ((1 / 1000) ^ (1 / 100000))` lies in `(3.80, 3.83)`, so every
returned radius is below `3.83 σ`, while a constant classifier returns a radius above `3.8 σ`.
The decimal bounds come from the Mills ratio bounds on the Gaussian tail and the decimal values
of `log 2`, `e⁻¹` and `(2π)^{-1/2}`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped RealInnerProductSpace
open TauCeti.Probability TauCeti.Probability.RandomizedSmoothing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/- With `N = 0` samples the hit count and the bound are `0`, and the failure event is empty. -/
example {k : ℕ} (σ : ℝ) (C : E → Fin k) (x : E) (A : Fin k) {α : ℝ} (hα : α < 1)
    (ω : Fin 0 → E) :
    hitCount σ C x A ω = 0 ∧ cpLower α 0 (hitCount σ C x A ω) = 0 ∧
      certifyFailure σ C x A α 0 = ∅ := by
  have h0 : ∀ ω : Fin 0 → E, hitCount σ C x A ω = 0 := fun ω => Nat.le_zero.1 (hitCount_le ..)
  refine ⟨h0 ω, by rw [h0, cpLower_zero hα], eq_empty_of_forall_notMem fun ω' hω' => ?_⟩
  have := ((mem_certifyFailure_iff).1 hω').1
  rw [h0, cpLower_zero hα] at this
  norm_num at this

/- A constant classifier `C ≡ A` with `N ≥ 1` samples: `K = N`, the bound is `α ^ (1 / N)`, and
the certificate is true, so the failure event is empty. -/
example {k N : ℕ} (hN : 1 ≤ N) (σ : ℝ) (x : E) (A : Fin k) {α : ℝ} (hα : α ∈ Ico 0 1)
    (ω : Fin N → E) :
    hitCount σ (fun _ => A) x A ω = N ∧
      cpLower α N (hitCount σ (fun _ => A) x A ω) = α ^ ((1 : ℝ) / N) ∧
      certifyFailure σ (fun _ => A) x A α N = ∅ := by
  refine ⟨by simp, by rw [hitCount_const_self, cpLower_self hα.1 hα.2.le hN], ?_⟩
  exact eq_empty_of_forall_notMem fun _ hω =>
    ((mem_certifyFailure_iff).1 hω).2 smoothCertified_const

/- At level `α = 0` the bound is `0` for every sample, and the failure event is empty. -/
example {k N : ℕ} (σ : ℝ) (C : E → Fin k) (x : E) (A : Fin k) :
    certifyFailure σ C x A 0 N = ∅ := by
  refine eq_empty_of_forall_notMem fun ω hω => ?_
  have := ((mem_certifyFailure_iff).1 hω).1
  rw [cpLower_eq_zero_of_nonpos le_rfl (hitCount_le σ C x A ω)] at this
  norm_num at this

/- The guarantee at level `α = 1 / 20` for a measurable classifier. -/
example {k N : ℕ} (σ : ℝ) {C : E → Fin k} (hC : Measurable C) (x : E) (A : Fin k) :
    (Measure.pi fun _ : Fin N => stdGaussian E).real (certifyFailure σ C x A (1 / 20) N) ≤
      1 / 20 :=
  measureReal_certifyFailure_le hC σ x A N (by norm_num)

/- A constant selection rule reduces the selection stage to the fixed-class failure event. -/
example {k N₀ N : ℕ} (σ : ℝ) (C : E → Fin k) (x : E) (A : Fin k) (α : ℝ) :
    ((Measure.pi fun _ : Fin N₀ => stdGaussian E).prod
        (Measure.pi fun _ : Fin N => stdGaussian E)).real
      {ω | ω.2 ∈ certifyFailure σ C x ((fun _ => A) ω.1) α N} =
      (Measure.pi fun _ : Fin N => stdGaussian E).real (certifyFailure σ C x A α N) := by
  rw [show {ω : (Fin N₀ → E) × (Fin N → E) | ω.2 ∈ certifyFailure σ C x ((fun _ => A) ω.1) α N} =
      univ ×ˢ certifyFailure σ C x A α N by ext; simp, measureReal_prod_prod]
  simp

/- With an empty selection sample `N₀ = 0`, every selection rule is constant. -/
example {k : ℕ} (s : (Fin 0 → E) → Fin k) (ω₀ ω₀' : Fin 0 → E) : s ω₀ = s ω₀' := by
  rw [Subsingleton.elim ω₀ ω₀']

/- With one sample at level `3 / 4`, the largest returned radius is `σ Φ⁻¹ (3 / 4)`. -/
example {k : ℕ} {σ : ℝ} (hσ : 0 ≤ σ) (x : E) (A : Fin k) :
    IsGreatest {r | ∃ (C : E → Fin k) (ω : Fin 1 → E),
        1 / 2 < cpLower (3 / 4) 1 (hitCount σ C x A ω) ∧
        σ * (gaussianReal 0 1).quantile (cpLower (3 / 4) 1 (hitCount σ C x A ω)) = r}
      (σ * (gaussianReal 0 1).quantile (3 / 4)) := by
  simpa using isGreatest_mul_quantile_cpLower_hitCount (α := 3 / 4) (N := 1) hσ
    ⟨by norm_num, by norm_num⟩ le_rfl (by norm_num) x A

/- With one sample at level `1 / 2`, no radius is returned. -/
example {k : ℕ} (σ : ℝ) (C : E → Fin k) (x : E) (A : Fin k) (ω : Fin 1 → E) :
    ¬ 1 / 2 < cpLower (1 / 2) 1 (hitCount σ C x A ω) := fun h =>
  absurd ((exists_half_lt_cpLower_hitCount_iff ⟨by norm_num, by norm_num⟩ σ x A).1 ⟨C, ω, h⟩).2
    (by norm_num)

example : hitCount 1 (fun t : ℝ => if t ≤ 0 then (0 : Fin 2) else 1) 0 0
    ![-1, 1] = 1 := by
  rw [hitCount_eq_sum_indicator, Fin.sum_univ_two]
  norm_num [Set.indicator]

example : hitCount 1 (fun t : ℝ => if t ≤ 0 then (0 : Fin 2) else 1) 0 0
    ![-1, 0] = 2 := by
  rw [hitCount_eq_sum_indicator, Fin.sum_univ_two]
  norm_num [Set.indicator]

example : hitCount 1 (fun t : ℝ => if t ≤ 0 then (0 : Fin 2) else 1) 0 1
    ![-1, 0] = 0 := by
  rw [hitCount_eq_sum_indicator, Fin.sum_univ_two]
  norm_num [Set.indicator]

/- Independence of the two samples is needed. Take `N = 1`, `α = 3 / 4`, the two-class
half-space classifier whose boundary passes through `x`, and read the class `A = C (x + σ • ω 0)`
from the estimation sample itself. The only sample is then always a hit, so the bound is
`cpLower (3 / 4) 1 1 = 3 / 4 > 1 / 2` and the radius `σ Φ⁻¹ (3 / 4) > 0` is always returned,
while both classes have probability `1 / 2` at `x`: the failure event has probability
`1 > 3 / 4`. -/
example {σ : ℝ} (hσ : 0 < σ) {u : E} (hu : ‖u‖ = 1) (x : E) {C : E → Fin 2}
    (hCdef : C = fun y => if ⟪y, u⟫ ≤ ⟪x, u⟫ then 0 else 1) :
    (Measure.pi fun _ : Fin 1 => stdGaussian E).real
      {ω | ω ∈ certifyFailure σ C x (C (x + σ • ω 0)) (3 / 4) 1} = 1 := by
  have hC : Measurable C := hCdef ▸
    Measurable.ite (measurableSet_le (by fun_prop) measurable_const) measurable_const
      measurable_const
  -- The class `0` region is the closed half-space `{y | ⟪y, u⟫ ≤ ⟪x, u⟫}`.
  have hpre : C ⁻¹' {0} = {y | ⟪y, u⟫ ≤ ⟪x, u⟫} := by
    ext y
    by_cases h : ⟪y, u⟫ ≤ ⟪x, u⟫ <;> simp [hCdef, h]
  -- At `x` the class `0` has probability `Φ 0 = 1 / 2`, and so does the class `1`.
  have h0 : classProb σ C 0 x = 1 / 2 := by
    rw [classProb_eq_smooth hC, hpre, smooth_indicator_setOf_inner_le hu _ hσ.ne', sub_self,
      zero_div, cdf_gaussianReal_self 0 one_ne_zero]
  have htie : ∀ c, classProb σ C c x = 1 / 2 := by
    have := sum_classProb hC σ x
    rw [Fin.sum_univ_two, h0] at this
    exact Fin.forall_fin_two.2 ⟨h0, by linarith⟩
  -- The returned radius `σ Φ⁻¹ (3 / 4)` is positive.
  have hR : 0 < σ * (gaussianReal 0 1).quantile (3 / 4) := by
    refine mul_pos hσ ((Measure.lt_quantile_iff _ (by norm_num) (by norm_num)).2 ?_)
    rw [cdf_gaussianReal_self 0 one_ne_zero]
    norm_num
  have hall : ∀ ω : Fin 1 → E, ω ∈ certifyFailure σ C x (C (x + σ • ω 0)) (3 / 4) 1 := by
    intro ω
    have hK : hitCount σ C x (C (x + σ • ω 0)) ω = 1 := by
      simp [hitCount_def, Subsingleton.elim _ (0 : Fin 1)]
    rw [mem_certifyFailure_iff, hK, cpLower_self (by norm_num) (by norm_num) le_rfl,
      Nat.cast_one, div_one, Real.rpow_one]
    refine ⟨by norm_num, fun h => ?_⟩
    -- At a tie no positive radius is certified.
    obtain ⟨B, hB⟩ := exists_ne (C (x + σ • ω 0))
    have := h.classProb_lt hR hB
    rw [htie, htie] at this
    exact lt_irrefl _ this
  simp [hall]

/- By contrast, the same rule applied to an independent selection sample keeps the failure
probability at most `3 / 4`. -/
example {σ : ℝ} {C : E → Fin 2} (hC : Measurable C) (x : E) :
    ((Measure.pi fun _ : Fin 1 => stdGaussian E).prod
        (Measure.pi fun _ : Fin 1 => stdGaussian E)).real
      {ω | ω.2 ∈ certifyFailure σ C x (C (x + σ • ω.1 0)) (3 / 4) 1} ≤ 3 / 4 :=
  measureReal_prod_certifyFailure_le hC σ x (s := fun ω₀ => C (x + σ • ω₀ 0)) (by fun_prop) 1
    (by norm_num)

namespace TauCeti.Examples.RandomizedSmoothingMonteCarlo

/-- The level `(1 / 1000) ^ (1 / 100000)` is `e^{-t}` with `t = log 1000 / 100000`, which lies in
`(6.9074, 6.9081) × 10⁻⁵`, so the level lies in `(1 - 6.9081 × 10⁻⁵, 1 - 6.906 × 10⁻⁵)`. -/
theorem one_div_thousand_rpow_mem_Ioo :
    (1 / 1000 : ℝ) ^ ((1 : ℝ) / 100000) ∈ Ioo (1 - 6.9081e-5) (1 - 6.906e-5) := by
  -- `log 1000 = 10 log 2 - log 1.024`, and `3 / 128 ≤ log 1.024 ≤ 3 / 125`.
  have hp : (1 / 1000 : ℝ) ^ ((1 : ℝ) / 100000) = exp (-(log 1000 / 100000)) := by
    rw [rpow_def_of_pos (by norm_num), one_div, log_inv]
    ring_nf
  have hlog : log 1000 = 10 * log 2 - log (128 / 125) := by
    rw [show (1000 : ℝ) = 2 ^ 10 / (128 / 125) by norm_num,
      log_div (by norm_num) (by norm_num), log_pow]
    norm_num
  have h1 := log_le_sub_one_of_pos (x := 128 / 125) (by norm_num)
  have h2 := one_sub_inv_le_log_of_pos (x := 128 / 125) (by norm_num)
  rw [hp, hlog]
  set t := (10 * log 2 - log (128 / 125)) / 100000 with ht
  have ht0 : 6.9074e-5 < t := by
    rw [ht]
    linarith only [log_two_gt_d9, h1]
  have ht1 : t < 6.9081e-5 := by
    rw [ht]
    norm_num at h2
    linarith only [log_two_lt_d9, h2]
  -- `1 - t ≤ e^{-t}`, and `e^{-t} (1 + t) ≤ 1` gives `e^{-t} ≤ 1 - t (1 - t)`.
  have hlo : 1 - t ≤ exp (-t) := by linarith only [add_one_le_exp (-t)]
  have hmul : exp (-t) * (1 + t) ≤ 1 := by
    calc exp (-t) * (1 + t) ≤ exp (-t) * exp t := by gcongr; linarith only [add_one_le_exp t]
      _ = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  have ht0' : 0 < t := ht0.trans' (by norm_num)
  have h3 : t * (1 - t) ≤ t * exp (-t) := mul_le_mul_of_nonneg_left hlo ht0'.le
  have h4 : t * t < t * 6.9081e-5 := mul_lt_mul_of_pos_left ht1 ht0'
  exact ⟨by linarith only [hlo, ht1], by linarith only [hmul, h3, h4, ht0]⟩

/-- `Φ(3.8) < 1 - 6.9081 × 10⁻⁵`, from the lower Mills ratio bound
`3.8 φ(3.8) ≤ (1 + 3.8²) (1 - Φ(3.8))` and decimal bounds on `(2π)^{-1/2}` and `e^{-7.22}`. -/
theorem cdf_gaussianReal_three_point_eight_lt : cdf (gaussianReal 0 1) 3.8 < 1 - 6.9081e-5 := by
  have hL := mul_gaussianPDFReal_le_one_add_sq_mul_one_sub_cdf 3.8
  have hφ : gaussianPDFReal 0 1 3.8 = (√(2 * π))⁻¹ * (exp (-1) ^ 7 * exp (-0.22)) := by
    rw [gaussianPDFReal_zero_one, ← exp_natCast_mul, ← exp_add]
    norm_num
  have hs := inv_sqrt_two_mul_pi_gt_d8
  have he7 : 9.1188e-4 < exp (-1) ^ 7 :=
    (pow_lt_pow_left₀ exp_neg_one_gt_d9 (by norm_num) (by norm_num)).trans' (by norm_num)
  have h22 : 0.78 ≤ exp (-0.22) := by linarith only [add_one_le_exp (-0.22)]
  have hφlo : 0.39894228 * (9.1188e-4 * 0.78) ≤ gaussianPDFReal 0 1 3.8 := by
    rw [hφ]
    gcongr
  norm_num at hL hφlo ⊢
  linarith only [hL, hφlo]

/-- `1 - 6.906 × 10⁻⁵ < Φ(3.83)`, from the Mills ratio bound `1 - Φ(3.83) < φ(3.83) / 3.83` and
decimal bounds on `(2π)^{-1/2}` and `e^{-7.33445}`. -/
theorem cdf_gaussianReal_three_point_eight_three_gt :
    1 - 6.906e-5 < cdf (gaussianReal 0 1) 3.83 := by
  have hU := one_sub_cdf_gaussianReal_lt_gaussianPDFReal_div (r := 3.83) (by norm_num)
  have hφ : gaussianPDFReal 0 1 3.83 = (√(2 * π))⁻¹ * (exp (-1) ^ 7 * exp (-0.33445)) := by
    rw [gaussianPDFReal_zero_one, ← exp_natCast_mul, ← exp_add]
    norm_num
  have hs := inv_sqrt_two_mul_pi_lt_d8
  have he7 : exp (-1) ^ 7 < 9.1189e-4 :=
    (pow_lt_pow_left₀ exp_neg_one_lt_d9 (exp_pos _).le (by norm_num)).trans (by norm_num)
  have h33 : exp (-0.33445) ≤ 0.7193 := by
    rw [exp_neg]
    refine (inv_anti₀ (by positivity) (quadratic_le_exp_of_nonneg (by norm_num))).trans ?_
    norm_num
  have hφhi : gaussianPDFReal 0 1 3.83 ≤ 0.39894229 * (9.1189e-4 * 0.7193) := by
    rw [hφ]
    gcongr
  norm_num at hU hφhi ⊢
  linarith only [hU, hφhi]

/-- The cap `Φ⁻¹ (α ^ (1 / N))` on the certified radius for `N = 100000` samples at level
`α = 1 / 1000` lies in `(3.80, 3.83)`; its value is about `3.81`. -/
theorem quantile_gaussianReal_rpow_mem_Ioo :
    (gaussianReal 0 1).quantile ((1 / 1000 : ℝ) ^ ((1 : ℝ) / 100000)) ∈ Ioo 3.8 3.83 := by
  have hp := one_div_thousand_rpow_mem_Ioo
  have hcdf := cdf_quantile_gaussianReal 0 one_ne_zero
    ⟨hp.1.trans' (by norm_num), hp.2.trans (by norm_num)⟩
  have hmono := strictMono_cdf_gaussianReal 0 one_ne_zero
  refine ⟨hmono.lt_iff_lt.1 ?_, hmono.lt_iff_lt.1 ?_⟩ <;> rw [hcdf]
  · exact cdf_gaussianReal_three_point_eight_lt.trans hp.1
  · exact hp.2.trans cdf_gaussianReal_three_point_eight_three_gt

/- With `N = 100000` samples at level `α = 1 / 1000`, every returned radius is below `3.83 σ`. -/
example {k : ℕ} {σ : ℝ} (hσ : 0 < σ) (C : E → Fin k) (x : E) (A : Fin k)
    (ω : Fin 100000 → E) (h : 1 / 2 < cpLower (1 / 1000) 100000 (hitCount σ C x A ω)) :
    σ * (gaussianReal 0 1).quantile (cpLower (1 / 1000) 100000 (hitCount σ C x A ω)) <
      σ * 3.83 := by
  have hq := quantile_cpLower_le_quantile_rpow (gaussianReal 0 1)
    (⟨by norm_num, by norm_num⟩ : (1 / 1000 : ℝ) ∈ Ico 0 1) (hitCount_le σ C x A ω)
    (by linarith)
  push_cast at hq
  exact mul_lt_mul_of_pos_left (hq.trans_lt quantile_gaussianReal_rpow_mem_Ioo.2) hσ

/- The cap is nearly attained: for a constant classifier all `100000` samples are hits, the bound
is `(1 / 1000) ^ (1 / 100000) > 1 / 2`, and the returned radius exceeds `3.8 σ`. -/
example {k : ℕ} {σ : ℝ} (hσ : 0 < σ) (x : E) (A : Fin k) (ω : Fin 100000 → E) :
    1 / 2 < cpLower (1 / 1000) 100000 (hitCount σ (fun _ => A) x A ω) ∧
      σ * 3.8 < σ * (gaussianReal 0 1).quantile
        (cpLower (1 / 1000) 100000 (hitCount σ (fun _ => A) x A ω)) := by
  rw [hitCount_const_self, cpLower_self (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  have hq := quantile_gaussianReal_rpow_mem_Ioo
  refine ⟨?_, mul_lt_mul_of_pos_left hq.1 hσ⟩
  -- The bound is `Φ (Φ⁻¹ p) > Φ 0 = 1 / 2`.
  have hp : (1 / 1000 : ℝ) ^ ((1 : ℝ) / 100000) ∈ Ioo 0 1 :=
    ⟨by positivity, rpow_lt_one (by norm_num) (by norm_num) (by norm_num)⟩
  rw [← cdf_quantile_gaussianReal 0 one_ne_zero hp, ← cdf_gaussianReal_self 0 one_ne_zero]
  exact strictMono_cdf_gaussianReal 0 one_ne_zero (by linarith [hq.1])

end TauCeti.Examples.RandomizedSmoothingMonteCarlo
