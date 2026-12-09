/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomizedSmoothing.MonteCarlo
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.SpecialFunctions.Gaussian.DecimalBounds
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Quantile

/-!
# Checks for Monte Carlo certification

With no samples the hit count and the Clopper–Pearson bound are `0`, so nothing is certified.
For a constant classifier every sample is a hit, the bound is `α ^ (1 / N)`, and the certificate
is true. At level `α = 0` the bound is `0`, so the failure event is empty. A constant selection
rule reduces the selection stage to a fixed class, and with an empty selection sample every rule
is constant. The selection sample must be independent of the estimation sample: with one sample at
level `3 / 4`, reading the class from the estimation sample itself makes a half-space classifier
with `x` on its boundary fail with probability `1`, while the same rule applied to an independent
sample fails with probability at most `3 / 4`. With one sample at level `3 / 4` the radius is at
most `σ Φ⁻¹ (3 / 4)`, and at level `1 / 2` no radius is returned.

With `N = 100000` samples at level `α = 1 / 1000`, the largest radius the procedure can return is
`σ Φ⁻¹ ((1 / 1000) ^ (1 / 100000))`, and `3.8 < Φ⁻¹ ((1 / 1000) ^ (1 / 100000)) < 3.83` (the
value is about `3.8115`). So no radius of `3.83 σ` or more is ever returned, while for the constant
classifier the procedure returns a radius above `3.8 σ`. The bracket compares
`1 − (1 / 1000) ^ (1 / 100000) ≈ 6.9075 · 10⁻⁵` with the Mills ratio bounds
`r φ(r) / (1 + r²) ≤ 1 − Φ(r) < φ(r) / r` at `r = 3.8` and `r = 3.83`. The decimal values of
`φ` there come from the bounds on `(2π)^{−1/2}` and `e^{−1/2}` in
`TauCeti/Analysis/SpecialFunctions/Gaussian/DecimalBounds.lean`, and the value of
`log 1000 = 10 log 2 − log (128 / 125)` from Mathlib's bounds on `log 2`.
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

/- With one sample at level `3 / 4`, every returned radius is at most `σ Φ⁻¹ (3 / 4)`. -/
example {k : ℕ} {σ : ℝ} (hσ : 0 ≤ σ) (C : E → Fin k) (x : E) (A : Fin k) (ω : Fin 1 → E)
    (h : 1 / 2 < cpLower (3 / 4) 1 (hitCount σ C x A ω)) :
    σ * (gaussianReal 0 1).quantile (cpLower (3 / 4) 1 (hitCount σ C x A ω)) ≤
      σ * (gaussianReal 0 1).quantile (3 / 4) := by
  simpa using mul_le_mul_of_nonneg_left (quantile_cpLower_le_quantile_rpow (gaussianReal 0 1)
    ⟨by norm_num, by norm_num⟩ (hitCount_le σ C x A ω) (by linarith)) hσ

/- With one sample at level `1 / 2`, the bound is at most `1 / 2`, so no radius is returned. -/
example {k : ℕ} (σ : ℝ) (C : E → Fin k) (x : E) (A : Fin k) (ω : Fin 1 → E) :
    ¬ 1 / 2 < cpLower (1 / 2) 1 (hitCount σ C x A ω) := by
  simpa using cpLower_le_rpow (α := 1 / 2) (by norm_num) (hitCount_le σ C x A ω)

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

/-! ### The largest radius at `N = 100000` and `α = 1 / 1000` -/

namespace TauCeti.Examples.RandomizedSmoothingMonteCarlo

/-- `1 − (1 / 1000) ^ (1 / 100000) ≈ 6.9075 · 10⁻⁵`. Here `(1 / 1000) ^ (1 / 100000)` is
`exp c` with `c = −log 1000 / 100000`, and `log 1000 = 10 log 2 − log (128 / 125)`. -/
private theorem one_sub_rpow_mem_Ioo :
    1 - (1 / 1000 : ℝ) ^ ((1 : ℝ) / 100000) ∈ Ioo 0.00006906 0.00006909 := by
  have hlog : log (1 / 1000 : ℝ) = log (128 / 125) - 10 * log 2 := by
    rw [show (1 / 1000 : ℝ) = 128 / 125 / 2 ^ 10 by norm_num,
      log_div (by norm_num) (by norm_num), log_pow]
    push_cast
    ring
  have h1 := log_le_sub_one_of_pos (show (0 : ℝ) < 128 / 125 by norm_num)
  have h2 := one_sub_inv_le_log_of_pos (show (0 : ℝ) < 128 / 125 by norm_num)
  have h3 := log_two_gt_d9
  have h4 := log_two_lt_d9
  rw [rpow_def_of_pos (by norm_num), hlog]
  generalize hc : (log (128 / 125) - 10 * log 2) * (1 / 100000) = c
  have hc₁ : c ≤ -0.0000690747 := by rw [← hc]; norm_num at h2 h3 ⊢; linarith
  have hc₂ : -0.0000690804 ≤ c := by rw [← hc]; norm_num at h1 h4 ⊢; linarith
  clear hc h1 h2 h3 h4
  -- `exp c ≥ 1 + c` bounds `1 − exp c` above; `exp c · (1 − c) ≤ exp c · exp (−c) = 1` below.
  have hm : exp c * exp (-c) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  have he := mul_le_mul_of_nonneg_left (show 1.0000690747 ≤ exp (-c) by
    linarith [add_one_le_exp (-c), hc₁]) (exp_pos c).le
  exact ⟨by linarith, by linarith [add_one_le_exp c, hc₂]⟩

/-- `exp (−r² / 2) = (e^{−1/2})¹⁴ · exp (−(r² / 2 − 7))`, which reduces `φ` at `r ≈ 3.8` to the
decimal value of `e^{−1/2}` and an exponential of a small argument. -/
private theorem exp_neg_sq_div_two_eq (r : ℝ) :
    exp (-(r ^ 2 / 2)) = exp (-(1 / 2)) ^ 14 * exp (-(r ^ 2 / 2 - 7)) := by
  rw [← exp_natCast_mul, ← exp_add]
  congr 1
  push_cast
  ring

/-- Mills' upper bound at `r = 3.83`: `φ(3.83) / 3.83 ≈ 6.80 · 10⁻⁵`. -/
private theorem gaussianPDFReal_div_lt :
    gaussianPDFReal 0 1 3.83 / 3.83 < 0.00006906 := by
  rw [gaussianPDFReal_zero_one, exp_neg_sq_div_two_eq, div_lt_iff₀ (by norm_num)]
  have h1 := inv_sqrt_two_mul_pi_lt_d8
  have h2 := pow_lt_pow_left₀ exp_neg_half_lt_d8 (exp_pos _).le (by norm_num : (14 : ℕ) ≠ 0)
  -- `exp (−x) ≤ 1 / (1 + x + x² / 2)` for `x = 3.83² / 2 − 7 = 0.33445`.
  have h3 : exp (-(3.83 ^ 2 / 2 - 7 : ℝ)) < 0.7193 := by
    have hq := quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 3.83 ^ 2 / 2 - 7 by norm_num)
    have hm : exp (-(3.83 ^ 2 / 2 - 7 : ℝ)) * exp (3.83 ^ 2 / 2 - 7) = 1 := by
      rw [← exp_add, neg_add_cancel, exp_zero]
    have := mul_le_mul_of_nonneg_left hq (exp_pos (-(3.83 ^ 2 / 2 - 7 : ℝ))).le
    norm_num at this hm ⊢
    linarith
  calc (√(2 * π))⁻¹ * (exp (-(1 / 2)) ^ 14 * exp (-(3.83 ^ 2 / 2 - 7)))
      < 0.39894229 * (0.60653067 ^ 14 * 0.7193) := by gcongr
    _ < 0.00006906 * 3.83 := by norm_num

/-- Mills' lower bound at `r = 3.8`: `3.8 φ(3.8) / (1 + 3.8²) ≈ 7.19 · 10⁻⁵`. -/
private theorem lt_mul_gaussianPDFReal :
    0.00006909 * (1 + 3.8 ^ 2) < 3.8 * gaussianPDFReal 0 1 3.8 := by
  rw [gaussianPDFReal_zero_one, exp_neg_sq_div_two_eq]
  have h1 := inv_sqrt_two_mul_pi_gt_d8
  have h2 := pow_lt_pow_left₀ exp_neg_half_gt_d8 (by norm_num) (by norm_num : (14 : ℕ) ≠ 0)
  -- `exp (−x) ≥ 1 − x` for `x = 3.8² / 2 − 7 = 0.22`.
  have h3 : 0.78 < exp (-(3.8 ^ 2 / 2 - 7 : ℝ)) := by
    have := add_one_lt_exp (show -(3.8 ^ 2 / 2 - 7 : ℝ) ≠ 0 by norm_num)
    norm_num at this ⊢
    linarith
  calc 0.00006909 * (1 + 3.8 ^ 2 : ℝ) < 3.8 * (0.39894228 * (0.60653065 ^ 14 * 0.78)) := by
        norm_num
    _ < 3.8 * ((√(2 * π))⁻¹ * (exp (-(1 / 2)) ^ 14 * exp (-(3.8 ^ 2 / 2 - 7)))) := by gcongr

/-- `3.8 < Φ⁻¹ ((1 / 1000) ^ (1 / 100000)) < 3.83`; the value is about `3.8115`. -/
theorem quantile_gaussianReal_rpow_mem_Ioo :
    (gaussianReal 0 1).quantile ((1 / 1000 : ℝ) ^ ((1 : ℝ) / 100000)) ∈ Ioo 3.8 3.83 := by
  have hε := one_sub_rpow_mem_Ioo
  have hp₀ : 0 < (1 / 1000 : ℝ) ^ ((1 : ℝ) / 100000) := by positivity
  -- Keep `linarith` from trying to evaluate the real power.
  generalize (1 / 1000 : ℝ) ^ ((1 : ℝ) / 100000) = p at hε hp₀ ⊢
  have hp : p ∈ Ioo 0 1 := ⟨hp₀, by linarith [hε.1]⟩
  have hmono := strictMono_cdf_gaussianReal 0 one_ne_zero
  have hq := cdf_quantile_gaussianReal 0 one_ne_zero hp
  constructor
  · rw [← hmono.lt_iff_lt, hq]
    linarith [mul_gaussianPDFReal_le_one_add_sq_mul_one_sub_cdf 3.8, lt_mul_gaussianPDFReal, hε.2]
  · rw [← hmono.lt_iff_lt, hq]
    linarith [one_sub_cdf_gaussianReal_lt_gaussianPDFReal_div (show (0 : ℝ) < 3.83 by norm_num),
      gaussianPDFReal_div_lt, hε.1]

end TauCeti.Examples.RandomizedSmoothingMonteCarlo

open TauCeti.Examples.RandomizedSmoothingMonteCarlo

/- With `N = 100000` samples at level `α = 1 / 1000`, every returned radius is below `3.83 σ`. -/
example {k : ℕ} {σ : ℝ} (hσ : 0 < σ) (C : E → Fin k) (x : E) (A : Fin k)
    (ω : Fin 100000 → E) (h : 1 / 2 < cpLower (1 / 1000) 100000 (hitCount σ C x A ω)) :
    σ * (gaussianReal 0 1).quantile (cpLower (1 / 1000) 100000 (hitCount σ C x A ω)) <
      3.83 * σ := by
  have hle := quantile_cpLower_le_quantile_rpow (gaussianReal 0 1) (α := 1 / 1000)
    ⟨by norm_num, by norm_num⟩ (hitCount_le σ C x A ω) (by linarith)
  rw [Nat.cast_ofNat] at hle
  rw [mul_comm 3.83]
  exact mul_lt_mul_of_pos_left (hle.trans_lt quantile_gaussianReal_rpow_mem_Ioo.2) hσ

/- At these sample sizes the constant classifier `C ≡ A` is certified with a radius above
`3.8 σ`: every sample is a hit, and the bound is `(1 / 1000) ^ (1 / 100000) > 1 / 2`. -/
example {k : ℕ} {σ : ℝ} (hσ : 0 < σ) (x : E) (A : Fin k) (ω : Fin 100000 → E) :
    1 / 2 < cpLower (1 / 1000) 100000 (hitCount σ (fun _ => A) x A ω) ∧
      3.8 * σ <
        σ * (gaussianReal 0 1).quantile (cpLower (1 / 1000) 100000 (hitCount σ (fun _ => A) x A ω))
      := by
  rw [hitCount_const_self, cpLower_self (by norm_num) (by norm_num) (by norm_num), Nat.cast_ofNat]
  have hε := one_sub_rpow_mem_Ioo
  have hq := quantile_gaussianReal_rpow_mem_Ioo
  generalize (1 / 1000 : ℝ) ^ ((1 : ℝ) / 100000) = p at hε hq ⊢
  refine ⟨by linarith [hε.2], ?_⟩
  rw [mul_comm 3.8]
  exact mul_lt_mul_of_pos_left hq.1 hσ
