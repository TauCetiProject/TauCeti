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
sample fails with probability at most `3 / 4`. With one sample at level `3 / 4` the radius is at
most `σ Φ⁻¹ (3 / 4)`, and at level `1 / 2` no radius is returned. With `100000` samples at level
`1 / 1000` the radius is at most `σ Φ⁻¹ ((1 / 1000) ^ (1 / 100000))`, and this ceiling, about
`3.81 σ`, lies in `(3.8 σ, 3.83 σ]`.

The numerical bracket uses Mills' ratio bounds on the Gaussian tail
(`TauCeti.Probability.one_sub_cdf_gaussianReal_lt_gaussianPDFReal_div` and
`TauCeti.Probability.mul_gaussianPDFReal_le_one_add_sq_mul_one_sub_cdf`), the decimal bounds on
`e`, `log 2` and `(2π)^{-1/2}`, and `log 1000 = 10 log 2 + log (125 / 128)`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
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

/-! ### The ceiling after `100000` samples at level `1 / 1000` -/

open Real

namespace TauCeti.Examples.MonteCarloCeiling

/-- The failure probability `1 - (1 / 1000) ^ (1 / 100000)` of a single sample lies in
`(6.89 · 10⁻⁵, 6.91 · 10⁻⁵)`. -/
private theorem one_sub_rpow_mem_Ioo :
    1 - (1 / 1000 : ℝ) ^ ((1 : ℝ) / 100000) ∈ Ioo 0.0000689 0.0000691 := by
  -- `(1 / 1000) ^ (1 / 100000) = e^{-x}` with `x = log 1000 / 100000`
  have hp : (1 / 1000 : ℝ) ^ ((1 : ℝ) / 100000) = exp (-(log 1000 / 100000)) := by
    rw [rpow_def_of_pos (by norm_num), one_div, log_inv]
    ring_nf
  -- forget the closed form of the level, which `linarith` would otherwise try to evaluate
  rw [hp]
  clear hp
  -- `log 1000 = 10 log 2 + log (125 / 128)` and `1 - 128 / 125 ≤ log (125 / 128) ≤ 125 / 128 - 1`
  have hlog : log 1000 = 10 * log 2 + log (125 / 128) := by
    rw [show (1000 : ℝ) = 2 ^ 10 * (125 / 128) by norm_num, log_mul (by positivity) (by positivity),
      log_pow]
    norm_num
  have h1 := log_le_sub_one_of_pos (x := 125 / 128) (by norm_num)
  have h2 := one_sub_inv_le_log_of_pos (x := 125 / 128) (by norm_num)
  have hxl : 0.000069 < log 1000 / 100000 := by
    linarith [log_two_gt_d9]
  have hxu : log 1000 / 100000 < 0.0000691 := by
    linarith [log_two_lt_d9]
  generalize log 1000 / 100000 = x at hxl hxu ⊢
  -- `1 - x ≤ e^{-x}` and `e^{-x} (1 + x) ≤ e^{-x} e^x = 1`
  have h3 := one_sub_le_exp_neg x
  have h4 : exp (-x) * (1 + x) ≤ 1 := by
    calc exp (-x) * (1 + x) ≤ exp (-x) * exp x := by
          gcongr
          linarith [add_one_le_exp x]
      _ = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  have h5 : x * (1 - x) ≤ x * exp (-x) := by gcongr
  have h6 : x * x < 0.0000691 * 0.0000691 := by gcongr
  constructor <;> linarith

/-- Mills' ratio bound at `3.83` is below `6.89 · 10⁻⁵`: `φ(3.83) / 3.83 < 6.89 · 10⁻⁵`. -/
private theorem gaussianPDFReal_div_lt : gaussianPDFReal 0 1 3.83 / 3.83 < 0.0000689 := by
  -- `e^{-3.83²/2} e⁷ e^{0.33445} = 1`, with `e > 2.7182818283` and
  -- `e^{0.33445} ≥ 1 + 0.33445 + 0.33445² / 2`
  have he : exp (-((3.83 : ℝ) ^ 2 / 2)) * (exp 1 ^ 7 * exp 0.33445) = 1 := by
    rw [exp_one_pow, ← exp_add, ← exp_add]
    norm_num
  have hE : exp (-((3.83 : ℝ) ^ 2 / 2)) *
      ((2.7182818283 : ℝ) ^ 7 * (1 + 0.33445 + 0.33445 ^ 2 / 2)) ≤ 1 := by
    refine le_of_le_of_eq ?_ he
    gcongr
    · exact exp_one_gt_d9.le
    · exact quadratic_le_exp_of_nonneg (by norm_num)
  have hs := inv_sqrt_two_mul_pi_lt_d8
  have h0 := exp_pos (-((3.83 : ℝ) ^ 2 / 2))
  rw [gaussianPDFReal_zero_one, div_lt_iff₀ (by norm_num)]
  nlinarith

/-- The lower Mills ratio bound at `3.8` is above `6.91 · 10⁻⁵`:
`6.91 · 10⁻⁵ (1 + 3.8²) < 3.8 φ(3.8)`. -/
private theorem lt_mul_gaussianPDFReal :
    0.0000691 * (1 + 3.8 ^ 2) < 3.8 * gaussianPDFReal 0 1 3.8 := by
  -- `e^{-3.8²/2} e⁷ e^{0.22} = 1`, with `e < 2.7182818286` and `(1 - 0.22) e^{0.22} ≤ 1`
  have he : exp (-((3.8 : ℝ) ^ 2 / 2)) * (exp 1 ^ 7 * exp 0.22) = 1 := by
    rw [exp_one_pow, ← exp_add, ← exp_add]
    norm_num
  have h22 : exp 0.22 * (1 - 0.22) ≤ 1 := by
    calc exp 0.22 * (1 - 0.22) ≤ exp 0.22 * exp (-0.22) := by
          gcongr
          exact one_sub_le_exp_neg _
      _ = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  have hE : 1 - 0.22 ≤ exp (-((3.8 : ℝ) ^ 2 / 2)) * (2.7182818286 : ℝ) ^ 7 := by
    calc (1 - 0.22 : ℝ)
        = exp (-((3.8 : ℝ) ^ 2 / 2)) * exp 1 ^ 7 * (exp 0.22 * (1 - 0.22)) := by
          linear_combination (-(1 - 0.22 : ℝ)) * he
      _ ≤ exp (-((3.8 : ℝ) ^ 2 / 2)) * exp 1 ^ 7 := by
          nlinarith [mul_pos (exp_pos (-((3.8 : ℝ) ^ 2 / 2))) (pow_pos (exp_pos 1) 7)]
      _ ≤ exp (-((3.8 : ℝ) ^ 2 / 2)) * (2.7182818286 : ℝ) ^ 7 := by
          gcongr
          exact exp_one_lt_d9.le
  have hs := inv_sqrt_two_mul_pi_gt_d8
  have h0 := exp_pos (-((3.8 : ℝ) ^ 2 / 2))
  rw [gaussianPDFReal_zero_one]
  nlinarith

/-- `Φ⁻¹ ((1 / 1000) ^ (1 / 100000)) ≈ 3.81` lies in `(3.8, 3.83]`: this is the largest radius,
in units of `σ`, that `100000` samples at level `1 / 1000` can certify. -/
theorem quantile_gaussianReal_rpow_mem_Ioc :
    (gaussianReal 0 1).quantile ((1 / 1000 : ℝ) ^ ((1 : ℝ) / 100000)) ∈ Ioc 3.8 3.83 := by
  have h0 : 0 < (1 / 1000 : ℝ) ^ ((1 : ℝ) / 100000) := rpow_pos_of_pos (by norm_num) _
  have h1 : (1 / 1000 : ℝ) ^ ((1 : ℝ) / 100000) < 1 :=
    rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  have hp := one_sub_rpow_mem_Ioo
  -- forget the closed form of the level, which `linarith` would otherwise try to evaluate
  generalize (1 / 1000 : ℝ) ^ ((1 : ℝ) / 100000) = p at h0 h1 hp ⊢
  rw [mem_Ioc, Measure.lt_quantile_iff _ h0 h1, Measure.quantile_le_iff _ h0 h1]
  constructor
  · -- `1 - Φ(3.8) ≥ 3.8 φ(3.8) / (1 + 3.8²) > 6.91 · 10⁻⁵ > 1 - p`
    linarith [mul_gaussianPDFReal_le_one_add_sq_mul_one_sub_cdf 3.8, lt_mul_gaussianPDFReal, hp.2]
  · -- `1 - Φ(3.83) < φ(3.83) / 3.83 < 6.89 · 10⁻⁵ < 1 - p`
    linarith [one_sub_cdf_gaussianReal_lt_gaussianPDFReal_div (r := 3.83) (by norm_num),
      gaussianPDFReal_div_lt, hp.1]

/- With `N = 100000` samples at level `α = 1 / 1000`, every returned radius is at most
`σ Φ⁻¹ ((1 / 1000) ^ (1 / 100000)) ≤ 3.83 σ`. -/
example {k : ℕ} {σ : ℝ} (hσ : 0 ≤ σ) (C : E → Fin k) (x : E) (A : Fin k)
    (ω : Fin 100000 → E) (h : 1 / 2 < cpLower (1 / 1000) 100000 (hitCount σ C x A ω)) :
    σ * (gaussianReal 0 1).quantile (cpLower (1 / 1000) 100000 (hitCount σ C x A ω)) ≤
      3.83 * σ := by
  have hq := quantile_cpLower_le_quantile_rpow (gaussianReal 0 1) (α := 1 / 1000)
    ⟨by norm_num, by norm_num⟩ (hitCount_le σ C x A ω) (by linarith)
  rw [Nat.cast_ofNat] at hq
  exact (mul_le_mul_of_nonneg_left (hq.trans quantile_gaussianReal_rpow_mem_Ioc.2) hσ).trans_eq
    (mul_comm _ _)

/- The ceiling is reached: when all `100000` samples are hits, the returned radius
`σ Φ⁻¹ ((1 / 1000) ^ (1 / 100000))` exceeds `3.8 σ`. -/
example {σ : ℝ} (hσ : 0 < σ) :
    3.8 * σ < σ * (gaussianReal 0 1).quantile (cpLower (1 / 1000) 100000 100000) := by
  rw [cpLower_self (by norm_num) (by norm_num) (by norm_num), Nat.cast_ofNat, mul_comm]
  exact mul_lt_mul_of_pos_left quantile_gaussianReal_rpow_mem_Ioc.1 hσ

end TauCeti.Examples.MonteCarloCeiling
