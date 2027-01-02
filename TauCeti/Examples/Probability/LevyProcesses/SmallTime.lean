/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LevyProcesses.SmallTime
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Poisson.SmallRate
import TauCeti.Probability.LevyProcesses.Poisson.Basic

/-!
# Examples: the small-time behaviour of a Lévy process

The limit `t⁻¹ E f(X t) → ∫ f dν` of `TauCeti.IsLevyProcessInLaw.tendsto_integral_div`, for a
bounded continuous `f` vanishing on a neighbourhood of `0`, and its version for sets,
`TauCeti.IsLevyProcessInLaw.tendsto_measureReal_preimage_div`, compared with limits computed from
the law of `X t` alone, without the triplet.

* Poisson process of rate `r`, with Lévy measure `r δ₁`: the limit is `r f(1)`. From the Poisson law
  of mean `r t`, `E f(X t) = ∑ e^{-r t} (r t)^k / k! f(k)`, and `t⁻¹` times this sum tends to
  `r f(1)` as well (`TauCeti.Probability.tendsto_integral_poissonMeasure_mul_sub_div`). For
  `f(k) = k / (1 + k)` at the integers, the limit is `r / 2`.
* The hypothesis that `f` vanishes near `0` cannot be dropped: for `f ≡ 1`, `t⁻¹ E f(X t) = t⁻¹`
  tends to infinity, while `∫ 1 d(r δ₁) = r`.
* Brownian motion, with Lévy measure `0`: `t⁻¹ P(|B t| > 1) → 0`. From the Gaussian law of
  variance `t`, `P(|B t| > 1) ≤ exp (-1 / (2 t))`, which is `o(t)`.

## References

* K. Sato, *Lévy Processes and Infinitely Divisible Distributions*, Cambridge Studies in
  Advanced Mathematics 68, Cambridge University Press, 1999, Corollary 8.9.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology TauCeti.Probability
open scoped NNReal Nat BoundedContinuousFunction

namespace TauCeti.Examples.LevySmallTime

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-! ### The Poisson process -/

section Poisson

variable {ℱ : Filtration ℝ≥0 mΩ} {r : ℝ≥0} {N : ℝ≥0 → Ω → ℝ}

/-- The Lévy measure `r δ₁` of the Poisson triplet integrates `f` to `r f(1)`. -/
example (f : ℝ → ℝ) : ∫ x, f x ∂(LevyTriplet.poisson r).levyMeasure = r * f 1 := by
  simp [LevyTriplet.poisson_levyMeasure, NNReal.smul_def]

/-- **By the theorem.** For a Poisson process of rate `r` and a bounded continuous `f` vanishing
near `0`, `t⁻¹ E f(N t) → r f(1)`. -/
example (hN : IsFilteredPoissonProcess ℱ r N P) (f : ℝ →ᵇ ℝ)
    (hf : ∃ ε > 0, ∀ x, |x| < ε → f x = 0) :
    Tendsto (fun t : ℝ≥0 ↦ (∫ ω, f (N t ω) ∂P) / t) (𝓝[>] 0) (𝓝 (r * f 1)) := by
  have h := hN.isLevyProcessInLaw.tendsto_integral_div
    (by simpa only [mul_one] using hN.hasLevyTriplet_map_eval 1) f hf
  simpa [LevyTriplet.poisson_levyMeasure, NNReal.smul_def] using h

/-- **From the Poisson law.** `E f(N t)` is the Poisson series `∑ e^{-r t} (r t)^k / k! f(k)`. -/
example (hN : IsFilteredPoissonProcess ℱ r N P) (f : ℝ →ᵇ ℝ) (t : ℝ≥0) :
    ∫ ω, f (N t ω) ∂P = ∑' k : ℕ, Real.exp (-(r * t)) * (r * t) ^ k / k ! * f k := by
  rw [← Function.comp_def f (N t),
    (hN.hasLaw_eval t).integral_comp f.continuous.aestronglyMeasurable,
    integral_map Measurable.of_discrete.aemeasurable f.continuous.aestronglyMeasurable,
    integral_poissonMeasure]
  simp [smul_eq_mul]

/-- **From the Poisson law.** For a Poisson process of rate `r` and a bounded `f` with `f 0 = 0`,
`t⁻¹ E f(N t) → r f(1)`, computed from the Poisson law of `N t` alone, in agreement with the
theorem. -/
example (hN : IsFilteredPoissonProcess ℱ r N P) (f : ℝ →ᵇ ℝ) (hf0 : f 0 = 0) :
    Tendsto (fun t : ℝ≥0 ↦ (∫ ω, f (N t ω) ∂P) / t) (𝓝[>] 0) (𝓝 (r * f 1)) := by
  have h := tendsto_integral_poissonMeasure_mul_sub_div (g := fun k : ℕ ↦ f k)
    ⟨‖f‖, fun k ↦ (Real.norm_eq_abs _).symm.le.trans (f.norm_coe_le_norm _)⟩ r
  simp only [Nat.cast_zero, hf0, sub_zero, Nat.cast_one] at h
  refine h.congr fun t ↦ ?_
  rw [← Function.comp_def f (N t),
    (hN.hasLaw_eval t).integral_comp f.continuous.aestronglyMeasurable,
    integral_map Measurable.of_discrete.aemeasurable f.continuous.aestronglyMeasurable]

/-- **The test function `k / (1 + k)`.** With `f(k) = k / (1 + k)` at the integers `k`,
`t⁻¹ ∑ e^{-r t} (r t)^k / k! f(k) → r f(1) = r / 2`. The term `k = 0` of the series vanishes. -/
example :
    Tendsto (fun t : ℝ≥0 ↦
        (∑' k : ℕ, Real.exp (-(r * t)) * (r * t) ^ k / k ! * (k / (1 + k))) / t)
      (𝓝[>] 0) (𝓝 (r / 2)) := by
  have hg (k : ℕ) : |(k : ℝ) / (1 + k)| ≤ 1 := by
    rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]
    linarith
  have h := tendsto_integral_poissonMeasure_mul_sub_div ⟨1, hg⟩ r
  simp only [Nat.cast_zero, zero_div, sub_zero, Nat.cast_one] at h
  rw [show (r : ℝ) / 2 = r * (1 / (1 + 1)) by ring]
  refine h.congr fun t ↦ ?_
  rw [integral_poissonMeasure]
  simp [smul_eq_mul]

/-- **The hypothesis that `f` vanishes near `0`.** For `f ≡ 1`, the Lévy measure `r δ₁` gives
`∫ 1 dν = r`, but `t⁻¹ E f(N t) = t⁻¹` tends to infinity. -/
example (hN : IsFilteredPoissonProcess ℱ r N P) :
    ∫ _x, (1 : ℝ) ∂(LevyTriplet.poisson r).levyMeasure = r ∧
      Tendsto (fun t : ℝ≥0 ↦ (∫ _ω, (1 : ℝ) ∂P) / t) (𝓝[>] 0) atTop := by
  have := hN.isProbabilityMeasure
  refine ⟨by simp [LevyTriplet.poisson_levyMeasure], ?_⟩
  refine (tendsto_inv_nhdsGT_zero.comp (NNReal.map_coe_nhdsGT 0).le).congr fun t ↦ ?_
  simp

end Poisson

/-! ### Brownian motion -/

section Brownian

variable {B : ℝ≥0 → Ω → ℝ}

/-- **By the theorem.** Brownian motion has Lévy measure `0`, so `t⁻¹ P(|B t| > 1) → 0`. -/
example (hB : IsPreBrownianReal B P) (hm : ∀ t, Measurable (B t)) :
    Tendsto (fun t : ℝ≥0 ↦ P.real {ω | 1 < |B t ω|} / t) (𝓝[>] 0) (𝓝 0) := by
  have h := (IsLevyProcessInLaw.of_isPreBrownianReal hB hm).tendsto_measureReal_preimage_div
    (hasLevyTriplet_gaussian_iff.2 (hB.hasLaw_eval 1).map_eq) (s := {x | 1 < |x|}) one_pos
    (fun _ hx ↦ by simp only [Set.mem_ofPred_eq] at hx ⊢; exact hx.le) (by simp)
  simpa using h

/-- **From the Gaussian law.** `P(|B t| > 1) ≤ exp (-1 / (2 t))`, by the Gaussian tail bound for
the law `N(0, t)` of `B t`. Since `t⁻¹ exp (-1 / (2 t)) → 0`, this gives `t⁻¹ P(|B t| > 1) → 0`
without the triplet, in agreement with the theorem. -/
example (hB : IsPreBrownianReal B P) :
    (∀ t : ℝ≥0, P.real {ω | 1 < |B t ω|} ≤ Real.exp (-1 / (2 * t))) ∧
      Tendsto (fun t : ℝ≥0 ↦ P.real {ω | 1 < |B t ω|} / t) (𝓝[>] 0) (𝓝 0) := by
  have hle (t : ℝ≥0) : P.real {ω | 1 < |B t ω|} ≤ Real.exp (-1 / (2 * t)) := by
    rw [(hB.hasLaw_eval t).measureReal_eq (p := fun x ↦ 1 < |x|)
      (measurableSet_lt measurable_const continuous_abs.measurable)]
    have hsub : {x : ℝ | 1 < |x|} ⊆ {x | 1 ≤ |x - 0|} := fun x hx ↦ by
      simp only [Set.mem_ofPred_eq, sub_zero] at hx ⊢
      exact hx.le
    simpa using (measureReal_mono hsub).trans
      (measureReal_gaussianReal_abs_sub_ge_le 0 t zero_le_one)
  refine ⟨hle, ?_⟩
  -- With `u = (2 t)⁻¹ → ∞`, `t⁻¹ exp (-1 / (2 t)) = 2 u e^{-u} → 0`.
  have hu : Tendsto (fun x : ℝ ↦ (2 * x)⁻¹) (𝓝[>] 0) atTop := by
    simpa [mul_inv, mul_comm] using
      tendsto_inv_nhdsGT_zero.const_mul_atTop (by norm_num : (0 : ℝ) < 2⁻¹)
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hu).const_mul 2
  rw [mul_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun t ↦ by positivity)
    ?_ (h.comp (NNReal.map_coe_nhdsGT 0).le)
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  -- `field_simp` needs `(t : ℝ) ≠ 0` in the context.
  have : (0 : ℝ) < t := NNReal.coe_pos.2 ht
  calc P.real {ω | 1 < |B t ω|} / t ≤ Real.exp (-1 / (2 * t)) / t := by gcongr; exact hle t
    _ = _ := by
      simp only [Function.comp_apply, pow_one, div_eq_mul_inv, neg_mul, one_mul]
      field_simp

end Brownian

end TauCeti.Examples.LevySmallTime
