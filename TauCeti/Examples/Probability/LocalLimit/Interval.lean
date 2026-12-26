/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LocalLimit.Interval
import TauCeti.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Probability.Distributions.Cauchy.CharFun

/-!
# Interval probabilities of sums of Cauchy variables

Let `X 0, X 1, …` be independent standard Cauchy variables. Then `Sₙ / n` is again standard Cauchy,
for `Sₙ = X 0 + ⋯ + X (n - 1)`, so the criterion
`TauCeti.Probability.eventually_abs_mul_measureReal_Icc_sub_charFunDensity_le` applies with the
scales `n` and the centres `0`, and gives, uniformly in `x` and in `h ∈ [0, H]`,

`n · P(Sₙ ∈ [x, x + h]) - h (π (1 + (x / n)²))⁻¹ → 0`.

The summands have no mean, and the scale is `n` instead of `√n`.
-/

open MeasureTheory ProbabilityTheory TauCeti.Probability Filter Set
open scoped Topology

namespace TauCeti.Examples.LocalLimitInterval

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The interval probabilities of a sum of `n` independent standard Cauchy variables, at the
scale `n`. -/
example (X : ℕ → Ω → ℝ) (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (cauchyMeasure 0 1) P)
    (H : ℝ) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, ∀ h ∈ Icc 0 H,
      |n * P.real {ω | ∑ i ∈ Finset.range n, X i ω ∈ Icc x (x + h)} -
        h * (Real.pi * (1 + (x / n) ^ 2))⁻¹| ≤ ε := by
  intro ε hε
  have := hindep.isProbabilityMeasure
  have hS (n : ℕ) : AEMeasurable (fun ω ↦ ∑ i ∈ Finset.range n, X i ω) P :=
    Finset.aemeasurable_fun_sum _ fun i _ ↦ (hlaw i).aemeasurable
  have hν := (integrable_charFun_cauchyMeasure_iff (x₀ := 0)).2 one_ne_zero
  -- `Sₙ / n` is standard Cauchy.
  have hmap {n : ℕ} (hn : n ≠ 0) : (P.map fun ω ↦ ∑ i ∈ Finset.range n, X i ω).map
      (fun x : ℝ ↦ (x - 0) / n) = cauchyMeasure 0 1 := by
    have : NeZero n := ⟨hn⟩
    have h := (hindep.precomp Fin.val_injective).hasLaw_average_cauchyMeasure
      fun i : Fin n ↦ hlaw i
    rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) (hS n), ← h.map_eq]
    simp only [Function.comp_def, Finset.sum_range, Fintype.card_fin, sub_zero,
      div_eq_inv_mul]
  have hlim (T : ℝ) (hT : 0 < T) : Tendsto (fun n : ℕ ↦ ∫ t, ‖(Ioc (-(T * n)) (T * n)).indicator
      (charFun ((P.map fun ω ↦ ∑ i ∈ Finset.range n, X i ω).map fun x ↦ (x - 0) / n)) t -
        charFun (cauchyMeasure 0 1) t‖) atTop (𝓝 0) := by
    have hTn : Tendsto (fun n : ℕ ↦ T * n) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop hT
    refine ((aecover_Ioc (tendsto_neg_atTop_atBot.comp hTn) hTn).tendsto_integral_norm_indicator_sub
      hν).congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    simp only [hmap hn, Function.comp_apply]
  filter_upwards [eventually_abs_mul_measureReal_Icc_sub_charFunDensity_le
    (ρ := fun n : ℕ ↦ P.map fun ω ↦ ∑ i ∈ Finset.range n, X i ω) (b := fun _ ↦ 0)
    tendsto_natCast_atTop_atTop hν hlim H hε] with n hn x h hh
  have h₁ := hn x h hh
  rw [map_measureReal_apply_of_aemeasurable (hS n) measurableSet_Icc,
    charFunDensity_cauchyMeasure, cauchyPDFReal_def'] at h₁
  simpa [preimage, mul_comm] using h₁

end TauCeti.Examples.LocalLimitInterval
