/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.ProjectionFamily.Basic
public import TauCeti.MeasureTheory.Function.Lp.Unconditional

/-!
# Randomized projection series in Bochner spaces

An unconditional projection decomposition remains unconditionally convergent after its
components are multiplied by scalar random variables dominated by a common `Lᵖ` function.
Two-sided bounds on the finite randomized sums pass to the resulting Bochner `Lᵖ` sum
without changing either constant.

On a probability space the majorant can be the constant one, covering independent real
Rademacher signs, also when the vector space is complex. Independence is unnecessary for
the convergence argument; it enters when establishing the finite randomized bounds.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Section 4.1, Theorem 4.1.14, pp. 277–279.
-/

public section

noncomputable section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace TauCeti.ProjectionFamily.Unconditional

variable {ι Ω 𝕜 E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞}
  [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] [Fact (1 ≤ p)]
  {D : ProjectionFamily ι 𝕜 E}

/-- Randomized finite projection bounds pass to an unconditionally convergent Bochner
series with exactly the same upper and lower constants. The scalar multipliers may be
arbitrarily dependent and need only admit a common `Lᵖ` majorant. -/
theorem exists_hasSum_compLp_toSpanSingleton (hD : D.Unconditional)
    (a : ι → Lp 𝕜 p μ) {G : Lp ℝ p μ}
    (ha : ∀ i, ∀ᵐ ω ∂μ, ‖a i ω‖ ≤ ‖G ω‖) (x : E) {A B : ℝ}
    (hu : ∀ s : Finset ι,
      ‖∑ i ∈ s, (ContinuousLinearMap.toSpanSingleton 𝕜 (D.component i x)).compLp (a i)‖ ≤
        B * ‖x‖)
    (hl : ∀ s : Finset ι, ‖D.partialSum s x‖ ≤
      A * ‖∑ i ∈ s, (ContinuousLinearMap.toSpanSingleton 𝕜 (D.component i x)).compLp (a i)‖) :
    ∃ F : Lp E p μ,
      HasSum (fun i ↦ (ContinuousLinearMap.toSpanSingleton 𝕜 (D.component i x)).compLp (a i)) F ∧
        ‖F‖ ≤ B * ‖x‖ ∧ ‖x‖ ≤ A * ‖F‖ := by
  have hs := (hD.hasSum x).summable.compLp_toSpanSingleton_of_dominated a ha
  refine ⟨_, hs.hasSum, ?_, ?_⟩
  · exact le_of_tendsto' hs.hasSum.norm hu
  · apply le_of_tendsto_of_tendsto' (hD.hasSum x).norm (hs.hasSum.norm.const_mul A)
    intro s
    simpa only [D.partialSum_apply] using hl s

/-- For a naturally indexed unconditional decomposition, bounds on ordered finite
randomized sums suffice to bound the unconditional Bochner sum with the same constants.
The scalar multipliers need only admit a common `Lᵖ` majorant. -/
theorem exists_hasSum_compLp_toSpanSingleton_of_range
    {D : ProjectionFamily ℕ 𝕜 E} (hD : D.Unconditional)
    (a : ℕ → Lp 𝕜 p μ) {G : Lp ℝ p μ}
    (ha : ∀ i, ∀ᵐ ω ∂μ, ‖a i ω‖ ≤ ‖G ω‖) (x : E) {A B : ℝ}
    (hu : ∀ n : ℕ,
      ‖∑ i ∈ Finset.range n,
        (ContinuousLinearMap.toSpanSingleton 𝕜 (D.component i x)).compLp (a i)‖ ≤ B * ‖x‖)
    (hl : ∀ n : ℕ, ‖D.partialSum (Finset.range n) x‖ ≤
      A * ‖∑ i ∈ Finset.range n,
        (ContinuousLinearMap.toSpanSingleton 𝕜 (D.component i x)).compLp (a i)‖) :
    ∃ F : Lp E p μ,
      HasSum (fun i ↦ (ContinuousLinearMap.toSpanSingleton 𝕜 (D.component i x)).compLp (a i)) F ∧
        ‖F‖ ≤ B * ‖x‖ ∧ ‖x‖ ≤ A * ‖F‖ := by
  have hs := (hD.hasSum x).summable.compLp_toSpanSingleton_of_dominated a ha
  refine ⟨_, hs.hasSum, ?_, ?_⟩
  · exact le_of_tendsto' hs.hasSum.tendsto_sum_nat.norm hu
  · apply le_of_tendsto_of_tendsto' (hD.hasSum x).tendsto_sum_nat.norm
      (hs.hasSum.tendsto_sum_nat.norm.const_mul A)
    intro n
    simpa only [D.partialSum_apply] using hl n

end TauCeti.ProjectionFamily.Unconditional
