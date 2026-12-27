/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne, The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.Predictable
import TauCeti.MeasureTheory.Function.StronglyMeasurable.SummableIncrements
import TauCeti.Probability.Process.Predictable.Basic

/-!
# Limits of predictable processes with summable increments

The set `N` of pairs `(t, ω)` at which the series `∑ⱼ ‖V (j + 1) t ω - V j t ω‖` of increments of
a sequence of predictable processes diverges is predictable. For processes valued in a complete
seminormed group the sequence converges off `N`, and setting the processes to `0` on `N` gives a
sequence of predictable processes which converges at every `(t, ω)` and is dominated by one finite
predictable process.

In the theory of stochastic integration this produces the integrand of a limit of stochastic
integrals `∫ V n dX`: along a fast subsequence the set `N` is negligible for the integrator, and
the limit and dominating processes are those of a dominated convergence argument.

## Main statements

* `MeasureTheory.measurableSet_predictable_tsum_eNorm_eq_top`: the divergence set of a countable
  series of norms of predictable processes is predictable.
* `MeasureTheory.IsStronglyPredictable.exists_tendsto_indicator_and_norm_le`: the predictable
  limit and the predictable dominating process.

## Provenance

Adapted from `BrownianMotion/SemimartingaleIntegral/Closedness.lean` in
<https://github.com/RemyDegenne/brownian-motion> at commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5` (Copyright (c) 2026 Rémy Degenne, Apache 2.0).

## References

* J. Mémin, *Espaces de semi martingales et changement de probabilité*, Z. Wahrsch. Verw. Gebiete
  52, 1980.
-/

public section

open Filter Set
open scoped ENNReal Topology

namespace MeasureTheory

variable {ι Ω E : Type*} {mΩ : MeasurableSpace Ω} [Preorder ι] [OrderBot ι] {𝓕 : Filtration ι mΩ}

/-- The set where a countable series of norms of predictable processes diverges is predictable. -/
theorem measurableSet_predictable_tsum_eNorm_eq_top {κ : Type*} [Countable κ] [TopologicalSpace E]
    [ContinuousENorm E] {D : κ → ι → Ω → E} (hD : ∀ k, IsStronglyPredictable 𝓕 (D k)) :
    MeasurableSet[𝓕.predictable] {p : ι × Ω | ∑' k, ‖D k p.1 p.2‖ₑ = ∞} :=
  StronglyMeasurable.measurableSet_tsum_eNorm_eq_top (mX := 𝓕.predictable)
    fun k ↦ (hD k).stronglyMeasurable_uncurry

/-- **Predictable limit and domination off the divergence set.** For predictable processes `V n`
with values in a complete seminormed group, let `N` be the predictable set where the series
`∑ⱼ ‖V (j + 1) t ω - V j t ω‖` diverges. The processes equal to `V n` off `N` and to `0` on `N`
converge at every `(t, ω)` to a predictable process `W`, and are all bounded in norm by one real
predictable process `G`. -/
theorem IsStronglyPredictable.exists_tendsto_indicator_and_norm_le [SeminormedAddCommGroup E]
    [CompleteSpace E] {V : ℕ → ι → Ω → E} (hV : ∀ n, IsStronglyPredictable 𝓕 (V n)) :
    ∃ (W : ι → Ω → E) (G : ι → Ω → ℝ), IsStronglyPredictable 𝓕 W ∧ IsStronglyPredictable 𝓕 G ∧
      (∀ t ω, Tendsto (fun n ↦ {p : ι × Ω | ∑' j, ‖V (j + 1) p.1 p.2 - V j p.1 p.2‖ₑ = ∞}ᶜ.indicator
        (Function.uncurry (V n)) (t, ω)) atTop (𝓝 (W t ω))) ∧
      ∀ n t ω, ‖{p : ι × Ω | ∑' j, ‖V (j + 1) p.1 p.2 - V j p.1 p.2‖ₑ = ∞}ᶜ.indicator
        (Function.uncurry (V n)) (t, ω)‖ ≤ G t ω := by
  obtain ⟨W, G, hW, hG, hlim, hle⟩ :=
    StronglyMeasurable.exists_tendsto_indicator_and_norm_le (mX := 𝓕.predictable)
      fun n ↦ (hV n).stronglyMeasurable_uncurry
  exact ⟨Function.curry W, Function.curry G, .of_stronglyMeasurable_uncurry hW,
    .of_stronglyMeasurable_uncurry hG, fun t ω ↦ hlim (t, ω),
    fun n t ω ↦ hle n (t, ω)⟩

end MeasureTheory
