/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Independence.Filtration
import Mathlib.Probability.Independence.ZeroOne
import TauCeti.MeasureTheory.Group.Arithmetic
import TauCeti.MeasureTheory.Measure.Continuity
import TauCeti.Probability.Independence.Completion

/-!
# The zero-one law for the start of a process with independent increments

Let `X` be a process adapted to a filtration `ℱ`, whose increments are independent of the past and
whose starting value `X ⊥` is deterministic. Assume that along some sequence of times `u n > ⊥`
tending to `⊥` the values `X (u n)` converge almost surely to `X ⊥`. An event that belongs to
`ℱ.rightCont ⊥`, so that it is decided immediately after the start, and that is an event of the
process `X` has probability zero or one. For Brownian motion this is Blumenthal's zero-one law.

The law turns a lower bound for probabilities at small times into an almost sure statement: if the
times `t n > ⊥` tend to `⊥` and events `G n` of the past up to time `t n` have probability at least
`δ > 0` for infinitely many `n`, then almost surely `G n` occurs for infinitely many `n`. In
particular this applies to the events that `X (t n)` lies in a fixed measurable set.

## Main results

* `MeasureTheory.Adapted.measure_eq_zero_or_one_of_rightCont`: the zero-one law.
* `MeasureTheory.Adapted.ae_frequently_mem_of_measurableSet_of_frequently_le_measure`: events with
  probabilities bounded below at arbitrarily small times.
* `MeasureTheory.Adapted.ae_frequently_mem_of_frequently_le_measure`: visits at arbitrarily small
  times.

## References

* P. Mörters, Y. Peres, *Brownian Motion*, Cambridge University Press, 2010, Theorems 2.5 and 2.7.
* I. Karatzas, S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition, Springer,
  1991, §2.7.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace MeasureTheory.Adapted

variable {Ω ι E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsZeroOrProbabilityMeasure μ]
  [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι] [AddGroup E]
  [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] [HasOuterApproxClosed E]
  [ContinuousSub E] [MeasurableSub₂ E] {ℱ : Filtration ι mΩ} {X : ι → Ω → E}

/-- **Zero-one law for the start of a process with independent increments.** Let `X` be an adapted
process whose increments are independent of the past, with a deterministic starting value `c`, whose
values along some sequence of times `u n > ⊥` tending to `⊥` converge almost surely to the starting
value. An event of `ℱ.rightCont ⊥` that is also an event of the process `X` has probability zero or
one. -/
theorem measure_eq_zero_or_one_of_rightCont (hX : Adapted ℱ X)
    (hindep : ∀ ⦃s t : ι⦄, s ≤ t → Indep (.comap (X t - X s) inferInstance) (ℱ s) μ)
    (hlim : ∃ u : ℕ → ι, (∀ n, ⊥ < u n) ∧ Tendsto u atTop (𝓝 ⊥) ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n ↦ X (u n) ω) atTop (𝓝 (X ⊥ ω)))
    {c : E} (h0 : ∀ᵐ ω ∂μ, X ⊥ ω = c) {A : Set Ω} (hA : MeasurableSet[ℱ.rightCont ⊥] A)
    (hAX : MeasurableSet[.comap (fun ω t ↦ X t ω) inferInstance] A) : μ A = 0 ∨ μ A = 1 := by
  rcases eq_zero_or_isProbabilityMeasure μ with rfl | _
  · simp
  have : MeasurableAdd E := TauCeti.measurableAdd_of_measurableSub
  -- The increments determine `X - X ⊥ + c`, which is almost surely the process `X`.
  have hind : Indep (.comap (fun ω t ↦ X t ω - X ⊥ ω + c) inferInstance) (ℱ.rightCont ⊥) μ :=
    indep_of_indep_of_le_left (hX.indep_comap_sub_Ici_rightCont_of_ae_tendsto hindep hlim) <|
      MeasurableSpace.comap_le_comap_of_eq_comp (fun f t ↦ f ⟨t, bot_le⟩ + c) (by fun_prop) rfl
  have hXc : (fun ω t ↦ X t ω - X ⊥ ω + c) =ᵐ[μ] fun ω t ↦ X t ω := by
    filter_upwards [h0] with ω hω
    simp only [hω, sub_add_cancel]
  exact measure_eq_zero_or_one_of_indepSet_self <|
    (hind.comap_congr_left hXc).indepSet_of_measurableSet hAX hA

/-- **Events at arbitrarily small times.** Let `X` be an adapted process whose increments are
independent of the past, with a deterministic starting value `c`, whose values along some sequence
of times `u n > ⊥` tending to `⊥` converge almost surely to the starting value. Let the times
`t n > ⊥` tend to `⊥`, and let `G n` be an event of `ℱ (t n)` that is also an event of the process
`X`. If `G n` has probability at least `δ ≠ 0` for infinitely many `n`, then almost surely `G n`
occurs for infinitely many `n`. -/
theorem ae_frequently_mem_of_measurableSet_of_frequently_le_measure (hX : Adapted ℱ X)
    (hindep : ∀ ⦃s t : ι⦄, s ≤ t → Indep (.comap (X t - X s) inferInstance) (ℱ s) μ)
    (hlim : ∃ u : ℕ → ι, (∀ n, ⊥ < u n) ∧ Tendsto u atTop (𝓝 ⊥) ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n ↦ X (u n) ω) atTop (𝓝 (X ⊥ ω)))
    {c : E} (h0 : ∀ᵐ ω ∂μ, X ⊥ ω = c) {t : ℕ → ι} (ht : Tendsto t atTop (𝓝[>] ⊥))
    {G : ℕ → Set Ω} (hG : ∀ n, MeasurableSet[ℱ (t n)] (G n))
    (hGX : ∀ n, MeasurableSet[.comap (fun ω t ↦ X t ω) inferInstance] (G n))
    {δ : ℝ≥0∞} (hδ : δ ≠ 0) (h : ∃ᶠ n in atTop, δ ≤ μ (G n)) :
    ∀ᵐ ω ∂μ, ∃ᶠ n in atTop, ω ∈ G n := by
  rcases eq_zero_or_isProbabilityMeasure μ with rfl | _
  · simp
  have hne : (𝓝[>] (⊥ : ι)).NeBot := ht.neBot
  let L : Set Ω := {ω | ∃ᶠ n in atTop, ω ∈ G n}
  have hLeq (N : ℕ) : L = limsup (fun n ↦ G (n + N)) atTop := by
    rw [limsup_nat_add G N]
    ext ω
    simp [L, mem_limsup_iff_frequently_mem]
  have hL : MeasurableSet[ℱ.rightCont ⊥] L := by
    rw [ℱ.rightCont_eq_of_neBot_nhdsGT]
    simp only [MeasurableSpace.measurableSet_iInf]
    intro s hs
    obtain ⟨N, hN⟩ := eventually_atTop.1
      ((ht.mono_right nhdsWithin_le_nhds).eventually_lt_const hs)
    rw [hLeq N]
    exact @MeasurableSet.measurableSet_limsup Ω (ℱ s) _ fun n ↦
      ℱ.mono (hN (n + N) le_add_self).le _ (hG (n + N))
  have hLX : MeasurableSet[.comap (fun ω t ↦ X t ω) inferInstance] L := by
    rw [hLeq 0]
    exact @MeasurableSet.measurableSet_limsup Ω (.comap (fun ω t ↦ X t ω) inferInstance) _
      fun n ↦ hGX (n + 0)
  have h1 : μ L = 1 := by
    refine (hX.measure_eq_zero_or_one_of_rightCont hindep hlim h0 hL hLX).resolve_left fun h0 ↦ ?_
    have hle : μ Lᶜ ≤ 1 - δ := TauCeti.measure_le_of_eventually_mem_of_frequently_measure_le
      (G := fun n ↦ (G n)ᶜ) (.of_forall fun ω hω ↦ not_frequently.1 hω)
      (h.mono fun n hn ↦ prob_compl_le_one_sub_of_le_prob hn (ℱ.le _ _ (hG n)))
    rw [(prob_compl_eq_one_iff (ℱ.rightCont.le _ _ hL)).2 h0] at hle
    exact hle.not_gt (ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hδ)
  exact (mem_ae_iff_prob_eq_one (ℱ.rightCont.le _ _ hL)).2 h1

/-- **Visits at arbitrarily small times.** Let `X` be an adapted process whose increments are
independent of the past, with a deterministic starting value `c`, whose values along some sequence
of times `u n > ⊥` tending to `⊥` converge almost surely to the starting value. Let the times
`t n > ⊥` tend to `⊥`. If `X (t n)` lies in the measurable set `A` with probability at least
`δ ≠ 0` for infinitely many `n`, then almost surely `X (t n)` lies in `A` for infinitely many
`n`. -/
theorem ae_frequently_mem_of_frequently_le_measure (hX : Adapted ℱ X)
    (hindep : ∀ ⦃s t : ι⦄, s ≤ t → Indep (.comap (X t - X s) inferInstance) (ℱ s) μ)
    (hlim : ∃ u : ℕ → ι, (∀ n, ⊥ < u n) ∧ Tendsto u atTop (𝓝 ⊥) ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n ↦ X (u n) ω) atTop (𝓝 (X ⊥ ω)))
    {c : E} (h0 : ∀ᵐ ω ∂μ, X ⊥ ω = c) {t : ℕ → ι} (ht : Tendsto t atTop (𝓝[>] ⊥)) {A : Set E}
    (hA : MeasurableSet A) {δ : ℝ≥0∞} (hδ : δ ≠ 0) (h : ∃ᶠ n in atTop, δ ≤ μ (X (t n) ⁻¹' A)) :
    ∀ᵐ ω ∂μ, ∃ᶠ n in atTop, X (t n) ω ∈ A :=
  hX.ae_frequently_mem_of_measurableSet_of_frequently_le_measure hindep hlim h0 ht
    (G := fun n ↦ X (t n) ⁻¹' A) (fun n ↦ hX (t n) hA)
    (fun n ↦ ⟨_, measurable_pi_apply (t n) hA, rfl⟩) hδ h

end MeasureTheory.Adapted
