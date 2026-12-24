/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Topology.Order.LeftRightNhds
import TauCeti.Topology.Closure
import TauCeti.Topology.Order.CountableDiscontinuity

/-!
# Processes with right limits are continuous in measure outside a countable set of times

Let `X` be a process indexed by a second countable linear order. If `X` has a limit in measure from
the right at every time, then `X s → X t` in measure as `s → t`, from both sides, for all `t`
outside a countable set (`MeasureTheory.countable_not_tendstoInMeasure_nhds`). Neither
measurability nor finiteness of the measure is needed.

The regularity results of martingale theory are about the paths along countable sets of times: along
any countable set `T` of times, almost every path has a limit from the right at `t`, with an
exceptional event that depends on `T`. On a finite measure space this gives limits in measure from
the right (`MeasureTheory.exists_tendstoInMeasure_of_forall_countable`), because a limit along a
countably generated filter can be tested on sequences. Hence, for all `t` outside a countable set,
the limit of almost every path at `t` from the right along `T` is the value at `t`
(`MeasureTheory.countable_not_ae_tendsto_nhdsGT`). In other words, the process of the right limits
of `X` along `T` agrees almost surely with `X` at all times outside a countable set
(`MeasureTheory.countable_not_ae_eq_of_ae_tendsto_nhdsGT`).

The countable set cannot be avoided: a deterministic process with a jump at time `1` which is not
right-continuous there differs at that time from the process of its right limits.
-/

public section

open Filter Set
open scoped ENNReal Topology

namespace MeasureTheory

variable {ι Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : ι → Ω → E}

section Filter

variable {l : Filter ι} [l.IsCountablyGenerated]

/-- If `X` converges to `g` in measure along `l` and almost every path of `X` has some limit
along `l`, then almost every path of `X` converges to `g` along `l`. -/
theorem TendstoInMeasure.ae_tendsto_of_ae_exists_tendsto [PseudoEMetricSpace E] {g : Ω → E}
    (hg : TendstoInMeasure μ X l g) (h : ∀ᵐ ω ∂μ, ∃ y, Tendsto (X · ω) l (𝓝 y)) :
    ∀ᵐ ω ∂μ, Tendsto (X · ω) l (𝓝 (g ω)) := by
  obtain rfl | hl := l.eq_or_neBot
  · simp
  obtain ⟨u, hu, hug⟩ := hg.exists_seq_tendsto_ae'
  filter_upwards [h, hug] with ω ⟨y, hy⟩ hω
  rwa [← (tendsto_nhds_unique_inseparable (hy.comp hu) hω).nhds_eq]

/-- On a finite measure space, if along every countable set of indices almost every path of `X` has
a limit along `l`, then `X` converges in measure along `l`. The exceptional event and the limit may
depend on the countable set. -/
theorem exists_tendstoInMeasure_of_forall_countable [PseudoEMetricSpace E] [IsFiniteMeasure μ]
    [l.NeBot] (hX : ∀ i, AEStronglyMeasurable (X i) μ)
    (h : ∀ T : Set ι, T.Countable → ∀ᵐ ω ∂μ, ∃ y, Tendsto (X · ω) (l ⊓ 𝓟 T) (𝓝 y)) :
    ∃ g, TendstoInMeasure μ X l g := by
  -- the candidate is the limit along one sequence `u`
  obtain ⟨u, hu⟩ := l.exists_seq_tendsto
  have hseq {T : Set ι} {v : ℕ → ι} (hv : Tendsto v atTop l) (hvT : range v ⊆ T) :
      Tendsto v atTop (l ⊓ 𝓟 T) :=
    tendsto_inf.2 ⟨hv, tendsto_principal.2 (.of_forall fun n ↦ hvT (mem_range_self n))⟩
  have hlim : ∀ᵐ ω ∂μ, ∃ y, Tendsto (fun n ↦ X (u n) ω) atTop (𝓝 y) :=
    (h _ (countable_range u)).mono fun ω ⟨y, hy⟩ ↦ ⟨y, hy.comp (hseq hu Subset.rfl)⟩
  classical
  let g : Ω → E := fun ω ↦
    if hω : ∃ y, Tendsto (fun n ↦ X (u n) ω) atTop (𝓝 y) then hω.choose else X (u 0) ω
  have hg : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ X (u n) ω) atTop (𝓝 (g ω)) := by
    filter_upwards [hlim] with ω hω
    simpa only [g, dite_eq_left hω] using hω.choose_spec
  refine ⟨g, fun ε hε ↦ tendsto_of_seq_tendsto fun v hv ↦ ?_⟩
  -- along another sequence `v` the limit is the same: there is one along `u` and `v` jointly
  refine tendstoInMeasure_of_tendsto_ae (fun n ↦ hX (v n)) ?_ ε hε
  filter_upwards [hg, h _ ((countable_range u).union (countable_range v))] with ω hω ⟨y, hy⟩
  rw [(tendsto_nhds_unique_inseparable hω (hy.comp (hseq hu subset_union_left))).nhds_eq]
  exact hy.comp (hseq hv subset_union_right)

end Filter

variable [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι]

/-- **Continuity in measure outside a countable set.** If a process indexed by a second countable
linear order has a limit in measure from the right at every time, then for all `t` outside a
countable set, `X s → X t` in measure as `s → t`, from both sides. -/
theorem countable_not_tendstoInMeasure_nhds [PseudoEMetricSpace E]
    (h : ∀ p, ∃ g, TendstoInMeasure μ X (𝓝[>] p) g) :
    {t | ¬TendstoInMeasure μ X (𝓝 t) (X t)}.Countable := by
  -- it is enough to consider the thresholds `(n + 1)⁻¹`
  have hcount (n : ℕ) :
      {t | ¬∀ᶠ s in 𝓝 t, μ {ω | (n + 1 : ℝ≥0∞)⁻¹ ≤ edist (X s ω) (X t ω)} ≤
        (n + 1 : ℝ≥0∞)⁻¹}.Countable := by
    refine TauCeti.countable_not_eventually_nhds_of_eventually_nhdsGT_prod fun p ↦ ?_
    obtain ⟨g, hg⟩ := h p
    have hn : (0 : ℝ≥0∞) < (n + 1 : ℝ≥0∞)⁻¹ / 2 := by simp
    have hev := (hg _ hn).eventually (ge_mem_nhds hn)
    filter_upwards [hev.prod_mk hev] with ⟨s, t⟩ ⟨hs, ht⟩
    refine (measure_mono fun ω hω ↦ ?_).trans ((measure_union_le _ _).trans
      ((add_le_add hs ht).trans_eq (ENNReal.add_halves _)))
    by_contra hlt
    simp only [mem_union, mem_ofPred_eq, not_or, not_le] at hlt hω
    refine hω.not_gt ((edist_triangle_right _ _ (g ω)).trans_lt ?_)
    exact (ENNReal.add_lt_add hlt.1 hlt.2).trans_eq (ENNReal.add_halves _)
  refine (countable_iUnion hcount).mono fun t ht ↦ ?_
  by_contra hcon
  simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_not] at hcon
  refine ht fun ε hε ↦ ENNReal.tendsto_nhds_zero.2 fun δ hδ ↦ ?_
  obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt (lt_min hε hδ).ne'
  have hn' : (n + 1 : ℝ≥0∞)⁻¹ ≤ min ε δ := (ENNReal.inv_le_inv.2 le_self_add).trans hn.le
  filter_upwards [hcon n] with s hs
  exact (measure_mono fun ω hω ↦ (hn'.trans (min_le_left _ _)).trans hω).trans
    (hs.trans (hn'.trans (min_le_right _ _)))

variable [IsFiniteMeasure μ]

/-- If along every countable set of times almost every path of `X` has a limit from the right at
every given time, then `X s → X t` in measure as `s → t`, for all `t` outside a countable set. -/
theorem countable_not_tendstoInMeasure_nhds_of_forall_countable [PseudoEMetricSpace E]
    (hX : ∀ t, AEStronglyMeasurable (X t) μ)
    (h : ∀ p, ∀ T : Set ι, T.Countable → ∀ᵐ ω ∂μ, ∃ y, Tendsto (X · ω) (𝓝[T ∩ Ioi p] p) (𝓝 y)) :
    {t | ¬TendstoInMeasure μ X (𝓝 t) (X t)}.Countable := by
  refine countable_not_tendstoInMeasure_nhds fun p ↦ ?_
  obtain hp | hp := (𝓝[>] p).eq_or_neBot
  · exact ⟨X p, fun ε _ ↦ by simp [hp]⟩
  · refine exists_tendstoInMeasure_of_forall_countable hX fun T hT ↦ ?_
    simpa only [nhdsWithin_inter', inter_comm T, nhdsWithin, inf_assoc, inf_principal]
      using h p T hT

/-- Suppose that along every countable set of times almost every path of `X` has a limit from the
right at every given time. Then, for `T` countable and all `t` outside a countable set, the limit of
almost every path from the right at `t` along `T` is the value at `t`. -/
theorem countable_not_ae_tendsto_nhdsGT [PseudoEMetricSpace E]
    (hX : ∀ t, AEStronglyMeasurable (X t) μ)
    (h : ∀ p, ∀ T : Set ι, T.Countable → ∀ᵐ ω ∂μ, ∃ y, Tendsto (X · ω) (𝓝[T ∩ Ioi p] p) (𝓝 y))
    {T : Set ι} (hT : T.Countable) :
    {t | ¬∀ᵐ ω ∂μ, Tendsto (X · ω) (𝓝[T ∩ Ioi t] t) (𝓝 (X t ω))}.Countable := by
  refine (countable_not_tendstoInMeasure_nhds_of_forall_countable hX h).mono fun t ht ↦ ?_
  exact fun hcont ↦
    ht ((hcont.mono nhdsWithin_le_nhds).ae_tendsto_of_ae_exists_tendsto (h t T hT))

/-- **The process of right limits agrees with the process outside a countable set of times.**
Suppose that along every countable set of times almost every path of `X` has a limit from the right
at every given time. Let `T` be a countable dense set of times, and `Y` a process such that, for
every `t`, almost every path of `X` tends to `Y t` from the right at `t` along `T`. Then
`Y t = X t` almost surely, for all `t` outside a countable set. -/
theorem countable_not_ae_eq_of_ae_tendsto_nhdsGT [EMetricSpace E]
    (hX : ∀ t, AEStronglyMeasurable (X t) μ)
    (h : ∀ p, ∀ T : Set ι, T.Countable → ∀ᵐ ω ∂μ, ∃ y, Tendsto (X · ω) (𝓝[T ∩ Ioi p] p) (𝓝 y))
    {T : Set ι} (hT : T.Countable) (hTd : Dense T) {Y : ι → Ω → E}
    (hY : ∀ t, ∀ᵐ ω ∂μ, Tendsto (X · ω) (𝓝[T ∩ Ioi t] t) (𝓝 (Y t ω))) :
    {t | ¬Y t =ᵐ[μ] X t}.Countable := by
  -- outside the countable set of times isolated on the right, the right limit along `T` is unique
  refine ((countable_not_ae_tendsto_nhdsGT hX h hT).union
    countable_setOfPred_isolated_right).mono fun t ht ↦ ?_
  by_contra hcon
  simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hcon
  have : (𝓝[T ∩ Ioi t] t).NeBot := by
    have : (𝓝[>] t).NeBot := ⟨hcon.2⟩
    rw [inter_comm, nhdsWithin_inter']
    exact frequently_mem_iff_neBot.1 (hTd.frequently_mem_nhdsWithin isOpen_Ioi)
  refine ht ?_
  filter_upwards [hY t, hcon.1] with ω h1 h2 using tendsto_nhds_unique h1 h2

end MeasureTheory
