/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.LocalProperty

import TauCeti.Topology.Order.WithTop

/-!
# Localizing sequences under a change of measure on every horizon

A localizing sequence for a measure `P` is a localizing sequence for every measure `Q` such that,
for each time `t`, the `P`-null events of `ℱ t` are `Q`-null. The measure `Q` need not be absolutely
continuous with respect to `P` on the whole σ-algebra; for that case see
`ProbabilityTheory.IsLocalizingSequence.mono_ac`. The weaker hypothesis is the one available when
`Q` has a density with respect to `P` on every finite horizon only, as in the change of measure for
Brownian motion with drift on an infinite time interval.

## Main results

* `ProbabilityTheory.IsLocalizingSequence.mono_of_forall_measurableSet`: the transfer of localizing
  sequences.

## References

* J. Jacod, A. N. Shiryaev, *Limit Theorems for Stochastic Processes*, second edition, Springer,
  2003, Chapter III, §3.
-/

public section

open MeasureTheory Filter Set TopologicalSpace
open scoped Topology

namespace ProbabilityTheory

/-- A localizing sequence for `P` is a localizing sequence for `Q` if every `P`-null event of each
`ℱ t` is `Q`-null. -/
theorem IsLocalizingSequence.mono_of_forall_measurableSet {ι Ω : Type*} [LinearOrder ι]
    [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ι mΩ} {P Q : Measure Ω} {τ : ℕ → Ω → WithTop ι}
    (hτ : IsLocalizingSequence ℱ τ P)
    (hQP : ∀ t s, MeasurableSet[ℱ t] s → P s = 0 → Q s = 0) :
    IsLocalizingSequence ℱ τ Q := by
  obtain ⟨D, hDc, hD⟩ := WithTop.exists_countable_forall_lt_exists_mem ι
  have hmono : ∀ᵐ ω ∂Q, Monotone (τ · ω) := by
    have hq (n : ℕ) (q : ι) : ∀ᵐ ω ∂Q, ω ∉ {ω | τ (n + 1) ω ≤ q} ∩ {ω | (q : WithTop ι) < τ n ω} :=
      measure_eq_zero_iff_ae_notMem.1 <| hQP q _
        (((hτ.isStoppingTime (n + 1)).measurableSet_le q).inter
          ((hτ.isStoppingTime n).measurableSet_gt q)) <|
        measure_eq_zero_iff_ae_notMem.2 <| hτ.mono.mono fun ω hm hω ↦
          (hω.2.trans_le (hm n.le_succ)).not_ge hω.1
    filter_upwards [ae_all_iff.2 fun n ↦ (ae_ball_iff hDc).2 fun q _ ↦ hq n q] with ω hω
    refine monotone_nat_of_le_succ fun n ↦ not_lt.1 fun hlt ↦ ?_
    obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.1 hlt.ne_top
    obtain ⟨q, hqD, haq, hqb⟩ := hD a (τ n ω) (ha ▸ hlt)
    exact hω n q hqD ⟨ha.symm.trans_le (WithTop.coe_le_coe.2 haq), hqb⟩
  refine ⟨⟨hτ.isStoppingTime, ?_⟩, hmono⟩
  have hb (q : ι) : ∀ᵐ ω ∂Q, ω ∉ ⋂ n, {ω | τ n ω ≤ q} :=
    measure_eq_zero_iff_ae_notMem.1 <| hQP q _
      (MeasurableSet.iInter fun n ↦ (hτ.isStoppingTime n).measurableSet_le q) <|
      measure_eq_zero_iff_ae_notMem.2 <| hτ.tendsto_top.mono fun ω ht hω ↦ by
        obtain ⟨n, hn⟩ := (ht.eventually (lt_mem_nhds (WithTop.coe_lt_top q))).exists
        exact hn.not_ge (mem_iInter.1 hω n)
  filter_upwards [hmono, (ae_ball_iff hDc).2 fun q _ ↦ hb q] with ω hm hω
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ absurd ha not_top_lt⟩
  lift a to ι using ha.ne
  obtain ⟨q, hqD, haq, -⟩ := hD a ⊤ ha
  obtain ⟨n, hn⟩ := not_forall.1 (mt mem_iInter.2 (hω q hqD))
  filter_upwards [eventually_ge_atTop n] with k hk
  exact ((WithTop.coe_le_coe.2 haq).trans_lt (not_le.1 hn)).trans_le (hm hk)

end ProbabilityTheory
