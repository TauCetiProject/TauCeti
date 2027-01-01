/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import TauCeti.Probability.Process.StochasticInterval
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import TauCeti.Probability.Process.StoppedValue.Basic
import TauCeti.Probability.Process.Stopping

/-!
# Sums of a process over the graphs of countably many stopping times

Let `Y` be a strongly progressive process which vanishes outside the union of the graphs of
countably many stopping times. If for every time `t` and every `ω` the values `Y s ω` for `s ≤ t`
are summable, then the process `t ↦ ∑_{s ≤ t} Y s` is adapted
(`MeasureTheory.IsStronglyProgressive.stronglyAdapted_tsum_Iic`). The sum runs over all the times
`s ≤ t`, of which there may be uncountably many, but for each `ω` only countably many of its terms
are not zero.

On a single path along which the random times up to `t` are distinct, for instance if their graphs
are disjoint, the sum over the times `s ≤ t` is the sum of the values of `Y` at those of the random
times which are at most `t` (`MeasureTheory.hasSum_indicator_stoppedValue_iff`). This needs no
measurability, and the times may be partially ordered.

The graphs may intersect, and the times at which `Y` is not zero may accumulate. No condition is
needed on the filtration: the stopping times can be replaced by stopping times with disjoint graphs
(`MeasureTheory.exists_seq_pairwise_disjoint_stochGraph`), and this only involves the events on
which two of them are equal.

The main example is a sum over the jumps of a càdlàg process; see
`MeasureTheory.StronglyAdapted.stronglyAdapted_tsum_Iic_of_forall_tendsto_imp_eq_zero`.
-/

public section

open Function Set
open TopologicalSpace (PseudoMetrizableSpace)

namespace MeasureTheory

variable {ι Ω G κ : Type*}

/-- Let `S` be random times whose values up to time `t` are distinct at `ω`, which holds in
particular if their graphs are disjoint. A sum over the times `s ≤ t` of terms which vanish outside
the values `S k ω` is the sum over `k` of the terms at the times `S k ω ≤ t`: one of the two sums
converges to `a` if and only if the other one does. -/
theorem hasSum_indicator_stoppedValue_iff [Preorder ι] [Nonempty ι] [AddCommMonoid G]
    [TopologicalSpace G] {S : κ → Ω → WithTop ι} {Y : ι → Ω → G} {t : ι} {ω : Ω} {a : G}
    (hS : InjOn (fun k ↦ S k ω) {k | S k ω ≤ t}) (hY : ∀ s ≤ t, (∀ k, S k ω ≠ s) → Y s ω = 0) :
    HasSum (fun k ↦ {ω | S k ω ≤ t}.indicator (stoppedValue Y (S k)) ω) a ↔
      HasSum (fun s : Iic t ↦ Y s ω) a := by
  classical
  have hcoe (k : {k | S k ω ≤ t}) : ∃ s : Iic t, S k ω = (s : ι) := by
    obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 (k.property.trans_lt (WithTop.coe_lt_top t)).ne
    exact ⟨⟨s, WithTop.coe_le_coe.1 (hs.trans_le k.property)⟩, hs.symm⟩
  choose e he using hcoe
  have he_inj : Injective e := fun k l hkl ↦
    Subtype.ext (hS k.property l.property (by simp only [he, hkl]))
  have hind : (fun k ↦ {ω | S k ω ≤ t}.indicator (stoppedValue Y (S k)) ω) =
      {k | S k ω ≤ t}.indicator fun k ↦ stoppedValue Y (S k) ω := by
    ext k
    simp only [indicator_apply, mem_ofPred_eq]
  have hval : (fun k ↦ stoppedValue Y (S k) ω) ∘ ((↑) : {k | S k ω ≤ t} → κ) =
      (fun s : Iic t ↦ Y s ω) ∘ e := funext fun k ↦ stoppedValue_of_eq (he k)
  rw [hind, ← hasSum_subtype_iff_indicator, hval]
  refine he_inj.hasSum_iff fun s hs ↦ hY s s.property fun k hk ↦ hs
    ⟨⟨k, hk.trans_le (WithTop.coe_le_coe.2 s.property)⟩, ?_⟩
  exact Subtype.ext (WithTop.coe_injective ((he _).symm.trans hk))

/-- **Sums over the graphs of countably many stopping times are adapted.** Let `Y` be a strongly
progressive process which vanishes outside the union of the graphs of countably many stopping times,
and such that the values `Y s ω`, `s ≤ t`, are always summable. Then the process
`t ↦ ∑_{s ≤ t} Y s` is adapted. The graphs may intersect, and the filtration is arbitrary. -/
theorem IsStronglyProgressive.stronglyAdapted_tsum_Iic [Countable κ] [LinearOrder ι]
    [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι] [MeasurableSpace ι]
    [BorelSpace ι] [AddCommMonoid G] [TopologicalSpace G] [ContinuousAdd G]
    [PseudoMetrizableSpace G] {m : MeasurableSpace Ω} {ℱ : Filtration ι m} {Y : ι → Ω → G}
    {T : κ → Ω → WithTop ι} (hY : IsStronglyProgressive ℱ Y) (hT : ∀ k, IsStoppingTime ℱ (T k))
    (hYT : ∀ s ω, (s, ω) ∉ ⋃ k, stochGraph (T k) → Y s ω = 0)
    (hs : ∀ (t : ι) ω, Summable fun s : Iic t ↦ Y s ω) :
    StronglyAdapted ℱ fun t ω ↦ ∑' s : Iic t, Y s ω := by
  classical
  intro t
  have : Nonempty ι := ⟨t⟩
  -- Replace the times by stopping times with disjoint graphs.
  have hrestrict (σ : ℕ → Ω → WithTop ι) (hσ : ∀ n, IsStoppingTime ℱ (σ n)) (n : ℕ) :
      IsStoppingTime ℱ ({ω | ∀ k < n, σ k ω ≠ σ n ω}.piecewise (σ n) fun _ ↦ ⊤) := by
    refine (hσ n).piecewise_top ?_
    simp only [ofPred_forall, ne_comm (b := σ n _)]
    exact .iInter fun k ↦ .iInter fun _ ↦ ((hσ n).measurableSet_eq_stopping_time (hσ k)).compl
  obtain ⟨S, hS, hdisj, hST⟩ :=
    exists_seq_pairwise_disjoint_stochGraph (isStoppingTime_top ℱ) hrestrict hT
  rw [← hST] at hYT
  let : MeasurableSpace Ω := ℱ t
  exact StronglyMeasurable.hasSum
    (fun n ↦ (hS n).stronglyMeasurable_indicator_le (hY.stronglyMeasurable_stoppedValue (hS n)) t)
    fun ω ↦ (hasSum_indicator_stoppedValue_iff
      (fun k _ l hl hkl ↦ by_contra fun hne ↦ ne_top_of_le_ne_top WithTop.coe_ne_top hl
        (disjoint_stochGraph_iff.1 (hdisj hne) ω hkl))
      fun s _ h ↦ hYT s ω (by simpa [eq_comm] using h)).2 (hs t ω).hasSum

end MeasureTheory
