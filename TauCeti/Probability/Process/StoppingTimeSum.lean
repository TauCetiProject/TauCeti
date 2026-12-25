/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import TauCeti.Probability.Process.StochasticInterval
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import TauCeti.Probability.Process.StoppedValue
import TauCeti.Probability.Process.Stopping

/-!
# Sums of a process over the graphs of countably many stopping times

Let `Y` be a strongly progressive process which vanishes outside the union of the graphs of
countably many stopping times. If for every time `t` and every `ω` the values `Y s ω` for `s ≤ t`
are summable, then the process `t ↦ ∑_{s ≤ t} Y s` is adapted
(`MeasureTheory.IsStronglyProgressive.stronglyAdapted_tsum_Iic`). The sum runs over all the times
`s ≤ t`, of which there may be uncountably many, but for each `ω` only countably many of its terms
are not zero.

The graphs may intersect, and the times at which `Y` is not zero may accumulate. No condition is
needed on the filtration: a point which belongs to several of the graphs is counted for the first
of them only, and this selection only involves the events on which two of the stopping times are
equal.

The main example is a sum over the jumps of a càdlàg process; see
`MeasureTheory.StronglyAdapted.stronglyAdapted_tsum_of_forall_tendsto_eq_zero`.
-/

public section

open Function Set
open TopologicalSpace (PseudoMetrizableSpace)

namespace MeasureTheory

variable {ι Ω G κ : Type*} [LinearOrder ι] {T : κ → Ω → WithTop ι}

/-- The indices `k` for which `T k ω` is at most `t` and is not a value `T j ω` for an index `j`
enumerated before `k`. -/
private def firstIndices [Encodable κ] (T : κ → Ω → WithTop ι) (t : ι) (ω : Ω) : Set κ :=
  {k | (∀ j, Encodable.encode j < Encodable.encode k → T k ω ≠ T j ω) ∧ T k ω ≤ t}

/-- A sum over the times `s ≤ t` of terms which vanish outside the values `T k ω` is a sum over
the first indices of these values. -/
private theorem hasSum_indicator_firstIndices [Encodable κ] [Nonempty ι] [AddCommMonoid G]
    [TopologicalSpace G] {Y : ι → Ω → G} {t : ι} {ω : Ω}
    (hY : ∀ s : ι, (∀ k, T k ω ≠ s) → Y s ω = 0) (hs : Summable fun s : Iic t ↦ Y s ω) :
    HasSum (fun k ↦ (firstIndices T t ω).indicator (fun k ↦ stoppedValue Y (T k) ω) k)
      (∑' s : Iic t, Y s ω) := by
  classical
  have hcoe (k : firstIndices T t ω) : ((T k ω).untopA : WithTop ι) = T k ω := by
    have h : T k ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top k.property.2
    rw [WithTop.untopA_eq_untop h, WithTop.coe_untop]
  let e (k : firstIndices T t ω) : Iic t :=
    ⟨(T k ω).untopA, WithTop.coe_le_coe.1 ((hcoe k).trans_le k.property.2)⟩
  have he : Injective e := fun k l hkl ↦ by
    have hT : T k ω = T l ω := by
      rw [← hcoe k, ← hcoe l]
      exact congrArg (fun s : Iic t ↦ ((s : ι) : WithTop ι)) hkl
    refine Subtype.ext (Encodable.encode_injective (le_antisymm ?_ ?_))
    · exact not_lt.1 fun h ↦ k.property.1 l h hT
    · exact not_lt.1 fun h ↦ l.property.1 k h hT.symm
  have hrange (s : Iic t) (h : s ∉ range e) : Y s ω = 0 := by
    refine hY s fun k hk ↦ h ?_
    -- The first index `j` with `T j ω = s` is a preimage of `s`.
    have hex : ∃ n, ∃ j : κ, Encodable.encode j = n ∧ T j ω = s := ⟨_, k, rfl, hk⟩
    obtain ⟨j, hj, hjs⟩ := Nat.find_spec hex
    refine ⟨⟨j, fun i hi his ↦ Nat.find_min hex (hj ▸ hi) ⟨i, rfl, his ▸ hjs⟩, ?_⟩, ?_⟩
    · exact hjs.trans_le (WithTop.coe_le_coe.2 s.property)
    · exact Subtype.ext (WithTop.coe_injective ((hcoe _).trans hjs))
  exact hasSum_subtype_iff_indicator.1 ((he.hasSum_iff hrange).2 hs.hasSum)

/-- **Sums over the graphs of countably many stopping times are adapted.** Let `Y` be a strongly
progressive process which vanishes outside the union of the graphs of countably many stopping times,
and such that the values `Y s ω`, `s ≤ t`, are always summable. Then the process
`t ↦ ∑_{s ≤ t} Y s` is adapted. The graphs may intersect, and the filtration is arbitrary. -/
theorem IsStronglyProgressive.stronglyAdapted_tsum_Iic [Countable κ]
    [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι] [MeasurableSpace ι]
    [BorelSpace ι] [AddCommMonoid G] [TopologicalSpace G] [ContinuousAdd G]
    [PseudoMetrizableSpace G] {m : MeasurableSpace Ω} {ℱ : Filtration ι m} {Y : ι → Ω → G}
    (hY : IsStronglyProgressive ℱ Y) (hT : ∀ k, IsStoppingTime ℱ (T k))
    (hYT : ∀ s ω, (s, ω) ∉ ⋃ k, stochGraph (T k) → Y s ω = 0)
    (hs : ∀ (t : ι) ω, Summable fun s : Iic t ↦ Y s ω) :
    StronglyAdapted ℱ fun t ω ↦ ∑' s : Iic t, Y s ω := by
  classical
  have := Encodable.ofCountable κ
  intro t
  have : Nonempty ι := ⟨t⟩
  have hterm (k : κ) : StronglyMeasurable[ℱ t]
      fun ω ↦ (firstIndices T t ω).indicator (fun k ↦ stoppedValue Y (T k) ω) k := by
    have hB : MeasurableSet[(hT k).measurableSpace]
        {ω | ∀ j, Encodable.encode j < Encodable.encode k → T k ω ≠ T j ω} := by
      simp only [ofPred_forall]
      exact .iInter fun j ↦ .iInter fun _ ↦ ((hT k).measurableSet_eq_stopping_time (hT j)).compl
    convert (hT k).stronglyMeasurable_indicator_le
      ((hY.stronglyMeasurable_stoppedValue (hT k)).indicator hB) t using 1
    ext ω
    simp only [indicator_apply, firstIndices, mem_ofPred_eq, and_comm (b := T k ω ≤ t), ite_and]
  refine stronglyMeasurable_of_tendsto (Filter.atTop : Filter (Finset κ))
    (fun F ↦ Finset.stronglyMeasurable_fun_sum F fun k _ ↦ hterm k) (tendsto_pi_nhds.2 fun ω ↦ ?_)
  exact hasSum_indicator_firstIndices (fun s h ↦ hYT s ω (by simpa [eq_comm] using h)) (hs t ω)

end MeasureTheory
