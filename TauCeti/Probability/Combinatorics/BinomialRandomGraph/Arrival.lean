/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.HittingTime
public import TauCeti.Probability.Combinatorics.BinomialRandomGraph.Clocks
public import TauCeti.Probability.Combinatorics.BinomialRandomGraph.EdgeSteps
import TauCeti.Combinatorics.SimpleGraph.Measurable.Basic

/-!
# First arrival times of graph properties

Let the pairs of vertices carry clocks in `[0, 1]`, and let `atTime U t` be the graph of the pairs
whose clocks have rung by time `t`. For a graph property `P`, this file studies the arrival time
`TauCeti.RandomGraph.arrival P U`, the infimum of the times at which the graph has `P`, with value
`1` if it never does. It is the hitting time `Function.hittingBtwn` of `P` by the graph process.

On a finite vertex type the graph process is right-continuous, so a property which holds at some
time holds at its arrival time (`TauCeti.RandomGraph.atTime_arrival`), which is then the first such
time. If the property is increasing and holds for the complete graph, then it has arrived by time
`t` exactly when the graph at time `t` has it (`TauCeti.RandomGraph.arrival_le_iff`). Arrival times
are random variables (`TauCeti.RandomGraph.measurable_arrival`), and for independent uniform clocks
the distribution function of the arrival time of an increasing property of the complete graph is
the probability of that property in the binomial random graph
(`TauCeti.RandomGraph.clocks_real_setOf_arrival_le`).

On a finite vertex type, two increasing properties of the complete graph arrive simultaneously
exactly when the process never tells them apart
(`TauCeti.RandomGraph.arrival_eq_arrival_iff`), and it suffices to compare them at time `0` and
when each clock rings (`TauCeti.RandomGraph.arrival_eq_arrival_iff_forall_apply`). Almost surely,
it is also enough to compare them at every step of the process by edge count
(`TauCeti.RandomGraph.ae_arrival_eq_arrival_iff_forall_atStep`). Consequently
the probability that they arrive at different times bounds the difference of their probabilities
in `G(V, t)`, uniformly in `t`
(`TauCeti.RandomGraph.abs_binomialRandom_real_sub_le_clocks_real_arrival_ne`). This is how a
statement about hitting times, such as the simultaneous arrival of connectivity and of the absence
of isolated vertices, gives a statement about random graphs with a fixed edge probability.
-/

public section

open MeasureTheory ProbabilityTheory SimpleGraph unitInterval

namespace TauCeti.RandomGraph

variable {V : Type*} {P Q : SimpleGraph V → Prop} {U : Sym2 V → I} {t : I}

/-- The arrival time of the property `P`: the infimum of the times at which the graph of the clocks
that have rung has `P`, or `1` if there is no such time. If `V` is finite and there is such a time,
then this is the first one. It is the hitting time of `P` by the graph process on `[0, 1]`. -/
noncomputable def arrival (P : SimpleGraph V → Prop) (U : Sym2 V → I) : I :=
  Function.hittingBtwn (atTime U) {G | P G} 0 1

/-- The arrival time is a hitting time of the graph process on `[0, 1]`. -/
theorem arrival_def (P : SimpleGraph V → Prop) (U : Sym2 V → I) :
    arrival P U = Function.hittingBtwn (atTime U) {G | P G} 0 1 := (rfl)

/-- The arrival time is the infimum of the times at which the graph has the property. -/
theorem arrival_eq_sInf (P : SimpleGraph V → Prop) (U : Sym2 V → I) :
    arrival P U = sInf {t | P (atTime U t)} := by
  have h0 : (0 : I) = ⊥ := le_antisymm nonneg' bot_le
  have h1 : (1 : I) = ⊤ := le_antisymm le_top le_one'
  rw [arrival_def, h0, h1, Function.hittingBtwn_bot_top, Set.preimage_ofPred_eq]

/-- A property has arrived by any time at which it holds. -/
theorem arrival_le (h : P (atTime U t)) : arrival P U ≤ t :=
  Function.hittingBtwn_le_of_mem nonneg' h

/-- A time before which a property never holds is at most its arrival time. -/
theorem le_arrival (h : ∀ s, P (atTime U s) → t ≤ s) : t ≤ arrival P U :=
  Function.le_hittingBtwn le_one' fun s _ hs => h s hs

/-- A property that never holds arrives at time `1`. -/
theorem arrival_eq_one (h : ∀ t, ¬P (atTime U t)) : arrival P U = 1 :=
  le_antisymm le_one' (le_arrival fun s hs => (h s hs).elim)

/-- A weaker property arrives no later. -/
theorem arrival_antitone (U : Sym2 V → I) : Antitone fun P => arrival P U :=
  fun _ _ h => Function.hittingBtwn_set_antitone (atTime U) 0 1 (Set.ofPred_subset_ofPred.2 h)

/-- A property arrives before time `t` exactly when it holds at some earlier time. -/
theorem arrival_lt_iff : arrival P U < t ↔ ∃ s < t, P (atTime U s) := by
  simp [arrival_def, Function.hittingBtwn_lt_iff (le_one' (t := t)), Set.mem_Ico]

section Finite

variable [Finite V]

/-- On a finite vertex type, a property that holds at some time holds at its arrival time. -/
theorem atTime_arrival (h : ∃ t, P (atTime U t)) : P (atTime U (arrival P U)) := by
  -- The property holds at times arbitrarily close to its arrival time, where by right-continuity
  -- the graph is the one at the arrival time.
  have hne : {t | P (atTime U t)}.Nonempty := h
  have hinf := (isGLB_csInf hne (OrderBot.bddBelow _)).frequently_mem hne
  rw [← arrival_eq_sInf] at hinf
  obtain ⟨s, hs, hsU⟩ := (hinf.and_eventually (eventually_atTime_eq U _)).exists
  exact hsU ▸ hs

/-- On a finite vertex type, a property that holds at some time arrives either at time `0` or when
the clock of a pair of distinct vertices rings. -/
theorem arrival_eq_zero_or_exists_apply_eq (h : ∃ t, P (atTime U t)) :
    arrival P U = 0 ∨ ∃ e, ¬e.IsDiag ∧ U e = arrival P U := by
  have hP := atTime_arrival h
  rcases atTime_eq_or_exists_atTime_apply_eq U (nonneg' (t := arrival P U)) with
    h0 | ⟨e, he, hU, hG⟩
  · exact .inl (le_antisymm (arrival_le (h0 ▸ hP)) nonneg')
  · exact .inr ⟨e, he, hU.2.antisymm (arrival_le (hG ▸ hP))⟩

/-- On a finite vertex type, an increasing property of the complete graph has arrived by time `t`
exactly when the graph at time `t` has it. -/
theorem arrival_le_iff (hP : Monotone P) (htop : P ⊤) : arrival P U ≤ t ↔ P (atTime U t) :=
  ⟨fun h => hP (atTime_le_atTime h) (atTime_arrival ⟨1, by rwa [atTime_one]⟩), arrival_le⟩

/-- On a finite vertex type, the arrival time of any property is a random variable. -/
@[fun_prop]
theorem measurable_arrival (P : SimpleGraph V → Prop) : Measurable (arrival P) := by
  -- By right-continuity it suffices to look at the graph at countably many times.
  obtain ⟨D, hD, hDd⟩ := TopologicalSpace.exists_countable_dense I
  refine measurable_of_Iio fun t => ?_
  have h : arrival P ⁻¹' Set.Iio t =
      ⋃ s ∈ D ∩ Set.Iio t, (fun U => atTime U s) ⁻¹' {G | P G} := by
    ext U
    simp only [Set.mem_preimage, Set.mem_Iio, arrival_lt_iff, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_ofPred_eq, exists_prop]
    refine ⟨fun ⟨s, hst, hs⟩ => ?_, fun ⟨s, hs, hsP⟩ => ⟨s, hs.2, hsP⟩⟩
    obtain ⟨u, hsu, hu⟩ := (mem_nhdsGE_iff_exists_Ico_subset' hst).1 (eventually_atTime_eq U s)
    obtain ⟨r, hr, hsr, hru⟩ := hDd.exists_between (lt_min hsu hst)
    refine ⟨r, ⟨hr, hru.trans_le (min_le_right _ _)⟩, ?_⟩
    have hG : atTime U r = atTime U s := hu ⟨hsr.le, hru.trans_le (min_le_left _ _)⟩
    exact hG ▸ hs
  rw [h]
  exact .biUnion (hD.mono Set.inter_subset_left) fun s _ => measurable_atTime s .of_discrete

/-- On a finite vertex type, two increasing properties of the complete graph arrive at the same
time exactly when the process never tells them apart. -/
theorem arrival_eq_arrival_iff (hP : Monotone P) (hPtop : P ⊤) (hQ : Monotone Q) (hQtop : Q ⊤) :
    arrival P U = arrival Q U ↔ ∀ t, P (atTime U t) ↔ Q (atTime U t) := by
  simp only [← arrival_le_iff hP hPtop, ← arrival_le_iff hQ hQtop]
  exact ⟨fun h _ => h ▸ Iff.rfl, eq_of_forall_ge_iff⟩

/-- On a finite vertex type, two increasing properties of the complete graph arrive at the same
time exactly when they agree at time `0` and whenever the clock of a pair of distinct vertices
rings. -/
theorem arrival_eq_arrival_iff_forall_apply (hP : Monotone P) (hPtop : P ⊤) (hQ : Monotone Q)
    (hQtop : Q ⊤) :
    arrival P U = arrival Q U ↔ (P (atTime U 0) ↔ Q (atTime U 0)) ∧
      ∀ e, ¬e.IsDiag → (P (atTime U (U e)) ↔ Q (atTime U (U e))) := by
  rw [arrival_eq_arrival_iff hP hPtop hQ hQtop]
  refine ⟨fun h => ⟨h 0, fun e _ => h (U e)⟩, fun ⟨h0, h⟩ t => ?_⟩
  rcases atTime_eq_or_exists_atTime_apply_eq U (nonneg' (t := t)) with ht | ⟨e, he, -, ht⟩
  · rwa [ht]
  · exact ht ▸ h e he

/-- On a finite vertex type, for almost all clocks, two increasing properties of the complete graph
arrive at the same time exactly when they agree at every step of the process by edge count. -/
theorem ae_arrival_eq_arrival_iff_forall_atStep (hP : Monotone P) (hPtop : P ⊤) (hQ : Monotone Q)
    (hQtop : Q ⊤) :
    ∀ᵐ U ∂clocks V, arrival P U = arrival Q U ↔ ∀ m, P (atStep U m) ↔ Q (atStep U m) := by
  filter_upwards [ae_forall_mem_Ioo_clocks] with U hU
  rw [arrival_eq_arrival_iff hP hPtop hQ hQtop,
    ← Set.forall_mem_range (f := atTime U) (p := fun G => P G ↔ Q G),
    ← range_atStep fun e _ => (hU e).1, Set.forall_mem_range]

/-- On a finite vertex type, an increasing property of the complete graph arrives by time `t` with
the probability that `G(V, t)` has it. -/
theorem clocks_setOf_arrival_le (hP : Monotone P) (htop : P ⊤) (t : I) :
    clocks V {U | arrival P U ≤ t} = G(V, t) {G | P G} := by
  simp only [arrival_le_iff hP htop]
  rw [← law_atTime, Measure.map_apply (measurable_atTime t) .of_discrete, Set.preimage_ofPred_eq]

/-- The distribution function of the arrival time of an increasing property of the complete graph
on a finite vertex type is the probability that the binomial random graph has it. -/
theorem clocks_real_setOf_arrival_le (hP : Monotone P) (htop : P ⊤) (t : I) :
    (clocks V).real {U | arrival P U ≤ t} = G(V, t).real {G | P G} := by
  rw [measureReal_def, clocks_setOf_arrival_le hP htop, measureReal_def]

/-- On a finite vertex type, the probabilities of two increasing properties of the complete graph
in `G(V, t)` differ, for every `t`, by at most the probability that the properties arrive at
different times. -/
theorem abs_binomialRandom_real_sub_le_clocks_real_arrival_ne (hP : Monotone P) (hPtop : P ⊤)
    (hQ : Monotone Q) (hQtop : Q ⊤) (t : I) :
    |G(V, t).real {G | P G} - G(V, t).real {G | Q G}| ≤
      (clocks V).real {U | arrival P U ≠ arrival Q U} := by
  rw [← clocks_real_setOf_arrival_le hP hPtop, ← clocks_real_setOf_arrival_le hQ hQtop]
  refine (abs_measureReal_sub_le_measureReal_symmDiff
    (measurableSet_le (measurable_arrival P) measurable_const).nullMeasurableSet
    (measurableSet_le (measurable_arrival Q) measurable_const).nullMeasurableSet).trans
    (measureReal_mono fun U hU heq => ?_)
  simp only [Set.mem_symmDiff, Set.mem_ofPred_eq, heq] at hU
  tauto

end Finite

end TauCeti.RandomGraph
