/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.Infinite.Basic
public import TauCeti.Combinatorics.ElectricalNetwork.RandomWalk
public import TauCeti.Probability.MarkovChain.Recurrence
import TauCeti.Combinatorics.ElectricalNetwork.Infinite.Dirichlet
import TauCeti.Combinatorics.ElectricalNetwork.Infinite.Escape

/-!
# Transience and the resistance to infinity

Let `N` be a locally finite preconnected network with infinitely many vertices. The walk started at
`a` never returns to `a` with probability `1 / (c a * R)`, where `c a` is the weight of `a` and `R`
its resistance to infinity. Hence the walk is transient at `a` exactly when `R` is finite.

The probability of leaving a finite set `S` before returning to `a` is known from the wired network
`N.wired S`. As `S` grows to the whole vertex set, the wired resistances increase to `R`, and up to
a null event the walk leaves every finite `S` before it returns exactly when it never returns.

## Main results

* `TauCeti.ElectricalNetwork.IsLocallyFiniteNetwork.`
  `markovChainLaw_dirac_hittingAfter_one_eq_top_eq_weight_mul_resistanceToInfty_inv`: the
  probability of never returning.
* `TauCeti.ElectricalNetwork.IsLocallyFiniteNetwork.isTransient_walk_iff_resistanceToInfty_lt_top`:
  the walk is transient exactly when the resistance to infinity is finite.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, CUP, 2016, Theorem 2.3.
-/

public section

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal Topology

namespace TauCeti.ElectricalNetwork.IsLocallyFiniteNetwork

variable {V : Type*} [MeasurableSpace V] [DiscreteMeasurableSpace V] [Infinite V]
  {N : ElectricalNetwork V}

/-- **The probability of never returning.** On a locally finite preconnected network with infinitely
many vertices, the walk started at `a` never returns to `a` with probability `1 / (c a * R)`, where
`c a` is the weight of `a` and `R` its resistance to infinity; this is `0` when `R = ∞`. -/
theorem markovChainLaw_dirac_hittingAfter_one_eq_top_eq_weight_mul_resistanceToInfty_inv
    (hlf : N.IsLocallyFiniteNetwork) (hN : N.graph.Preconnected) (a : V) :
    markovChainLaw (Measure.dirac a) N.walk {ω | Function.hittingAfter ω {a} 1 = ⊤} =
      (ENNReal.ofReal (N.weight a) * N.resistanceToInfty a)⁻¹ := by
  have := hlf.isIrreducible_walk hN
  have := Kernel.countable_of_isIrreducible_count (κ := N.walk)
  let E (S : Finset V) : Set (ℕ → V) :=
    {ω | Function.hittingAfter ω (S : Set V)ᶜ 0 < Function.hittingAfter ω {a} 1}
  -- Almost surely, a walk that never returns leaves every finite set.
  have hleave : ∀ᵐ ω ∂markovChainLaw (Measure.dirac a) N.walk,
      Function.hittingAfter ω {a} 1 = ⊤ →
        ∀ S : Finset V, Function.hittingAfter ω (S : Set V)ᶜ 0 ≠ ⊤ := by
    by_cases ha : N.walk.IsRecurrent a
    · filter_upwards [ha.ae_hittingAfter_one_ne_top] with ω hω h using absurd h hω
    filter_upwards [(Kernel.isTransient_iff.2 ha).ae_forall_finite_setOf_mem (Measure.dirac a)]
      with ω hω _ S htop
    refine Set.infinite_univ ((hω S).subset fun n _ => ?_)
    simpa using Function.hittingAfter_eq_top_iff.1 htop n (Nat.zero_le n)
  have hE : {ω | Function.hittingAfter ω {a} 1 = ⊤}
      =ᵐ[markovChainLaw (Measure.dirac a) N.walk] ⋂ S, E S := by
    filter_upwards [hleave] with ω hω
    refine ⟨fun h => Set.mem_iInter.2 fun S => ?_, fun h => ?_⟩
    · exact (lt_top_iff_ne_top.2 (hω h S)).trans_eq (Eq.symm h)
    · exact Directed.hittingAfter_eq_top_of_hittingAfter_compl_le
        (S := fun S : Finset V => (S : Set V))
        (directed_of_isDirected_le fun _ _ h => Finset.coe_subset.2 h)
        (fun n => ⟨{ω n}, by simp⟩) fun S => (Set.mem_iInter.1 h S).le
  have hlim := tendsto_measure_iInter_atTop (μ := markovChainLaw (Measure.dirac a) N.walk) (s := E)
    (fun S => (measurableSet_hittingAfter_coord_lt .of_discrete .of_discrete 0 1).nullMeasurableSet)
    (fun S T hST ω hω => (Function.hittingAfter_set_antitone ω 0
      (Set.compl_subset_compl.2 (Finset.coe_subset.2 hST))).trans_lt hω)
    ⟨∅, measure_ne_top _ _⟩
  have hR := (tendsto_wiredResistance hlf hN a monotone_id fun x => ⟨{x}, by simp⟩).2
  rw [measure_congr hE]
  refine tendsto_nhds_unique hlim
    ((ENNReal.Tendsto.const_mul hR (.inr ENNReal.ofReal_ne_top)).inv.congr' ?_)
  filter_upwards [eventually_ge_atTop {a}] with S hS
  have hrow := N.isLocallyFiniteNetwork_def.1 hlf
  symm
  exact
    N.markovChainLaw_dirac_hittingAfter_compl_lt_hittingAfter_one_eq_weight_mul_wiredResistance_inv
      (Finset.singleton_subset_iff.1 hS) (fun x _ => hrow x)
      (connected_wired hN (fun x => hrow x) S.exists_notMem).preconnected

/-- **Transience and resistance to infinity.** On a locally finite preconnected network with
infinitely many vertices, the walk is transient at `a` exactly when the resistance from `a` to
infinity is finite. -/
theorem isTransient_walk_iff_resistanceToInfty_lt_top (hlf : N.IsLocallyFiniteNetwork)
    (hN : N.graph.Preconnected) (a : V) :
    N.walk.IsTransient a ↔ N.resistanceToInfty a < ∞ := by
  have hw : ENNReal.ofReal (N.weight a) ≠ 0 := (ENNReal.ofReal_pos.2
    (N.weight_pos_of_preconnected hN a (N.isLocallyFiniteNetwork_def.1 hlf a))).ne'
  have hc := prob_compl_eq_zero_iff (μ := markovChainLaw (Measure.dirac a) N.walk)
    (measurableSet_hittingAfter_coord_ne_top (measurableSet_singleton a) 1)
  simp only [Set.compl_ofPred, not_not,
    hlf.markovChainLaw_dirac_hittingAfter_one_eq_top_eq_weight_mul_resistanceToInfty_inv hN a,
    ENNReal.inv_eq_zero] at hc
  rw [Kernel.isTransient_iff, Kernel.isRecurrent_iff, ← hc, ENNReal.mul_eq_top]
  simp [hw, lt_top_iff_ne_top]

end TauCeti.ElectricalNetwork.IsLocallyFiniteNetwork
