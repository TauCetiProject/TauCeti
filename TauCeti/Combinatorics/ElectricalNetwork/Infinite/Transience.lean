/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.Infinite.Current
public import TauCeti.Combinatorics.ElectricalNetwork.RandomWalk
public import TauCeti.Probability.MarkovChain.Recurrence
import TauCeti.Combinatorics.ElectricalNetwork.GreenFunction
import TauCeti.Combinatorics.ElectricalNetwork.Infinite.Escape
import TauCeti.Probability.MarkovChain.ClosedClass

/-!
# Transience and the resistance to infinity

Let `N` be a preconnected network with finite weights (the conductances at every vertex are
summable) and infinitely many vertices. The walk started at `a` never returns to `a` with
probability `1 / (c a * R)`, where `c a` is the weight of `a` and `R` its resistance to infinity.
Hence the walk is transient at `a` exactly when `R` is finite. If `R` is finite, the current to
infinity is a unit flow of energy `R`.

Two criteria need summable conductances only at the vertices joined to `a`, and the network may be
disconnected or finite. The walk is recurrent at `a` exactly when the finitely supported potentials
equal to `1` at `a` have energies with infimum `0`, and transient at `a` exactly when some unit flow
from `a` to infinity has finite energy. Both follow from the case of the connected component of `a`,
in which the walk started at `a` stays. Restricting a potential or a unit flow to this component
does not increase its energy, and extending it by zero preserves the energy. If the component is
finite, the walk is recurrent at `a` and there is no unit flow from `a` to infinity.

The probability of leaving a finite set `S` before returning to `a` is known from the wired network
`N.wired S`. As `S` grows to the whole vertex set, the wired resistances increase to `R`, and up to
a null event the walk leaves every finite `S` before it returns exactly when it never returns.

## Main results

* `TauCeti.ElectricalNetwork.`
  `markovChainLaw_dirac_hittingAfter_one_eq_top_eq_weight_mul_resistanceToInfty_inv`: the
  probability of never returning.
* `TauCeti.ElectricalNetwork.isTransient_walk_iff_resistanceToInfty_lt_top` and
  `TauCeti.ElectricalNetwork.isRecurrent_walk_iff_resistanceToInfty_eq_top`:
  the walk is transient exactly when the resistance to infinity is finite, and recurrent exactly
  when it is infinite.
* `TauCeti.ElectricalNetwork.isTransient_walk_induce_iff` and
  `TauCeti.ElectricalNetwork.isRecurrent_walk_induce_iff`: if no edge leaves a set of vertices, the
  walk of the induced network is transient or recurrent at a vertex of the set exactly when the walk
  of the network is.
* `TauCeti.ElectricalNetwork.isRecurrent_walk_iff_iInf_potentialEnergy_eq_zero`: if the
  conductances at every vertex joined to `a` are summable, the walk is recurrent at `a` exactly when
  the energies of the finitely supported potentials equal to one at `a` have infimum zero.
* `TauCeti.ElectricalNetwork.`
  `isTransient_walk_iff_exists_isUnitFlowToInfty_and_flowEnergyToInfty_lt_top`: if the conductances
  at every vertex joined to `a` are summable, the walk is transient at `a` exactly when there is a
  unit flow from `a` to infinity of finite energy.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, CUP, 2016, Theorems 2.3 and 2.11.
* The recurrence criterion was formalized before in PaperLib (google-deepmind/formal-papers, at
  `6fbdced1`, `PaperLib/Probability/RandomWalk/NashWilliams.lean`,
  `isRecurrent_infConductanceKernel_iff_effectiveConductanceInf_eq_zero`), for connected locally
  finite networks. This is a statement reference only.
-/

public section

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal Topology

namespace TauCeti.ElectricalNetwork

variable {V : Type*} [MeasurableSpace V] [DiscreteMeasurableSpace V] [Infinite V]
  {N : ElectricalNetwork V}

omit [Infinite V] in
/-- If no edge of positive conductance leaves the set of vertices `S`, the walk of the induced
network `N.induce S` is transient at `a ∈ S` exactly when the walk of `N` is. -/
theorem isTransient_walk_induce_iff {S : Set V} (hS : ∀ x ∈ S, ∀ y, 0 < N.cond x y → y ∈ S)
    (a : S) : (N.induce S).walk.IsTransient a ↔ N.walk.IsTransient (a : V) := by
  have hwalk := N.walk_induce hS
  have : IsMarkovKernel (N.walk.subtype (.of_discrete : MeasurableSet S)) := by
    rw [← hwalk]
    infer_instance
  exact (Kernel.isTransient_congr hwalk a).trans (N.walk.isTransient_subtype_iff .of_discrete a)

omit [Infinite V] in
/-- If no edge of positive conductance leaves the set of vertices `S`, the walk of the induced
network `N.induce S` is recurrent at `a ∈ S` exactly when the walk of `N` is. -/
theorem isRecurrent_walk_induce_iff {S : Set V} (hS : ∀ x ∈ S, ∀ y, 0 < N.cond x y → y ∈ S)
    (a : S) : (N.induce S).walk.IsRecurrent a ↔ N.walk.IsRecurrent (a : V) := by
  simpa only [Kernel.isTransient_iff, not_iff_not] using isTransient_walk_induce_iff hS a

/-- **The probability of never returning.** On a preconnected network with finite weights and
infinitely many vertices, the walk started at `a` never returns to `a` with probability
`1 / (c a * R)`, where `c a` is the weight of `a` and `R` its resistance to infinity; this is `0`
when `R = ∞`. -/
theorem markovChainLaw_dirac_hittingAfter_one_eq_top_eq_weight_mul_resistanceToInfty_inv
    (hsum : ∀ x, Summable (N.cond x)) (hN : N.graph.Preconnected) (a : V) :
    markovChainLaw (Measure.dirac a) N.walk {ω | Function.hittingAfter ω {a} 1 = ⊤} =
      (ENNReal.ofReal (N.weight a) * N.resistanceToInfty a)⁻¹ := by
  have := N.isIrreducible_walk hN hsum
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
  have hR := tendsto_wiredResistance_atTop hsum hN a
  rw [measure_congr hE]
  refine tendsto_nhds_unique hlim
    ((ENNReal.Tendsto.const_mul hR (.inr ENNReal.ofReal_ne_top)).inv.congr' ?_)
  filter_upwards [eventually_ge_atTop {a}] with S hS
  symm
  exact
    N.markovChainLaw_dirac_hittingAfter_compl_lt_hittingAfter_one_eq_weight_mul_wiredResistance_inv
      (Finset.singleton_subset_iff.1 hS) (fun x _ => hsum x)
      (connected_wired hN (fun x => hsum x) S.exists_notMem).preconnected

/-- **Transience and resistance to infinity** (Lyons–Peres, Theorem 2.3). On a preconnected network
with finite weights and infinitely many vertices, the walk is transient at `a` exactly when the
resistance from `a` to infinity is finite. -/
theorem isTransient_walk_iff_resistanceToInfty_lt_top (hsum : ∀ x, Summable (N.cond x))
    (hN : N.graph.Preconnected) (a : V) :
    N.walk.IsTransient a ↔ N.resistanceToInfty a < ∞ := by
  have hw : ENNReal.ofReal (N.weight a) ≠ 0 := (ENNReal.ofReal_pos.2
    (N.weight_pos_of_preconnected hN a (hsum a))).ne'
  have hc := prob_compl_eq_zero_iff (μ := markovChainLaw (Measure.dirac a) N.walk)
    (measurableSet_hittingAfter_coord_ne_top (measurableSet_singleton a) 1)
  simp only [Set.compl_ofPred, not_not,
    markovChainLaw_dirac_hittingAfter_one_eq_top_eq_weight_mul_resistanceToInfty_inv hsum hN a,
    ENNReal.inv_eq_zero] at hc
  rw [Kernel.isTransient_iff, Kernel.isRecurrent_iff, ← hc, ENNReal.mul_eq_top]
  simp [hw, lt_top_iff_ne_top]

/-- **Recurrence and resistance to infinity.** On a preconnected network with finite weights and
infinitely many vertices, the walk is recurrent at `a` exactly when the resistance from `a` to
infinity is infinite. -/
theorem isRecurrent_walk_iff_resistanceToInfty_eq_top (hsum : ∀ x, Summable (N.cond x))
    (hN : N.graph.Preconnected) (a : V) :
    N.walk.IsRecurrent a ↔ N.resistanceToInfty a = ∞ :=
  not_iff_not.1 <| Kernel.isTransient_iff.symm.trans <|
    (isTransient_walk_iff_resistanceToInfty_lt_top hsum hN a).trans lt_top_iff_ne_top

omit [Infinite V] in
/-- The criterion `isRecurrent_walk_iff_iInf_potentialEnergy_eq_zero` on a preconnected network. -/
private theorem isRecurrent_walk_iff_of_preconnected (hsum : ∀ x, Summable (N.cond x))
    (hN : N.graph.Preconnected) (a : V) :
    N.walk.IsRecurrent a ↔
      (⨅ (f : V → ℝ) (_ : f a = 1) (_ : (Function.support f).Finite), N.potentialEnergy f) = 0 := by
  rcases finite_or_infinite V with _ | _
  · -- Both sides hold: every state is recurrent, and the constant potential `1` has energy zero.
    exact iff_of_true (N.isPositiveRecurrent_walk a).isRecurrent <| nonpos_iff_eq_zero.1 <|
      iInf_le_of_le (fun _ => 1) <| iInf₂_le_of_le rfl (Set.toFinite _)
        (N.potentialEnergy_const 1).le
  rw [← inv_resistanceToInfty hsum hN a, ENNReal.inv_eq_zero,
    isRecurrent_walk_iff_resistanceToInfty_eq_top hsum hN a]

omit [Infinite V] in
/-- **Recurrence and Dirichlet's principle.** If the conductances at every vertex joined to `a` are
summable, the walk is recurrent at `a` exactly when the infimum of the energies of the finitely
supported potentials taking value one at `a` is zero. The network need not be connected or
infinite. -/
theorem isRecurrent_walk_iff_iInf_potentialEnergy_eq_zero {a : V}
    (hsum : ∀ x, N.graph.Reachable a x → Summable (N.cond x)) :
    N.walk.IsRecurrent a ↔
      (⨅ (f : V → ℝ) (_ : f a = 1) (_ : (Function.support f).Finite), N.potentialEnergy f) = 0 := by
  -- Pass to the network induced on the connected component `C` of `a`.
  let C := N.graph.connectedComponentMk a
  have hC : ∀ x ∈ C.supp, ∀ y, 0 < N.cond x y → y ∈ C.supp :=
    fun _ hx _ => N.mem_supp_of_cond_pos hx
  let b : C.supp := ⟨a, (SimpleGraph.ConnectedComponent.mem_supp_iff _ a).2 rfl⟩
  have hsumC (x : C.supp) : Summable ((N.induce C.supp).cond x) := N.summable_induce_cond <|
    hsum x (SimpleGraph.ConnectedComponent.exact ((C.mem_supp_iff x).1 x.property)).symm
  exact (isRecurrent_walk_induce_iff hC b).symm.trans <|
    (isRecurrent_walk_iff_of_preconnected hsumC
      (N.connected_graph_induce_supp C).preconnected b).trans <|
      iff_of_eq (congrArg (· = 0) (iInf_potentialEnergy_induce hC b))

omit [Infinite V] in
/-- **Lyons's criterion, flow form** (Lyons–Peres, Theorem 2.11). If the conductances at every
vertex joined to `a` are summable, the walk is transient at `a` exactly when there is a unit flow
from `a` to infinity of finite energy. The network need not be connected or infinite. -/
theorem isTransient_walk_iff_exists_isUnitFlowToInfty_and_flowEnergyToInfty_lt_top {a : V}
    (hsum : ∀ x, N.graph.Reachable a x → Summable (N.cond x)) :
    N.walk.IsTransient a ↔ ∃ θ, N.IsUnitFlowToInfty a θ ∧ N.flowEnergyToInfty θ < ∞ := by
  -- Pass to the network induced on the connected component `C` of `a`.
  let C := N.graph.connectedComponentMk a
  have hC : ∀ x ∈ C.supp, ∀ y, 0 < N.cond x y → y ∈ C.supp :=
    fun _ hx _ => N.mem_supp_of_cond_pos hx
  let b : C.supp := ⟨a, (SimpleGraph.ConnectedComponent.mem_supp_iff _ a).2 rfl⟩
  refine (isTransient_walk_induce_iff hC b).symm.trans <| Iff.trans ?_ <|
    N.exists_isUnitFlowToInfty_induce_and_flowEnergyToInfty_lt_iff hC b ∞
  have hsumC (x : C.supp) : Summable ((N.induce C.supp).cond x) := N.summable_induce_cond <|
    hsum x (SimpleGraph.ConnectedComponent.exact ((C.mem_supp_iff x).1 x.property)).symm
  have hN := (N.connected_graph_induce_supp C).preconnected
  rcases finite_or_infinite C.supp with hfin | hinf
  · exact iff_of_false ((N.induce C.supp).isPositiveRecurrent_walk b).not_isTransient
      fun ⟨_, hθ, _⟩ => hθ.infinite.not_finite hfin
  rw [isTransient_walk_iff_resistanceToInfty_lt_top hsumC hN b]
  refine ⟨fun hR => ⟨_, isUnitFlowToInfty_iSup_wiredVoltage hsumC hN hR.ne, ?_⟩,
    fun ⟨θ, hθ, hE⟩ => (resistanceToInfty_le_flowEnergyToInfty (fun x _ => hsumC x) hθ).trans_lt hE⟩
  rwa [flowEnergyToInfty_iSup_wiredVoltage hsumC hN hR.ne]

end TauCeti.ElectricalNetwork
