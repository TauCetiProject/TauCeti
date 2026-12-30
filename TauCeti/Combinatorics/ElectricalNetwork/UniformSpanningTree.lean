/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.SpanningTree
public import TauCeti.Combinatorics.SimpleGraph.Unicyclic
public import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Combinatorics.SimpleGraph.Dart.Basic
import TauCeti.Probability.Concentration.SubsetSelection

/-!
# The weighted uniform spanning tree

A finite electrical network `N` carries a natural random spanning tree: each spanning tree `T` of
its graph is drawn with probability proportional to its weight `w(T) = ∏_{e ∈ T} c e`, the
product of the conductances of its edges. This file defines that law, the *weighted uniform
spanning tree* `N.ust`, as a measure on edge sets `Finset (Sym2 V)`: it gives each spanning tree
`T` the mass `w(T) / Z`, where `Z = ∑_T w(T)` is the total weight of the spanning trees.

`N.ust` is the finite Boltzmann measure `TauCeti.finiteBoltzmannMeasure` of the spanning trees
for the weight `w`, and its masses come from the API of that measure. On a connected network
`Z > 0` and `N.ust` is a probability measure. A disconnected network has no spanning tree, and
`N.ust` is the zero measure. The type `Finset (Sym2 V)` is finite and its singletons are
measurable, so every set of edge sets is measurable, every function on edge sets is integrable
against `N.ust`, and its integral is the finite sum `∑_T (w(T) / Z) • f T` over the spanning
trees.

This is the law under which the edge probabilities `c(a, z) R(a ↔ z)` of
`TauCeti.ElectricalNetwork.sum_forestWeight_edgeCond_mem_div` are probabilities, and the measure
behind Kirchhoff's description of the unit current as the expected current along the tree path, the
transfer-current theorem of Burton and Pemantle, and the Aldous–Broder construction of the tree by
the random walk.

## Main definitions

* `TauCeti.ElectricalNetwork.ust`: the weighted uniform spanning tree of a network.

## Main results

* `TauCeti.ElectricalNetwork.ust_apply`, `TauCeti.ElectricalNetwork.ust_apply_eq_ofReal`,
  `TauCeti.ElectricalNetwork.ust_real_apply`: the mass of a set of edge sets is the weight of the
  spanning trees in it divided by `Z`.
* `TauCeti.ElectricalNetwork.ust_singleton_of_mem`,
  `TauCeti.ElectricalNetwork.ust_real_singleton_of_mem`,
  `TauCeti.ElectricalNetwork.ust_singleton_of_notMem`,
  `TauCeti.ElectricalNetwork.ust_real_singleton_of_notMem`: a spanning tree `T` has mass
  `w(T) / Z`, and every other edge set has mass `0`.
* `TauCeti.ElectricalNetwork.ae_ust_mem_spanningTrees`: the weighted uniform spanning tree is
  almost surely a spanning tree.
* `TauCeti.ElectricalNetwork.ust_congr`: the weighted uniform spanning tree does not depend on the
  loops of the network.
* `TauCeti.ElectricalNetwork.integral_ust`, `TauCeti.ElectricalNetwork.lintegral_ust`:
  `∫ f ∂(N.ust) = ∑_T (w(T) / Z) • f T`, and the same formula for lower integrals.
* `TauCeti.ElectricalNetwork.sum_ust_real_mem`: on a connected network on `n` vertices, the
  probabilities that the tree contains the edges add up to `n - 1`.
* `TauCeti.ElectricalNetwork.two_mul_sum_ust_real_mem`: Foster's sum `∑ₑ c(e) R(e)` is the expected
  number of edges of the tree.
* `TauCeti.ElectricalNetwork.isProbabilityMeasure_ust`: on a connected network the weighted
  uniform spanning tree is a probability measure.
* `TauCeti.ElectricalNetwork.ust_eq_zero_iff`: it is the zero measure exactly on a disconnected
  network.
* `SimpleGraph.ust_unitNetwork_singleton`: for unit conductances on a graph, each spanning tree has
  mass one over the number of spanning trees.
* `TauCeti.ElectricalNetwork.ust_real_singleton_erase_edgeFinset`,
  `TauCeti.ElectricalNetwork.ust_real_notMem_of_not_isBridge`: on a connected network with exactly
  one cycle, the weighted uniform spanning tree is the graph of the network without one edge of the
  cycle, and the missing edge is `e` with probability proportional to its resistance `(c e)⁻¹`.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016;
  corrected and updated paperback edition, author's version of 19 August 2026,
  `rdlyons.pages.iu.edu/prbtree/book.pdf`: Chapter 4, where `Ξ(T)` denotes the weight `w(T)`.
-/

public section

open Finset MeasureTheory SimpleGraph
open scoped ENNReal

namespace TauCeti.ElectricalNetwork

variable {V : Type*} [Fintype V] (N : ElectricalNetwork V)

open Classical in
/-- The **weighted uniform spanning tree** of a network: the measure on edge sets giving each
spanning tree `T` of the graph of the network the mass `w(T) / Z`, where `w(T) = ∏_{e ∈ T} c e` is
the product of the conductances of its edges and `Z = ∑_{T'} w(T')` is the total weight of the
spanning trees. It is the finite Boltzmann measure of the spanning trees for the weight `w`, a
probability measure on a connected network
(`TauCeti.ElectricalNetwork.isProbabilityMeasure_ust`) and the zero measure on a disconnected
one. -/
noncomputable def ust : Measure (Finset (Sym2 V)) :=
  finiteBoltzmannMeasure N.graph.spanningTrees.finite_toSet (forestWeight N.edgeCond)

section Def

variable [DecidableRel N.graph.Adj]

/-- The weighted uniform spanning tree is the finite Boltzmann measure of the spanning trees for
the weight `w(T) = ∏_{e ∈ T} c e`. -/
theorem ust_def :
    N.ust = finiteBoltzmannMeasure N.graph.spanningTrees.finite_toSet
      (forestWeight N.edgeCond) := by
  unfold ust
  congr!

/-- The weighted uniform spanning tree is the sum over the spanning trees `T` of the Dirac masses
at `T`, weighted by `w(T) / Z`. -/
theorem ust_eq_sum :
    N.ust = ∑ T ∈ N.graph.spanningTrees,
      ENNReal.ofReal (forestWeight N.edgeCond T /
        ∑ T' ∈ N.graph.spanningTrees, forestWeight N.edgeCond T') • Measure.dirac T := by
  rw [ust_def, finiteBoltzmannMeasure_def, finite_toSet_toFinset]

end Def

/-- **Loops do not matter.** Two networks with the same conductances between distinct vertices have
the same weighted uniform spanning tree: no spanning tree contains a loop. -/
theorem ust_congr {N N' : ElectricalNetwork V} (h : ∀ x y, x ≠ y → N.cond x y = N'.cond x y) :
    N.ust = N'.ust := by
  classical
  have hG : N.graph = N'.graph := by
    ext x y
    simp only [graph_adj]
    exact and_congr_right fun hxy => by rw [h x y hxy]
  have hS : N.graph.spanningTrees = N'.graph.spanningTrees := by congr!
  have hw : ∀ T ∈ N'.graph.spanningTrees,
      forestWeight N.edgeCond T = forestWeight N'.edgeCond T := by
    refine fun T hT => forestWeight_congr fun e he => ?_
    induction e using Sym2.ind with
    | _ x y => simpa using h x y (adj_of_mk_mem_spanningTrees hT he).ne
  rw [ust_eq_sum, ust_eq_sum, hS, sum_congr rfl hw]
  exact sum_congr rfl fun T hT => by rw [hw T hT]

/-- On a disconnected network there is no spanning tree, and the weighted uniform spanning tree
is the zero measure. -/
theorem ust_eq_zero_of_not_connected (hN : ¬N.graph.Connected) : N.ust = 0 := by
  classical
  rw [ust_eq_sum, not_nonempty_iff_eq_empty.1 (mt spanningTrees_nonempty_iff.1 hN), sum_empty]

/-- On a connected network the weighted uniform spanning tree is a probability measure: the total
weight `Z` of the spanning trees is positive, and the masses `w(T) / Z` add up to `1`. -/
theorem isProbabilityMeasure_ust (hN : N.graph.Connected) : IsProbabilityMeasure N.ust := by
  classical
  rw [ust_def]
  refine isProbabilityMeasure_finiteBoltzmannMeasure _
    (fun T _ => forestWeight_nonneg fun e _ => N.edgeCond_nonneg e) ?_
  rw [finite_toSet_toFinset]
  exact N.sum_forestWeight_edgeCond_pos_iff.2 hN

/-- The weighted uniform spanning tree is a finite measure: its total mass is `1` on a connected
network and `0` otherwise. -/
instance isFiniteMeasure_ust : IsFiniteMeasure N.ust := by
  classical
  rw [ust_def]
  infer_instance

section Apply

variable [DecidableRel N.graph.Adj]

/-- The probability of a set `s` of edge sets under the weighted uniform spanning tree, as a real
number: the total weight of the spanning trees in `s` divided by the total weight `Z` of all
spanning trees. -/
theorem ust_real_apply (s : Set (Finset (Sym2 V))) [DecidablePred (· ∈ s)] :
    N.ust.real s = (∑ T ∈ N.graph.spanningTrees with T ∈ s, forestWeight N.edgeCond T) /
      ∑ T ∈ N.graph.spanningTrees, forestWeight N.edgeCond T := by
  rw [ust_def, finiteBoltzmannMeasure_real_apply _
    (fun T _ => forestWeight_nonneg fun e _ => N.edgeCond_nonneg e), finite_toSet_toFinset]

/-- The mass under the weighted uniform spanning tree of a set `s` of edge sets: the sum of the
masses `w(T) / Z` of the spanning trees in `s`. -/
theorem ust_apply (s : Set (Finset (Sym2 V))) [DecidablePred (· ∈ s)] :
    N.ust s = ∑ T ∈ N.graph.spanningTrees with T ∈ s,
      ENNReal.ofReal (forestWeight N.edgeCond T /
        ∑ T' ∈ N.graph.spanningTrees, forestWeight N.edgeCond T') := by
  rw [sum_filter]
  simp [ust_eq_sum, Measure.dirac_apply, Set.indicator_apply]

/-- The mass of a set `s` of edge sets under the weighted uniform spanning tree, as a single
quotient: the total weight of the spanning trees in `s` divided by the total weight `Z` of all
spanning trees. -/
theorem ust_apply_eq_ofReal (s : Set (Finset (Sym2 V))) [DecidablePred (· ∈ s)] :
    N.ust s = ENNReal.ofReal ((∑ T ∈ N.graph.spanningTrees with T ∈ s, forestWeight N.edgeCond T) /
      ∑ T ∈ N.graph.spanningTrees, forestWeight N.edgeCond T) := by
  rw [← ofReal_measureReal, ust_real_apply]

/-- A spanning tree `T` has mass `w(T) / Z` under the weighted uniform spanning tree. -/
@[simp]
theorem ust_singleton_of_mem {T : Finset (Sym2 V)} (hT : T ∈ N.graph.spanningTrees) :
    N.ust {T} = ENNReal.ofReal (forestWeight N.edgeCond T /
      ∑ T' ∈ N.graph.spanningTrees, forestWeight N.edgeCond T') := by
  rw [ust_def, finiteBoltzmannMeasure_singleton _ _ (mem_coe.2 hT), finite_toSet_toFinset]

/-- A spanning tree `T` has probability `w(T) / Z` under the weighted uniform spanning tree. -/
@[simp]
theorem ust_real_singleton_of_mem {T : Finset (Sym2 V)} (hT : T ∈ N.graph.spanningTrees) :
    N.ust.real {T} = forestWeight N.edgeCond T /
      ∑ T' ∈ N.graph.spanningTrees, forestWeight N.edgeCond T' := by
  classical
  simp only [ust_real_apply, Set.mem_singleton_iff, filter_eq', hT, ↓reduceIte, sum_singleton]

/-- An edge set that is not a spanning tree has mass `0` under the weighted uniform spanning
tree. -/
@[simp]
theorem ust_singleton_of_notMem {T : Finset (Sym2 V)} (hT : T ∉ N.graph.spanningTrees) :
    N.ust {T} = 0 := by
  rw [ust_def]
  exact measure_mono_null (Set.singleton_subset_iff.2 hT) (finiteBoltzmannMeasure_compl_eq_zero _ _)

/-- An edge set that is not a spanning tree has probability `0` under the weighted uniform
spanning tree. -/
@[simp]
theorem ust_real_singleton_of_notMem {T : Finset (Sym2 V)} (hT : T ∉ N.graph.spanningTrees) :
    N.ust.real {T} = 0 := by
  rw [measureReal_def, N.ust_singleton_of_notMem hT, ENNReal.toReal_zero]

/-- The weighted uniform spanning tree is carried by the spanning trees. -/
theorem ae_ust_mem_spanningTrees : ∀ᵐ T ∂N.ust, T ∈ N.graph.spanningTrees := by
  rw [ust_def]
  exact finiteBoltzmannMeasure_compl_eq_zero _ _

end Apply

/-- The **expectation under the weighted uniform spanning tree**: the integral of a function `f`
on edge sets is the sum over the spanning trees `T` of `(w(T) / Z) • f T`. -/
theorem integral_ust [DecidableRel N.graph.Adj] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (f : Finset (Sym2 V) → E) :
    ∫ T, f T ∂N.ust = ∑ T ∈ N.graph.spanningTrees,
      (forestWeight N.edgeCond T / ∑ T' ∈ N.graph.spanningTrees, forestWeight N.edgeCond T') •
        f T := by
  rw [ust_def, integral_finiteBoltzmannMeasure _
    (fun T _ => forestWeight_nonneg fun e _ => N.edgeCond_nonneg e), finite_toSet_toFinset]

/-- **Lower integrals against the weighted uniform spanning tree.** For every function `f` of edge
sets with values in `ℝ≥0∞`, `∫⁻ f ∂(N.ust) = ∑_T (w(T) / Z) f(T)`, the sum running over the
spanning trees. -/
theorem lintegral_ust [DecidableRel N.graph.Adj] (f : Finset (Sym2 V) → ℝ≥0∞) :
    ∫⁻ T, f T ∂N.ust = ∑ T ∈ N.graph.spanningTrees,
      ENNReal.ofReal (forestWeight N.edgeCond T /
        ∑ T' ∈ N.graph.spanningTrees, forestWeight N.edgeCond T') * f T := by
  rw [ust_eq_sum, lintegral_finsetSum_measure]
  simp

/-- **The expected number of edges of the weighted uniform spanning tree.** On a connected network
on `n` vertices, the probabilities that the weighted uniform spanning tree contains the edge `e`
add up to `n - 1` over the edges `e`, since every spanning tree has `n - 1` edges. -/
theorem sum_ust_real_mem [DecidableRel N.graph.Adj] (hN : N.graph.Connected) :
    ∑ e ∈ N.graph.edgeFinset, N.ust.real {T | e ∈ T} = Fintype.card V - 1 := by
  classical
  have := N.isProbabilityMeasure_ust hN
  have hcard : ∀ᵐ T ∂N.ust, (#{e ∈ N.graph.edgeFinset | e ∈ T} : ℝ) = Fintype.card V - 1 := by
    refine N.ae_ust_mem_spanningTrees.mono fun T hT => ?_
    rw [filter_mem_eq_inter, inter_eq_right.2 (mem_spanningTrees.1 hT).1,
      ← card_add_one_of_mem_spanningTrees hT]
    simp
  have h := integral_card_filter_mem (μ := N.ust) (fun T => T) N.graph.edgeFinset
    fun _ _ => (Set.toFinite _).measurableSet
  rw [← h, integral_congr_ae hcard]
  simp

/-- **Foster's sum through the weighted uniform spanning tree.** The sum of `c(e) R(e)` over the
edges `e`, written as a sum over ordered pairs of vertices in which every edge appears twice, is
twice the sum of the probabilities that the weighted uniform spanning tree contains the edge `e`. On
a connected network on `n` vertices the latter sum is `n - 1`
(`TauCeti.ElectricalNetwork.sum_ust_real_mem`), which is Foster's theorem. No connectivity is needed
here: on a disconnected network both sides are `0`. -/
theorem two_mul_sum_ust_real_mem [DecidableEq V] [DecidableRel N.graph.Adj] :
    2 * ∑ e ∈ N.graph.edgeFinset, N.ust.real {T | e ∈ T} =
      ∑ x, ∑ y, N.cond x y * N.effResistance x y := by
  classical
  have hcond (x y : V) : N.cond x y * N.effResistance x y =
      if N.graph.Adj x y then N.ust.real {T | s(x, y) ∈ T} else 0 := by
    split_ifs with h
    · simp only [ust_real_apply, Set.mem_ofPred_eq, sum_forestWeight_edgeCond_mem_div]
    · rcases eq_or_ne x y with rfl | hxy
      · simp
      · rw [N.cond_eq_zero_of_not_adj hxy h, zero_mul]
  simp only [hcond]
  rw [← N.graph.sum_sum_ite_adj_div_two_eq_sum_edgeFinset
    (g := fun x y => N.ust.real {T | s(x, y) ∈ T}) (fun x y _ => by rw [Sym2.eq_swap])
    fun _ _ _ => .inl rfl]
  ring

/-- The weighted uniform spanning tree is the zero measure exactly on a disconnected network. -/
@[simp]
theorem ust_eq_zero_iff : N.ust = 0 ↔ ¬N.graph.Connected := by
  refine ⟨fun h hN => ?_, N.ust_eq_zero_of_not_connected⟩
  have := N.isProbabilityMeasure_ust hN
  exact IsProbabilityMeasure.ne_zero N.ust h

/-! ### Networks with one cycle

A preconnected graph with as many edges as vertices has exactly one cycle, whose edges are the edges
that are not bridges, and its spanning trees are the graphs left by deleting one of them. -/

section Unicyclic

variable {N : ElectricalNetwork V} [DecidableRel N.graph.Adj] [DecidablePred N.graph.IsBridge]
  {e : Sym2 V}

/-- On a network whose graph has as many edges as vertices, the total weight of the spanning trees
is the product of all the conductances of the edges times the sum of the resistances `(c f)⁻¹` of
the edges `f` that are not bridges. -/
theorem sum_forestWeight_edgeCond_eq_forestWeight_mul_sum_inv (hN : N.graph.Preconnected)
    (hcard : #N.graph.edgeFinset = Fintype.card V) :
    ∑ T ∈ N.graph.spanningTrees, forestWeight N.edgeCond T =
      forestWeight N.edgeCond N.graph.edgeFinset *
        ∑ f ∈ N.graph.edgeFinset with ¬N.graph.IsBridge f, (N.edgeCond f)⁻¹ := by
  classical
  rw [spanningTrees_eq_image_erase hN hcard,
    sum_image ((erase_injOn _).mono fun f hf => (mem_filter.1 hf).1), mul_sum]
  refine sum_congr rfl fun f hf => ?_
  have hf' := (mem_filter.1 hf).1
  rw [← mul_forestWeight_erase _ hf', mul_comm, inv_mul_cancel_left₀
    (N.edgeCond_pos_of_mem_edgeSet (mem_edgeFinset.1 hf')).ne']

/-- **The uniform spanning tree of a network with one cycle.** On a preconnected network whose graph
has as many edges as vertices, the weighted uniform spanning tree is the graph without the edge `e`,
for an edge `e` that is not a bridge, with probability `(c e)⁻¹ / ∑ (c f)⁻¹`, the sum running over
the edges `f` that are not bridges. These are the edges of the only cycle of the graph
(`SimpleGraph.Walk.IsCycle.mem_edges_iff_not_isBridge`), so the probability is the share of `e` in
the resistance of the cycle. -/
theorem ust_real_singleton_erase_edgeFinset [DecidableEq V] (hN : N.graph.Preconnected)
    (hcard : #N.graph.edgeFinset = Fintype.card V) (he : e ∈ N.graph.edgeSet)
    (hb : ¬N.graph.IsBridge e) :
    N.ust.real {N.graph.edgeFinset.erase e} =
      (N.edgeCond e)⁻¹ / ∑ f ∈ N.graph.edgeFinset with ¬N.graph.IsBridge f, (N.edgeCond f)⁻¹ := by
  have he' := mem_edgeFinset.2 he
  have hc := (N.edgeCond_pos_of_mem_edgeSet he).ne'
  have hP := (N.forestWeight_edgeCond_pos (erase_subset e N.graph.edgeFinset)).ne'
  rw [ust_real_singleton_of_mem _ ((erase_edgeFinset_mem_spanningTrees_iff hN hcard he).2 hb),
    sum_forestWeight_edgeCond_eq_forestWeight_mul_sum_inv hN hcard, ← mul_forestWeight_erase _ he']
  field_simp

/-- On a preconnected network whose graph has as many edges as vertices, the weighted uniform
spanning tree avoids an edge `e` that is not a bridge with probability `(c e)⁻¹ / ∑ (c f)⁻¹`, the
sum running over the edges `f` that are not bridges. -/
theorem ust_real_notMem_of_not_isBridge (hN : N.graph.Preconnected)
    (hcard : #N.graph.edgeFinset = Fintype.card V) (he : e ∈ N.graph.edgeSet)
    (hb : ¬N.graph.IsBridge e) :
    N.ust.real {T | e ∉ T} =
      (N.edgeCond e)⁻¹ / ∑ f ∈ N.graph.edgeFinset with ¬N.graph.IsBridge f, (N.edgeCond f)⁻¹ := by
  classical
  rw [← ust_real_singleton_erase_edgeFinset hN hcard he hb]
  -- The only spanning tree without `e` is the graph without `e`.
  refine measureReal_congr (N.ae_ust_mem_spanningTrees.mono fun T hT => ?_)
  rw [spanningTrees_eq_image_erase hN hcard] at hT
  obtain ⟨f, hf, rfl⟩ := mem_image.1 hT
  rw [Set.mem_ofPred_eq, Set.mem_singleton_iff, erase_inj _ (mem_filter.1 hf).1]
  simp [mem_edgeFinset.2 he, eq_comm]

end Unicyclic

end TauCeti.ElectricalNetwork

namespace SimpleGraph

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Unit conductances give the uniform law.** The weighted uniform spanning tree of the unit
network of a graph gives each spanning tree of the graph the mass one over the number of spanning
trees. -/
theorem ust_unitNetwork_singleton [Fintype G.edgeSet] {T : Finset (Sym2 V)}
    (hT : T ∈ G.spanningTrees) :
    G.unitNetwork.ust {T} = (G.numSpanningTrees : ℝ≥0∞)⁻¹ := by
  classical
  have hS : G.unitNetwork.graph.spanningTrees = G.spanningTrees := by
    ext; simp [subset_iff]
  -- Every spanning tree has weight `1`, so the total weight is the number of spanning trees.
  have hw : ∀ T ∈ G.spanningTrees, forestWeight G.unitNetwork.edgeCond T = 1 := fun T hT =>
    G.unitNetwork.forestWeight_edgeCond_eq_one_of_cond_eq_one (fun x y h => by simpa using h)
      (Set.subset_toFinset.1 (mem_spanningTrees.1 (hS ▸ hT)).1)
  have hpos : (0 : ℝ) < G.numSpanningTrees :=
    Nat.cast_pos.2 (numSpanningTrees_pos_iff.2 (spanningTrees_nonempty_iff.1 ⟨T, hT⟩))
  rw [G.unitNetwork.ust_singleton_of_mem (hS ▸ hT), hS, hw T hT, sum_congr rfl hw, sum_const,
    nsmul_one, ← numSpanningTrees_def, one_div, ENNReal.ofReal_inv_of_pos hpos,
    ENNReal.ofReal_natCast]

end SimpleGraph
