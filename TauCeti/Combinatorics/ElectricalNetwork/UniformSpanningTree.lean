/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.SpanningTree
public import TauCeti.MeasureTheory.Integral.Bochner.Basic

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
`TauCeti.ElectricalNetwork.sum_prod_edgeCond_mem_div` are probabilities, and the measure behind
Kirchhoff's description of the unit current as the expected current along the tree path, the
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
* `TauCeti.ElectricalNetwork.isProbabilityMeasure_ust`: on a connected network the weighted
  uniform spanning tree is a probability measure.
* `TauCeti.ElectricalNetwork.ust_eq_zero_iff`: it is the zero measure exactly on a disconnected
  network.
* `SimpleGraph.ust_unitNetwork_singleton`: for unit conductances on a graph, each spanning tree has
  mass one over the number of spanning trees.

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
  finiteBoltzmannMeasure N.graph.spanningTrees.finite_toSet fun T => ∏ e ∈ T, N.edgeCond e

section Def

variable [DecidableRel N.graph.Adj]

/-- The weighted uniform spanning tree is the finite Boltzmann measure of the spanning trees for
the weight `w(T) = ∏_{e ∈ T} c e`. -/
theorem ust_def :
    N.ust = finiteBoltzmannMeasure N.graph.spanningTrees.finite_toSet
      fun T => ∏ e ∈ T, N.edgeCond e := by
  unfold ust
  congr!

/-- The weighted uniform spanning tree is the sum over the spanning trees `T` of the Dirac masses
at `T`, weighted by `w(T) / Z`. -/
theorem ust_eq_sum :
    N.ust = ∑ T ∈ N.graph.spanningTrees,
      ENNReal.ofReal ((∏ e ∈ T, N.edgeCond e) /
        ∑ T' ∈ N.graph.spanningTrees, ∏ e ∈ T', N.edgeCond e) • Measure.dirac T := by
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
  have hw : ∀ T ∈ N'.graph.spanningTrees, ∏ e ∈ T, N.edgeCond e = ∏ e ∈ T, N'.edgeCond e := by
    refine fun T hT => prod_congr rfl fun e he => ?_
    have hadj := mem_edgeFinset.1 ((mem_spanningTrees.1 hT).1 he)
    induction e using Sym2.ind with
    | _ x y => simpa using h x y (N'.graph.ne_of_adj hadj)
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
    (fun T _ => prod_nonneg fun e _ => N.edgeCond_nonneg e) ?_
  rw [finite_toSet_toFinset]
  exact N.sum_prod_edgeCond_pos_iff.2 hN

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
    N.ust.real s = (∑ T ∈ N.graph.spanningTrees with T ∈ s, ∏ e ∈ T, N.edgeCond e) /
      ∑ T ∈ N.graph.spanningTrees, ∏ e ∈ T, N.edgeCond e := by
  rw [ust_def, finiteBoltzmannMeasure_real_apply _
    (fun T _ => prod_nonneg fun e _ => N.edgeCond_nonneg e), finite_toSet_toFinset]

/-- The mass under the weighted uniform spanning tree of a set `s` of edge sets: the sum of the
masses `w(T) / Z` of the spanning trees in `s`. -/
theorem ust_apply (s : Set (Finset (Sym2 V))) [DecidablePred (· ∈ s)] :
    N.ust s = ∑ T ∈ N.graph.spanningTrees with T ∈ s,
      ENNReal.ofReal ((∏ e ∈ T, N.edgeCond e) /
        ∑ T' ∈ N.graph.spanningTrees, ∏ e ∈ T', N.edgeCond e) := by
  rw [sum_filter]
  simp [ust_eq_sum, Measure.dirac_apply, Set.indicator_apply]

/-- The mass of a set `s` of edge sets under the weighted uniform spanning tree, as a single
quotient: the total weight of the spanning trees in `s` divided by the total weight `Z` of all
spanning trees. -/
theorem ust_apply_eq_ofReal (s : Set (Finset (Sym2 V))) [DecidablePred (· ∈ s)] :
    N.ust s = ENNReal.ofReal ((∑ T ∈ N.graph.spanningTrees with T ∈ s, ∏ e ∈ T, N.edgeCond e) /
      ∑ T ∈ N.graph.spanningTrees, ∏ e ∈ T, N.edgeCond e) := by
  rw [← ofReal_measureReal, ust_real_apply]

/-- A spanning tree `T` has mass `w(T) / Z` under the weighted uniform spanning tree. -/
@[simp]
theorem ust_singleton_of_mem {T : Finset (Sym2 V)} (hT : T ∈ N.graph.spanningTrees) :
    N.ust {T} = ENNReal.ofReal ((∏ e ∈ T, N.edgeCond e) /
      ∑ T' ∈ N.graph.spanningTrees, ∏ e ∈ T', N.edgeCond e) := by
  rw [ust_def, finiteBoltzmannMeasure_singleton _ _ (mem_coe.2 hT), finite_toSet_toFinset]

/-- A spanning tree `T` has probability `w(T) / Z` under the weighted uniform spanning tree. -/
@[simp]
theorem ust_real_singleton_of_mem {T : Finset (Sym2 V)} (hT : T ∈ N.graph.spanningTrees) :
    N.ust.real {T} = (∏ e ∈ T, N.edgeCond e) /
      ∑ T' ∈ N.graph.spanningTrees, ∏ e ∈ T', N.edgeCond e := by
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
      ((∏ e ∈ T, N.edgeCond e) / ∑ T' ∈ N.graph.spanningTrees, ∏ e ∈ T', N.edgeCond e) • f T := by
  rw [ust_def, integral_finiteBoltzmannMeasure _
    (fun T _ => prod_nonneg fun e _ => N.edgeCond_nonneg e), finite_toSet_toFinset]

/-- **Lower integrals against the weighted uniform spanning tree.** For every function `f` of edge
sets with values in `ℝ≥0∞`, `∫⁻ f ∂(N.ust) = ∑_T (w(T) / Z) f(T)`, the sum running over the
spanning trees. -/
theorem lintegral_ust [DecidableRel N.graph.Adj] (f : Finset (Sym2 V) → ℝ≥0∞) :
    ∫⁻ T, f T ∂N.ust = ∑ T ∈ N.graph.spanningTrees,
      ENNReal.ofReal ((∏ e ∈ T, N.edgeCond e) /
        ∑ T' ∈ N.graph.spanningTrees, ∏ e ∈ T', N.edgeCond e) * f T := by
  rw [ust_eq_sum, lintegral_finsetSum_measure]
  simp

/-- The weighted uniform spanning tree is the zero measure exactly on a disconnected network. -/
@[simp]
theorem ust_eq_zero_iff : N.ust = 0 ↔ ¬N.graph.Connected := by
  refine ⟨fun h hN => ?_, N.ust_eq_zero_of_not_connected⟩
  have := N.isProbabilityMeasure_ust hN
  exact IsProbabilityMeasure.ne_zero N.ust h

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
  have hw : ∀ T ∈ G.spanningTrees, ∏ e ∈ T, G.unitNetwork.edgeCond e = 1 := by
    refine fun T hT => prod_eq_one fun e he => ?_
    have hadj := mem_edgeFinset.1 ((mem_spanningTrees.1 hT).1 he)
    induction e using Sym2.ind with
    | _ x y => simpa using hadj
  have hpos : (0 : ℝ) < G.numSpanningTrees :=
    Nat.cast_pos.2 (numSpanningTrees_pos_iff.2 (spanningTrees_nonempty_iff.1 ⟨T, hT⟩))
  rw [G.unitNetwork.ust_singleton_of_mem (hS ▸ hT), hS, hw T hT, sum_congr rfl hw, sum_const,
    nsmul_one, ← numSpanningTrees_def, one_div, ENNReal.ofReal_inv_of_pos hpos,
    ENNReal.ofReal_natCast]

end SimpleGraph
