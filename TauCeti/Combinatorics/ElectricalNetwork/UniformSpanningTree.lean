/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import TauCeti.Combinatorics.ElectricalNetwork.SpanningTree

/-!
# The weighted uniform spanning tree

A finite electrical network `N` carries a natural random spanning tree: each spanning tree `T` of
its graph is drawn with probability proportional to its weight `w(T) = ∏_{e ∈ T} c e`, the
product of the conductances of its edges. This file defines that law, the *weighted uniform
spanning tree* `N.ust`, as a measure on edge sets `Finset (Sym2 V)`: it gives each spanning tree
`T` the mass `w(T) / Z`, where `Z = ∑_T w(T)` is the total weight of the spanning trees.

On a connected network `Z > 0` and `N.ust` is a probability measure. A disconnected network has no
spanning tree, and `N.ust` is the zero measure. The type `Finset (Sym2 V)` is finite and its
singletons are measurable, so every set of edge sets is measurable, every function on edge sets is
integrable against `N.ust`, and its integral is the finite sum `∑_T (w(T) / Z) • f T` over the
spanning trees.

This is the law under which the edge probabilities `c(a, z) R(a ↔ z)` of
`TauCeti.ElectricalNetwork.sum_prod_edgeCond_mem_div` are probabilities, and the measure behind
Kirchhoff's current theorem, the transfer-current theorem of Burton and Pemantle and the
Aldous–Broder theorem.

## Main definitions

* `TauCeti.ElectricalNetwork.ust`: the weighted uniform spanning tree of a network.

## Main results

* `TauCeti.ElectricalNetwork.ust_apply`, `TauCeti.ElectricalNetwork.ust_real_apply`: the mass of a
  set of edge sets is the weight of the spanning trees in it divided by `Z`.
* `TauCeti.ElectricalNetwork.ust_real_singleton_of_mem`,
  `TauCeti.ElectricalNetwork.ust_singleton_of_notMem`: a spanning tree `T` has mass `w(T) / Z`, and
  every other edge set has mass `0`.
* `TauCeti.ElectricalNetwork.integral_ust`: `∫ f ∂(N.ust) = ∑_T (w(T) / Z) • f T`.
* `TauCeti.ElectricalNetwork.isProbabilityMeasure_ust`: on a connected network the weighted
  uniform spanning tree is a probability measure.
* `TauCeti.ElectricalNetwork.ust_eq_zero_iff`: it is the zero measure exactly on a disconnected
  network.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016;
  corrected and updated paperback edition, author's version of 19 August 2026,
  `rdlyons.pages.iu.edu/prbtree/book.pdf`: Chapter 4, where `Ξ(T)` denotes the weight `w(T)`.
-/

public section

open Finset MeasureTheory SimpleGraph

namespace TauCeti.ElectricalNetwork

variable {V : Type*} [Fintype V] (N : ElectricalNetwork V)

open Classical in
/-- The **weighted uniform spanning tree** of a network: the measure on edge sets giving each
spanning tree `T` of the graph of the network the mass `w(T) / Z`, where `w(T) = ∏_{e ∈ T} c e` is
the product of the conductances of its edges and `Z = ∑_{T'} w(T')` is the total weight of the
spanning trees. It is a probability measure on a connected network
(`TauCeti.ElectricalNetwork.isProbabilityMeasure_ust`) and the zero measure on a disconnected
one. -/
noncomputable def ust : Measure (Finset (Sym2 V)) :=
  ∑ T ∈ N.graph.spanningTrees,
    ENNReal.ofReal ((∏ e ∈ T, N.edgeCond e) /
      ∑ T' ∈ N.graph.spanningTrees, ∏ e ∈ T', N.edgeCond e) • Measure.dirac T

omit [Fintype V] in
/-- A total weight `∑_{T ∈ s} ∏_{e ∈ T} c e` of edge sets is nonnegative. -/
private theorem sum_prod_edgeCond_nonneg (s : Finset (Finset (Sym2 V))) :
    0 ≤ ∑ T ∈ s, ∏ e ∈ T, N.edgeCond e :=
  sum_nonneg fun _ _ => prod_nonneg fun e _ => N.edgeCond_nonneg e

section Apply

variable [DecidableRel N.graph.Adj]

/-- The weighted uniform spanning tree is the sum over the spanning trees `T` of the Dirac masses
at `T`, weighted by `w(T) / Z`. -/
theorem ust_def :
    N.ust = ∑ T ∈ N.graph.spanningTrees,
      ENNReal.ofReal ((∏ e ∈ T, N.edgeCond e) /
        ∑ T' ∈ N.graph.spanningTrees, ∏ e ∈ T', N.edgeCond e) • Measure.dirac T := by
  unfold ust
  congr!

/-- The normalized weight `w(T) / Z` of an edge set is nonnegative. -/
private theorem prod_edgeCond_div_nonneg (T : Finset (Sym2 V)) :
    0 ≤ (∏ e ∈ T, N.edgeCond e) / ∑ T' ∈ N.graph.spanningTrees, ∏ e ∈ T', N.edgeCond e :=
  div_nonneg (prod_nonneg fun e _ => N.edgeCond_nonneg e) (N.sum_prod_edgeCond_nonneg _)

/-- The mass of a set `s` of edge sets under the weighted uniform spanning tree: the total weight
of the spanning trees in `s` divided by the total weight `Z` of all spanning trees. -/
theorem ust_apply (s : Set (Finset (Sym2 V))) [DecidablePred (· ∈ s)] :
    N.ust s = ENNReal.ofReal ((∑ T ∈ N.graph.spanningTrees with T ∈ s, ∏ e ∈ T, N.edgeCond e) /
      ∑ T ∈ N.graph.spanningTrees, ∏ e ∈ T, N.edgeCond e) := by
  rw [ust_def, sum_div, sum_filter, ENNReal.ofReal_sum_of_nonneg fun T _ => by
    split_ifs
    exacts [N.prod_edgeCond_div_nonneg T, le_rfl]]
  simp only [_root_.sum_apply, _root_.smul_apply, smul_eq_mul, Measure.dirac_apply]
  refine sum_congr rfl fun T _ => ?_
  by_cases hT : T ∈ s <;> simp [hT]

/-- The probability of a set `s` of edge sets under the weighted uniform spanning tree, as a real
number: the total weight of the spanning trees in `s` divided by the total weight `Z` of all
spanning trees. -/
theorem ust_real_apply (s : Set (Finset (Sym2 V))) [DecidablePred (· ∈ s)] :
    N.ust.real s = (∑ T ∈ N.graph.spanningTrees with T ∈ s, ∏ e ∈ T, N.edgeCond e) /
      ∑ T ∈ N.graph.spanningTrees, ∏ e ∈ T, N.edgeCond e := by
  rw [measureReal_def, ust_apply, ENNReal.toReal_ofReal
    (div_nonneg (N.sum_prod_edgeCond_nonneg _) (N.sum_prod_edgeCond_nonneg _))]

/-- A spanning tree `T` has mass `w(T) / Z` under the weighted uniform spanning tree. -/
theorem ust_singleton_of_mem {T : Finset (Sym2 V)} (hT : T ∈ N.graph.spanningTrees) :
    N.ust {T} = ENNReal.ofReal ((∏ e ∈ T, N.edgeCond e) /
      ∑ T' ∈ N.graph.spanningTrees, ∏ e ∈ T', N.edgeCond e) := by
  classical
  simp only [ust_apply, Set.mem_singleton_iff, filter_eq', hT, ↓reduceIte, sum_singleton]

/-- A spanning tree `T` has probability `w(T) / Z` under the weighted uniform spanning tree. -/
theorem ust_real_singleton_of_mem {T : Finset (Sym2 V)} (hT : T ∈ N.graph.spanningTrees) :
    N.ust.real {T} = (∏ e ∈ T, N.edgeCond e) /
      ∑ T' ∈ N.graph.spanningTrees, ∏ e ∈ T', N.edgeCond e := by
  rw [measureReal_def, N.ust_singleton_of_mem hT, ENNReal.toReal_ofReal
    (N.prod_edgeCond_div_nonneg T)]

/-- An edge set that is not a spanning tree has mass `0` under the weighted uniform spanning
tree. -/
@[simp]
theorem ust_singleton_of_notMem {T : Finset (Sym2 V)} (hT : T ∉ N.graph.spanningTrees) :
    N.ust {T} = 0 := by
  classical
  simp only [ust_apply, Set.mem_singleton_iff, filter_eq', hT, ↓reduceIte, sum_empty, zero_div,
    ENNReal.ofReal_zero]

/-- The weighted uniform spanning tree is carried by the spanning trees. -/
theorem ae_ust_mem_spanningTrees : ∀ᵐ T ∂N.ust, T ∈ N.graph.spanningTrees := by
  classical
  rw [ae_iff, ust_apply, filter_false_of_mem fun _ hT h => h hT, sum_empty, zero_div,
    ENNReal.ofReal_zero]

end Apply

/-- The weighted uniform spanning tree is a finite measure: its total mass is `1` on a connected
network and `0` otherwise. -/
instance isFiniteMeasure_ust : IsFiniteMeasure N.ust :=
  ⟨by classical exact (N.ust_apply Set.univ).trans_lt ENNReal.ofReal_lt_top⟩

/-- Every function on edge sets is integrable against the weighted uniform spanning tree. -/
theorem integrable_ust {E : Type*} [NormedAddCommGroup E] (f : Finset (Sym2 V) → E) :
    Integrable f N.ust :=
  .of_finite

/-- The **expectation under the weighted uniform spanning tree**: the integral of a function `f`
on edge sets is the sum over the spanning trees `T` of `(w(T) / Z) • f T`. -/
theorem integral_ust [DecidableRel N.graph.Adj] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (f : Finset (Sym2 V) → E) :
    ∫ T, f T ∂N.ust = ∑ T ∈ N.graph.spanningTrees,
      ((∏ e ∈ T, N.edgeCond e) / ∑ T' ∈ N.graph.spanningTrees, ∏ e ∈ T', N.edgeCond e) • f T := by
  rw [integral_fintype (N.integrable_ust f)]
  refine (sum_subset (subset_univ _) fun T _ hT => ?_).symm.trans
    (sum_congr rfl fun T hT => by rw [N.ust_real_singleton_of_mem hT])
  rw [measureReal_def, N.ust_singleton_of_notMem hT, ENNReal.toReal_zero, zero_smul]

/-- On a disconnected network there is no spanning tree, and the weighted uniform spanning tree
is the zero measure. -/
theorem ust_eq_zero_of_not_connected (hN : ¬N.graph.Connected) : N.ust = 0 := by
  classical
  rw [ust_def, not_nonempty_iff_eq_empty.1 (mt spanningTrees_nonempty_iff.1 hN), sum_empty]

/-- On a connected network the weighted uniform spanning tree is a probability measure: the total
weight `Z` of the spanning trees is positive, and the masses `w(T) / Z` add up to `1`. -/
theorem isProbabilityMeasure_ust (hN : N.graph.Connected) : IsProbabilityMeasure N.ust := by
  classical
  refine ⟨?_⟩
  rw [ust_apply, filter_true_of_mem fun _ _ => Set.mem_univ _,
    div_self (N.sum_prod_edgeCond_pos_iff.2 hN).ne', ENNReal.ofReal_one]

/-- The weighted uniform spanning tree is the zero measure exactly on a disconnected network. -/
theorem ust_eq_zero_iff : N.ust = 0 ↔ ¬N.graph.Connected := by
  refine ⟨fun h hN => ?_, N.ust_eq_zero_of_not_connected⟩
  have := N.isProbabilityMeasure_ust hN
  simpa [h] using measure_univ (μ := N.ust)

end TauCeti.ElectricalNetwork
