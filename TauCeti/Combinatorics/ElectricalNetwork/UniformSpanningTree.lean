/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.SpanningTree
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# The weighted uniform spanning tree

The weighted uniform spanning tree of a finite electrical network is the random spanning tree of
its graph drawn with probability proportional to its weight, the product
`w(T) = ∏_{e ∈ T} c(e)` of the conductances of its edges. We realise it as the measure `ust N`
on edge sets, `Finset (Sym2 V)`, giving each spanning tree `T` the mass `w(T) / Z`, where
`Z = ∑_T w(T)` is the total weight of the spanning trees.

Every edge of a spanning tree has positive conductance, so `Z > 0` exactly when the network is
connected; then `ust N` is a probability measure. A disconnected network has no spanning tree,
and `ust N` is the zero measure.

The edge sets carry Mathlib's σ-algebra `Finset.instMeasurableSpace`. It has measurable
singletons and the type is finite, so every set of edge sets is measurable and every function of
the tree is integrable; integrals against `ust N` are the finite sums
`∑_T (w(T) / Z) f(T)` over the spanning trees.

This is the law of the random spanning tree in the transfer-current theorem of Burton and
Pemantle, in Kirchhoff's description of the unit current as the expected current along the tree
path, and in the Aldous–Broder construction of the tree by the random walk.

## Main definitions

* `TauCeti.ElectricalNetwork.ust`: the weighted uniform spanning tree of a network.

## Main statements

* `TauCeti.ElectricalNetwork.ust_apply`, `TauCeti.ElectricalNetwork.ust_real_apply`: the mass of a
  set of edge sets is the total weight of the spanning trees it contains, divided by `Z`.
* `TauCeti.ElectricalNetwork.ust_singleton_of_mem`,
  `TauCeti.ElectricalNetwork.ust_singleton_of_notMem`: a spanning tree `T` has mass `w(T) / Z`,
  and any other edge set has mass `0`.
* `TauCeti.ElectricalNetwork.ae_ust_mem_spanningTrees`: the weighted uniform spanning tree is
  almost surely a spanning tree.
* `TauCeti.ElectricalNetwork.isProbabilityMeasure_ust`: on a connected network `ust N` is a
  probability measure.
* `TauCeti.ElectricalNetwork.ust_eq_zero_iff`: `ust N` is the zero measure exactly on a
  disconnected network.
* `TauCeti.ElectricalNetwork.integral_ust`, `TauCeti.ElectricalNetwork.lintegral_ust`: integrals
  against `ust N` as weighted sums over the spanning trees.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  Chapter 4, where the weighted uniform spanning tree of a finite network gives each spanning tree
  `T` probability proportional to `Ξ(T) = ∏_{e ∈ T} c(e)`.
-/

public section

open Finset MeasureTheory SimpleGraph
open scoped ENNReal

namespace TauCeti.ElectricalNetwork

variable {V : Type*} [Fintype V] (N : ElectricalNetwork V)
  [DecidableRel N.graph.Adj]

/-- The **weighted uniform spanning tree** of a network `N`: the measure on edge sets giving each
spanning tree `T` of the graph of `N` the mass `w(T) / ∑_{T'} w(T')`, where
`w(T) = ∏_{e ∈ T} c(e)` is the product of the conductances of its edges. It is a probability
measure on a connected network and the zero measure on a disconnected one. -/
noncomputable def ust : Measure (Finset (Sym2 V)) :=
  ∑ T ∈ N.graph.spanningTrees,
    ENNReal.ofReal ((∏ e ∈ T, N.edgeCond e) /
      ∑ T' ∈ N.graph.spanningTrees, ∏ e ∈ T', N.edgeCond e) • Measure.dirac T

/-- The mass under the weighted uniform spanning tree of a set `s` of edge sets: the sum of the
masses `w(T) / Z` of the spanning trees in `s`. -/
theorem ust_apply (s : Set (Finset (Sym2 V))) [DecidablePred (· ∈ s)] :
    N.ust s = ∑ T ∈ N.graph.spanningTrees with T ∈ s,
      ENNReal.ofReal ((∏ e ∈ T, N.edgeCond e) /
        ∑ T' ∈ N.graph.spanningTrees, ∏ e ∈ T', N.edgeCond e) := by
  rw [sum_filter]
  simp [ust, Measure.dirac_apply, Set.indicator_apply]

/-- The probability under the weighted uniform spanning tree of a set `s` of edge sets: the total
weight of the spanning trees in `s`, divided by the total weight of all spanning trees. -/
theorem ust_real_apply (s : Set (Finset (Sym2 V))) [DecidablePred (· ∈ s)] :
    N.ust.real s = (∑ T ∈ N.graph.spanningTrees with T ∈ s, ∏ e ∈ T, N.edgeCond e) /
      ∑ T ∈ N.graph.spanningTrees, ∏ e ∈ T, N.edgeCond e := by
  rw [measureReal_def, ust_apply, ENNReal.toReal_sum fun _ _ => ENNReal.ofReal_ne_top, sum_div]
  refine sum_congr rfl fun T _ => ENNReal.toReal_ofReal ?_
  exact div_nonneg (prod_nonneg fun e _ => N.edgeCond_nonneg e)
    (sum_nonneg fun T' _ => prod_nonneg fun e _ => N.edgeCond_nonneg e)

/-- A spanning tree `T` has mass `w(T) / Z` under the weighted uniform spanning tree. -/
@[simp]
theorem ust_singleton_of_mem {T : Finset (Sym2 V)} (hT : T ∈ N.graph.spanningTrees) :
    N.ust {T} = ENNReal.ofReal ((∏ e ∈ T, N.edgeCond e) /
      ∑ T' ∈ N.graph.spanningTrees, ∏ e ∈ T', N.edgeCond e) := by
  classical
  simp [ust_apply, filter_eq', hT]

/-- An edge set that is not a spanning tree has mass `0` under the weighted uniform spanning
tree. -/
@[simp]
theorem ust_singleton_of_notMem {T : Finset (Sym2 V)} (hT : T ∉ N.graph.spanningTrees) :
    N.ust {T} = 0 := by
  classical
  simp [ust_apply, filter_eq', hT]

/-- A spanning tree `T` has probability `w(T) / Z` under the weighted uniform spanning tree. -/
@[simp]
theorem ust_real_singleton_of_mem {T : Finset (Sym2 V)} (hT : T ∈ N.graph.spanningTrees) :
    N.ust.real {T} = (∏ e ∈ T, N.edgeCond e) /
      ∑ T' ∈ N.graph.spanningTrees, ∏ e ∈ T', N.edgeCond e := by
  classical
  simp [ust_real_apply, filter_eq', hT]

/-- An edge set that is not a spanning tree has probability `0` under the weighted uniform
spanning tree. -/
@[simp]
theorem ust_real_singleton_of_notMem {T : Finset (Sym2 V)} (hT : T ∉ N.graph.spanningTrees) :
    N.ust.real {T} = 0 := by
  simp [measureReal_def, N.ust_singleton_of_notMem hT]

/-- The weighted uniform spanning tree is almost surely a spanning tree. -/
theorem ae_ust_mem_spanningTrees : ∀ᵐ T ∂N.ust, T ∈ N.graph.spanningTrees := by
  classical
  rw [ae_iff, ust_apply]
  simp

/-- The weighted uniform spanning tree is a finite measure on every network. -/
instance isFiniteMeasure_ust : IsFiniteMeasure N.ust :=
  ⟨by simp [ust_apply, ENNReal.sum_lt_top]⟩

/-- On a connected network the weighted uniform spanning tree is a probability measure. -/
theorem isProbabilityMeasure_ust (h : N.graph.Connected) : IsProbabilityMeasure N.ust := by
  refine ⟨?_⟩
  rw [← ENNReal.ofReal_toReal (measure_ne_top N.ust Set.univ), ← measureReal_def,
    ust_real_apply]
  simp [div_self (N.sum_prod_edgeCond_pos_iff.2 h).ne']

/-- On a disconnected network there is no spanning tree, and the weighted uniform spanning tree is
the zero measure. -/
theorem ust_eq_zero_of_not_connected (h : ¬N.graph.Connected) : N.ust = 0 := by
  have : N.graph.spanningTrees = ∅ := by
    rw [← card_eq_zero, ← numSpanningTrees_def]
    exact Nat.eq_zero_of_not_pos (mt numSpanningTrees_pos_iff.1 h)
  simp [ust, this]

/-- The weighted uniform spanning tree is the zero measure exactly on a disconnected network. -/
theorem ust_eq_zero_iff : N.ust = 0 ↔ ¬N.graph.Connected := by
  refine ⟨fun h hc => ?_, N.ust_eq_zero_of_not_connected⟩
  have := N.isProbabilityMeasure_ust hc
  exact IsProbabilityMeasure.ne_zero N.ust h

/-- **Integrals against the weighted uniform spanning tree.** For every function `f` of edge sets,
`∫ f ∂(ust N) = ∑_T (w(T) / Z) • f(T)`, the sum running over the spanning trees. -/
theorem integral_ust {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : Finset (Sym2 V) → E) :
    ∫ T, f T ∂N.ust = ∑ T ∈ N.graph.spanningTrees,
      ((∏ e ∈ T, N.edgeCond e) / ∑ T' ∈ N.graph.spanningTrees, ∏ e ∈ T', N.edgeCond e) • f T := by
  rw [integral_fintype .of_finite, ← sum_subset (subset_univ N.graph.spanningTrees)]
  · exact sum_congr rfl fun T hT => by rw [N.ust_real_singleton_of_mem hT]
  · intro T _ hT
    simp [N.ust_real_singleton_of_notMem hT]

/-- **Lower integrals against the weighted uniform spanning tree.** For every function `f` of edge
sets with values in `ℝ≥0∞`, `∫⁻ f ∂(ust N) = ∑_T (w(T) / Z) f(T)`, the sum running over the
spanning trees. -/
theorem lintegral_ust (f : Finset (Sym2 V) → ℝ≥0∞) :
    ∫⁻ T, f T ∂N.ust = ∑ T ∈ N.graph.spanningTrees,
      ENNReal.ofReal ((∏ e ∈ T, N.edgeCond e) /
        ∑ T' ∈ N.graph.spanningTrees, ∏ e ∈ T', N.edgeCond e) * f T := by
  rw [lintegral_fintype, ← sum_subset (subset_univ N.graph.spanningTrees)]
  · exact sum_congr rfl fun T hT => by rw [N.ust_singleton_of_mem hT, mul_comm]
  · intro T _ hT
    simp [N.ust_singleton_of_notMem hT]

end TauCeti.ElectricalNetwork
