/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Measurable.Basic
public import TauCeti.Combinatorics.Tree.Plane.Graph.Labelling
public import TauCeti.Combinatorics.Tree.Plane.SimplyGenerated.Basic
public import Mathlib.Probability.UniformOn
import Mathlib.Data.Fintype.Perm
import TauCeti.Combinatorics.SimpleGraph.Prufer
import TauCeti.Data.ENNReal.Factorial
import TauCeti.Probability.Distributions.Uniform.Finite.Basic

/-!
# Uniform labellings of simply generated trees

Label the vertices of a random plane tree uniformly at random by the elements of a finite type `V`,
and forget the order of the children. The result is a random rooted tree on the vertex type `V`,
that is, a random pair of a root `r : V` and a graph `G : SimpleGraph V`. For the simply generated
tree with weights `w` and `n = |V|` vertices, a rooted tree in which the vertex `v` has `k v`
children has probability `∏ v, (k v)! * w (k v)`, up to the normalization `n! * Z_n(w)`: it comes
from `∏ v, (k v)!` labelled plane trees, all of the same weight.

For the weights `w k = 1 / k!` these probabilities are all equal, so the random rooted tree is
uniform (Janson, Example 9.2). It is the uniform rooted Cayley tree.

## Main definitions

* `TauCeti.PlaneTree.labelledGraphLaw V t`: the law of the rooted tree on `V` obtained by labelling
  the vertices of `t` uniformly at random.

## Main results

* `TauCeti.PlaneTree.factorial_mul_partitionFunction`: `n! * Z_n(w)` is the sum of
  `∏ v, (k v)! * w (k v)` over the rooted trees on `V`.
* `TauCeti.PlaneTree.bind_labelledGraphLaw_simplyGeneratedLaw_singleton`: the probabilities of the
  rooted trees on `V`.
* `TauCeti.PlaneTree.bind_labelledGraphLaw_simplyGeneratedLaw_inv_factorial`: for the weights
  `1 / k!` the law is uniform.
* `TauCeti.PlaneTree.factorial_mul_partitionFunction_inv_factorial`: for these weights and `n ≥ 1`,
  `n! * Z_n = n ^ (n - 1)`.

## References

* S. Janson, *Simply generated trees, conditioned Galton–Watson trees, random allocations and
  condensation*, arXiv:1112.0510v1 (2011), Example 9.2, pp. 26–27.
* I. Kortchemski, *random-trees-lean* v1.0.1: an earlier Lean formalization for the weights
  `1 / k!`, in the modules `BGW.Combinatorics.PoissonCayley` and
  `BGW.Combinatorics.PoissonCayleyAuxBorel` (theorems
  `conditionedPoissonRootedCayleyLaw_eq_uniformRooted` and `sum_wt_size_mul`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Nat

namespace TauCeti.PlaneTree

variable {α V : Type*}

/-! ### Sums over labelled plane trees -/

/-- The sum over labelled plane trees of a function of the induced rooted tree, weighted by a
product weight. A rooted tree is counted once for each order of the children. -/
private theorem tsum_labelling [Fintype V] (w : ℕ → ℝ≥0∞) (F : V × SimpleGraph V → ℝ≥0∞) :
    ∑' t : {t : PlaneTree Unit // t.size = Fintype.card V},
        (∑' ψ : TreeVertex t.val ≃ V, F (ψ default, t.val.graph.map ψ)) * t.val.weight w =
      ∑' x : {x : V × SimpleGraph V // x.2.IsTree}, F x.val *
        ∏ v, (x.val.2.childCount x.val.1 v)! * w (x.val.2.childCount x.val.1 v) := by
  -- A plane tree of another size has no labelling.
  have hsize (t : PlaneTree Unit) (ht : t ∉ {t : PlaneTree Unit | t.size = Fintype.card V}) :
      IsEmpty (TreeVertex t ≃ V) :=
    ⟨fun ψ ↦ ht (by simpa using Fintype.card_congr ψ)⟩
  have hsub : ∑' t : {t : PlaneTree Unit // t.size = Fintype.card V},
      (∑' ψ : TreeVertex t.val ≃ V, F (ψ default, t.val.graph.map ψ)) * t.val.weight w =
      ∑' t : PlaneTree Unit,
        (∑' ψ : TreeVertex t ≃ V, F (ψ default, t.graph.map ψ)) * t.weight w :=
    tsum_subtype_eq_of_support_subset (s := {t : PlaneTree Unit | t.size = Fintype.card V})
      (f := fun t ↦ (∑' ψ : TreeVertex t ≃ V, F (ψ default, t.graph.map ψ)) * t.weight w)
      fun t ht ↦ by
        by_contra h
        have := hsize t h
        simp at ht
  -- Group the labelled plane trees by the rooted tree that they induce.
  let Φ (y : Σ t : PlaneTree Unit, TreeVertex t ≃ V) : {x : V × SimpleGraph V // x.2.IsTree} :=
    ⟨(y.2 default, y.1.graph.map y.2),
      (SimpleGraph.Iso.map y.2 y.1.graph).isTree_iff.1 y.1.isTree_graph⟩
  simp_rw [hsub, ← ENNReal.tsum_mul_right]
  rw [← tsum_sigma' fun y : Σ t : PlaneTree Unit, TreeVertex t ≃ V ↦
    F (Φ y).val * y.1.weight w, ← tsum_fiberwise _ Φ]
  refine tsum_congr fun x ↦ ?_
  have hterm (y : Φ ⁻¹' {x}) : F (Φ y.val).val * y.val.1.weight w =
      F x.val * ∏ v, w (x.val.2.childCount x.val.1 v) := by
    obtain ⟨y, rfl⟩ := y
    rw [y.1.weight_eq_prod_childCount y.2]
  have hcard : Nat.card (Φ ⁻¹' {x}) = ∏ v, (x.val.2.childCount x.val.1 v)! := by
    rw [← x.property.natCard_planeTree_labelling x.val.1]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun y ↦ by
      simp [Φ, Subtype.ext_iff, Prod.ext_iff])
  have hfin : (Φ ⁻¹' {x}).Finite := Set.finite_coe_iff.1 <| Nat.finite_of_card_ne_zero <| by
    rw [hcard]
    exact Finset.prod_ne_zero_iff.2 fun v _ ↦ Nat.factorial_ne_zero _
  have hencard : (Φ ⁻¹' {x}).encard = (∏ v, (x.val.2.childCount x.val.1 v)! : ℕ) := by
    rw [← hfin.cast_ncard_eq, ← Nat.card_coe_set_eq, hcard]
  rw [tsum_congr hterm, ENNReal.tsum_set_const, hencard, ENat.toENNReal_coe,
    Finset.prod_mul_distrib, Nat.cast_prod]
  ac_rfl

/-- For `|V| = n`, the sum of `∏ v, (k v)! * w (k v)` over the rooted trees on `V`, where `k v` is
the number of children of `v`, is `n!` times the partition function `Z_n(w)` of plane trees. -/
theorem factorial_mul_partitionFunction [Fintype V] (w : ℕ → ℝ≥0∞) :
    (Fintype.card V)! * partitionFunction w (Fintype.card V) =
      ∑' x : {x : V × SimpleGraph V // x.2.IsTree},
        ∏ v, (x.val.2.childCount x.val.1 v)! * w (x.val.2.childCount x.val.1 v) := by
  classical
  have h := tsum_labelling (V := V) w fun _ ↦ 1
  simp only [one_mul] at h
  rw [← h, partitionFunction_def, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun t ↦ ?_
  have e : TreeVertex t.val ≃ V := Fintype.equivOfCardEq (by simp [t.property])
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_equiv e, card_treeVertex,
    t.property, nsmul_one]

/-- For `n ≥ 1` and the weights `1 / k!`, the partition function of plane trees with `n` vertices,
multiplied by `n!`, is `n ^ (n - 1)`. At `n = 0` the left side is `0` and the right side is
`1`. -/
theorem factorial_mul_partitionFunction_inv_factorial {n : ℕ} (hn : n ≠ 0) :
    n ! * partitionFunction (fun k ↦ (k ! : ℝ≥0∞)⁻¹) n = n ^ (n - 1) := by
  have : NeZero n := ⟨hn⟩
  have h := factorial_mul_partitionFunction (V := Fin n) fun k ↦ (k ! : ℝ≥0∞)⁻¹
  simp only [ENNReal.factorial_mul_inv_cancel, Finset.prod_const_one, Fintype.card_fin] at h
  rw [h, ENNReal.tsum_one, ENat.card_eq_coe_natCard, SimpleGraph.card_prod_isTree, Nat.card_fin]
  simp

/-! ### The law of a uniformly labelled tree -/

/-- The law of the rooted tree on the vertex type `V`, as a pair of a root and a graph, obtained by
labelling the vertices of the plane tree `t` by a uniform bijection to `V` and forgetting the order
of the children. It is the zero measure when `V` does not have as many elements as `t` has
vertices. -/
def labelledGraphLaw (V : Type*) [MeasurableSpace V] (t : PlaneTree α) :
    Measure (V × SimpleGraph V) :=
  letI : MeasurableSpace (TreeVertex t ≃ V) := ⊤
  (uniformOn Set.univ).map fun ψ : TreeVertex t ≃ V ↦ (ψ default, t.graph.map ψ)

variable [MeasurableSpace V]

/-- The defining formula of `TauCeti.PlaneTree.labelledGraphLaw`, for any discrete σ-algebra on the
labellings. -/
theorem labelledGraphLaw_def (t : PlaneTree α) [m : MeasurableSpace (TreeVertex t ≃ V)]
    [DiscreteMeasurableSpace (TreeVertex t ≃ V)] :
    labelledGraphLaw V t =
      (uniformOn Set.univ).map fun ψ : TreeVertex t ≃ V ↦ (ψ default, t.graph.map ψ) := by
  obtain rfl : m = ⊤ := top_unique fun s _ ↦ .of_discrete
  rfl

/-- The law is zero when `V` does not have as many elements as `t` has vertices, for instance when
`V` is infinite, since there is no labelling. -/
theorem labelledGraphLaw_of_size_ne {t : PlaneTree α} (ht : t.size ≠ Nat.card V) :
    labelledGraphLaw V t = 0 := by
  let : MeasurableSpace (TreeVertex t ≃ V) := ⊤
  have : IsEmpty (TreeVertex t ≃ V) := ⟨fun ψ ↦ ht (by simpa using Nat.card_congr ψ)⟩
  rw [labelledGraphLaw_def, Measure.eq_zero_of_isEmpty (uniformOn _), Measure.map_zero]

/-- The integral against the law of the uniformly labelled tree is the average over the
labellings. -/
theorem lintegral_labelledGraphLaw [Fintype V] [MeasurableSingletonClass V] {t : PlaneTree α}
    (ht : t.size = Fintype.card V) (g : V × SimpleGraph V → ℝ≥0∞) :
    ∫⁻ x, g x ∂labelledGraphLaw V t =
      (∑' ψ : TreeVertex t ≃ V, g (ψ default, t.graph.map ψ)) / (Fintype.card V)! := by
  classical
  let : MeasurableSpace (TreeVertex t ≃ V) := ⊤
  have e : TreeVertex t ≃ V := Fintype.equivOfCardEq (by simp [ht])
  have hmass (ψ : TreeVertex t ≃ V) :
      uniformOn (Set.univ : Set (TreeVertex t ≃ V)) {ψ} = ((Fintype.card V)! : ℝ≥0∞)⁻¹ := by
    rw [uniformOn_univ, Measure.count_singleton, Fintype.card_equiv e, card_treeVertex, ht, one_div]
  rw [labelledGraphLaw_def, lintegral_map .of_discrete .of_discrete, lintegral_fintype]
  simp only [hmass]
  rw [← Finset.sum_mul, tsum_fintype, div_eq_mul_inv]

/-- When `V` has as many elements as `t` has vertices, the law of the uniformly labelled tree is a
probability measure. -/
theorem isProbabilityMeasure_labelledGraphLaw {t : PlaneTree α} (ht : t.size = Nat.card V) :
    IsProbabilityMeasure (labelledGraphLaw V t) := by
  let : MeasurableSpace (TreeVertex t ≃ V) := ⊤
  have : Finite V := Nat.finite_of_card_ne_zero (ht ▸ t.size_pos.ne')
  have : Nonempty (TreeVertex t ≃ V) := Finite.card_eq.1 (by simpa using ht)
  rw [labelledGraphLaw_def]
  infer_instance

/-- The law of the uniformly labelled tree is either the zero measure or a probability measure. -/
instance isZeroOrProbabilityMeasure_labelledGraphLaw (t : PlaneTree α) :
    IsZeroOrProbabilityMeasure (labelledGraphLaw V t) := by
  by_cases ht : t.size = Nat.card V
  · have := isProbabilityMeasure_labelledGraphLaw ht
    infer_instance
  · rw [labelledGraphLaw_of_size_ne ht]
    infer_instance

/-- The integral of a function of the simply generated tree with `n = |V|` vertices, labelled
uniformly by `V`: every rooted tree on `V` has weight `∏ v, (k v)! * w (k v)`, where `k v` is the
number of children of `v`, up to the normalization `n! * Z_n(w)`. When `Z_n(w)` is `0` or `∞`, both
sides are `0`. -/
theorem lintegral_bind_labelledGraphLaw_simplyGeneratedLaw [Fintype V] [MeasurableSingletonClass V]
    (w : ℕ → ℝ≥0∞) (g : V × SimpleGraph V → ℝ≥0∞) :
    ∫⁻ x, g x ∂(simplyGeneratedLaw w (Fintype.card V)).bind (labelledGraphLaw V) =
      (∑' x : {x : V × SimpleGraph V // x.2.IsTree}, g x.val *
        ∏ v, (x.val.2.childCount x.val.1 v)! * w (x.val.2.childCount x.val.1 v)) /
          ((Fintype.card V)! * partitionFunction w (Fintype.card V)) := by
  rw [Measure.lintegral_bind measurable_from_top.aemeasurable (Measurable.of_discrete).aemeasurable,
    lintegral_simplyGeneratedLaw, ← tsum_labelling w g]
  have h (t : {t : PlaneTree Unit // t.size = Fintype.card V}) :
      (∫⁻ x, g x ∂labelledGraphLaw V t.val) * t.val.weight w =
        ((Fintype.card V)! : ℝ≥0∞)⁻¹ *
          ((∑' ψ : TreeVertex t.val ≃ V, g (ψ default, t.val.graph.map ψ)) * t.val.weight w) := by
    rw [lintegral_labelledGraphLaw t.property, ENNReal.div_eq_inv_mul, mul_assoc]
  have hinv : ((Fintype.card V)! * partitionFunction w (Fintype.card V))⁻¹ =
      ((Fintype.card V)! : ℝ≥0∞)⁻¹ * (partitionFunction w (Fintype.card V))⁻¹ :=
    ENNReal.mul_inv (.inl (by simp [Nat.factorial_ne_zero])) (.inl (ENNReal.natCast_ne_top _))
  rw [tsum_congr h, ENNReal.tsum_mul_left, div_eq_mul_inv, div_eq_mul_inv, hinv]
  ring

open Classical in
/-- **Uniformly labelled simply generated trees.** Label the vertices of the simply generated tree
with weights `w` and `n = |V|` vertices uniformly by `V`, and forget the order of the children. The
result is the tree `G` rooted at `r` with probability `∏ v, (k v)! * w (k v)` up to the
normalization `n! * Z_n(w)`, where `k v` is the number of children of `v`. A graph that is not a
tree has probability `0`, and when `Z_n(w)` is `0` or `∞` both sides are `0`. -/
theorem bind_labelledGraphLaw_simplyGeneratedLaw_singleton [Fintype V] [MeasurableSingletonClass V]
    (w : ℕ → ℝ≥0∞) (r : V) (G : SimpleGraph V) :
    (simplyGeneratedLaw w (Fintype.card V)).bind (labelledGraphLaw V) {(r, G)} =
      if G.IsTree then (∏ v, (G.childCount r v)! * w (G.childCount r v)) /
        ((Fintype.card V)! * partitionFunction w (Fintype.card V)) else 0 := by
  rw [← lintegral_indicator_one (MeasurableSet.singleton _),
    lintegral_bind_labelledGraphLaw_simplyGeneratedLaw]
  split_ifs with hG
  · rw [tsum_eq_single ⟨(r, G), hG⟩ fun x hx ↦ by
      rw [Set.indicator_of_notMem (fun h ↦ hx (Subtype.ext (Set.mem_singleton_iff.1 h))), zero_mul]]
    simp
  · rw [ENNReal.div_eq_zero_iff, tsum_eq_zero_iff]
    refine .inl fun x ↦ ?_
    have hx : x.val ≠ (r, G) := fun h ↦ hG (by simpa [h] using x.property)
    rw [Set.indicator_of_notMem (Set.mem_singleton_iff.not.2 hx), zero_mul]

/-- **The uniform rooted labelled tree** (Janson, Example 9.2). Label the vertices of the simply
generated tree with weights `1 / k!` and `|V|` vertices uniformly by `V`, and forget the order of
the children. The result is uniform on the rooted trees on `V`. When `V` is empty, both sides are
`0`. -/
theorem bind_labelledGraphLaw_simplyGeneratedLaw_inv_factorial [Fintype V]
    [MeasurableSingletonClass V] :
    (simplyGeneratedLaw (fun k ↦ (k ! : ℝ≥0∞)⁻¹) (Fintype.card V)).bind (labelledGraphLaw V) =
      uniformOn {x : V × SimpleGraph V | x.2.IsTree} := by
  classical
  refine Measure.ext_of_singleton fun ⟨r, G⟩ ↦ ?_
  rw [bind_labelledGraphLaw_simplyGeneratedLaw_singleton, factorial_mul_partitionFunction]
  have hS : {x : V × SimpleGraph V | x.2.IsTree}.Finite := Set.toFinite _
  have hcard : Nat.card {x : V × SimpleGraph V // x.2.IsTree} = hS.toFinset.card :=
    Nat.subtype_card hS.toFinset fun _ ↦ hS.mem_toFinset
  rw [← hS.coe_toFinset, Finset.uniformOn_coe_finset_apply_singleton]
  simp only [ENNReal.factorial_mul_inv_cancel, Finset.prod_const_one, ENNReal.tsum_one, one_div,
    hS.mem_toFinset, Set.mem_ofPred_eq, ENat.card_eq_coe_natCard, ENat.toENNReal_coe, hcard]

/-- For the weights `1 / k!` and `n = |V|`, every rooted tree on `V` has probability
`1 / n ^ (n - 1)`. -/
theorem bind_labelledGraphLaw_simplyGeneratedLaw_inv_factorial_singleton [Fintype V]
    [MeasurableSingletonClass V] (r : V) {G : SimpleGraph V} (hG : G.IsTree) :
    (simplyGeneratedLaw (fun k ↦ (k ! : ℝ≥0∞)⁻¹) (Fintype.card V)).bind (labelledGraphLaw V)
      {(r, G)} = ((Fintype.card V : ℝ≥0∞) ^ (Fintype.card V - 1))⁻¹ := by
  have : Nonempty V := ⟨r⟩
  rw [bind_labelledGraphLaw_simplyGeneratedLaw_singleton, ite_eq_left hG,
    factorial_mul_partitionFunction_inv_factorial Fintype.card_ne_zero]
  simp only [ENNReal.factorial_mul_inv_cancel, Finset.prod_const_one, one_div]

end TauCeti.PlaneTree
