/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.Graph.Basic
public import TauCeti.Combinatorics.Tree.Plane.Weight
import Mathlib.Data.Fintype.Perm
import TauCeti.Combinatorics.Tree.Plane.LocallyFinite
import TauCeti.Dynamics.ForwardOrbit

/-!
# Labelled plane trees over a rooted labelled tree

Label the vertices of a plane tree `t` by the elements of a type `V`, through a bijection
`φ : TreeVertex t ≃ V`. Forgetting the order of the children leaves a rooted tree on the vertex
type `V`: its root is the label of the root of `t`, and its graph is that of `t`, relabelled. A
labelled plane tree over a rooted tree on `V` amounts to an order on the children of every vertex.
So a rooted tree on a finite type `V`, in which the vertex `v` has `k v` children, comes from
exactly `∏ v, (k v)!` labelled plane trees. This count compares random plane trees with random
rooted labelled trees: it cancels the weights `∏ v, 1 / (k v)!`.

## Main results

* `TauCeti.IsArborescence.natCard_planeTree_labelling`: the number of labelled plane trees over a
  rooted tree given by its parent map.
* `SimpleGraph.IsTree.natCard_planeTree_labelling`: the number of labelled plane trees over a rooted
  tree given by its graph.
* `TauCeti.PlaneTree.weight_eq_prod_childCount`: a product weight of a plane tree is a product over
  the vertices of any rooted labelled tree that it induces.

## References

* S. Janson, *Simply generated trees, conditioned Galton–Watson trees, random allocations and
  condensation*, arXiv:1112.0510v1 (2011), Example 9.2, pp. 26–27.
* I. Kortchemski, *random-trees-lean* v1.0.1: an earlier Lean formalization of the count, as the
  statement that the labelled plane trees over a rooted tree have total weight `1` for the weights
  `1 / k!`, in the modules `BGW.Combinatorics.PoissonCayleyAuxFibre` and
  `BGW.Combinatorics.PoissonCayleyAuxBorel` (theorems `fibre_sum_le_one` and `fibre_sum_eq_one`).
  The proof there gets one inequality from the orders of the children and the other from Cayley's
  formula; the one here is a bijection.
-/

public section

open scoped ENNReal Nat

namespace TauCeti.PlaneTree

variable {α V : Type*} {r : V} {p : V → V}

/-! ### The order of the children -/

/-- The children of `v` in the rooted tree with root `r` and parent map `p`. -/
private abbrev Child (r : V) (p : V → V) (v : V) : Type _ := {u : V // u ≠ r ∧ p u = v}

/-- An order on the children of every vertex, as a numbering from `0`. -/
private abbrev ChildOrder (r : V) (p : V → V) : Type _ :=
  ∀ v, Fin (Nat.card (Child r p v)) ≃ Child r p v

/-- The order of the children read from a labelled plane tree. -/
private noncomputable def childOrder {t : PlaneTree α} (φ : TreeVertex t ≃ V) (hr : φ default = r)
    (hp : φ.conj t.parent = p) : ChildOrder r p := fun v ↦
  let e := (t.childEquiv (φ.symm v)).trans <| φ.subtypeEquiv
      (q := fun u ↦ u ≠ r ∧ p u = v) fun w ↦ by
    subst hr hp
    simp [Equiv.eq_symm_apply, φ.injective.eq_iff]
  (finCongr ((Nat.card_congr e).symm.trans (Nat.card_fin _))).trans e

/-- The child of `u` numbered `j` is the vertex at `u ++ [j + 1]`. -/
private theorem val_childOrder {t : PlaneTree α} (φ : TreeVertex t ≃ V) (hr : φ default = r)
    (hp : φ.conj t.parent = p) {u w : TreeVertex t} (j : Fin (Nat.card (Child r p (φ u))))
    (hw : w.val = u.val ++ [j.val + 1]) : (childOrder φ hr hp (φ u) j).val = φ w := by
  simp only [childOrder, Equiv.trans_apply, Equiv.subtypeEquiv_apply]
  congr 1
  apply Subtype.ext
  simp [hw]

/-- A labelling preserves the numbers of children. -/
private theorem degreeAt_eq_natCard_child {t : PlaneTree α} (φ : TreeVertex t ≃ V)
    (hr : φ default = r) (hp : φ.conj t.parent = p) (u : TreeVertex t) :
    t.degreeAt u.val = Nat.card (Child r p (φ u)) := by
  rw [← t.natCard_parent_eq]
  refine Nat.card_congr (φ.subtypeEquiv fun w ↦ ?_)
  subst hr hp
  simp [φ.injective.eq_iff]

/-! ### The labelled plane tree of an order of the children -/

/-- The label at the address `u`, found by going down from the root `r` and taking at each step the
child with the number given by the address. -/
private noncomputable def descend (r : V) (o : ChildOrder r p) (u : List ℕ) : V :=
  u.foldl (fun v j ↦ if h : j - 1 < Nat.card (Child r p v) then (o v ⟨j - 1, h⟩).val else v) r

/-- The number of children of the vertex with address `u`. -/
private noncomputable def descendDegree (r : V) (o : ChildOrder r p) (u : List ℕ) : ℕ :=
  Nat.card (Child r p (descend r o u))

private theorem descend_nil {o : ChildOrder r p} : descend r o [] = r := by
  rw [descend, List.foldl_nil]

private theorem descend_append_succ {o : ChildOrder r p} {u : List ℕ} {j : ℕ}
    (h : j < Nat.card (Child r p (descend r o u))) :
    descend r o (u ++ [j + 1]) = (o (descend r o u) ⟨j, h⟩).val := by
  rw [descend, List.foldl_append, List.foldl_cons, List.foldl_nil, ← descend]
  simp only [Nat.add_sub_cancel, h, dite_true]

private theorem isAddress_descendDegree_append {o : ChildOrder r p} {u : List ℕ} {j : ℕ} :
    IsAddress (descendDegree r o) (u ++ [j]) ↔ IsAddress (descendDegree r o) u ∧
      ∃ i < Nat.card (Child r p (descend r o u)), j = i + 1 := by
  rw [isAddress_append_singleton, descendDegree]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ⟨j - 1, by omega, by omega⟩, ?_⟩
  rintro ⟨i, hi, rfl⟩
  omega

private theorem descend_append_spec {o : ChildOrder r p} {u : List ℕ} {j : ℕ}
    (h : IsAddress (descendDegree r o) (u ++ [j])) :
    descend r o (u ++ [j]) ≠ r ∧ p (descend r o (u ++ [j])) = descend r o u := by
  obtain ⟨-, i, hi, rfl⟩ := isAddress_descendDegree_append.1 h
  rw [descend_append_succ hi]
  exact (o _ _).property

/-- Distinct addresses carry distinct labels. -/
private theorem injOn_descend {o : ChildOrder r p} :
    Set.InjOn (descend r o) {u | IsAddress (descendDegree r o) u} := by
  intro u hu w hw h
  induction u using List.reverseRecOn generalizing w with
  | nil =>
    rcases List.eq_nil_or_concat' w with rfl | ⟨w, k, rfl⟩
    · rfl
    · exact absurd h.symm (descend_append_spec hw).1
  | append_singleton u j ih =>
    rcases List.eq_nil_or_concat' w with rfl | ⟨w, k, rfl⟩
    · exact absurd h (descend_append_spec hu).1
    · obtain ⟨hu', j, hj, rfl⟩ := isAddress_descendDegree_append.1 hu
      obtain ⟨hw', k, hk, rfl⟩ := isAddress_descendDegree_append.1 hw
      obtain rfl := ih hu' hw' (by rw [← (descend_append_spec hu).2, h, (descend_append_spec hw).2])
      rw [descend_append_succ hj, descend_append_succ hk, Subtype.val_inj,
        (o _).injective.eq_iff, Fin.mk.injEq] at h
      rw [h]

/-- Every vertex is the label of an address. -/
private theorem exists_isAddress_descend_eq (o : ChildOrder r p) (h : IsArborescence r p) (v : V) :
    ∃ u, IsAddress (descendDegree r o) u ∧ descend r o u = v := by
  obtain ⟨d, hd⟩ := Function.exists_height_of_forall_exists_iterate_eq h.exists_iterate_eq
  induction hv : d v using Nat.strong_induction_on generalizing v with
  | ind n ih =>
    by_cases hr : v = r
    · exact ⟨[], isAddress_nil _, descend_nil.trans hr.symm⟩
    · obtain ⟨u, hu, hpu⟩ := ih (d (p v)) (hv ▸ hd v hr) (p v) rfl
      let j := (o (descend r o u)).symm ⟨v, hr, hpu.symm⟩
      exact ⟨u ++ [j.val + 1], isAddress_descendDegree_append.2 ⟨hu, j, j.is_lt, rfl⟩,
        by simp [descend_append_succ j.is_lt, j]⟩

/-- A labelled plane tree is recovered from its order of the children: the labels. -/
private theorem apply_eq_descend {t : PlaneTree α} (φ : TreeVertex t ≃ V) (hr : φ default = r)
    (hp : φ.conj t.parent = p) (u : List ℕ) (hu : u ∈ t.vertices) :
    φ ⟨u, hu⟩ = descend r (childOrder φ hr hp) u := by
  induction u using List.reverseRecOn with
  | nil =>
    rw [descend_nil, ← hr]
    exact congrArg φ (Subtype.ext (TreeVertex.val_default t).symm)
  | append_singleton u j ih =>
    have hu' := mem_vertices_of_append_mem hu
    obtain ⟨hj, hj'⟩ := append_singleton_mem_vertices_iff.1 hu
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hj
    rw [degreeAt_eq_natCard_child φ hr hp ⟨u, hu'⟩] at hj'
    rw [← val_childOrder φ hr hp (u := ⟨u, hu'⟩) ⟨j, hj'⟩ rfl]
    have key := ih hu'
    rw [descend_append_succ (by rw [← key]; exact hj')]
    congr!

/-- A labelled plane tree is recovered from its order of the children: the tree. -/
private theorem toLocallyFinite_eq_prune {t : PlaneTree α} (φ : TreeVertex t ≃ V)
    (hr : φ default = r) (hp : φ.conj t.parent = p) :
    t.toLocallyFinite = prune (descendDegree r (childOrder φ hr hp)) := by
  have hdeg (u : List ℕ) (hu : u ∈ t.vertices) :
      descendDegree r (childOrder φ hr hp) u = t.degreeAt u := by
    rw [descendDegree, ← apply_eq_descend φ hr hp u hu, ← degreeAt_eq_natCard_child φ hr hp]
  have hmem (u : List ℕ) : IsAddress (descendDegree r (childOrder φ hr hp)) u ↔ u ∈ t.vertices := by
    induction u using List.reverseRecOn with
    | nil => simp [t.nil_mem_vertices]
    | append_singleton u j ih =>
      rw [isAddress_append_singleton, ih, append_singleton_mem_vertices_iff]
      constructor
      · rintro ⟨hu, h⟩
        rwa [hdeg u hu] at h
      · intro h
        have hu := mem_vertices_of_append_mem (append_singleton_mem_vertices_iff.2 h)
        exact ⟨hu, by rwa [hdeg u hu]⟩
  refine Subtype.ext (funext fun u ↦ ?_)
  rw [val_prune_apply, val_toLocallyFinite]
  split_ifs with hu
  · exact (hdeg u ((hmem u).1 hu)).symm
  · exact degreeAt_eq_zero_of_notMem fun h ↦ hu ((hmem u).2 h)

/-- Every order of the children comes from a labelled plane tree. -/
private theorem exists_labelling [Finite V] (h : IsArborescence r p)
    (o : ChildOrder r p) :
    ∃ (t : PlaneTree Unit) (φ : TreeVertex t ≃ V) (hr : φ default = r)
      (hp : φ.conj t.parent = p), childOrder φ hr hp = o := by
  have hfin : (prune (descendDegree r o)).IsFinite := by
    rw [LocallyFiniteTree.isFinite_iff]
    simp only [LocallyFiniteTree.isVertex_iff, isAddress_prune]
    exact Set.Finite.of_finite_image (Set.toFinite _) injOn_descend
  obtain ⟨t, ht⟩ := PlaneTree.range_toLocallyFinite.ge hfin
  have hmem (u : List ℕ) : u ∈ t.vertices ↔ IsAddress (descendDegree r o) u := by
    rw [← isVertex_toLocallyFinite, ht, LocallyFiniteTree.isVertex_iff, isAddress_prune]
  let φ : TreeVertex t ≃ V := .ofBijective (fun u ↦ descend r o u.val) <| by
    refine ⟨fun u w huw ↦ Subtype.ext <|
      injOn_descend ((hmem _).1 u.property) ((hmem _).1 w.property) huw, fun v ↦ ?_⟩
    obtain ⟨u, hu, huv⟩ := exists_isAddress_descend_eq o h v
    exact ⟨⟨u, (hmem u).2 hu⟩, huv⟩
  have hφ (u : TreeVertex t) : φ u = descend r o u.val := Equiv.ofBijective_apply _ _ u
  have hr : φ default = r := by rw [hφ, TreeVertex.val_default, descend_nil]
  have hp : φ.conj t.parent = p := by
    funext v
    obtain ⟨u, rfl⟩ := φ.surjective v
    rw [Equiv.conj_apply, φ.symm_apply_apply, hφ, hφ]
    obtain ⟨u, hu⟩ := u
    rcases List.eq_nil_or_concat' u with rfl | ⟨u, j, rfl⟩
    · simp [descend_nil, h.apply_root]
    · simpa using (descend_append_spec ((hmem _).1 hu)).2.symm
  refine ⟨t, φ, hr, hp, funext fun v ↦ Equiv.ext fun j ↦ Subtype.ext ?_⟩
  obtain ⟨u, rfl⟩ := φ.surjective v
  have hw : u.val ++ [j.val + 1] ∈ t.vertices := by
    rw [append_singleton_mem_vertices_iff, degreeAt_eq_natCard_child φ hr hp]
    omega
  rw [val_childOrder φ hr hp (w := ⟨_, hw⟩) j rfl]
  have hj : j.val < Nat.card (Child r p (descend r o u.val)) := hφ u ▸ j.is_lt
  rw [hφ, descend_append_succ hj]
  congr!

/-! ### The number of labelled plane trees -/

/-- **Labelled plane trees over a rooted tree.** A rooted tree on a finite type `V`, given by its
root `r` and its parent map `p`, comes from `∏ v, (k v)!` labelled plane trees, where `k v` is the
number of children of `v`. -/
theorem _root_.TauCeti.IsArborescence.natCard_planeTree_labelling [Fintype V]
    (h : IsArborescence r p) :
    Nat.card {x : Σ t : PlaneTree Unit, TreeVertex t ≃ V //
        x.2 default = r ∧ x.2.conj x.1.parent = p} =
      ∏ v, (Nat.card {u : V // u ≠ r ∧ p u = v})! := by
  have key : Function.Bijective fun x : {x : Σ t : PlaneTree Unit, TreeVertex t ≃ V //
      x.2 default = r ∧ x.2.conj x.1.parent = p} ↦
        childOrder x.val.2 x.property.1 x.property.2 := by
    refine ⟨?_, fun o ↦ ?_⟩
    · rintro ⟨⟨t, φ⟩, hr, hp⟩ ⟨⟨t', φ'⟩, hr', hp'⟩ ho
      dsimp only at ho
      obtain rfl : t = t' := toLocallyFinite_injective <| by
        rw [toLocallyFinite_eq_prune φ hr hp, toLocallyFinite_eq_prune φ' hr' hp', ho]
      obtain rfl : φ = φ' := Equiv.ext fun u ↦ by
        rw [apply_eq_descend φ hr hp u.val u.property, apply_eq_descend φ' hr' hp' u.val u.property,
          ho]
      rfl
    · obtain ⟨t, φ, hr, hp, ho⟩ := exists_labelling h o
      exact ⟨⟨⟨t, φ⟩, hr, hp⟩, ho⟩
  classical
  rw [Nat.card_congr (.ofBijective _ key), Nat.card_pi]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  have := Fintype.ofFinite (Child r p v)
  rw [Nat.card_eq_fintype_card, Fintype.card_equiv (Finite.equivFin _).symm, Fintype.card_fin]

/-- The graph of a labelled plane tree, given by the relabelled parent map. -/
theorem map_graph (t : PlaneTree α) (φ : TreeVertex t ≃ V) :
    t.graph.map φ = parentGraph (φ default) (φ.conj t.parent) := by
  rw [graph_def, map_parentGraph]

/-- **Labelled plane trees over a rooted tree.** A tree `G` on a finite type `V`, rooted at `r`,
comes from `∏ v, (k v)!` labelled plane trees, where `k v` is the number of children of `v`. -/
theorem _root_.SimpleGraph.IsTree.natCard_planeTree_labelling [Fintype V] {G : SimpleGraph V}
    (hG : G.IsTree) (r : V) :
    Nat.card {x : Σ t : PlaneTree Unit, TreeVertex t ≃ V //
        x.2 default = r ∧ x.1.graph.map x.2 = G} = ∏ v, (G.childCount r v)! := by
  obtain ⟨p, ⟨hp, rfl⟩, -⟩ := hG.existsUnique_isArborescence r
  simp_rw [hp.childCount_parentGraph]
  rw [← hp.natCard_planeTree_labelling]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ and_congr_right fun hr ↦ ?_)
  rw [map_graph, hr]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  exact (hp.eq_of_parentGraph_le (by simp [← hr, x.1.isArborescence_parent.apply_root])
    h.ge).symm

/-- A product weight of a plane tree is the product of the weights of the numbers of children in the
rooted tree given by any labelling of its vertices. -/
theorem weight_eq_prod_childCount [Fintype V] (t : PlaneTree α) (φ : TreeVertex t ≃ V)
    (w : ℕ → ℝ≥0∞) : t.weight w = ∏ v, w ((t.graph.map φ).childCount (φ default) v) := by
  rw [weight_eq_prod_degreeAt, ← φ.prod_comp]
  simp

end TauCeti.PlaneTree
