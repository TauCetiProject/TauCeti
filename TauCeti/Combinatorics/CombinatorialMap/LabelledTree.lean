/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.PlaneTree
public import TauCeti.Combinatorics.Tree.Plane.Labelling.Basic

/-!
# Labelled tree maps

A *labelled tree map* is a tree map with a root dart and an integer label on each dart, such that
the label of a dart only depends on the vertex at which it starts, the labels at the two ends of an
edge differ by at most `1`, and the root has label `0`
(`TauCeti.CombinatorialMap.IsLabelledTreeMap`).

If `ℓ` is a labelling of a plane tree `t` with `n ≠ 0` edges, then the darts of the contour map of
`t`, labelled by `t.contourLabel ℓ`, form a labelled tree map rooted at the dart `0`. Conversely,
every rooted labelled tree map is obtained in this way from exactly one labelled tree, for exactly
one numbering of its darts that gives the root the number `0`.

## Main definitions

* `TauCeti.CombinatorialMap.IsLabelledTreeMap`: labelled tree maps.

## Main statements

In these statements, the maps have `n ≠ 0` edges.

* `TauCeti.PlaneTree.IsContourMap.isLabelledTreeMap`: the contour map of a labelled tree is a
  labelled tree map.
* `TauCeti.PlaneTree.IsContourMap.existsUnique_isLabelling`: labels that make a contour map, rooted
  at the dart `0`, a labelled tree map come from exactly one labelling of the plane tree.
* `TauCeti.CombinatorialMap.IsLabelledTreeMap.existsUnique_labelledTree`: a rooted labelled tree map
  is the contour map of exactly one labelled tree, for exactly one numbering of its darts that gives
  the root the number `0`.

## References

* J.-F. Le Gall and G. Miermont, *Scaling limits of random trees and planar maps*, Clay
  Mathematics Proceedings 15 (2012), arXiv:1101.4856v2, §5.4.2, p. 31, for the labels of the corners
  of a labelled tree.
-/

open Equiv

public section

namespace TauCeti

namespace CombinatorialMap

variable {D : Type*} [Finite D]

/-- A *labelled tree map*, rooted at the dart `r`: the map `T` is a tree, and the integer labels
`ℓ d` of its darts are constant around each vertex, differ by at most `1` between the two darts of
an edge, and vanish at the root. The label of a dart is that of the vertex at which it starts. -/
@[mk_iff]
structure IsLabelledTreeMap (T : CombinatorialMap D) (ℓ : D → ℤ) (r : D) : Prop where
  /-- The map is a tree. -/
  isTree : T.IsTree
  /-- The label is constant around each vertex. -/
  apply_σ : ∀ d, ℓ (T.σ d) = ℓ d
  /-- The labels at the two ends of an edge differ by at most `1`. -/
  abs_apply_α_sub_le_one : ∀ d, |ℓ (T.α d) - ℓ d| ≤ 1
  /-- The root has label `0`. -/
  apply_root : ℓ r = 0

namespace IsLabelledTreeMap

variable {T : CombinatorialMap D} {ℓ : D → ℤ} {r : D}

/-- Two darts that start at the same vertex have the same label. -/
theorem apply_eq_of_vertexOf_eq (h : T.IsLabelledTreeMap ℓ r) {d d' : D}
    (hd : T.vertexOf d = T.vertexOf d') : ℓ d = ℓ d' :=
  (T.vertexOf_eq_vertexOf_iff.1 hd).apply_eq_of_apply_eq h.apply_σ

/-- The labels of two consecutive darts of the face differ by at most `1`. -/
theorem abs_apply_facePerm_sub_le_one (h : T.IsLabelledTreeMap ℓ r) (d : D) :
    |ℓ (T.facePerm d) - ℓ d| ≤ 1 := by
  rw [T.label_facePerm ℓ h.apply_σ]
  exact h.abs_apply_α_sub_le_one d

end IsLabelledTreeMap

/-- Transport along a bijection `e` of the darts, applied to the map, the labels and the root,
preserves labelled tree maps. -/
@[simp]
theorem isLabelledTreeMap_transport_iff {D' : Type*} [Finite D'] (T : CombinatorialMap D)
    (e : D ≃ D') {ℓ : D' → ℤ} {r : D'} :
    (T.transport e).IsLabelledTreeMap ℓ r ↔ T.IsLabelledTreeMap (ℓ ∘ e) (e.symm r) := by
  simp [isLabelledTreeMap_iff, e.symm.surjective.forall]

end CombinatorialMap

namespace PlaneTree.IsContourMap

open CombinatorialMap

variable {α : Type*} {n : ℕ} [NeZero n] {t : PlaneTree α} {T : CombinatorialMap (Fin (2 * n))}

/-- **The contour map of a labelled tree is a labelled tree map.** Let `ℓ` be a labelling of a plane
tree with `n ≠ 0` edges. The contour map of the tree, where the dart `i` carries the label
`t.contourLabel ℓ i` of the address at which it starts, is a labelled tree map rooted at the dart
`0`. -/
theorem isLabelledTreeMap (h : t.IsContourMap T) {ℓ : List ℕ → ℤ} (hℓ : t.IsLabelling ℓ) :
    T.IsLabelledTreeMap (fun i ↦ t.contourLabel ℓ i) 0 where
  isTree := h.isTree (NeZero.ne n)
  apply_σ i := by simp only [contourLabel_def, h.contourAddr_σ]
  abs_apply_α_sub_le_one i := by
    simpa only [contourLabel_def, h.contourAddr_α] using hℓ.abs_contourLabel_add_one_sub_le_one i
  apply_root := by simp [hℓ.apply_nil]

/-- **Labels on a contour map.** Let `T` be the contour map of a plane tree `t` with `n ≠ 0` edges.
If labels on the darts make `T`, rooted at the dart `0`, a labelled tree map, then they are the
labels `t.contourLabel ℓ` for exactly one labelling `ℓ` of `t`. -/
theorem existsUnique_isLabelling (h : t.IsContourMap T) {L : Fin (2 * n) → ℤ}
    (hL : T.IsLabelledTreeMap L 0) :
    ∃! ℓ : List ℕ → ℤ, t.IsLabelling ℓ ∧ ∀ i : Fin (2 * n), L i = t.contourLabel ℓ i := by
  have hsize := h.size_eq
  -- The label of an address is the label of any dart that starts there.
  have hfact : L.FactorsThrough fun i : Fin (2 * n) ↦ t.contourAddr i := fun i j hij ↦
    hL.apply_eq_of_vertexOf_eq (h.vertexOf_eq_vertexOf_iff.2 hij)
  let ℓ : List ℕ → ℤ := Function.extend (fun i : Fin (2 * n) ↦ t.contourAddr i) L 0
  have hℓ (i : Fin (2 * n)) : t.contourLabel ℓ i = L i := by
    rw [contourLabel_def]
    exact hfact.extend_apply 0 i
  have hoff (u : List ℕ) (hu : u ∉ t.vertices) : ℓ u = 0 :=
    Function.extend_apply' _ _ _ fun ⟨i, hi⟩ ↦ hu (hi ▸ contourAddr_mem_vertices t i)
  have h₀ : ℓ [] = 0 := by simpa [hL.apply_root] using hℓ 0
  have hlab : t.IsLabelling ℓ := by
    refine isLabelling_iff_contourLabel.2 ⟨h₀, fun i hi ↦ ?_, hoff⟩
    lift i to Fin (2 * n) using by omega
    have hnext : t.contourLabel ℓ (i + 1) = L (T.facePerm i) := by
      rw [← hℓ, contourLabel_def, contourLabel_def, h.facePerm_eq, contourAddr_finRotate hsize]
    rw [hnext, hℓ]
    exact hL.abs_apply_facePerm_sub_le_one i
  refine ⟨ℓ, ⟨hlab, fun i ↦ (hℓ i).symm⟩, fun ℓ' ⟨hℓ', hL'⟩ ↦ ?_⟩
  refine (hℓ'.forall_contourLabel_eq_iff hlab).1 fun i hi ↦ ?_
  lift i to Fin (2 * n) using by omega
  rw [hℓ, hL']

end PlaneTree.IsContourMap

/-- **A rooted labelled tree map is a labelled tree.** Let `T` be a labelled tree map with `n ≠ 0`
edges, labels `ℓ` and root `r`. There are exactly one numbering of the darts by `Fin (2 * n)` and
one labelled tree with `n` edges such that `r` has the number `0`, the numbered map is the contour
map of the plane tree, and the label of each dart is that of the address at which it starts. -/
theorem CombinatorialMap.IsLabelledTreeMap.existsUnique_labelledTree {D : Type*} [Finite D]
    {n : ℕ} [NeZero n] {T : CombinatorialMap D} {ℓ : D → ℤ} {r : D} (h : T.IsLabelledTreeMap ℓ r)
    (hn : T.edgeCount = n) :
    ∃! p : (D ≃ Fin (2 * n)) × LabelledTree n, p.1 r = 0 ∧
      p.2.val.1.IsContourMap (T.transport p.1) ∧
        ∀ d, ℓ d = p.2.val.1.contourLabel p.2.val.2 (p.1 d) := by
  obtain ⟨⟨e, t⟩, ⟨her, ht⟩, huniq⟩ := h.isTree.existsUnique_isContourMap_transport hn r
  have hr : e.symm 0 = r := e.symm_apply_eq.2 her.symm
  have hL : (T.transport e).IsLabelledTreeMap (ℓ ∘ e.symm) 0 := by
    simpa [Function.comp_assoc, hr] using h
  obtain ⟨m, ⟨hm, hLm⟩, hmuniq⟩ := ht.existsUnique_isLabelling hL
  -- The anonymous constructors and patterns below unfold the `@[expose]` definition
  -- `LabelledTree n` to its subtype, as recorded by `labelledTree_def`.
  refine ⟨(e, ⟨(t, m), ht.size_eq, hm⟩), ⟨her, ht, fun d ↦ by simpa using hLm (e d)⟩, ?_⟩
  rintro ⟨e', ⟨⟨t', m'⟩, hsize', hm'⟩⟩ ⟨her', ht', hL'⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (huniq (e', t') ⟨her', ht'⟩)
  obtain rfl := hmuniq m' ⟨hm', fun i ↦ by simpa using hL' (e'.symm i)⟩
  rfl

end TauCeti
