/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.ContourMap
public import TauCeti.Combinatorics.CombinatorialMap.Mobile
public import TauCeti.Combinatorics.CombinatorialMap.SuccessorClosure.Closure
public import TauCeti.Combinatorics.Tree.Plane.JansonStefansson
import TauCeti.Combinatorics.CombinatorialMap.SuccessorClosure.Distance
import TauCeti.Combinatorics.CombinatorialMap.SuccessorClosure.Face
import TauCeti.Combinatorics.CombinatorialMap.SuccessorClosure.Vertex
import TauCeti.Dynamics.PeriodicPts.Basic
import TauCeti.GroupTheory.Perm.Cycle.PeriodicOrbit

/-!
# The closure of a labelled mobile

Let `T` be a combinatorial map on finitely many darts whose vertices are coloured white and black,
so that every edge joins a white vertex to a black one. Let the white vertices have integer labels,
and suppose that the labels of the white neighbours of a black vertex, in the order of the rotation,
go down by at most `1` from one neighbour to the next. This is the unit-drop condition
`TauCeti.CombinatorialMap.IsUnitDrop` for the white corners
(`TauCeti.CombinatorialMap.isUnitDrop_setOf_color_iff`). The closed map
`TauCeti.CombinatorialMap.closureMap` of `T`, with the white corners active, joins every white
corner to its successor, or to an extra vertex in its face when it has none. This file proves that
the faces of the closed map are the black vertices of `T`, and that a black vertex of degree `k`
gives a face of degree `2 k`. The closed map has as many edges as `T` and the same Euler
characteristic.

If `T` is a labelled mobile (`TauCeti.CombinatorialMap.IsMobileMap`), then it is a tree and the
closed map is a planar bipartite map. Its vertices are the white vertices of the mobile and one
extra vertex `v*`. This is the construction of Bouttier–Di Francesco–Guitter. As for the closure of
a labelled map with all corners active, the statements on faces do not need that `T` is a tree, and
hold for maps of any genus.

The face of a black vertex `v` is found as follows. Let `b` be a dart that starts at `v`, so that
`α b` is a white corner. The arriving end `(α b, false)` of the arc of this corner lies in the face
of `v`, and the next arriving end on the boundary of this face is that of the previous white
neighbour `α (σ⁻¹ b)` of `v`. In particular, if the mobile is rooted at the white dart `r`, then the
first black child of the root, which is the vertex of `α r`, gives the face of `(r, false)`.

## Main definitions

* `TauCeti.CombinatorialMap.bdgFaceEquiv`: the faces of the closed map are the black vertices of
  `T`.

## Main statements

* `TauCeti.CombinatorialMap.faceOf_closureMap_false_eq_iff_of_color`,
  `TauCeti.CombinatorialMap.faceDegree_closureMap_false_of_color`,
  `TauCeti.CombinatorialMap.faceDegree_out_bdgFaceEquiv`: the faces of the closed map and their
  degrees.
* `TauCeti.CombinatorialMap.eulerChar_closureMap_of_color`,
  `TauCeti.CombinatorialMap.isPlanar_closureMap_iff_of_color`: the closed map has the Euler
  characteristic of `T`, and it is planar iff `T` is.
* `TauCeti.CombinatorialMap.IsMobileMap.isPlanar_closureMap`,
  `TauCeti.CombinatorialMap.IsMobileMap.isBipartite_closureMap`: the closed map of a labelled mobile
  is planar and bipartite.
* `TauCeti.CombinatorialMap.IsMobileMap.vertexCount_closureMap`,
  `TauCeti.CombinatorialMap.IsMobileMap.edgeCount_closureMap`,
  `TauCeti.CombinatorialMap.IsMobileMap.faceCount_closureMap`: it has one vertex more than the
  mobile has white vertices, as many edges as the mobile, and as many faces as the mobile has black
  vertices.
* `TauCeti.CombinatorialMap.IsMobileMap.faceDegree_closureMap_root_of_isContourMap`: the degree of
  the face of `(r, false)`, for the root `r`, in terms of the Janson–Stefánsson tree.

## References

* J. Bouttier, P. Di Francesco and E. Guitter, *Planar maps as labeled mobiles*, Electron. J.
  Combin. 11 (2004), R69, §§2.1–2.3.
* J.-F. Marckert and G. Miermont, *Invariance principles for random bipartite planar maps*,
  Ann. Probab. 35 (2007), 1642–1705, Proposition 6, p. 17 of arXiv:math/0504110v3.
* C. Marzouk, *On scaling limits of planar maps with stable face-degrees*, ALEA Lat. Am. J.
  Probab. Math. Stat. 15 (2018), 1089–1122, property (iii), p. 8 of arXiv:1803.07899v1, for the
  root face and the tree of Janson and Stefánsson.
-/

open Equiv Function Set

public section

namespace TauCeti

namespace CombinatorialMap

variable {D : Type*} [Finite D] {T : CombinatorialMap D} {c : D → Bool} {ℓ : D → ℤ}

/-! ### Maps with coloured vertices -/

section Color

variable (h : Bijective (T.closureRotation ℓ {d | c d = true})) (hσ : ∀ d, c (T.σ d) = c d)
  (hα : ∀ d, c (T.α d) ≠ c d)

include hσ hα

omit [Finite D] in
/-- The dart `α (σ⁻¹ (α d))` is white iff `d` is. -/
private theorem color_α_mul_σ_inv_mul_α (d : D) :
    (T.α * T.σ⁻¹ * T.α) d ∈ {d | c d = true} ↔ d ∈ {d | c d = true} := by
  have h₁ := hα (T.σ.symm (T.α d))
  have h₂ := hσ (T.σ.symm (T.α d))
  have h₃ := hα d
  rw [apply_symm_apply] at h₂
  simp only [Perm.mul_apply, Perm.inv_def, mem_ofPred_eq]
  grind

omit [Finite D] in
/-- The next white corner after `α (σ⁻¹ (α d))` is `σ d`. -/
private theorem nextVisit_subtypePerm (d : {d | c d = true}) :
    nextVisit T.facePerm {d | c d = true}
      ((T.α * T.σ⁻¹ * T.α).subtypePerm (color_α_mul_σ_inv_mul_α hσ hα) d) = some (T.σ d) :=
  (T.nextVisit_facePerm_of_color hσ hα ((color_α_mul_σ_inv_mul_α hσ hα d).2 d.property)).trans
    (by simp)

variable (hT : T.IsUnitDrop ℓ {d | c d = true})
include hT

omit [Finite D] in
/-- **Two arriving ends in one face.** Let the vertices of `T` be coloured so that every edge joins
two colours, and suppose that the faces of the white corners are finite and that the unit-drop
condition holds for the white corners. Then the arriving ends of two white corners `d` and `d'` lie
in the same face of the closed map iff the edges of `d` and `d'` end at the same black vertex of
`T`. -/
theorem faceOf_closureMap_false_eq_iff_of_color (hφ : {d | c d = true} ⊆ periodicPts T.facePerm)
    {d d' : {d | c d = true}} :
    (T.closureMap ℓ _ h).faceOf (d, false) = (T.closureMap ℓ _ h).faceOf (d', false) ↔
      T.vertexOf (T.α d) = T.vertexOf (T.α d') := by
  have hconj := Perm.sameCycle_conj (f := T.σ⁻¹) (g := T.α) (x := (d : D)) (y := d')
  rw [T.α_inv] at hconj
  rw [hT.faceOf_closureMap_false_eq_iff_sameCycle h hφ (nextVisit_subtypePerm hσ hα),
    Perm.sameCycle_subtypePerm, hconj, Perm.sameCycle_inv, vertexOf_eq_vertexOf_iff]

/-- **The degrees of the faces.** Let the vertices of `T` be coloured so that every edge joins two
colours, and suppose that the unit-drop condition holds for the white corners and that the labels
are constant around the white vertices. Then the degree of the face of `(d, false)` in the closed
map is twice the degree of the black vertex at which the edge of the white corner `d` ends. -/
theorem faceDegree_closureMap_false_of_color (hℓ : ∀ d, c d = true → ℓ (T.σ d) = ℓ d)
    (d : {d | c d = true}) :
    (T.closureMap ℓ _ h).faceDegree (d, false) = 2 * T.vertexDegree (T.α d) := by
  have hsemi : Semiconj (fun d : {d | c d = true} ↦ T.α d)
      ((T.α * T.σ⁻¹ * T.α).subtypePerm (color_α_mul_σ_inv_mul_α hσ hα)) T.σ.symm := fun d ↦ by
    simp
  rw [hT.faceDegree_closureMap_false h (fun d _ ↦ T.facePerm.injective.mem_periodicPts d)
      (fun d hd _ ↦ hℓ d hd) (nextVisit_subtypePerm hσ hα),
    ← hsemi.minimalPeriod_eq_of_injective (T.α.injective.comp Subtype.val_injective),
    Perm.minimalPeriod_symm, vertexDegree_def]

/-- **The black vertices of `T` are the faces of the closed map**, when the vertices of `T` are
coloured so that every edge joins two colours and the unit-drop condition holds for the white
corners: the vertex of a black dart `b` corresponds to the face of the arriving end `(α b, false)`.
-/
noncomputable def bdgFaceEquiv :
    T.vertexOf '' {d | c d = false} ≃ (T.closureMap ℓ {d | c d = true} h).Face :=
  have hb (v : T.vertexOf '' {d | c d = false}) : c (T.α v.property.choose) = true := by
    have h₁ : c v.property.choose = false := v.property.choose_spec.1
    simpa [h₁] using hα v.property.choose
  .ofBijective (fun v ↦ faceOf _ (⟨T.α v.property.choose, hb v⟩, false)) <| by
    refine ⟨fun v v' hvv' ↦ Subtype.ext ?_, fun f ↦ ?_⟩
    · rw [← v.property.choose_spec.2, ← v'.property.choose_spec.2]
      simpa using (faceOf_closureMap_false_eq_iff_of_color h hσ hα hT
        fun d _ ↦ T.facePerm.injective.mem_periodicPts d).1 hvv'
    · obtain ⟨d, rfl⟩ := exists_faceOf_closureMap_false_eq h f
      have hd : c (T.α d) = false := by simpa [mem_ofPred.1 d.property] using hα d
      refine ⟨⟨_, mem_image_of_mem _ (mem_ofPred.2 hd)⟩,
        (faceOf_closureMap_false_eq_iff_of_color h hσ hα hT
          fun d _ ↦ T.facePerm.injective.mem_periodicPts d).2 ?_⟩
      simpa using (mem_image_of_mem T.vertexOf (mem_ofPred.2 hd)).choose_spec.2

/-- Under `bdgFaceEquiv`, the vertex of a black dart `b` corresponds to the face of
`(α b, false)`. -/
@[simp]
theorem bdgFaceEquiv_vertexOf {b : D} (hb : c b = false) :
    bdgFaceEquiv h hσ hα hT ⟨T.vertexOf b, mem_image_of_mem _ (mem_ofPred.2 hb)⟩ =
      (T.closureMap ℓ _ h).faceOf (⟨T.α b, by simpa [hb] using hα b⟩, false) :=
  (faceOf_closureMap_false_eq_iff_of_color h hσ hα hT
    fun d _ ↦ T.facePerm.injective.mem_periodicPts d).2 <| by
    simpa using (mem_image_of_mem T.vertexOf (mem_ofPred.2 hb)).choose_spec.2

/-- Under `bdgFaceEquiv`, the black vertex at which the edge of a white corner `d` ends corresponds
to the face of `(d, false)`. -/
@[simp]
theorem bdgFaceEquiv_vertexOf_α (d : {d | c d = true})
    (hd : T.vertexOf (T.α d) ∈ T.vertexOf '' {d | c d = false}) :
    bdgFaceEquiv h hσ hα hT ⟨T.vertexOf (T.α d), hd⟩ =
      (T.closureMap ℓ _ h).faceOf (d, false) :=
  (faceOf_closureMap_false_eq_iff_of_color h hσ hα hT
    fun d _ ↦ T.facePerm.injective.mem_periodicPts d).2 (by simpa using hd.choose_spec.2)

/-- Under `bdgFaceEquiv`, the face of the arriving end `(d, false)` corresponds to the black vertex
at which the edge of the white corner `d` ends. -/
@[simp]
theorem coe_bdgFaceEquiv_symm_faceOf_false (d : {d | c d = true}) :
    ((bdgFaceEquiv h hσ hα hT).symm ((T.closureMap ℓ _ h).faceOf (d, false)) : T.Vertex) =
      T.vertexOf (T.α d) := by
  have hd : c (T.α d) = false := by simpa [mem_ofPred.1 d.property] using hα d
  rw [← bdgFaceEquiv_vertexOf_α h hσ hα hT d (mem_image_of_mem _ hd), symm_apply_apply]

/-- **The degree of the face of a black vertex.** Let the vertices of `T` be coloured so that every
edge joins two colours, and suppose that the unit-drop condition holds for the white corners and
that the labels are constant around the white vertices. Then the face of the closed map that
corresponds to a black vertex of degree `k` under `bdgFaceEquiv` has degree `2 k`. -/
theorem faceDegree_out_bdgFaceEquiv (hℓ : ∀ d, c d = true → ℓ (T.σ d) = ℓ d)
    (v : T.vertexOf '' {d | c d = false}) :
    (T.closureMap ℓ _ h).faceDegree (bdgFaceEquiv h hσ hα hT v).out =
      2 * T.vertexDegree (v : T.Vertex).out := by
  obtain ⟨d, hd⟩ := exists_faceOf_closureMap_false_eq h (bdgFaceEquiv h hσ hα hT v)
  have hv : (v : T.Vertex) = T.vertexOf (T.α d) := by
    rw [← coe_bdgFaceEquiv_symm_faceOf_false h hσ hα hT, hd, symm_apply_apply]
  rw [← hd, faceDegree_out_faceOf, faceDegree_closureMap_false_of_color h hσ hα hT hℓ, hv,
    vertexDegree_out_vertexOf]

omit hT in
/-- If the vertices of `T` are coloured so that every edge joins two colours, then the closed map
with the white corners active has as many vertices as `T` has white vertices and faces. -/
theorem vertexCount_closureMap_of_color : (T.closureMap ℓ _ h).vertexCount =
    (T.vertexOf '' {d | c d = true}).ncard + T.faceCount := by
  rw [vertexCount_closureMap h fun d hd ↦ (hσ d).trans hd, T.image_faceOf_setOf_color hσ hα,
    ncard_univ, natCard_face]

omit [Finite D] hσ hT in
/-- If the vertices of `T` are coloured so that every edge joins two colours, then the closed map
with the white corners active has as many edges as `T`. If `T` has infinitely many darts, then both
numbers are `0`. -/
theorem edgeCount_closureMap_of_color : (T.closureMap ℓ _ h).edgeCount = T.edgeCount := by
  rw [edgeCount_closureMap, Nat.card_coe_set_eq, T.ncard_setOf_color_eq_edgeCount hα]

/-- If the vertices of `T` are coloured so that every edge joins two colours and the unit-drop
condition holds for the white corners, then the closed map has as many faces as `T` has black
vertices. -/
theorem faceCount_closureMap_of_color :
    (T.closureMap ℓ _ h).faceCount = (T.vertexOf '' {d | c d = false}).ncard := by
  rw [← natCard_face, ← Nat.card_congr (bdgFaceEquiv h hσ hα hT), Nat.card_coe_set_eq]

/-- If the vertices of `T` are coloured so that every edge joins two colours and the unit-drop
condition holds for the white corners, then the closed map has the Euler characteristic of `T`. -/
theorem eulerChar_closureMap_of_color : (T.closureMap ℓ _ h).eulerChar = T.eulerChar := by
  rw [eulerChar_eq_vertexCount_sub_edgeCount_add_faceCount,
    eulerChar_eq_vertexCount_sub_edgeCount_add_faceCount, vertexCount_closureMap_of_color h hσ hα,
    edgeCount_closureMap_of_color h hα, faceCount_closureMap_of_color h hσ hα hT,
    ← T.ncard_image_vertexOf_add_ncard_image_vertexOf hσ]
  push_cast
  ring

/-- If the vertices of `T` are coloured so that every edge joins two colours and the unit-drop
condition holds for the white corners, then the closed map has the genus of `T`. -/
theorem genus_closureMap_of_color : (T.closureMap ℓ _ h).genus = T.genus := by
  rw [genus_eq_toNat, eulerChar_closureMap_of_color h hσ hα hT, genus_eq_toNat]

omit hT in
/-- If the vertices of `T` are coloured so that every edge joins two colours, then the closed map
with the white corners active is connected iff `T` is. -/
theorem isConnected_closureMap_iff_of_color :
    (T.closureMap ℓ _ h).IsConnected ↔ T.IsConnected :=
  isConnected_closureMap_iff_of_forall_mem_or_mem h (fun d hd ↦ (hσ d).trans hd) fun d ↦ by
    have := hα d
    simp only [mem_ofPred_eq]
    grind

/-- **The closed map is planar iff `T` is**, when the vertices of `T` are coloured so that every
edge joins two colours and the unit-drop condition holds for the white corners. -/
theorem isPlanar_closureMap_iff_of_color : (T.closureMap ℓ _ h).IsPlanar ↔ T.IsPlanar := by
  rw [isPlanar_iff, isPlanar_iff, isConnected_closureMap_iff_of_color h hσ hα,
    eulerChar_closureMap_of_color h hσ hα hT]

end Color

/-! ### Labelled mobiles -/

namespace IsMobileMap

section Closure

variable {r : D} (hT : IsMobileMap T c ℓ r)
include hT

/-- The closure rotation of a labelled mobile, with the white corners active, is a permutation. -/
theorem bijective_closureRotation : Bijective (T.closureRotation ℓ {d | c d = true}) :=
  T.bijective_closureRotation ℓ _ fun d hd ↦ (hT.color_σ d).trans hd

variable (h : Bijective (T.closureRotation ℓ {d | c d = true}))

/-- **The Bouttier–Di Francesco–Guitter construction yields a planar map.** The closure of a
labelled mobile along its white corners is planar. -/
theorem isPlanar_closureMap : (T.closureMap ℓ _ h).IsPlanar :=
  (isPlanar_closureMap_iff_of_color h hT.color_σ hT.color_α hT.isUnitDrop).2 hT.isTree.isPlanar

/-- **The Bouttier–Di Francesco–Guitter construction yields a bipartite map.** The closure of a
labelled mobile along its white corners is bipartite. -/
theorem isBipartite_closureMap : (T.closureMap ℓ _ h).IsBipartite :=
  hT.isUnitDrop.isBipartite_closureMap (fun d _ ↦ T.facePerm.injective.mem_periodicPts d)
    (fun d _ _ ↦ hT.label_σ d) h

/-- The closed map of a labelled mobile has one vertex more than the mobile has white vertices. -/
theorem vertexCount_closureMap :
    (T.closureMap ℓ _ h).vertexCount = (T.vertexOf '' {d | c d = true}).ncard + 1 := by
  rw [vertexCount_closureMap_of_color h hT.color_σ hT.color_α, hT.isTree.faceCount_eq_one]

/-- The closed map of a labelled mobile has as many edges as the mobile. -/
theorem edgeCount_closureMap : (T.closureMap ℓ _ h).edgeCount = T.edgeCount :=
  edgeCount_closureMap_of_color h hT.color_α

/-- The closed map of a labelled mobile has as many faces as the mobile has black vertices. The
bijection is `TauCeti.CombinatorialMap.bdgFaceEquiv`. -/
theorem faceCount_closureMap :
    (T.closureMap ℓ _ h).faceCount = (T.vertexOf '' {d | c d = false}).ncard :=
  faceCount_closureMap_of_color h hT.color_σ hT.color_α hT.isUnitDrop

/-- **The degrees of the faces.** In the closed map of a labelled mobile, the face of `(d, false)`
has twice the degree of the black vertex at which the edge of the white corner `d` ends. When `d` is
the root `r` of the mobile, this is the face of the first black child of the root vertex. -/
theorem faceDegree_closureMap_false (d : {d | c d = true}) :
    (T.closureMap ℓ _ h).faceDegree (d, false) = 2 * T.vertexDegree (T.α d) :=
  faceDegree_closureMap_false_of_color h hT.color_σ hT.color_α hT.isUnitDrop hT.apply_σ d

end Closure

/-- **The root face and the Janson–Stefánsson tree.** Let the mobile be the contour map of a plane
tree `t`, rooted at its first dart `r`. Then the degree of the face of `(r, false)` in the closed
map is twice the number of children of the root of the Janson–Stefánsson tree of `t`. -/
theorem faceDegree_closureMap_root_of_isContourMap {α : Type*} {n : ℕ} {t : PlaneTree α}
    {T : CombinatorialMap (Fin (2 * n))} {c : Fin (2 * n) → Bool} {ℓ : Fin (2 * n) → ℤ}
    {r : Fin (2 * n)} (hT : IsMobileMap T c ℓ r)
    (h : Bijective (T.closureRotation ℓ {d | c d = true})) (ht : t.IsContourMap T)
    (hr : (r : ℕ) = 0) :
    (T.closureMap ℓ _ h).faceDegree (⟨r, hT.color_root⟩, false) =
      2 * t.jsWhite.degreeAt [] := by
  obtain ⟨a, _ | ⟨⟨b, ws⟩, bs⟩⟩ := t
  · -- The tree with one vertex has no dart.
    have hn : n = 0 := by simpa using ht.size_eq
    have := r.isLt
    omega
  · -- The first step of the contour leads to the first child, which has the address `[1]`.
    have hone : (PlaneTree.node a (.node b ws :: bs)).contourAddr (T.α r) = [1] := by
      rw [ht.contourAddr_α, hr, zero_add]
      refine PlaneTree.contourAddr_one_eq_of_one_lt_size _ ?_
      have := r.isLt
      rw [ht.size_eq]
      omega
    rw [hT.faceDegree_closureMap_false h, ht.vertexDegree_eq, hone]
    simp

end IsMobileMap

end CombinatorialMap

end TauCeti
