/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.Component
public import TauCeti.Combinatorics.CombinatorialMap.LocallyFinite
import TauCeti.Dynamics.Ergodic.InducedMap.Perm
import TauCeti.GroupTheory.GroupAction.Orbit.Closure
import TauCeti.GroupTheory.Perm.Cycle.Pair
import TauCeti.GroupTheory.Perm.SwapFactors

/-!
# Deleting an edge of a combinatorial map

Let `M` be a combinatorial map on a finite type of darts and let `r` be a dart. *Deleting the edge*
of `r` removes the darts `r` and `α r`. The remaining darts keep their edges, and the rotation goes
to the next remaining dart around the vertex (`TauCeti.CombinatorialMap.deleteEdge`). A vertex whose
darts are all deleted disappears, because maps have no isolated vertices.

If the two darts of the edge lie in different faces, then deleting the edge merges these faces and
does not change the other ones. The merged face has the darts of both faces except
`r` and `α r`: its boundary walk goes along the face of `α r` from the dart after `α r`, then along
the face of `r` from the dart after `r`. If both faces have degree `1`, then no dart of them
remains, and both faces disappear. If another edge remains, then a connected map stays connected,
and a planar map stays planar.

If the two darts of the edge lie in the same face, then deleting the edge cuts this face into two
portions and does not change the other ones. The two portions are the boundary walk from the dart
`σ r` after `α r` up to `r`, and the walk from the dart `σ (α r)` after `r` up to `α r`. If `r` is
the only dart at its vertex, then the first portion is empty and this vertex disappears; likewise
for `α r` and the second portion. In a planar map such an edge is a bridge, and deleting it leaves
one component for each nonempty portion. These components are planar. In a map of positive genus the
two portions can lie in one component.

## Main definitions

* `TauCeti.CombinatorialMap.deleteEdge`: the map after deleting the edge of a dart.
* `TauCeti.CombinatorialMap.deleteEdgeFaceEquiv`: if the edge lies between two different faces, the
  other faces are the faces after the deletion, except the merged face.

## Main statements

* `TauCeti.CombinatorialMap.coe_deleteEdge_facePerm_of_mem`,
  `TauCeti.CombinatorialMap.coe_deleteEdge_facePerm_of_eq`,
  `TauCeti.CombinatorialMap.coe_deleteEdge_facePerm_of_eq_α`: the boundary walks after the deletion.

If `r` and `α r` lie in different faces:

* `TauCeti.CombinatorialMap.faceOf_deleteEdge_eq_iff`: these faces are merged, and no others.
* `TauCeti.CombinatorialMap.faceDegree_deleteEdge_add_two`,
  `TauCeti.CombinatorialMap.faceDegree_deleteEdge_of_ne`: the degree of the merged face is the sum
  of the two degrees minus `2`, and the other degrees do not change.
* `TauCeti.CombinatorialMap.eulerChar_deleteEdge`: the Euler characteristic does not change, if
  a remaining dart starts at the vertex of `r`.
* `TauCeti.CombinatorialMap.IsConnected.deleteEdge`, `TauCeti.CombinatorialMap.IsPlanar.deleteEdge`:
  a connected map stays connected and a planar map stays planar, if another edge remains.

If `r` and `α r` lie in the same face:

* `TauCeti.CombinatorialMap.faceOf_deleteEdge_ne`,
  `TauCeti.CombinatorialMap.exists_faceOf_deleteEdge_eq`: if neither dart is the only dart at its
  vertex, then the face is cut into the face of `σ r` and the face of `σ (α r)`.
* `TauCeti.CombinatorialMap.faceDegree_deleteEdge_add_faceDegree_deleteEdge_add_two`: in this case,
  the degrees of these two faces add up to the degree of the face minus `2`.
* `TauCeti.CombinatorialMap.faceDegree_deleteEdge_add_two_of_σ_eq`: if one of the two darts is the
  only dart at its vertex, then the face of each remaining dart of the face has the degree of the
  face minus `2`.
* `TauCeti.CombinatorialMap.eulerChar_deleteEdge_add`: the Euler characteristic after the deletion.
* `TauCeti.CombinatorialMap.IsPlanar.card_connectedComponent_deleteEdge_add`,
  `TauCeti.CombinatorialMap.IsPlanar.componentOf_deleteEdge_ne`: in a planar map the deletion leaves
  two components, those of `σ r` and `σ (α r)`, or fewer if one of these darts is deleted.
* `TauCeti.CombinatorialMap.IsConnected.deleteEdge_of_σ_eq`,
  `TauCeti.CombinatorialMap.IsPlanar.deleteEdge_of_σ_eq`: when a pendant edge is deleted, a
  connected map stays connected and a planar map stays planar, if another edge remains.

For every edge of a planar map:

* `TauCeti.CombinatorialMap.IsPlanar.isPlanar_component_deleteEdge`: the components that remain are
  planar.

## References

* W. T. Tutte, *Combinatorial oriented maps*, Canad. J. Math. 31 (1979), 986-1004, §4 (deletion of
  an edge).
* G. Miermont, *Aspects of random maps*, Saint-Flour lecture notes, draft of 9 October 2014, §2.1
  (deletion of the root edge of a rooted planar map).
-/

open Equiv Function Set

public section

namespace TauCeti

namespace CombinatorialMap

variable {D : Type*} (M : CombinatorialMap D) (r : D)

/-- A dart outside the edge of `r` is neither `r` nor `α r`. -/
private theorem ne_and_ne_α_of_mem {M : CombinatorialMap D} {r d : D}
    (hd : d ∈ ({r, M.α r}ᶜ : Set D)) : d ≠ r ∧ d ≠ M.α r := by
  simpa using hd

/-- The darts outside the edge of `r` are closed under the edge involution. -/
theorem mapsTo_α_compl_pair : MapsTo M.α {r, M.α r}ᶜ {r, M.α r}ᶜ := by
  refine SurjOn.mapsTo_compl ?_ M.α.injective
  rintro _ (rfl | rfl)
  · exact ⟨_, mem_insert_of_mem _ (mem_singleton _), M.α_α _⟩
  · exact mem_image_of_mem _ (mem_insert _ _)

/-- The map obtained from a map on a finite type of darts by *deleting the edge* of the dart `r`:
its darts are those other than `r` and `α r`, and its rotation goes to the next remaining dart
around the vertex. A vertex all of whose darts are deleted disappears. -/
noncomputable def deleteEdge [Finite D] : CombinatorialMap ({r, M.α r}ᶜ : Set D) :=
  (M.toLocallyFiniteMap.submap {r, M.α r}ᶜ <| by
    rw [toCombinatorialMap_toLocallyFiniteMap]
    exact M.mapsTo_α_compl_pair r).toCombinatorialMap

variable {M r}

/-! ### The edge involution and the rotation -/

section Rotation

variable [Finite D]

/-- The edge involution after deleting an edge is the restriction of the edge involution. -/
@[simp]
theorem coe_deleteEdge_α_apply (d : ({r, M.α r}ᶜ : Set D)) :
    ((M.deleteEdge r).α d : D) = M.α d := by
  rw [deleteEdge, LocallyFiniteMap.coe_submap_α_apply, toCombinatorialMap_toLocallyFiniteMap]

/-- The rotation after deleting the edge of `r` is the first return of the rotation to the darts
other than `r` and `α r`. -/
theorem coe_deleteEdge_σ_apply (d : ({r, M.α r}ᶜ : Set D)) :
    ((M.deleteEdge r).σ d : D) = inducedMap M.σ {r, M.α r}ᶜ d := by
  rw [deleteEdge, LocallyFiniteMap.coe_submap_σ_apply, toCombinatorialMap_toLocallyFiniteMap]

variable (M r) in
/-- The inclusion of the remaining darts presents the map after deleting the edge of `r` as the
submap on these darts. -/
theorem isSubmapOn_deleteEdge : M.IsSubmapOn {r, M.α r}ᶜ (M.deleteEdge r) Subtype.val :=
  isSubmapOn_iff.2 ⟨Subtype.val_injective, Subtype.range_val,
    fun d ↦ ⟨coe_deleteEdge_α_apply d, coe_deleteEdge_σ_apply d⟩⟩

/-- Deleting the edge of `r` does not change the rotation at a dart `d` if `σ d` remains. -/
theorem coe_deleteEdge_σ_of_mem {d : ({r, M.α r}ᶜ : Set D)}
    (h : M.σ d ∈ ({r, M.α r}ᶜ : Set D)) : ((M.deleteEdge r).σ d : D) = M.σ d :=
  (M.isSubmapOn_deleteEdge r).apply_σ_of_mem h

/-- After deleting the edge of `r`, the rotation at a dart `d` with `σ d = r` skips `r`, and also
`α r` if this dart follows `r`. -/
theorem coe_deleteEdge_σ_of_eq [DecidableEq D] {d : ({r, M.α r}ᶜ : Set D)} (h : M.σ d = r) :
    ((M.deleteEdge r).σ d : D) = if M.σ r = M.α r then M.σ (M.α r) else M.σ r := by
  have hd := ne_and_ne_α_of_mem d.property
  rw [coe_deleteEdge_σ_apply,
    M.σ.injective.inducedMap_compl_pair_of_apply_eq hd.2 h]

/-- After deleting the edge of `r`, the rotation at a dart `d` with `σ d = α r` skips `α r`, and
also `r` if this dart follows `α r`. -/
theorem coe_deleteEdge_σ_of_eq_α [DecidableEq D] {d : ({r, M.α r}ᶜ : Set D)}
    (h : M.σ d = M.α r) :
    ((M.deleteEdge r).σ d : D) = if M.σ (M.α r) = r then M.σ r else M.σ (M.α r) := by
  have hd := ne_and_ne_α_of_mem d.property
  have hσ := M.σ.injective.inducedMap_compl_pair_of_apply_eq hd.1 h
  rwa [pair_comm, ← coe_deleteEdge_σ_apply] at hσ

/-- Two remaining darts start at the same vertex after deleting an edge iff they did before. -/
@[simp]
theorem vertexOf_deleteEdge_eq_iff {d d' : ({r, M.α r}ᶜ : Set D)} :
    (M.deleteEdge r).vertexOf d = (M.deleteEdge r).vertexOf d' ↔
      M.vertexOf d = M.vertexOf d' :=
  (M.isSubmapOn_deleteEdge r).vertexOf_eq_iff

/-- Two remaining darts lie on the same edge after deleting an edge iff they did before. -/
@[simp]
theorem edgeOf_deleteEdge_eq_iff {d d' : ({r, M.α r}ᶜ : Set D)} :
    (M.deleteEdge r).edgeOf d = (M.deleteEdge r).edgeOf d' ↔ M.edgeOf d = M.edgeOf d' :=
  (M.isSubmapOn_deleteEdge r).edgeOf_eq_iff

variable (M r) in
/-- Deleting an edge removes one edge. -/
theorem edgeCount_deleteEdge_add_one : (M.deleteEdge r).edgeCount + 1 = M.edgeCount := by
  have h := ncard_add_ncard_compl {r, M.α r}
  rw [ncard_pair (M.α_free r).symm, ← Nat.card_coe_set_eq, ← two_mul_edgeCount M,
    ← two_mul_edgeCount (M.deleteEdge r)] at h
  omega

end Rotation

/-! ### The face permutation

Exchanging the images of `r` and `α r` under the face permutation `φ` gives a permutation `ψ` of all
darts that is equal to `φ` at the remaining darts and to the rotation at `r` and `α r`. The face
permutation after deleting the edge of `r` is the first return of `ψ` to the remaining darts. If
`r` and `α r` lie in different faces, then the cycles of `ψ` are those of `φ`, with the cycles of
`r` and `α r` merged. -/

section OpenFacePerm

private theorem sameCycle_facePerm (hr : M.faceOf r = M.faceOf (M.α r)) :
    M.facePerm.SameCycle (M.facePerm r) (M.facePerm (M.α r)) := by
  rwa [Perm.sameCycle_apply_left, Perm.sameCycle_apply_right, ← faceOf_eq_faceOf_iff]

private theorem not_sameCycle_facePerm (hr : M.faceOf r ≠ M.faceOf (M.α r)) :
    ¬ M.facePerm.SameCycle (M.facePerm r) (M.facePerm (M.α r)) := by
  rwa [Perm.sameCycle_apply_left, Perm.sameCycle_apply_right, ← faceOf_eq_faceOf_iff]

variable [DecidableEq D]

/-- The permutation `ψ` equal to the face permutation at the darts other than `r` and `α r`, and to
the rotation at these two darts. -/
private def openFacePerm (M : CombinatorialMap D) (r : D) : Perm D :=
  swap (M.facePerm r) (M.facePerm (M.α r)) * M.facePerm

private theorem openFacePerm_of_mem {d : D} (hd : d ∈ ({r, M.α r}ᶜ : Set D)) :
    openFacePerm M r d = M.facePerm d := by
  replace hd := ne_and_ne_α_of_mem hd
  rw [openFacePerm, Perm.mul_apply, swap_apply_of_ne_of_ne]
  · exact fun h ↦ hd.1 (M.facePerm.injective h)
  · exact fun h ↦ hd.2 (M.facePerm.injective h)

private theorem openFacePerm_self : openFacePerm M r r = M.σ r := by
  rw [openFacePerm, Perm.mul_apply, swap_apply_left, facePerm_apply, α_α]

private theorem openFacePerm_α : openFacePerm M r (M.α r) = M.σ (M.α r) := by
  rw [openFacePerm, Perm.mul_apply, swap_apply_right, facePerm_apply]

private theorem facePerm_self_eq_openFacePerm : M.facePerm r = openFacePerm M r (M.α r) := by
  rw [openFacePerm_α, facePerm_apply]

private theorem facePerm_α_eq_openFacePerm : M.facePerm (M.α r) = openFacePerm M r r := by
  rw [openFacePerm_self, facePerm_apply, α_α]

/-- If `r` and `α r` lie in different faces, then the cycles of `ψ` are the faces, with the faces of
`r` and `α r` merged. -/
private theorem sameCycle_openFacePerm_iff [Finite D] (hr : M.faceOf r ≠ M.faceOf (M.α r))
    {d d' : D} : (openFacePerm M r).SameCycle d d' ↔ M.faceOf d = M.faceOf d' ∨
      (M.faceOf d = M.faceOf r ∨ M.faceOf d = M.faceOf (M.α r)) ∧
        (M.faceOf d' = M.faceOf r ∨ M.faceOf d' = M.faceOf (M.α r)) := by
  rw [openFacePerm, sameCycle_swap_mul_iff_of_mem_periodicPts_of_not_sameCycle
    (M.facePerm.injective.mem_periodicPts _) (not_sameCycle_facePerm hr)]
  simp only [← faceOf_eq_faceOf_iff, faceOf_facePerm]

/-- If `r` and `α r` lie in the same face, then `ψ` separates them. -/
private theorem not_sameCycle_openFacePerm (hr : M.faceOf r = M.faceOf (M.α r)) :
    ¬ (openFacePerm M r).SameCycle r (M.α r) := by
  have h : ¬ (openFacePerm M r).SameCycle (M.facePerm r) (M.facePerm (M.α r)) :=
    not_sameCycle_swap_mul_of_ne_of_sameCycle (M.facePerm.injective.ne (M.α_free r).symm)
      (sameCycle_facePerm hr)
  rwa [facePerm_self_eq_openFacePerm, facePerm_α_eq_openFacePerm, Perm.sameCycle_apply_left,
    Perm.sameCycle_apply_right, Perm.sameCycle_comm] at h

/-- If `r` and `α r` lie in the same face, then `ψ` cuts this face into the cycles of `r` and
`α r`. -/
private theorem faceOf_eq_iff_sameCycle_openFacePerm (hr : M.faceOf r = M.faceOf (M.α r)) {d : D} :
    M.faceOf d = M.faceOf r ↔
      (openFacePerm M r).SameCycle r d ∨ (openFacePerm M r).SameCycle (M.α r) d := by
  have h := (sameCycle_facePerm hr).sameCycle_iff_sameCycle_swap_mul_or (x := d)
  rw [Perm.sameCycle_apply_right, ← faceOf_eq_faceOf_iff, ← openFacePerm] at h
  rw [h, facePerm_self_eq_openFacePerm, facePerm_α_eq_openFacePerm, Perm.sameCycle_apply_right,
    Perm.sameCycle_apply_right, or_comm, Perm.sameCycle_comm, Perm.sameCycle_comm (x := d)]

/-- The cycle under `ψ` of a dart outside the faces of `r` and `α r` is its face. -/
private theorem sameCycle_openFacePerm_iff_of_ne {d d' : D} (h : M.faceOf d ≠ M.faceOf r)
    (h' : M.faceOf d ≠ M.faceOf (M.α r)) :
    (openFacePerm M r).SameCycle d d' ↔ M.facePerm.SameCycle d d' := by
  apply sameCycle_swap_mul_iff_of_not_sameCycle_of_not_sameCycle <;>
    rwa [← faceOf_eq_faceOf_iff, faceOf_facePerm]

/-- The face permutation after deleting the edge of `r` is the first return of `ψ`. -/
private theorem coe_deleteEdge_facePerm_apply [Finite D] (d : ({r, M.α r}ᶜ : Set D)) :
    ((M.deleteEdge r).facePerm d : D) = inducedMap (openFacePerm M r) {r, M.α r}ᶜ d := by
  rw [facePerm_apply, coe_deleteEdge_σ_apply, coe_deleteEdge_α_apply]
  refine Set.EqOn.inducedMap_eq_inducedMap ?_ ?_ ?_
  · rw [compl_compl]
    rintro _ (rfl | rfl)
    · exact openFacePerm_self.symm
    · exact openFacePerm_α.symm
  · rw [openFacePerm_of_mem d.property, facePerm_apply]
  · obtain ⟨n, hn, h⟩ := mem_periodicPts.1 (M.σ.injective.mem_periodicPts (M.α d))
    exact positiveReturnTime_ne_top_iff.2
      ⟨n, hn, h.eq.symm ▸ M.mapsTo_α_compl_pair r d.property⟩

private theorem sameCycle_facePerm_deleteEdge_iff [Finite D] {d d' : ({r, M.α r}ᶜ : Set D)} :
    (M.deleteEdge r).facePerm.SameCycle d d' ↔ (openFacePerm M r).SameCycle d d' :=
  Function.Semiconj.sameCycle_iff_of_inducedMap coe_deleteEdge_facePerm_apply
    Subtype.val_injective Subtype.range_val

private theorem faceDegree_deleteEdge_eq_ncard [Finite D] (d : ({r, M.α r}ᶜ : Set D)) :
    (M.deleteEdge r).faceDegree d =
      ({z | (openFacePerm M r).SameCycle d z} ∩ {r, M.α r}ᶜ).ncard := by
  rw [faceDegree_def]
  exact Function.Semiconj.minimalPeriod_eq_ncard_of_inducedMap coe_deleteEdge_facePerm_apply
    Subtype.val_injective Subtype.range_val d

/-- Let `r` and `α r` lie in the same face, and let `a` be one of them. The face after the deletion
of a dart on the cycle of `a` under `ψ` consists of the other darts of this cycle. -/
private theorem faceDegree_deleteEdge_add_one [Finite D] (hr : M.faceOf r = M.faceOf (M.α r))
    {a : D} (ha : a = r ∨ a = M.α r) {d : ({r, M.α r}ᶜ : Set D)}
    (hd : (openFacePerm M r).SameCycle a d) :
    (M.deleteEdge r).faceDegree d + 1 = minimalPeriod (openFacePerm M r) a := by
  have hψ := not_sameCycle_openFacePerm hr
  have hset : {z | (openFacePerm M r).SameCycle d z} ∩ {r, M.α r}ᶜ =
      {z | (openFacePerm M r).SameCycle a z} \ {a} := by
    ext z
    have hdz : (openFacePerm M r).SameCycle d z ↔ (openFacePerm M r).SameCycle a z :=
      ⟨hd.trans, hd.symm.trans⟩
    have hsr := mt Perm.SameCycle.symm hψ
    simp only [mem_inter_iff, mem_ofPred_eq, hdz, mem_compl_iff, mem_insert_iff,
      mem_singleton_iff, mem_sdiff]
    grind
  rw [faceDegree_deleteEdge_eq_ncard, hset,
    ncard_sdiff_singleton_add_one (by exact Perm.SameCycle.refl _ _) (toFinite _),
    Perm.ncard_setOf_sameCycle]

/-- If `r` and `α r` lie in the same face, then the lengths of the cycles of `r` and `α r` under `ψ`
add up to the degree of this face. -/
private theorem minimalPeriod_openFacePerm_add [Finite D] (hr : M.faceOf r = M.faceOf (M.α r)) :
    minimalPeriod (openFacePerm M r) r + minimalPeriod (openFacePerm M r) (M.α r) =
      M.faceDegree r := by
  have hφ := M.facePerm.injective.mem_periodicPts
  have hψ := (openFacePerm M r).injective.mem_periodicPts
  have h := Perm.minimalPeriod_swap_mul_add_minimalPeriod_swap_mul
    (M.facePerm.injective.ne (M.α_free r).symm) (sameCycle_facePerm hr) (hφ _)
  rw [← openFacePerm, minimalPeriod_apply (hφ r), ← faceDegree_def] at h
  rwa [facePerm_self_eq_openFacePerm, facePerm_α_eq_openFacePerm, minimalPeriod_apply (hψ _),
    minimalPeriod_apply (hψ _), add_comm] at h

end OpenFacePerm

/-! ### The boundary walk -/

section Walk

variable [Finite D]

/-- Deleting the edge of `r` does not change the dart after `d` in its face if this dart
remains. -/
theorem coe_deleteEdge_facePerm_of_mem {d : ({r, M.α r}ᶜ : Set D)}
    (h : M.facePerm d ∈ ({r, M.α r}ᶜ : Set D)) :
    ((M.deleteEdge r).facePerm d : D) = M.facePerm d :=
  (M.isSubmapOn_deleteEdge r).apply_facePerm_of_mem h

/-- As long as the boundary walk of a face from a remaining dart does not meet the deleted edge, it
is a boundary walk after the deletion. -/
theorem coe_deleteEdge_facePerm_iterate {d : ({r, M.α r}ᶜ : Set D)} {n : ℕ}
    (h : ∀ i, 0 < i → i ≤ n → M.facePerm^[i] d ∈ ({r, M.α r}ᶜ : Set D)) :
    ((M.deleteEdge r).facePerm^[n] d : D) = M.facePerm^[n] d :=
  (M.isSubmapOn_deleteEdge r).apply_facePerm_iterate h

/-- **The boundary walk at the deleted edge.** After deleting the edge of `r`, the dart that
preceded `r` in its face is followed by the dart after `α r` in the face of `α r`. If `α r` is
alone in its face, then it is followed by the dart after `r`. -/
theorem coe_deleteEdge_facePerm_of_eq [DecidableEq D] {d : ({r, M.α r}ᶜ : Set D)}
    (h : M.facePerm d = r) : ((M.deleteEdge r).facePerm d : D) =
      if M.facePerm (M.α r) = M.α r then M.facePerm r else M.facePerm (M.α r) := by
  have hd := ne_and_ne_α_of_mem d.property
  rw [coe_deleteEdge_facePerm_apply, (openFacePerm M r).injective.inducedMap_compl_pair_of_apply_eq
    hd.2 ((openFacePerm_of_mem d.property).trans h), openFacePerm_self, openFacePerm_α]
  simp

/-- **The boundary walk at the deleted edge.** After deleting the edge of `r`, the dart that
preceded `α r` in its face is followed by the dart after `r` in the face of `r`. If `r` is alone in
its face, then it is followed by the dart after `α r`. -/
theorem coe_deleteEdge_facePerm_of_eq_α [DecidableEq D] {d : ({r, M.α r}ᶜ : Set D)}
    (h : M.facePerm d = M.α r) : ((M.deleteEdge r).facePerm d : D) =
      if M.facePerm r = r then M.facePerm (M.α r) else M.facePerm r := by
  have hd := ne_and_ne_α_of_mem d.property
  have hψ := (openFacePerm M r).injective.inducedMap_compl_pair_of_apply_eq hd.1
    ((openFacePerm_of_mem d.property).trans h)
  rw [pair_comm, ← coe_deleteEdge_facePerm_apply, openFacePerm_self, openFacePerm_α] at hψ
  simpa using hψ

end Walk

/-! ### Faces and their degrees -/

section Faces

variable [Finite D]

/-- **Deleting an edge between two different faces merges these faces**, and does not change the
other faces. -/
theorem faceOf_deleteEdge_eq_iff (hr : M.faceOf r ≠ M.faceOf (M.α r))
    {d d' : ({r, M.α r}ᶜ : Set D)} :
    (M.deleteEdge r).faceOf d = (M.deleteEdge r).faceOf d' ↔ M.faceOf d = M.faceOf d' ∨
      (M.faceOf d = M.faceOf r ∨ M.faceOf d = M.faceOf (M.α r)) ∧
        (M.faceOf d' = M.faceOf r ∨ M.faceOf d' = M.faceOf (M.α r)) := by
  classical
  rw [faceOf_eq_faceOf_iff, sameCycle_facePerm_deleteEdge_iff, sameCycle_openFacePerm_iff hr]

/-- **The degree of the merged face.** If `r` and `α r` lie in different faces, then after deleting
the edge of `r` these faces form one face, whose degree is the sum of their degrees minus `2`. -/
theorem faceDegree_deleteEdge_add_two (hr : M.faceOf r ≠ M.faceOf (M.α r))
    {d : ({r, M.α r}ᶜ : Set D)}
    (hd : M.faceOf d = M.faceOf r ∨ M.faceOf d = M.faceOf (M.α r)) :
    (M.deleteEdge r).faceDegree d + 2 = M.faceDegree r + M.faceDegree (M.α r) := by
  classical
  have hψ : {z | (openFacePerm M r).SameCycle d z} =
      {z | M.facePerm.SameCycle r z} ∪ {z | M.facePerm.SameCycle (M.α r) z} := by
    ext z
    simp only [mem_ofPred_eq, mem_union, sameCycle_openFacePerm_iff hr, ← faceOf_eq_faceOf_iff]
    grind
  have hdisj : Disjoint {z | M.facePerm.SameCycle r z} {z | M.facePerm.SameCycle (M.α r) z} :=
    disjoint_left.2 fun z hz hz' ↦ hr (M.faceOf_eq_faceOf_iff.2 (hz.trans hz'.symm))
  have hsub : {r, M.α r} ⊆ {z | M.facePerm.SameCycle r z} ∪ {z | M.facePerm.SameCycle (M.α r) z} :=
    pair_subset (Or.inl (.refl _ _)) (Or.inr (.refl _ _))
  have hcard : (M.deleteEdge r).faceDegree d + ({r, M.α r} : Set D).ncard =
      ({z | M.facePerm.SameCycle r z} ∪ {z | M.facePerm.SameCycle (M.α r) z}).ncard := by
    rw [faceDegree_deleteEdge_eq_ncard, hψ, ← sdiff_eq, ncard_sdiff_add_ncard_of_subset hsub]
  rwa [ncard_pair (M.α_free r).symm, ncard_union_eq hdisj, Perm.ncard_setOf_sameCycle,
    Perm.ncard_setOf_sameCycle, ← faceDegree_def, ← faceDegree_def] at hcard

/-- Deleting the edge of `r` does not change a face that contains neither `r` nor `α r`. -/
theorem faceOf_deleteEdge_eq_iff_of_ne {d d' : ({r, M.α r}ᶜ : Set D)}
    (h : M.faceOf d ≠ M.faceOf r) (h' : M.faceOf d ≠ M.faceOf (M.α r)) :
    (M.deleteEdge r).faceOf d = (M.deleteEdge r).faceOf d' ↔ M.faceOf d = M.faceOf d' := by
  classical
  rw [faceOf_eq_faceOf_iff, sameCycle_facePerm_deleteEdge_iff,
    sameCycle_openFacePerm_iff_of_ne h h', faceOf_eq_faceOf_iff]

/-- Deleting the edge of `r` does not change the degree of a face that contains neither `r` nor
`α r`. -/
theorem faceDegree_deleteEdge_of_ne {d : ({r, M.α r}ᶜ : Set D)} (h : M.faceOf d ≠ M.faceOf r)
    (h' : M.faceOf d ≠ M.faceOf (M.α r)) : (M.deleteEdge r).faceDegree d = M.faceDegree d := by
  classical
  have hsub : {z | M.facePerm.SameCycle d z} ⊆ {r, M.α r}ᶜ := by
    rintro z hz (rfl | rfl)
    · exact h (M.faceOf_eq_faceOf_iff.2 hz)
    · exact h' (M.faceOf_eq_faceOf_iff.2 hz)
  simp only [faceDegree_deleteEdge_eq_ncard, sameCycle_openFacePerm_iff_of_ne h h']
  rw [inter_eq_left.2 hsub, Perm.ncard_setOf_sameCycle, faceDegree_def]

omit [Finite D] in
/-- A dart outside the faces of `r` and `α r` is a remaining dart. -/
theorem mem_compl_pair_of_faceOf_ne {d : D}
    (h : M.faceOf d ≠ M.faceOf r ∧ M.faceOf d ≠ M.faceOf (M.α r)) :
    d ∈ ({r, M.α r}ᶜ : Set D) := by
  rintro (rfl | rfl)
  · exact h.1 rfl
  · exact h.2 rfl

/-- Let `r` and `α r` lie in different faces, and let `d₀` be a remaining dart in one of them. The
faces that contain neither `r` nor `α r` are the faces after deleting the edge of `r`, except the
face of `d₀`. This equivalence sends the face of a remaining dart to the face of the same dart. -/
noncomputable def deleteEdgeFaceEquiv (hr : M.faceOf r ≠ M.faceOf (M.α r))
    {d₀ : ({r, M.α r}ᶜ : Set D)}
    (hd₀ : M.faceOf d₀ = M.faceOf r ∨ M.faceOf d₀ = M.faceOf (M.α r)) :
    {f : M.Face // f ≠ M.faceOf r ∧ f ≠ M.faceOf (M.α r)} ≃
      {f : (M.deleteEdge r).Face // f ≠ (M.deleteEdge r).faceOf d₀} :=
  Equiv.ofBijective
    (fun f ↦ ⟨(M.deleteEdge r).faceOf ⟨f.val.out, mem_compl_pair_of_faceOf_ne <| by
      rw [faceOf_out]; exact f.property⟩, fun h ↦ by
        have := (faceOf_deleteEdge_eq_iff hr).1 h
        grind [faceOf_out]⟩) <| by
    refine ⟨fun f f' h ↦ ?_, fun ⟨f, hf⟩ ↦ ?_⟩
    · have := (faceOf_deleteEdge_eq_iff hr).1 (congrArg Subtype.val h)
      grind [faceOf_out]
    · obtain ⟨d, rfl⟩ := faceOf_surjective _ f
      rw [Ne, faceOf_deleteEdge_eq_iff hr] at hf
      refine ⟨⟨M.faceOf d, by grind⟩, Subtype.ext ((faceOf_deleteEdge_eq_iff hr).2 ?_)⟩
      exact Or.inl (M.faceOf_out _)

/-- The equivalence of faces sends the face of a remaining dart to the face of the same dart. -/
@[simp]
theorem coe_deleteEdgeFaceEquiv_faceOf (hr : M.faceOf r ≠ M.faceOf (M.α r))
    {d₀ : ({r, M.α r}ᶜ : Set D)}
    (hd₀ : M.faceOf d₀ = M.faceOf r ∨ M.faceOf d₀ = M.faceOf (M.α r))
    {d : ({r, M.α r}ᶜ : Set D)}
    (hd : M.faceOf d ≠ M.faceOf r ∧ M.faceOf d ≠ M.faceOf (M.α r)) :
    (deleteEdgeFaceEquiv hr hd₀ ⟨M.faceOf d, hd⟩ : (M.deleteEdge r).Face) =
      (M.deleteEdge r).faceOf d :=
  (faceOf_deleteEdge_eq_iff hr).2 (Or.inl (M.faceOf_out _))

/-- The inverse of the equivalence of faces sends the face of a dart after the deletion to the face
of the same dart before the deletion. -/
@[simp]
theorem coe_deleteEdgeFaceEquiv_symm_faceOf (hr : M.faceOf r ≠ M.faceOf (M.α r))
    {d₀ : ({r, M.α r}ᶜ : Set D)}
    (hd₀ : M.faceOf d₀ = M.faceOf r ∨ M.faceOf d₀ = M.faceOf (M.α r))
    {d : ({r, M.α r}ᶜ : Set D)} (hd : (M.deleteEdge r).faceOf d ≠ (M.deleteEdge r).faceOf d₀) :
    ((deleteEdgeFaceEquiv hr hd₀).symm ⟨(M.deleteEdge r).faceOf d, hd⟩ : M.Face) = M.faceOf d := by
  have hne : M.faceOf d ≠ M.faceOf r ∧ M.faceOf d ≠ M.faceOf (M.α r) := by
    rw [Ne, faceOf_deleteEdge_eq_iff hr] at hd
    grind
  have h : deleteEdgeFaceEquiv hr hd₀ ⟨M.faceOf d, hne⟩ = ⟨(M.deleteEdge r).faceOf d, hd⟩ :=
    Subtype.ext (coe_deleteEdgeFaceEquiv_faceOf hr hd₀ hne)
  rw [← h, Equiv.symm_apply_apply]

/-- The equivalence of faces preserves the degrees. -/
theorem faceDegree_out_deleteEdgeFaceEquiv (hr : M.faceOf r ≠ M.faceOf (M.α r))
    {d₀ : ({r, M.α r}ᶜ : Set D)}
    (hd₀ : M.faceOf d₀ = M.faceOf r ∨ M.faceOf d₀ = M.faceOf (M.α r))
    (f : {f : M.Face // f ≠ M.faceOf r ∧ f ≠ M.faceOf (M.α r)}) :
    (M.deleteEdge r).faceDegree (deleteEdgeFaceEquiv hr hd₀ f : (M.deleteEdge r).Face).out =
      M.faceDegree f.val.out := by
  obtain ⟨f, hf⟩ := f
  obtain ⟨d, rfl⟩ := M.faceOf_surjective f
  lift d to ({r, M.α r}ᶜ : Set D) using mem_compl_pair_of_faceOf_ne hf
  rw [coe_deleteEdgeFaceEquiv_faceOf, faceDegree_eq_of_faceOf_eq _ (faceOf_out _ _),
    faceDegree_eq_of_faceOf_eq _ (faceOf_out _ _), faceDegree_deleteEdge_of_ne hf.1 hf.2]

/-! ### An edge with the same face on both sides

If `r` and `α r` lie in the same face, then deleting their edge cuts this face into two portions:
the darts after `α r` up to `r`, which begin with `σ r`, and the darts after `r` up to `α r`, which
begin with `σ (α r)`. The first portion is empty when `σ r = r`, that is, when `r` is the only dart
at its vertex, and the second one when `σ (α r) = α r`. -/

section SameFace

omit [Finite D] in
/-- If `r` and `α r` lie in the same face, then the rotation does not send one of them to the
other. -/
private theorem σ_ne_α_of_faceOf_eq (hr : M.faceOf r = M.faceOf (M.α r)) {a : D}
    (ha : a = r ∨ a = M.α r) : M.σ a ≠ M.α a := by
  intro h
  -- Otherwise `α a` is alone in its face.
  have hfix : IsFixedPt M.facePerm (M.α a) := by simpa [IsFixedPt] using h
  have hcycle : M.facePerm.SameCycle (M.α a) a := by
    rw [← faceOf_eq_faceOf_iff]
    obtain rfl | rfl := ha
    · exact hr.symm
    · simpa using hr
  exact M.α_free a (hcycle.eq_of_left hfix)

omit [Finite D] in
/-- Let `r` and `α r` lie in the same face, and let `a` be one of them. If `a` is not the only dart
at its vertex, then `σ a` is a remaining dart. -/
theorem σ_mem_compl_pair_of_faceOf_eq (hr : M.faceOf r = M.faceOf (M.α r)) {a : D}
    (ha : a = r ∨ a = M.α r) (h : M.σ a ≠ a) : M.σ a ∈ ({r, M.α r}ᶜ : Set D) := by
  have h' := σ_ne_α_of_faceOf_eq hr ha
  have hα := M.α_α r
  simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff]
  grind

/-- **Deleting an edge with the same face on both sides splits this face.** If neither `r` nor `α r`
is the only dart at its vertex, then the darts `σ r` and `σ (α r)` lie in different faces after the
deletion. -/
theorem faceOf_deleteEdge_ne (hr : M.faceOf r = M.faceOf (M.α r))
    {x y : ({r, M.α r}ᶜ : Set D)} (hx : (x : D) = M.σ r) (hy : (y : D) = M.σ (M.α r)) :
    (M.deleteEdge r).faceOf x ≠ (M.deleteEdge r).faceOf y := by
  classical
  rw [Ne, faceOf_eq_faceOf_iff, sameCycle_facePerm_deleteEdge_iff, hx, hy, ← openFacePerm_self,
    ← openFacePerm_α, Perm.sameCycle_apply_left, Perm.sameCycle_apply_right]
  exact not_sameCycle_openFacePerm hr

/-- **The degrees of the two portions of a face.** If `r` and `α r` lie in the same face and neither
is alone at its vertex, then after deleting their edge the degrees of the faces of `σ r` and
`σ (α r)` add up to the degree of this face minus `2`. -/
theorem faceDegree_deleteEdge_add_faceDegree_deleteEdge_add_two
    (hr : M.faceOf r = M.faceOf (M.α r)) {x y : ({r, M.α r}ᶜ : Set D)} (hx : (x : D) = M.σ r)
    (hy : (y : D) = M.σ (M.α r)) :
    (M.deleteEdge r).faceDegree x + (M.deleteEdge r).faceDegree y + 2 = M.faceDegree r := by
  classical
  have h₁ := faceDegree_deleteEdge_add_one hr (.inl rfl) (d := x)
    (by simpa only [hx, ← openFacePerm_self] using Perm.sameCycle_apply_right.2 (.refl _ _))
  have h₂ := faceDegree_deleteEdge_add_one hr (.inr rfl) (d := y)
    (by simpa only [hy, ← openFacePerm_α] using Perm.sameCycle_apply_right.2 (.refl _ _))
  have := minimalPeriod_openFacePerm_add hr
  omega

omit [Finite D] in
/-- If one of the darts `r` and `α r` is the only dart at its vertex, then they lie in the same
face. -/
private theorem faceOf_eq_of_σ_eq {a : D} (ha : a = r ∨ a = M.α r) (h : M.σ a = a) :
    M.faceOf r = M.faceOf (M.α r) := by
  obtain rfl | rfl := ha
  · exact (M.faceOf_α_of_σ_eq h).symm
  · simpa using M.faceOf_α_of_σ_eq h

/-- After deleting the edge of `r`, every remaining dart of the faces of `r` and `α r` lies in the
face of `σ r` or in the face of `σ (α r)`. -/
theorem exists_faceOf_deleteEdge_eq {d : ({r, M.α r}ᶜ : Set D)}
    (hd : M.faceOf d = M.faceOf r ∨ M.faceOf d = M.faceOf (M.α r)) :
    ∃ a, (a = r ∨ a = M.α r) ∧ ∃ x : ({r, M.α r}ᶜ : Set D), (x : D) = M.σ a ∧
      (M.deleteEdge r).faceOf d = (M.deleteEdge r).faceOf x := by
  classical
  by_cases hr : M.faceOf r = M.faceOf (M.α r)
  · obtain ⟨a, ha, hψa, had⟩ : ∃ a, (a = r ∨ a = M.α r) ∧ openFacePerm M r a = M.σ a ∧
        (openFacePerm M r).SameCycle a d :=
      ((faceOf_eq_iff_sameCycle_openFacePerm hr).1 (hd.elim id (·.trans hr.symm))).elim
        (fun h ↦ ⟨r, .inl rfl, openFacePerm_self, h⟩)
        fun h ↦ ⟨M.α r, .inr rfl, openFacePerm_α, h⟩
    have hσ : M.σ a ≠ a := fun h ↦ by
      have hda := had.eq_of_left (hψa.trans h)
      exact d.property (hda ▸ ha)
    refine ⟨a, ha, ⟨M.σ a, σ_mem_compl_pair_of_faceOf_eq hr ha hσ⟩, rfl, ?_⟩
    rw [faceOf_eq_faceOf_iff, sameCycle_facePerm_deleteEdge_iff]
    simpa only [← hψa, Perm.sameCycle_apply_right] using had.symm
  -- The two faces are merged, so it suffices that one of the darts `σ r` and `σ (α r)` remains.
  obtain ⟨a, ha, hσ⟩ : ∃ a, (a = r ∨ a = M.α r) ∧ M.σ a ∈ ({r, M.α r}ᶜ : Set D) := by
    by_contra! h
    have h₁ := (notMem_compl_iff.1 (h r (.inl rfl))).resolve_left
      fun h ↦ hr (faceOf_eq_of_σ_eq (.inl rfl) h)
    have h₂ := (notMem_compl_iff.1 (h (M.α r) (.inr rfl))).resolve_right
      fun h ↦ hr (faceOf_eq_of_σ_eq (.inr rfl) h)
    -- Otherwise `r` and `α r` are alone in their faces.
    refine d.property (hd.imp (fun hd ↦ ?_) fun hd ↦ ?_)
    · exact (M.faceOf_eq_faceOf_iff.1 hd).eq_of_right (by simpa [IsFixedPt] using h₂)
    · exact (M.faceOf_eq_faceOf_iff.1 hd).eq_of_right (by simpa [IsFixedPt] using h₁)
  refine ⟨a, ha, ⟨M.σ a, hσ⟩, rfl, (faceOf_deleteEdge_eq_iff hr).2 (.inr ⟨hd, ?_⟩)⟩
  obtain rfl | rfl := ha <;> simp [faceOf_σ]

/-- **Deleting a pendant edge.** If one of the darts `r` and `α r` is the only dart at its vertex,
then deleting their edge lowers the degree of their face by `2`, if a dart of this face
remains. -/
theorem faceDegree_deleteEdge_add_two_of_σ_eq {a : D} (ha : a = r ∨ a = M.α r) (h : M.σ a = a)
    {d : ({r, M.α r}ᶜ : Set D)} (hd : M.faceOf d = M.faceOf r) :
    (M.deleteEdge r).faceDegree d + 2 = M.faceDegree r := by
  classical
  have hr := faceOf_eq_of_σ_eq ha h
  have hne := ne_and_ne_α_of_mem d.property
  have hsum := minimalPeriod_openFacePerm_add hr
  have hd' := (faceOf_eq_iff_sameCycle_openFacePerm hr).1 hd
  obtain rfl | rfl := ha
  · have hfix : IsFixedPt (openFacePerm M a) a := openFacePerm_self.trans h
    rw [minimalPeriod_eq_one_iff_isFixedPt.2 hfix] at hsum
    have := faceDegree_deleteEdge_add_one hr (.inr rfl)
      (hd'.resolve_left fun h ↦ hne.1 (h.eq_of_left hfix).symm)
    omega
  · have hfix : IsFixedPt (openFacePerm M r) (M.α r) := openFacePerm_α.trans h
    rw [minimalPeriod_eq_one_iff_isFixedPt.2 hfix] at hsum
    have := faceDegree_deleteEdge_add_one hr (.inl rfl)
      (hd'.resolve_right fun h ↦ hne.2 (h.eq_of_left hfix).symm)
    omega

end SameFace

end Faces

/-! ### Counts, connectedness and planarity -/

section Counts

variable [Finite D]

omit [Finite D] in
/-- If `r` and `α r` lie in different faces, then neither dart is fixed by the rotation. -/
private theorem σ_ne_of_faceOf_ne
    (hr : M.faceOf r ≠ M.faceOf (M.α r)) : M.σ r ≠ r ∧ M.σ (M.α r) ≠ M.α r :=
  ⟨mt (faceOf_eq_of_σ_eq (.inl rfl)) hr, mt (faceOf_eq_of_σ_eq (.inr rfl)) hr⟩

omit [Finite D] in
/-- If a remaining dart starts at the vertex of `r`, then the rotation does not exchange `r` and
`α r`. -/
private theorem not_σ_exchange
    (hv : ∃ d : ({r, M.α r}ᶜ : Set D), M.vertexOf d = M.vertexOf r) :
    ¬ (M.σ r = M.α r ∧ M.σ (M.α r) = r) := by
  rintro ⟨h, h'⟩
  obtain ⟨d, hd⟩ := hv
  have hinv (z : D) : (M.σ z ∈ ({r, M.α r} : Set D)) = (z ∈ ({r, M.α r} : Set D)) := by
    rw [mem_insert_iff, mem_singleton_iff, M.σ.injective.eq_iff' h', M.σ.injective.eq_iff' h,
      or_comm, mem_insert_iff, mem_singleton_iff]
  refine d.property ?_
  rw [(M.vertexOf_eq_vertexOf_iff.1 hd).apply_eq_of_apply_eq hinv]
  exact mem_insert _ _

omit [Finite D] in
/-- If `r` and `α r` lie in different faces and a remaining dart starts at the vertex of `r`, then a
remaining dart also starts at the vertex of `α r`. -/
theorem exists_vertexOf_eq_α_of_faceOf_ne (hr : M.faceOf r ≠ M.faceOf (M.α r))
    (hv : ∃ d : ({r, M.α r}ᶜ : Set D), M.vertexOf d = M.vertexOf r) :
    ∃ d : ({r, M.α r}ᶜ : Set D), M.vertexOf d = M.vertexOf (M.α r) := by
  obtain ⟨d, hd, h⟩ := Perm.exists_mem_compl_pair_sameCycle (not_σ_exchange hv)
    fun _ ↦ (σ_ne_of_faceOf_ne hr).2
  exact ⟨⟨d, hd⟩, M.vertexOf_eq_vertexOf_iff.2 h⟩

/-- If remaining darts start at the vertices of `r` and of `α r`, then deleting the edge of `r` does
not change the number of vertices. -/
theorem vertexCount_deleteEdge
    (hv : ∃ d : ({r, M.α r}ᶜ : Set D), M.vertexOf d = M.vertexOf r)
    (hv' : ∃ d : ({r, M.α r}ᶜ : Set D), M.vertexOf d = M.vertexOf (M.α r)) :
    (M.deleteEdge r).vertexCount = M.vertexCount := by
  refine (M.isSubmapOn_deleteEdge r).vertexCount_eq fun x ↦ ?_
  by_cases hx : x ∈ ({r, M.α r}ᶜ : Set D)
  · exact ⟨x, hx, rfl⟩
  obtain rfl | rfl := notMem_compl_iff.1 hx
  · obtain ⟨d, hd⟩ := hv
    exact ⟨d, d.property, hd⟩
  · obtain ⟨d, hd⟩ := hv'
    exact ⟨d, d.property, hd⟩

/-- Unless the rotation exchanges `r` and `α r`, deleting their edge removes one vertex for each of
these two darts that is the only dart at its vertex. -/
theorem vertexCount_deleteEdge_add [DecidableEq D] (h : ¬ (M.σ r = M.α r ∧ M.σ (M.α r) = r)) :
    (M.deleteEdge r).vertexCount +
      ((if M.σ r = r then 1 else 0) + if M.σ (M.α r) = M.α r then 1 else 0) = M.vertexCount := by
  rw [vertexCount_def, vertexCount_def]
  exact Function.Semiconj.orbitCount_add_of_inducedMap_compl_pair coe_deleteEdge_σ_apply
    Subtype.val_injective Subtype.range_val h

/-- Unless the rotation exchanges `r` and `α r`, the number of cycles of `ψ` is the number of faces
after deleting the edge of `r`, plus one for each of these two darts that is the only dart at its
vertex. -/
private theorem faceCount_deleteEdge_add_eq_orbitCount [DecidableEq D]
    (h : ¬ (M.σ r = M.α r ∧ M.σ (M.α r) = r)) :
    (M.deleteEdge r).faceCount +
      ((if M.σ r = r then 1 else 0) + if M.σ (M.α r) = M.α r then 1 else 0) =
        orbitCount (openFacePerm M r) := by
  rw [← openFacePerm_self, ← openFacePerm_α] at h
  have hcount := Function.Semiconj.orbitCount_add_of_inducedMap_compl_pair
    coe_deleteEdge_facePerm_apply Subtype.val_injective Subtype.range_val h
  rwa [openFacePerm_self, openFacePerm_α, ← faceCount_def] at hcount

/-- If `r` and `α r` lie in different faces and a remaining dart starts at the vertex of `r`, then
deleting the edge of `r` removes one face. -/
theorem faceCount_deleteEdge_add_one (hr : M.faceOf r ≠ M.faceOf (M.α r))
    (hv : ∃ d : ({r, M.α r}ᶜ : Set D), M.vertexOf d = M.vertexOf r) :
    (M.deleteEdge r).faceCount + 1 = M.faceCount := by
  classical
  have h := faceCount_deleteEdge_add_eq_orbitCount (not_σ_exchange hv)
  rw [ite_eq_right (σ_ne_of_faceOf_ne hr).1, ite_eq_right (σ_ne_of_faceOf_ne hr).2, add_zero,
    add_zero] at h
  rw [h, openFacePerm, orbitCount_swap_mul_add_one_of_not_sameCycle (not_sameCycle_facePerm hr),
    faceCount_def]

/-- If `r` and `α r` lie in the same face, then deleting their edge adds one face, and removes one
for each of these two darts that is the only dart at its vertex. -/
theorem faceCount_deleteEdge_add [DecidableEq D] (hr : M.faceOf r = M.faceOf (M.α r)) :
    (M.deleteEdge r).faceCount +
      ((if M.σ r = r then 1 else 0) + if M.σ (M.α r) = M.α r then 1 else 0) =
        M.faceCount + 1 := by
  rw [faceCount_deleteEdge_add_eq_orbitCount fun h ↦ σ_ne_α_of_faceOf_eq hr (.inl rfl) h.1,
    openFacePerm, faceCount_def]
  exact orbitCount_swap_mul_of_sameCycle (M.facePerm.injective.ne (M.α_free r).symm)
    (sameCycle_facePerm hr)

/-- **Deleting an edge between two different faces preserves the Euler characteristic**, provided
that a remaining dart starts at the vertex of `r`. -/
theorem eulerChar_deleteEdge (hr : M.faceOf r ≠ M.faceOf (M.α r))
    (hv : ∃ d : ({r, M.α r}ᶜ : Set D), M.vertexOf d = M.vertexOf r) :
    (M.deleteEdge r).eulerChar = M.eulerChar := by
  have hV := vertexCount_deleteEdge hv (exists_vertexOf_eq_α_of_faceOf_ne hr hv)
  have hE := M.edgeCount_deleteEdge_add_one r
  have hF := faceCount_deleteEdge_add_one hr hv
  rw [eulerChar_eq_vertexCount_sub_edgeCount_add_faceCount,
    eulerChar_eq_vertexCount_sub_edgeCount_add_faceCount]
  omega

/-- **The Euler characteristic after deleting an edge with the same face on both sides.** It
increases by `2`, and decreases by `2` for each of the darts `r` and `α r` that is the only dart at
its vertex. In particular, deleting a pendant edge does not change it, unless the edge is a whole
component. -/
theorem eulerChar_deleteEdge_add [DecidableEq D] (hr : M.faceOf r = M.faceOf (M.α r)) :
    (M.deleteEdge r).eulerChar +
      2 * ((if M.σ r = r then 1 else 0) + if M.σ (M.α r) = M.α r then 1 else 0) =
        M.eulerChar + 2 := by
  have hV := vertexCount_deleteEdge_add (M := M) (r := r) fun h ↦
    σ_ne_α_of_faceOf_eq hr (.inl rfl) h.1
  have hE := M.edgeCount_deleteEdge_add_one r
  have hF := faceCount_deleteEdge_add hr
  rw [eulerChar_eq_vertexCount_sub_edgeCount_add_faceCount,
    eulerChar_eq_vertexCount_sub_edgeCount_add_faceCount]
  split_ifs at hV hF ⊢ <;> omega

/-- Deleting an edge between two different faces preserves the genus, provided that a remaining dart
starts at the vertex of `r`. -/
theorem genus_deleteEdge (hr : M.faceOf r ≠ M.faceOf (M.α r))
    (hv : ∃ d : ({r, M.α r}ᶜ : Set D), M.vertexOf d = M.vertexOf r) :
    (M.deleteEdge r).genus = M.genus := by
  rw [genus_eq_toNat, genus_eq_toNat, eulerChar_deleteEdge hr hv]

omit [Finite D] in
/-- Let `r` and `α r` lie in different faces of a connected map with another edge. Then a remaining
dart starts at the vertex of `r`. -/
theorem IsConnected.exists_vertexOf_eq_of_faceOf_ne (hM : M.IsConnected)
    (hr : M.faceOf r ≠ M.faceOf (M.α r)) [Nonempty ({r, M.α r}ᶜ : Set D)] :
    ∃ d : ({r, M.α r}ᶜ : Set D), M.vertexOf d = M.vertexOf r := by
  by_contra! hv
  -- Otherwise the rotation exchanges `r` and `α r`, and these two darts form a component.
  have hmem {d : D} (hd : M.vertexOf d = M.vertexOf r) : d = r ∨ d = M.α r := by
    by_contra h
    exact hv ⟨d, h⟩ hd
  have h₁ : M.σ r = M.α r := (hmem (M.vertexOf_σ r)).resolve_left (σ_ne_of_faceOf_ne hr).1
  have h₂ : M.σ (M.α r) = r :=
    (hmem (by rw [vertexOf_σ, ← h₁, vertexOf_σ])).resolve_right (σ_ne_of_faceOf_ne hr).2
  have := hM.isPretransitive
  obtain ⟨d⟩ := ‹Nonempty ({r, M.α r}ᶜ : Set D)›
  have horb : MulAction.orbit M.cartographicGroup r ⊆ {r, M.α r} := by
    rw [← closure_pair_eq_cartographicGroup]
    refine MulAction.orbit_closure_subset_of_finite ((finite_singleton _).insert _)
      (mem_insert _ _) ?_
    rintro _ (rfl | rfl) _ (rfl | rfl) <;> simp [h₁, h₂]
  exact d.property (horb (MulAction.mem_orbit_iff.2 (MulAction.exists_smul_eq _ r d)))

/-- Let `d` be a remaining dart in the component of `r`. After deleting the edge of `r`, the
component of `d` contains the dart `σ a` after one of the two darts `a` of this edge. -/
theorem exists_componentOf_deleteEdge_eq {d : ({r, M.α r}ᶜ : Set D)}
    (hd : M.componentOf d = M.componentOf r) :
    ∃ a, (a = r ∨ a = M.α r) ∧ ∃ x : ({r, M.α r}ᶜ : Set D), (x : D) = M.σ a ∧
      (M.deleteEdge r).componentOf d = (M.deleteEdge r).componentOf x := by
  -- With `r` and `α r`, the darts of these components form a set preserved by `σ` and `α`.
  let T : Set D := {z | ∀ hz : z ∈ ({r, M.α r}ᶜ : Set D), ∃ a, (a = r ∨ a = M.α r) ∧
    ∃ x : ({r, M.α r}ᶜ : Set D), (x : D) = M.σ a ∧
      (M.deleteEdge r).componentOf ⟨z, hz⟩ = (M.deleteEdge r).componentOf x}
  have hT : MulAction.orbit M.cartographicGroup r ⊆ T := by
    rw [← closure_pair_eq_cartographicGroup]
    refine MulAction.orbit_closure_subset_of_finite (toFinite _)
      (fun h ↦ (h (mem_insert _ _)).elim) ?_
    rintro _ (rfl | rfl) z hz hz'
    · rw [Perm.smul_def] at hz'
      by_cases hzr : z ∈ ({r, M.α r}ᶜ : Set D)
      · have hσ : (M.deleteEdge r).σ ⟨z, hzr⟩ = ⟨M.σ z, hz'⟩ :=
          Subtype.ext (coe_deleteEdge_σ_of_mem hz')
        simpa only [Perm.smul_def, ← hσ, componentOf_σ] using hz hzr
      · exact ⟨z, notMem_compl_iff.1 hzr, ⟨_, hz'⟩, rfl, rfl⟩
    · rw [Perm.smul_def] at hz'
      have hzr : z ∈ ({r, M.α r}ᶜ : Set D) := by
        simpa using M.mapsTo_α_compl_pair r hz'
      have hα : (M.deleteEdge r).α ⟨z, hzr⟩ = ⟨M.α z, hz'⟩ :=
        Subtype.ext (coe_deleteEdge_α_apply _)
      simpa only [Perm.smul_def, ← hα, componentOf_α] using hz hzr
  exact hT (M.componentOf_eq_componentOf_iff.1 hd) d.property

/-- **Deleting an edge between two different faces keeps a map connected**, if the map has another
edge. -/
theorem IsConnected.deleteEdge (hM : M.IsConnected) (hr : M.faceOf r ≠ M.faceOf (M.α r))
    [Nonempty ({r, M.α r}ᶜ : Set D)] : (M.deleteEdge r).IsConnected := by
  refine (isConnected_iff_componentOf_eq _).2 ⟨inferInstance, fun d d' ↦ ?_⟩
  obtain ⟨a, ha, x, hx, hd⟩ := exists_componentOf_deleteEdge_eq (hM.componentOf_eq d r)
  obtain ⟨a', ha', x', hx', hd'⟩ := exists_componentOf_deleteEdge_eq (hM.componentOf_eq d' r)
  -- The merged face contains the darts after `r` and after `α r`.
  have hface {a : D} (ha : a = r ∨ a = M.α r) :
      M.faceOf (M.σ a) = M.faceOf r ∨ M.faceOf (M.σ a) = M.faceOf (M.α r) := by
    obtain rfl | rfl := ha <;> simp [faceOf_σ]
  rw [hd, hd']
  exact componentOf_eq_of_faceOf_eq _
    ((faceOf_deleteEdge_eq_iff hr).2 (.inr ⟨hx ▸ hface ha, hx' ▸ hface ha'⟩))

/-- **Deleting an edge between two different faces of a planar map gives a planar map**, if the map
has another edge. -/
theorem IsPlanar.deleteEdge (hM : M.IsPlanar) (hr : M.faceOf r ≠ M.faceOf (M.α r))
    [Nonempty ({r, M.α r}ᶜ : Set D)] : (M.deleteEdge r).IsPlanar :=
  (isPlanar_iff _).2 ⟨hM.isConnected.deleteEdge hr,
    (eulerChar_deleteEdge hr (hM.isConnected.exists_vertexOf_eq_of_faceOf_ne hr)).trans
      hM.eulerChar_eq_two⟩

end Counts

/-! ### Deleting a bridge

In a planar map, the edges with the same face on both sides are the bridges
(`TauCeti.CombinatorialMap.IsPlanar.isBridge_edgeOf_iff`). Deleting a bridge separates the two
vertices of the edge, and both components are planar. A component is missing if it would have no
dart, that is, if `r` or `α r` is the only dart at its vertex. -/

section Bridge

variable [Finite D]

/-- Deleting the edge of `r` from a connected map leaves at most two components, and at most one
fewer for each of the darts `r` and `α r` that is the only dart at its vertex. -/
private theorem IsConnected.card_connectedComponent_deleteEdge_add_le [DecidableEq D]
    (hM : M.IsConnected) :
    Nat.card (M.deleteEdge r).ConnectedComponent +
      ((if M.σ r = r then 1 else 0) + if M.σ (M.α r) = M.α r then 1 else 0) ≤ 2 := by
  let s : Finset D := {r, M.α r}
  let f (a : s.filter fun a ↦ M.σ a ∉ s) : (M.deleteEdge r).ConnectedComponent :=
    (M.deleteEdge r).componentOf ⟨M.σ a, by simpa [s] using (Finset.mem_filter.1 a.property).2⟩
  have hf : Surjective f := by
    intro c
    obtain ⟨d, rfl⟩ := (M.deleteEdge r).componentOf_surjective c
    obtain ⟨a, ha, x, hx, h⟩ := exists_componentOf_deleteEdge_eq (hM.componentOf_eq d r)
    have hxs : M.σ a ∉ s := by simpa [s, hx] using x.property
    exact ⟨⟨a, Finset.mem_filter.2 ⟨by simpa [s] using ha, hxs⟩⟩, by simp only [f, h, ← hx]⟩
  have hle := Nat.card_le_card_of_surjective f hf
  -- An end that is alone at its vertex is sent to itself, so it does not count.
  have hsub : (s.filter fun a ↦ M.σ a ∉ s).card ≤ (s.filter fun a ↦ M.σ a ≠ a).card :=
    Finset.card_le_card fun a ha ↦ by grind
  have hsum := s.card_filter_add_card_filter_not fun a ↦ M.σ a = a
  simp only [← ne_eq] at hsum
  rw [Finset.card_pair (M.α_free r).symm, Finset.card_filter (fun a ↦ M.σ a = a),
    Finset.sum_pair (M.α_free r).symm] at hsum
  rw [Nat.card_eq_fintype_card (α := s.filter _), Fintype.card_coe] at hle
  omega

/-- **Deleting a bridge of a planar map leaves two components**, one fewer for each of the darts `r`
and `α r` that is the only dart at its vertex. -/
theorem IsPlanar.card_connectedComponent_deleteEdge_add [DecidableEq D] (hM : M.IsPlanar)
    (hr : M.faceOf r = M.faceOf (M.α r)) :
    Nat.card (M.deleteEdge r).ConnectedComponent +
      ((if M.σ r = r then 1 else 0) + if M.σ (M.α r) = M.α r then 1 else 0) = 2 := by
  have hle := hM.isConnected.card_connectedComponent_deleteEdge_add_le (r := r)
  have hχ := eulerChar_deleteEdge_add hr
  have hχ' := (M.deleteEdge r).eulerChar_le_two_mul_card_connectedComponent
  rw [hM.eulerChar_eq_two] at hχ
  split_ifs at hle hχ ⊢ <;> omega

/-- **Every component left by deleting an edge of a planar map is planar.** -/
theorem IsPlanar.isPlanar_component_deleteEdge (hM : M.IsPlanar)
    (c : (M.deleteEdge r).ConnectedComponent) : ((M.deleteEdge r).component c).IsPlanar := by
  classical
  refine (eulerChar_eq_two_mul_card_connectedComponent_iff _).1 ?_ c
  by_cases hr : M.faceOf r = M.faceOf (M.α r)
  · have hχ := eulerChar_deleteEdge_add hr
    have hc := hM.card_connectedComponent_deleteEdge_add hr
    rw [hM.eulerChar_eq_two] at hχ
    split_ifs at hc hχ <;> omega
  · obtain ⟨d, -⟩ := (M.deleteEdge r).componentOf_surjective c
    have : Nonempty ({r, M.α r}ᶜ : Set D) := ⟨d⟩
    have hN := hM.deleteEdge hr
    rw [hN.eulerChar_eq_two, (isConnected_iff_card_connectedComponent_eq_one _).1 hN.isConnected]
    simp

/-- **Deleting a pendant edge keeps a map connected**, if the map has another edge. -/
theorem IsConnected.deleteEdge_of_σ_eq (hM : M.IsConnected) {a : D} (ha : a = r ∨ a = M.α r)
    (h : M.σ a = a) [Nonempty ({r, M.α r}ᶜ : Set D)] : (M.deleteEdge r).IsConnected := by
  classical
  have hle := hM.card_connectedComponent_deleteEdge_add_le (r := r)
  have : Nonempty (M.deleteEdge r).ConnectedComponent :=
    .map (M.deleteEdge r).componentOf inferInstance
  have hpos := Nat.card_pos (α := (M.deleteEdge r).ConnectedComponent)
  rw [isConnected_iff_card_connectedComponent_eq_one]
  obtain rfl | rfl := ha <;> rw [ite_eq_left h] at hle <;> omega

/-- **Deleting a pendant edge of a planar map gives a planar map**, if the map has another edge. -/
theorem IsPlanar.deleteEdge_of_σ_eq (hM : M.IsPlanar) {a : D} (ha : a = r ∨ a = M.α r)
    (h : M.σ a = a) [Nonempty ({r, M.α r}ᶜ : Set D)] : (M.deleteEdge r).IsPlanar := by
  have hN := hM.isConnected.deleteEdge_of_σ_eq ha h
  refine (isPlanar_iff _).2 ⟨hN, ?_⟩
  rw [(eulerChar_eq_two_mul_card_connectedComponent_iff _).2 hM.isPlanar_component_deleteEdge,
    (isConnected_iff_card_connectedComponent_eq_one _).1 hN]
  simp

section Separation

variable {x y : ({r, M.α r}ᶜ : Set D)}

/-- Let `σ r` and `σ (α r)` be remaining darts, and let `d` be a remaining dart in the component of
`r`. After deleting the edge of `r`, the component of `d` is that of `σ r` or that of `σ (α r)`. -/
theorem componentOf_deleteEdge_eq_or_eq {d : ({r, M.α r}ᶜ : Set D)}
    (hd : M.componentOf d = M.componentOf r) (hx : (x : D) = M.σ r)
    (hy : (y : D) = M.σ (M.α r)) :
    (M.deleteEdge r).componentOf d = (M.deleteEdge r).componentOf x ∨
      (M.deleteEdge r).componentOf d = (M.deleteEdge r).componentOf y := by
  obtain ⟨_, rfl | rfl, z, hz, hd⟩ := exists_componentOf_deleteEdge_eq hd
  · exact .inl (hd.trans (congrArg _ (Subtype.ext (hz.trans hx.symm))))
  · exact .inr (hd.trans (congrArg _ (Subtype.ext (hz.trans hy.symm))))

/-- **Deleting a bridge of a planar map separates its two ends.** If neither `r` nor `α r` is the
only dart at its vertex, then the darts `σ r` and `σ (α r)` at the two vertices lie in different
components. -/
theorem IsPlanar.componentOf_deleteEdge_ne (hM : M.IsPlanar) (hr : M.faceOf r = M.faceOf (M.α r))
    (hx : (x : D) = M.σ r) (hy : (y : D) = M.σ (M.α r)) :
    (M.deleteEdge r).componentOf x ≠ (M.deleteEdge r).componentOf y := by
  classical
  intro h
  have hxr : M.σ r ≠ r := hx ▸ (ne_and_ne_α_of_mem x.property).1
  have hyr : M.σ (M.α r) ≠ M.α r := hy ▸ (ne_and_ne_α_of_mem y.property).2
  have hc := hM.card_connectedComponent_deleteEdge_add hr
  simp only [hxr, hyr, ite_false, add_zero] at hc
  -- Otherwise there is only one component.
  have hall (c : (M.deleteEdge r).ConnectedComponent) : c = (M.deleteEdge r).componentOf x := by
    obtain ⟨d, rfl⟩ := (M.deleteEdge r).componentOf_surjective c
    exact (componentOf_deleteEdge_eq_or_eq (hM.isConnected.componentOf_eq d r) hx hy).elim id
      (·.trans h.symm)
  have := Nat.card_eq_one_iff_unique.2
    ⟨⟨fun c c' ↦ (hall c).trans (hall c').symm⟩, ⟨(M.deleteEdge r).componentOf x⟩⟩
  omega

/-- If neither `r` nor `α r` is the only dart at its vertex, then the numbers of edges of the two
components left by deleting the bridge of `r` from a planar map add up to the number of edges of the
map minus `1`. -/
theorem IsPlanar.edgeCount_component_deleteEdge_add (hM : M.IsPlanar)
    (hr : M.faceOf r = M.faceOf (M.α r)) (hx : (x : D) = M.σ r) (hy : (y : D) = M.σ (M.α r)) :
    ((M.deleteEdge r).component ((M.deleteEdge r).componentOf x)).edgeCount +
      ((M.deleteEdge r).component ((M.deleteEdge r).componentOf y)).edgeCount + 1 =
        M.edgeCount := by
  classical
  have := Fintype.ofFinite (M.deleteEdge r).ConnectedComponent
  have huniv : (Finset.univ : Finset (M.deleteEdge r).ConnectedComponent) =
      {(M.deleteEdge r).componentOf x, (M.deleteEdge r).componentOf y} := by
    refine (Finset.eq_univ_of_forall fun c ↦ ?_).symm
    obtain ⟨d, rfl⟩ := (M.deleteEdge r).componentOf_surjective c
    simpa using componentOf_deleteEdge_eq_or_eq (hM.isConnected.componentOf_eq d r) hx hy
  rw [← M.edgeCount_deleteEdge_add_one r, (M.deleteEdge r).edgeCount_eq_sum_component, huniv,
    Finset.sum_pair (hM.componentOf_deleteEdge_ne hr hx hy)]

end Separation

end Bridge

end CombinatorialMap

end TauCeti
