/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.EulerCharacteristic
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

This file treats the edges whose two darts lie in different faces. Deleting such an edge merges the
two faces and does not change the other ones. The merged face has the darts of both faces except
`r` and `α r`: its boundary walk goes along the face of `α r` from the dart after `α r`, then along
the face of `r` from the dart after `r`. If both faces have degree `1`, then no dart of them
remains, and both faces disappear. If another edge remains, then a connected map stays connected,
and a planar map stays planar.

When `r` and `α r` lie in the same face of a planar map, deleting the edge disconnects the map or
removes a vertex. That case is not treated here; the description of the rotation, of the vertices
and of the boundary walk does not depend on the case.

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
    (h : M.σ d ∈ ({r, M.α r}ᶜ : Set D)) : ((M.deleteEdge r).σ d : D) = M.σ d := by
  rw [coe_deleteEdge_σ_apply, inducedMap_of_apply_mem h]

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
      M.vertexOf d = M.vertexOf d' := by
  rw [vertexOf_eq_vertexOf_iff, vertexOf_eq_vertexOf_iff]
  exact Function.Semiconj.sameCycle_iff_of_inducedMap coe_deleteEdge_σ_apply
    Subtype.val_injective Subtype.range_val

/-- Two remaining darts lie on the same edge after deleting an edge iff they did before. -/
@[simp]
theorem edgeOf_deleteEdge_eq_iff {d d' : ({r, M.α r}ᶜ : Set D)} :
    (M.deleteEdge r).edgeOf d = (M.deleteEdge r).edgeOf d' ↔ M.edgeOf d = M.edgeOf d' := by
  simp [edgeOf_eq_edgeOf_iff, Subtype.ext_iff]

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

/-- If `r` and `α r` lie in different faces, then the cycles of `ψ` are the faces, with the faces of
`r` and `α r` merged. -/
private theorem sameCycle_openFacePerm_iff [Finite D] (hr : M.faceOf r ≠ M.faceOf (M.α r))
    {d d' : D} : (openFacePerm M r).SameCycle d d' ↔ M.faceOf d = M.faceOf d' ∨
      (M.faceOf d = M.faceOf r ∨ M.faceOf d = M.faceOf (M.α r)) ∧
        (M.faceOf d' = M.faceOf r ∨ M.faceOf d' = M.faceOf (M.α r)) := by
  rw [openFacePerm, sameCycle_swap_mul_iff_of_mem_periodicPts_of_not_sameCycle
    (M.facePerm.injective.mem_periodicPts _) (not_sameCycle_facePerm hr)]
  simp only [← faceOf_eq_faceOf_iff, faceOf_facePerm]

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

end OpenFacePerm

/-! ### The boundary walk -/

section Walk

variable [Finite D]

/-- Deleting the edge of `r` does not change the dart after `d` in its face if this dart
remains. -/
theorem coe_deleteEdge_facePerm_of_mem {d : ({r, M.α r}ᶜ : Set D)}
    (h : M.facePerm d ∈ ({r, M.α r}ᶜ : Set D)) :
    ((M.deleteEdge r).facePerm d : D) = M.facePerm d := by
  classical
  have hψ := openFacePerm_of_mem d.property
  rw [coe_deleteEdge_facePerm_apply, inducedMap_of_apply_mem (hψ ▸ h), hψ]

/-- As long as the boundary walk of a face from a remaining dart does not meet the deleted edge, it
is a boundary walk after the deletion. -/
theorem coe_deleteEdge_facePerm_iterate {d : ({r, M.α r}ᶜ : Set D)} {n : ℕ}
    (h : ∀ i, 0 < i → i ≤ n → M.facePerm^[i] d ∈ ({r, M.α r}ᶜ : Set D)) :
    ((M.deleteEdge r).facePerm^[n] d : D) = M.facePerm^[n] d := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have ih := ih fun i hi hin ↦ h i hi (by omega)
    have hn := h (n + 1) n.succ_pos le_rfl
    rw [iterate_succ_apply', ← ih] at hn
    rw [iterate_succ_apply', coe_deleteEdge_facePerm_of_mem hn, ih, iterate_succ_apply']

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

end Faces

/-! ### Counts, connectedness and planarity -/

section Counts

variable [Finite D]

omit [Finite D] in
/-- If `r` and `α r` lie in different faces, then neither dart is fixed by the rotation. -/
private theorem σ_ne_of_faceOf_ne
    (hr : M.faceOf r ≠ M.faceOf (M.α r)) : M.σ r ≠ r ∧ M.σ (M.α r) ≠ M.α r := by
  refine ⟨fun h ↦ hr ?_, fun h ↦ hr ?_⟩
  · simpa [h] using M.faceOf_σ_α (M.α r)
  · simpa [h] using (M.faceOf_σ_α r).symm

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
  obtain ⟨d, hd, h⟩ := Perm.exists_mem_compl_pair_sameCycle (σ_ne_of_faceOf_ne hr).1
    (σ_ne_of_faceOf_ne hr).2 (not_σ_exchange hv) (M.α r)
  exact ⟨⟨d, hd⟩, M.vertexOf_eq_vertexOf_iff.2 h⟩

/-- If remaining darts start at the vertices of `r` and of `α r`, then deleting the edge of `r` does
not change the number of vertices. -/
theorem vertexCount_deleteEdge
    (hv : ∃ d : ({r, M.α r}ᶜ : Set D), M.vertexOf d = M.vertexOf r)
    (hv' : ∃ d : ({r, M.α r}ᶜ : Set D), M.vertexOf d = M.vertexOf (M.α r)) :
    (M.deleteEdge r).vertexCount = M.vertexCount := by
  rw [vertexCount_def, vertexCount_def]
  refine Function.Semiconj.orbitCount_eq_of_inducedMap coe_deleteEdge_σ_apply
    Subtype.val_injective Subtype.range_val fun x ↦ ?_
  simp only [← vertexOf_eq_vertexOf_iff]
  by_cases hx : x ∈ ({r, M.α r}ᶜ : Set D)
  · exact ⟨x, hx, rfl⟩
  obtain rfl | rfl := notMem_compl_iff.1 hx
  · obtain ⟨d, hd⟩ := hv
    exact ⟨d, d.property, hd⟩
  · obtain ⟨d, hd⟩ := hv'
    exact ⟨d, d.property, hd⟩

/-- If `r` and `α r` lie in different faces and a remaining dart starts at the vertex of `r`, then
deleting the edge of `r` removes one face. -/
theorem faceCount_deleteEdge_add_one (hr : M.faceOf r ≠ M.faceOf (M.α r))
    (hv : ∃ d : ({r, M.α r}ᶜ : Set D), M.vertexOf d = M.vertexOf r) :
    (M.deleteEdge r).faceCount + 1 = M.faceCount := by
  classical
  have h₁ := openFacePerm_self (M := M) (r := r)
  have h₂ := openFacePerm_α (M := M) (r := r)
  have h : (M.deleteEdge r).faceCount = orbitCount (openFacePerm M r) := by
    rw [faceCount_def]
    refine Function.Semiconj.orbitCount_eq_of_inducedMap coe_deleteEdge_facePerm_apply
      Subtype.val_injective Subtype.range_val (Perm.exists_mem_compl_pair_sameCycle ?_ ?_ ?_)
    · exact h₁ ▸ (σ_ne_of_faceOf_ne hr).1
    · exact h₂ ▸ (σ_ne_of_faceOf_ne hr).2
    · rw [h₁, h₂]
      exact not_σ_exchange hv
  rw [h, openFacePerm, orbitCount_swap_mul_add_one_of_not_sameCycle (not_sameCycle_facePerm hr),
    faceCount_def]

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

/-- If `r` and `α r` lie in different faces and start at different vertices, then these vertices are
joined by the merged face: it contains a dart starting at each of them. -/
private theorem exists_faceOf_deleteEdge_eq (hr : M.faceOf r ≠ M.faceOf (M.α r)) {a : D}
    (ha : a = r ∨ a = M.α r) (hv : M.vertexOf a ≠ M.vertexOf (M.α a)) :
    ∃ y z : ({r, M.α r}ᶜ : Set D), M.vertexOf y = M.vertexOf a ∧
      M.vertexOf z = M.vertexOf (M.α a) ∧
      (M.deleteEdge r).faceOf y = (M.deleteEdge r).faceOf z := by
  have hσr := σ_ne_of_faceOf_ne hr
  have hα := M.α_α r
  refine ⟨⟨M.σ a, ?_⟩, ⟨M.σ (M.α a), ?_⟩, M.vertexOf_σ a, M.vertexOf_σ _,
    (faceOf_deleteEdge_eq_iff hr).2 (Or.inr ?_)⟩
  · grind [M.vertexOf_σ a]
  · grind [M.vertexOf_σ (M.α a)]
  · grind [M.faceOf_σ_α a, M.faceOf_σ_α (M.α a), M.α_α a]

/-- **Deleting an edge between two different faces keeps a map connected**, if the map has another
edge. -/
theorem IsConnected.deleteEdge (hM : M.IsConnected) (hr : M.faceOf r ≠ M.faceOf (M.α r))
    [Nonempty ({r, M.α r}ᶜ : Set D)] : (M.deleteEdge r).IsConnected := by
  obtain ⟨x⟩ := ‹Nonempty ({r, M.α r}ᶜ : Set D)›
  refine (isConnected_iff _).2 ⟨⟨x⟩, (MulAction.isPretransitive_iff_orbit_eq_univ x).2 ?_⟩
  set O := MulAction.orbit (M.deleteEdge r).cartographicGroup x
  -- The component `O` of `x` is a union of vertices.
  have hO {y z : ({r, M.α r}ᶜ : Set D)} (h : M.vertexOf y = M.vertexOf z) (hy : y ∈ O) : z ∈ O :=
    MulAction.mem_orbit_trans
      (mem_orbit_cartographicGroup_of_vertexOf_eq _ (vertexOf_deleteEdge_eq_iff.2 h)) hy
  -- The darts at the vertices that meet `O` form a component of `M`, so they are all darts.
  have hT : MulAction.orbit M.cartographicGroup (x : D) ⊆
      {d | ∃ y ∈ O, M.vertexOf y = M.vertexOf d} := by
    rw [← closure_pair_eq_cartographicGroup]
    refine MulAction.orbit_closure_subset_of_finite (Set.toFinite _)
      ⟨x, MulAction.mem_orbit_self x, rfl⟩ ?_
    rintro _ (rfl | rfl) d ⟨y, hy, hyd⟩
    · exact ⟨y, hy, hyd.trans (M.vertexOf_σ d).symm⟩
    by_cases hd : d ∈ ({r, M.α r}ᶜ : Set D)
    · exact ⟨(M.deleteEdge r).α ⟨d, hd⟩, MulAction.mem_orbit_of_mem_orbit
        (⟨_, α_mem_cartographicGroup _⟩ : (M.deleteEdge r).cartographicGroup) (hO hyd hy),
        by simp⟩
    by_cases hv : M.vertexOf d = M.vertexOf (M.α d)
    · exact ⟨y, hy, hyd.trans hv⟩
    obtain ⟨u, z, hu, hz, huz⟩ := exists_faceOf_deleteEdge_eq hr (notMem_compl_iff.1 hd) hv
    exact ⟨z, MulAction.mem_orbit_trans (mem_orbit_cartographicGroup_of_faceOf_eq _ huz)
      (hO (hyd.trans hu.symm) hy), hz⟩
  have := hM.isPretransitive
  refine eq_univ_of_forall fun z ↦ ?_
  obtain ⟨y, hy, hyz⟩ := hT (MulAction.mem_orbit_iff.2 (MulAction.exists_smul_eq _ (x : D) z))
  exact hO hyz hy

/-- **Deleting an edge between two different faces of a planar map gives a planar map**, if the map
has another edge. -/
theorem IsPlanar.deleteEdge (hM : M.IsPlanar) (hr : M.faceOf r ≠ M.faceOf (M.α r))
    [Nonempty ({r, M.α r}ᶜ : Set D)] : (M.deleteEdge r).IsPlanar :=
  (isPlanar_iff _).2 ⟨hM.isConnected.deleteEdge hr,
    (eulerChar_deleteEdge hr (hM.isConnected.exists_vertexOf_eq_of_faceOf_ne hr)).trans
      hM.eulerChar_eq_two⟩

end Counts

end CombinatorialMap

end TauCeti
