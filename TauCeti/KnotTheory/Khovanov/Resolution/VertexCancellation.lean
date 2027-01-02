/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.Khovanov.Resolution.Cube
public import TauCeti.KnotTheory.Khovanov.Resolution.SaddleCancellation

/-!
# Cancelling a circle along an edge of the cube of resolutions

Let `U` and `U ∪ {a}` be the ends of an edge of the cube of resolutions of a planar PD-code `E`, and
suppose that the circles of the resolution at one of the two ends are those of a second code `D` at
a vertex `S`, together with one more circle `O` which passes through the crossing `a`. Suppose also
that two circles pass through `a` at that end, so that the saddle along the edge merges `O` into
another circle, or splits it off. This file records what the birth and death cancellations of
`TauCeti.PDCode.resolutionMergeMap_reindex_insertCircle` and
`TauCeti.PDCode.deleteCircle_reindex_resolutionSplitMap` say about the vertices of the two cubes, in
fixed quantum degrees:

* if `O` lives at `U`, then including the vertex `S` of the cube of `D` with the label `1` on `O`,
  followed by the edge map, is an isomorphism;
* if `O` lives at `U ∪ {a}`, then the edge map, followed by reading off the coefficient of the label
  `X` on `O`, is an isomorphism.

These are the isomorphisms along which the contractible summands cancel in the proofs of invariance
of the Khovanov complex under the Reidemeister moves.

## Main results

* `TauCeti.PDCode.isIso_comp_resolutionCube_map_of_insertCircle`: a birth followed by a merge.
* `TauCeti.PDCode.isIso_resolutionCube_map_comp_of_deleteCircle`: a split followed by a death.

## References

* M. Khovanov, *A categorification of the Jones polynomial*, Duke Math. J. 101 (2000), §5.
* D. Bar-Natan, *On Khovanov's categorification of the Jones polynomial*,
  Algebr. Geom. Topol. 2 (2002), §3.5.
-/

public section

noncomputable section

open CategoryTheory Finset PiTensorProduct DualNumber

namespace TauCeti.PDCode

universe u

variable {m n : ℕ} {D : PDCode m} {E : PDCode n} {hD : D.IsPlanar} {hE : E.IsPlanar} {R : Type u}
  [CommRing R] {j j' : ℤ} {S : Finset (Fin m)} {U T : Finset (Fin n)} {a : Fin n}

/-- A circle through some slot of the crossing `a` passes through slot `0` or slot `2` of `a`. -/
private theorem eq_inl_crossing_zero_or_two {s : Fin n → Bool} {x : E.ResolvedCircle s}
    (h : ∃ k, x = .inl ⟦E.crossing a k⟧) :
    x = .inl ⟦E.crossing a 0⟧ ∨ x = .inl ⟦E.crossing a 2⟧ := by
  obtain ⟨k, rfl⟩ := h
  have := E.mk_crossing_mem_circlesAt s a k
  rw [circlesAt_eq_pair, mem_insert, mem_singleton] at this
  simpa using this

/-- **A birth followed by a merge along an edge of the cube is an isomorphism.** Let the circles of
`E` at the vertex `U` be those of `D` at the vertex `S` and one more circle, which is one of the two
circles through the crossing `a ∉ U`. If a map `f` from the vertex `S` to the vertex `U` gives the
additional circle the label `1`, then `f` followed by the edge map from `U` to `T = insert a U` is
an isomorphism. The condition `hj` says that the vertices `S` and `T` are pieces of the same
degree. -/
theorem isIso_comp_resolutionCube_map_of_insertCircle (ha : a ∉ U) (hT : insert a U = T)
    (i : U ⟶ T) (e : D.ResolvedCircle (cubeState S) ⊕ Unit ≃ E.ResolvedCircle (cubeState U))
    (he : ∃ k, e (.inr ()) = .inl ⟦E.crossing a k⟧) (hU : #(E.circlesAt (cubeState U) a) = 2)
    (hj : j' - #S = j - #T)
    (f : (D.resolutionCube hD R j').obj S ⟶ (E.resolutionCube hE R j).obj U)
    (hf : f ≫ E.resolutionCubeι hE R j U = D.resolutionCubeι hD R j' S ≫
      ModuleCat.ofHom ((reindex R (fun _ ↦ R[ε]) e).toLinearMap ∘ₗ Khovanov.insertCircle R false)) :
    IsIso (f ≫ (E.resolutionCube hE R j).map i) := by
  have haT : a ∈ T := hT ▸ mem_insert_self a U
  have hst := cubeState_eq_of_covBy (hT ▸ covBy_insert ha) ha haT
  have hc := cubeState_ne_of_notMem_of_mem ha haT
  have key : f ≫ (E.resolutionCube hE R j).map i =
      (D.resolutionCubeObjCongr hD R j' hE (E.birthSaddleCircleEquiv hst hc hU e
        (eq_inl_crossing_zero_or_two he)) hj).toModuleIso.hom := by
    rw [← cancel_mono (E.resolutionCubeι hE R j T), Category.assoc,
      Subsingleton.elim i (homOfLE i.le),
      E.resolutionCube_map_homOfLE_comp_resolutionCubeι hE R j hT i.le hst hc (.inl hU),
      reassoc_of% hf, resolutionEdgeMap_eq_resolutionMergeMap _ _ _ _ _ hU]
    ext x
    exact (E.resolutionMergeMap_reindex_insertCircle hst hc hU e _ R _).trans
      (D.resolutionCubeι_resolutionCubeObjCongr hD R j' hE _ hj x).symm
  rw [key]
  infer_instance

/-- **A split along an edge of the cube followed by a death is an isomorphism.** Let the circles of
`E` at the vertex `T = insert a U`, where `a ∉ U`, be those of `D` at the vertex `S` and one more
circle, which is one of the two circles through the crossing `a`. If a map `g` from the vertex `T`
to the vertex `S` reads off the coefficient of the label `X` on the additional circle, then the edge
map from `U` to `T` followed by `g` is an isomorphism. The condition `hj` says that the vertices `U`
and `S` are pieces of the same degree. -/
theorem isIso_resolutionCube_map_comp_of_deleteCircle (ha : a ∉ U) (hT : insert a U = T)
    (i : U ⟶ T) (e : D.ResolvedCircle (cubeState S) ⊕ Unit ≃ E.ResolvedCircle (cubeState T))
    (he : ∃ k, e (.inr ()) = .inl ⟦E.crossing a k⟧) (hT₂ : #(E.circlesAt (cubeState T) a) = 2)
    (hj : j - #U = j' - #S)
    (g : (E.resolutionCube hE R j).obj T ⟶ (D.resolutionCube hD R j').obj S)
    (hg : g ≫ D.resolutionCubeι hD R j' S = E.resolutionCubeι hE R j T ≫
      ModuleCat.ofHom (Khovanov.deleteCircle R true ∘ₗ
        (reindex R (fun _ ↦ R[ε]) e.symm).toLinearMap)) :
    IsIso ((E.resolutionCube hE R j).map i ≫ g) := by
  have haT : a ∈ T := hT ▸ mem_insert_self a U
  have hst := cubeState_eq_of_covBy (hT ▸ covBy_insert ha) ha haT
  have hc := cubeState_ne_of_notMem_of_mem ha haT
  have key : (E.resolutionCube hE R j).map i ≫ g = (E.resolutionCubeObjCongr hE R j hD
      (E.birthSaddleCircleEquiv (fun j hj ↦ (hst j hj).symm) hc.symm hT₂ e
        (eq_inl_crossing_zero_or_two he)).symm hj).toModuleIso.hom := by
    rw [← cancel_mono (D.resolutionCubeι hD R j' S), Category.assoc, hg,
      Subsingleton.elim i (homOfLE i.le), ← Category.assoc,
      E.resolutionCube_map_homOfLE_comp_resolutionCubeι hE R j hT i.le hst hc (.inr hT₂),
      resolutionEdgeMap_eq_resolutionSplitMap _ _ _ _ _ hT₂]
    ext x
    exact (E.deleteCircle_reindex_resolutionSplitMap (fun j hj ↦ (hst j hj).symm) hc.symm hT₂ e _ R
      _).trans (E.resolutionCubeι_resolutionCubeObjCongr hE R j hD _ hj x).symm
  rw [key]
  infer_instance

end TauCeti.PDCode
