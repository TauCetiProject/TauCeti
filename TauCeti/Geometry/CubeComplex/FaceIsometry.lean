/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.CubeComplex.Basic
import TauCeti.Combinatorics.SimpleGraph.Hamming
import TauCeti.InformationTheory.Hamming

/-!
# Isometries between faces of cubes

Every isometric equivalence between two faces of unit cubes is a cube isometry: a bijection between
the free coordinates of the faces followed by reflections `t ↦ 1 - t` of some of them. So the gluing
maps of a cube complex, which are only assumed to be isometric equivalences for the Euclidean
distance, carry vertices to vertices and edges to edges, and preserve every distance that
permutations and reflections of the coordinates preserve. An isometric embedding of a face in a face
of larger dimension need not have this form: an edge also embeds in a square along a line that is
parallel to no side.

The proof recovers the coordinates of a point from distances. Two points of a face with `k` free
coordinates are at distance at most `√k`, with equality only for opposite vertices, so an isometric
equivalence carries vertices to vertices. It then carries the edges at a vertex to the edges at its
image, and the coordinate of a point along an edge is determined by its distances to the two ends.

## Main statements

* `IsometryEquiv.exists_freeCoords_equiv`: an isometric equivalence between faces of cubes is a
  bijection of the free coordinates followed by reflections.
* `IsometryEquiv.exists_cubeVertex_eq`: an isometric equivalence between faces carries
  vertices to vertices.

## References

* M. R. Bridson, A. Haefliger, *Metric Spaces of Non-Positive Curvature*, Springer (1999),
  Chapter I.7.
-/

public section

open TauCeti.CubeComplex

namespace IsometryEquiv

variable {k m : ℕ} {f : Fin k → Option Bool} {g : Fin m → Option Bool}

/-- An isometry between faces preserves the distances of the cubes. -/
private theorem dist_val_cubeFace_eq {φ : cubeFace f → cubeFace g} (hφ : Isometry φ)
    (a b : cubeFace f) : dist (φ a).val (φ b).val = dist a.val b.val := by
  rw [← Subtype.dist_eq, hφ.dist_eq, Subtype.dist_eq]

/-- A face that embeds isometrically in another has at most as many free coordinates. -/
theorem _root_.Isometry.card_freeCoords_le {φ : cubeFace f → cubeFace g} (hφ : Isometry φ) :
    Fintype.card {l // f l = none} ≤ Fintype.card {l // g l = none} := by
  have hv := cubeVertex_getD_mem_cubeFace f fun _ ↦ false
  obtain ⟨w, hw, hvw⟩ := exists_cubeVertex_mem_cubeFace_dist_sq_eq_card hv
  have := dist_sq_le_card_of_mem_cubeFace (φ ⟨_, hv⟩).property (φ ⟨_, hw⟩).property
  rw [dist_val_cubeFace_eq hφ, hvw] at this
  exact_mod_cast this

/-- Isometric faces of cubes have the same number of free coordinates. -/
theorem card_freeCoords_eq (h : cubeFace f ≃ᵢ cubeFace g) :
    Fintype.card {l // f l = none} = Fintype.card {l // g l = none} :=
  h.isometry.card_freeCoords_le.antisymm h.symm.isometry.card_freeCoords_le

/-- An isometric equivalence between faces of cubes carries vertices to vertices. -/
theorem exists_cubeVertex_eq (h : cubeFace f ≃ᵢ cubeFace g) {v : Fin k → Bool}
    (hv : cubeVertex v ∈ cubeFace f) : ∃ w, cubeVertex w = (h ⟨cubeVertex v, hv⟩).val := by
  obtain ⟨w, hw, hvw⟩ := exists_cubeVertex_mem_cubeFace_dist_sq_eq_card hv
  refine exists_cubeVertex_eq_of_dist_sq_eq_card (h ⟨_, hv⟩).property (h ⟨_, hw⟩).property ?_
  rw [dist_val_cubeFace_eq h.isometry, hvw, h.card_freeCoords_eq]

/-- Let an isometric equivalence between faces carry the vertex `v` to the vertex `w`. It carries
the edge at `v` in a free direction `l` to an edge at `w`, in a free direction `i`, and the distance
of a point to `v` along `l` is the distance of its image to `w` along `i`. -/
private theorem exists_coord_eq (h : cubeFace f ≃ᵢ cubeFace g) {v : Fin k → Bool}
    (hv : cubeVertex v ∈ cubeFace f) {w : Fin m → Bool}
    (hw : cubeVertex w = (h ⟨cubeVertex v, hv⟩).val) {l : Fin k} (hl : f l = none) :
    ∃ i, g i = none ∧ ∀ z : cubeFace f,
      (if w i then 1 - (h z).val.val i else (h z).val.val i) =
        if v l then 1 - z.val.val l else z.val.val l := by
  have hu := cubeVertex_update_mem_cubeFace hv hl (!v l)
  obtain ⟨u, hu'⟩ := h.exists_cubeVertex_eq hu
  -- The image of the other end of the edge differs from `w` in exactly one coordinate.
  have hwu : hammingDist w u = 1 := by
    have h1 := dist_sq_cubeVertex w u
    rw [hw, hu', dist_val_cubeFace_eq h.isometry, dist_sq_cubeVertex,
      TauCeti.hammingDist_update_eq_one v l (Bool.not_ne_self _).symm] at h1
    exact_mod_cast h1.symm
  obtain ⟨i, hi, rfl⟩ := SimpleGraph.hypercube_adj_iff_exists_update_not.1
    (SimpleGraph.hammingGraph_adj.2 hwu)
  refine ⟨i, ?_, fun z ↦ ?_⟩
  · by_contra hne
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 hne
    have h₁ := cubeVertex_mem_cubeFace.1 (hw ▸ (h _).property) i c hc
    have h₂ := cubeVertex_mem_cubeFace.1 (hu' ▸ (h _).property) i c hc
    simp [h₁] at h₂
  · have h₁ := dist_sq_cubeVertex_update_not (h z).val w i
    rw [hu', hw, dist_val_cubeFace_eq h.isometry, dist_val_cubeFace_eq h.isometry,
      dist_sq_cubeVertex_update_not] at h₁
    linarith

/-- **Isometric equivalences between faces of cubes are cube isometries.** An isometric equivalence
between two faces is a bijection `σ` of their free coordinates followed by the reflections
`t ↦ 1 - t` of the coordinates with `s l = true`. The fixed coordinates of the two faces
are constant. -/
theorem exists_freeCoords_equiv (h : cubeFace f ≃ᵢ cubeFace g) :
    ∃ (σ : {l // f l = none} ≃ {i // g i = none}) (s : {l // f l = none} → Bool),
      ∀ (z : cubeFace f) (l : {l // f l = none}),
        (h z).val.val (σ l) = if s l then 1 - z.val.val l else z.val.val l := by
  let v : Fin k → Bool := fun l ↦ (f l).getD false
  have hv : cubeVertex v ∈ cubeFace f := cubeVertex_getD_mem_cubeFace f _
  obtain ⟨w, hw⟩ := h.exists_cubeVertex_eq hv
  choose i hi hcoord using fun l : {l // f l = none} ↦
    exists_coord_eq h hv hw l.property
  have hinj : Function.Injective fun l ↦ (⟨i l, hi l⟩ : {i // g i = none}) := fun l l' hll' ↦ by
    -- The other end of the edge at `v` in the direction `l` has distance `1` to `v` along `l` and
    -- `0` along every other direction.
    by_contra hne
    have hu := cubeVertex_update_mem_cubeFace hv l.property (!v l)
    have h₁ := hcoord l ⟨_, hu⟩
    have h₂ := hcoord l' ⟨_, hu⟩
    rw [Subtype.mk.injEq] at hll'
    rw [← hll', h₁] at h₂
    have hne' : l'.val ≠ l.val := fun h ↦ hne (Subtype.ext h.symm)
    cases hvl : v l <;> cases hvl' : v l' <;>
      simp [hvl, hvl', Function.update_of_ne hne'] at h₂
  refine ⟨.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).2
    ⟨hinj, h.card_freeCoords_eq⟩), fun l ↦ v l ^^ w (i l), fun z l ↦ ?_⟩
  have hz := hcoord l z
  rw [Equiv.ofBijective_apply]
  cases hvl : v l <;> cases hwl : w (i l) <;> simp [hvl, hwl] at hz ⊢ <;> linarith

end IsometryEquiv
