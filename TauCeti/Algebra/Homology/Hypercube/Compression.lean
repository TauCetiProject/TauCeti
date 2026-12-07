/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Hypercube.Hyperbox
public import TauCeti.Algebra.Homology.Hypercube.MappingCone

/-!
# Compressing a hyperbox of length two composes its maps of hypercubes

Fix a direction `a` of a hyperbox of chain complexes `H` (`TauCeti.ChainHyperbox`). A unit cube of
the box spanned by the other directions, at a fixed coordinate in the direction `a`, carries a
hypercube of chain complexes indexed by the sets of the other directions, with the arrows of `H`
(`TauCeti.ChainHyperbox.slice`). Two such cubes one layer apart, the bottom and the top face of a
unit cube of the box, are joined by the arrows of `H` crossing that layer, which form a map of
hypercubes from the negative of the lower one to the upper one
(`TauCeti.ChainHyperbox.sliceHom`), with the components of the face map of the unit cube
(`TauCeti.ChainHypercube.faceMap`). So a hyperbox of length `m` in the direction `a` gives, above
each vertex at the layer `0`, a sequence of `m` maps of hypercubes.

In the sense of Manolescu and Ozsváth, a map of hypercubes is a hypercube of one dimension more,
and composing two maps is compressing a hyperbox of length two. This file proves this for the two
maps read off a hyperbox of length two. Let `H` have length `2` in the direction `a`, let `v` be a
vertex at the layer `0`, write `e_a` for the unit vector in the direction `a`, and let `F` and `G`
be the slice maps of the two unit cubes above `v` and above `v + e_a`. Then the unit cube above `v`
of the compression of `H` along `a` (`TauCeti.ChainHyperbox.compress`) is the hypercube
(`TauCeti.ChainHypercube.ofFaceMap`) of the composite of `F` and `G`
(`TauCeti.ChainHyperbox.cube_compress_eq_ofFaceMap`). Its `0`-face is the bottom slice
(`TauCeti.ChainHyperbox.faceZero_cube_compress`), its `1`-face is the negative of the top slice
(`TauCeti.ChainHyperbox.faceOne_cube_compress`), and its face map is the composite of `F` and `G`,
the latter read as a map from the middle slice to the negative of the top one
(`TauCeti.ChainHypercube.Hom.negEquiv`). Over a ring of characteristic two these signs disappear,
and this is the statement of Manolescu and Ozsváth.

The hypercubes are compared as equal, not merely isomorphic. To make this possible the slices are
defined on an arbitrary family of vertices `p S` of the box equal to the vertices of a unit cube,
so that each can be stated on the very family of vertices on which the compression places it.

## Main definitions

* `TauCeti.ChainHyperbox.slice`: the hypercube of a hyperbox on a unit cube spanned by the
  directions other than `a`.
* `TauCeti.ChainHyperbox.sliceHom`: the map of hypercubes given by the arrows from one such slice
  to the next one in the direction `a`.

## Main results

* `TauCeti.ChainHyperbox.slice_eq_faceZero`, `TauCeti.ChainHyperbox.slice_eq_faceOne`: the slices
  on the vertices of a unit cube of the box are its two faces in the direction `a`.
* `TauCeti.ChainHyperbox.faceZero_cube_compress`, `TauCeti.ChainHyperbox.faceOne_cube_compress`:
  the faces of a unit cube of the compression along `a`.
* `TauCeti.ChainHyperbox.cube_compress_eq_ofFaceMap`: compressing a hyperbox of length two in the
  direction `a` gives the hypercube of the composite of its two slice maps.

## References

* C. Manolescu and P. Ozsváth, *Heegaard Floer homology and integer surgeries on links*,
  arXiv:1011.1317, Section 3 (hyperboxes of chain complexes, their compression, and chain maps of
  hypercubes as hypercubes of one dimension more).
-/

public section

open Finset Function

namespace TauCeti.ChainHyperbox

variable {ι : Type*} [DecidableEq ι] {a : ι}

/-- A lattice point between a vertex `w` and `w + 1` with the same coordinate as `w` in the
direction `a` is a vertex of the unit cube above `w` spanned by the other directions. -/
private theorem exists_cubeVertex_map_subtype_eq [Finite ι] {w u : ι → ℕ} (hwu : w ≤ u)
    (huw : u ≤ w + 1) (ha : u a = w a) :
    ∃ U : Finset {b // b ≠ a}, cubeVertex w (U.map (Embedding.subtype _)) = u := by
  obtain ⟨S, rfl⟩ := exists_cubeVertex_eq hwu huw
  have haS : a ∉ S := fun h ↦ by simp [h] at ha
  exact ⟨S.subtype (· ≠ a), by
    rw [subtype_map_of_mem fun _ hb ↦ ne_of_mem_of_not_mem hb haS]⟩

section Semiring

variable {R : Type*} {C : (ι → ℕ) → Type*} [Semiring R] [∀ v, AddCommMonoid (C v)]
  [∀ v, Module R (C v)] [Fintype ι] {d : ι → ℕ} (H : ChainHyperbox R C d)

variable (a) in
/-- **The slice of a hyperbox on a unit cube spanned by the directions other than `a`**: the
hypercube, indexed by the sets of the other directions, with the arrows `D_{p S, p T}` of `H`. The
vertices `p S` are those of the unit cube above some vertex `v` of the box, `p S = v + 1_S`
(`TauCeti.ChainHyperbox.arrow_slice`); they are taken as a parameter so that a slice can be stated
on any family of vertices equal to these, such as those on which a compression places it. -/
def slice (p : Finset {b // b ≠ a} → ι → ℕ)
    (hp : ∃ v, ∀ S, p S = cubeVertex v (S.map (Embedding.subtype _))) :
    ChainHypercube R fun S ↦ C (p S) where
  arrow S T := H.arrow (p S) (p T)
  arrow_eq_zero S T h := by
    obtain ⟨v, hv⟩ := hp
    exact H.arrow_eq_zero_of_not_le (by rwa [hv, hv, cubeVertex_le_cubeVertex_iff, map_subset_map])
  sum_arrow_comp_arrow_of_subset S T h := by
    -- On the vertices of the unit cube, this is the relation of its `0`-face in the direction `a`.
    obtain ⟨v, hv⟩ := hp
    obtain rfl := funext hv
    simpa only [ChainHypercube.arrow_faceZero, arrow_cube] using
      ((H.cube v).faceZero a).sum_arrow_comp_arrow_of_subset h

@[simp]
theorem arrow_slice (p : Finset {b // b ≠ a} → ι → ℕ)
    (hp : ∃ v, ∀ S, p S = cubeVertex v (S.map (Embedding.subtype _))) (S T : Finset {b // b ≠ a}) :
    (H.slice a p hp).arrow S T = H.arrow (p S) (p T) :=
  (rfl)

/-- The slice on the vertices `v + 1_S` is the `0`-face in the direction `a` of the unit cube above
`v`. -/
theorem slice_eq_faceZero (v : ι → ℕ) :
    H.slice a (fun S ↦ cubeVertex v (S.map (Embedding.subtype _))) ⟨v, fun _ ↦ rfl⟩ =
      (H.cube v).faceZero a := by
  ext S T : 3
  simp

/-- The slice on the vertices `v + 1_{a ∪ S}` is the `1`-face in the direction `a` of the unit
cube above `v`. -/
theorem slice_eq_faceOne (v : ι → ℕ) :
    H.slice a (fun S ↦ cubeVertex v (insert a (S.map (Embedding.subtype _))))
        ⟨update v a (v a + 1), cubeVertex_insert_map_subtype v⟩ =
      (H.cube v).faceOne a := by
  ext S T : 3
  simp

end Semiring

section AddCommGroup

variable {R : Type*} {C : (ι → ℕ) → Type*} [Semiring R] [∀ v, AddCommGroup (C v)]
  [∀ v, Module R (C v)] [Fintype ι] {d : ι → ℕ} (H : ChainHyperbox R C d)

variable (a) in
/-- **The slice map** of a hyperbox from the slice on the vertices `p S = v + 1_S` to the slice on
the vertices `q S = v + 1_{a ∪ S}` one layer up in the direction `a`: the map of hypercubes, from
the negative of the lower slice to the upper one, whose components are the arrows `D_{p S, q T}`
of `H` crossing the layer. These are the components of the face map in the direction `a` of the
unit cube above `v` (`TauCeti.ChainHypercube.faceMap`). -/
def sliceHom (p q : Finset {b // b ≠ a} → ι → ℕ) (v : ι → ℕ)
    (hp : ∀ S, p S = cubeVertex v (S.map (Embedding.subtype _)))
    (hq : ∀ S, q S = cubeVertex v (insert a (S.map (Embedding.subtype _)))) :
    ChainHypercube.Hom (-H.slice a p ⟨v, hp⟩)
      (H.slice a q ⟨update v a (v a + 1), fun S ↦ (hq S).trans (cubeVertex_insert_map_subtype v S)⟩)
    where
  arrow S T := H.arrow (p S) (q T)
  arrow_eq_zero S T h := H.arrow_eq_zero_of_not_le (by
    rwa [hp, hq, cubeVertex_le_cubeVertex_iff, map_subtype_subset_insert_map_subtype_iff])
  sum_comp_arrow_eq_sum_arrow_comp_of_subset S T h := by
    -- On the vertices of the unit cube, this is the relation of its face map in the direction `a`.
    obtain rfl := funext hp
    obtain rfl := funext hq
    simpa only [ChainHypercube.arrow_faceMap, ChainHypercube.arrow_faceZero,
      ChainHypercube.arrow_faceOne, ChainHypercube.arrow_neg, arrow_cube, arrow_slice] using
      ((H.cube v).faceMap a).sum_comp_arrow_eq_sum_arrow_comp_of_subset h

@[simp]
theorem arrow_sliceHom (p q : Finset {b // b ≠ a} → ι → ℕ) (v : ι → ℕ)
    (hp : ∀ S, p S = cubeVertex v (S.map (Embedding.subtype _)))
    (hq : ∀ S, q S = cubeVertex v (insert a (S.map (Embedding.subtype _))))
    (S T : Finset {b // b ≠ a}) :
    (H.sliceHom a p q v hp hq).arrow S T = H.arrow (p S) (q T) :=
  (rfl)

/-! ### Compressing a hyperbox of length two -/

omit [Fintype ι] in
/-- At the layer `0` in the direction `a`, the compression along `a` places the vertex `v + 1_S`
of a unit cube spanned by the other directions at itself. -/
theorem update_cubeVertex_map_subtype_of_eq_zero {v : ι → ℕ} (hv : v a = 0)
    (S : Finset {b // b ≠ a}) :
    update (cubeVertex v (S.map (Embedding.subtype _))) a
        (cubeVertex v (S.map (Embedding.subtype _)) a * d a) =
      cubeVertex v (S.map (Embedding.subtype _)) := by
  simp [hv, update_eq_self_iff]

omit [Fintype ι] in
/-- When the box has length `2` in the direction `a`, the compression along `a` places the vertex
`v + 1_{a ∪ S}` of the unit cube above a vertex `v` at the layer `0` at the vertex
`v + e_a + 1_{a ∪ S}` two layers up. -/
theorem update_cubeVertex_insert_map_subtype_of_eq_two (hd : d a = 2) {v : ι → ℕ} (hv : v a = 0)
    (S : Finset {b // b ≠ a}) :
    update (cubeVertex v (insert a (S.map (Embedding.subtype _)))) a
        (cubeVertex v (insert a (S.map (Embedding.subtype _))) a * d a) =
      cubeVertex (update v a 1) (insert a (S.map (Embedding.subtype _))) := by
  funext j
  by_cases hj : j = a
  · subst hj
    simp [hv, hd]
  · simp [hj]

/-- **A composite across two layers is a sum over the middle slice.** Let `x` lie one layer below
`w` in the direction `a`, and `y` one layer above it, with `w ≤ x` and `y ≤ w + 1` in the other
directions. The composites of the arrows of `H` from `x` to `y` across the two layers are the sum,
over the vertices `w + 1_U` of the unit cube above `w` spanned by the other directions, of
`D_{w + 1_U, y} ∘ D_{x, w + 1_U}`. -/
private theorem compositeArrow_one_eq_sum {x w y : ι → ℕ} (hx : x a + 1 = w a)
    (hy : w a + 1 = y a) (hxw : ∀ j, j ≠ a → w j ≤ x j) (hyw : ∀ j, j ≠ a → y j ≤ w j + 1) :
    H.compositeArrow a 1 x y = ∑ U : Finset {b // b ≠ a},
      H.arrow (cubeVertex w (U.map (Embedding.subtype _))) y ∘ₗ
        H.arrow x (cubeVertex w (U.map (Embedding.subtype _))) := by
  have hg : Injective fun U : Finset {b // b ≠ a} ↦ cubeVertex w (U.map (Embedding.subtype _)) :=
    (cubeVertex_injective w).comp (map_injective _)
  -- On the middle layer both steps cross a layer, and off it the first step does not.
  have hcross : ∀ u ∈ (Icc x y).filter fun u ↦ u a = w a,
      H.crossingArrow a u y ∘ₗ H.compositeArrow a 0 x u = H.arrow u y ∘ₗ H.arrow x u :=
    fun u hu ↦ by
      have := (mem_filter.1 hu).2
      rw [compositeArrow_zero, H.crossingArrow_eq_arrow (by omega),
        H.crossingArrow_eq_arrow (by omega)]
  rw [compositeArrow_succ, ← sum_image (f := fun u ↦ H.arrow u y ∘ₗ H.arrow x u) hg.injOn,
    ← sum_filter_of_ne (p := fun u ↦ u a = w a) fun u _ hu ↦ not_not.1 fun hua ↦ hu ?_,
    sum_congr rfl hcross]
  · -- The middle layer of the box between `x` and `y` is the image of the unit cube above `w`.
    refine sum_subset (fun u hu ↦ ?_) fun u hu hu' ↦ ?_
    · obtain ⟨hu, hua⟩ := mem_filter.1 hu
      obtain ⟨hxu, huy⟩ := mem_Icc.1 hu
      obtain ⟨U, rfl⟩ := exists_cubeVertex_map_subtype_eq (a := a) (w := w) (u := u)
        (fun j ↦ by
          by_cases hj : j = a
          · rw [hj, hua]
          · exact (hxw j hj).trans (hxu j))
        (fun j ↦ by
          by_cases hj : j = a
          · simp [hj, hua]
          · simpa using (huy j).trans (hyw j hj))
        hua
      exact mem_image_of_mem _ (mem_univ U)
    · obtain ⟨U, -, rfl⟩ := mem_image.1 hu
      have hxy : ¬(x ≤ cubeVertex w (U.map (Embedding.subtype _)) ∧
          cubeVertex w (U.map (Embedding.subtype _)) ≤ y) := fun h ↦
        hu' (mem_filter.2 ⟨mem_Icc.2 h, cubeVertex_map_subtype_self w U⟩)
      rcases not_and_or.1 hxy with h | h
      · rw [H.arrow_eq_zero_of_not_le h, LinearMap.comp_zero]
      · rw [H.arrow_eq_zero_of_not_le h, LinearMap.zero_comp]
  · rw [compositeArrow_zero, H.crossingArrow_eq_zero_of_ne (by omega), LinearMap.zero_comp]

/-- **The `0`-face of a unit cube of the compression along `a`**, above a vertex `v` at the layer
`0`, is the slice of `H` on the vertices of the unit cube above `v`, read on the vertices on which
the compression places them. -/
theorem faceZero_cube_compress (hi : 0 < d a) {v : ι → ℕ} (hv : v a = 0) :
    ((H.compress a hi).cube v).faceZero a =
      H.slice a (fun S ↦ update (cubeVertex v (S.map (Embedding.subtype _))) a
          (cubeVertex v (S.map (Embedding.subtype _)) a * d a))
        ⟨v, update_cubeVertex_map_subtype_of_eq_zero hv⟩ := by
  ext S T : 3
  rw [ChainHypercube.arrow_faceZero, arrow_cube, arrow_slice]
  exact H.arrow_compress_of_eq_zero hi (by simp [hv])

/-- **The `1`-face of a unit cube of the compression along `a`**, above a vertex `v` at the layer
`0` when `H` has length `2` in the direction `a`, is the negative of the slice of `H` on the
vertices of the unit cube above `v + 2 e_a`, read on the vertices on which the compression places
them. The sign is that of the arrows of the compression within its top layer
(`TauCeti.ChainHyperbox.arrow_compress_of_eq_one`). -/
theorem faceOne_cube_compress (hd : d a = 2) {v : ι → ℕ} (hv : v a = 0) :
    ((H.compress a (by omega)).cube v).faceOne a =
      -H.slice a (fun S ↦ update (cubeVertex v (insert a (S.map (Embedding.subtype _)))) a
          (cubeVertex v (insert a (S.map (Embedding.subtype _))) a * d a))
        ⟨_, fun S ↦ (update_cubeVertex_insert_map_subtype_of_eq_two hd hv S).trans
          (cubeVertex_insert_map_subtype _ S)⟩ := by
  ext S T : 3
  rw [ChainHypercube.arrow_faceOne, ChainHyperbox.arrow_cube, H.arrow_compress_of_eq_one _ (by
    simp [hv]), show d a - 1 = 1 by omega]
  simp

/-- **Compressing a hyperbox of length two composes its slice maps.** Let `H` have length `2` in
the direction `a`, and let `v` be a vertex at the layer `0`. Write `F` for the slice map from the
slice on the vertices `v + 1_S` to the slice on the vertices `v + e_a + 1_S`, and `G` for the slice
map from the latter to the slice on the vertices `v + 2 e_a + 1_S`
(`TauCeti.ChainHyperbox.sliceHom`). Then the unit cube above `v` of the compression of `H` along
`a` is the hypercube (`TauCeti.ChainHypercube.ofFaceMap`) of the composite of `F` and `G`, with `G`
read as a map from the middle slice to the negative of the top one
(`TauCeti.ChainHypercube.Hom.negEquiv`): its `0`-face is the bottom slice, its `1`-face is the
negative of the top slice, and its arrows from the one to the other are `∑_U G_{U,T} ∘ F_{S,U}`. -/
theorem cube_compress_eq_ofFaceMap (hd : d a = 2) {v : ι → ℕ} (hv : v a = 0) :
    (H.compress a (by omega)).cube v =
      ChainHypercube.ofFaceMap
        (C := fun S ↦ C (update (cubeVertex v S) a (cubeVertex v S a * d a)))
        ((ChainHypercube.Hom.negEquiv
          (H.sliceHom a (fun S ↦ cubeVertex (update v a 1) (S.map (Embedding.subtype _)))
            (fun S ↦ update (cubeVertex v (insert a (S.map (Embedding.subtype _)))) a
              (cubeVertex v (insert a (S.map (Embedding.subtype _))) a * d a))
            (update v a 1) (fun _ ↦ rfl)
            (update_cubeVertex_insert_map_subtype_of_eq_two hd hv))).comp
          (H.sliceHom a (fun S ↦ update (cubeVertex v (S.map (Embedding.subtype _))) a
              (cubeVertex v (S.map (Embedding.subtype _)) a * d a))
            (fun S ↦ cubeVertex (update v a 1) (S.map (Embedding.subtype _))) v
            (update_cubeVertex_map_subtype_of_eq_zero hv) fun S ↦ by
              rw [cubeVertex_insert_map_subtype, hv, zero_add])) := by
  refine ChainHypercube.ext_face a ?_ ?_ fun S T ↦ ?_
  · rw [ChainHypercube.faceZero_ofFaceMap]
    exact H.faceZero_cube_compress _ hv
  · rw [ChainHypercube.faceOne_ofFaceMap]
    exact H.faceOne_cube_compress hd hv
  · rw [ChainHypercube.arrow_faceMap_ofFaceMap, ChainHypercube.arrow_faceMap,
      ChainHyperbox.arrow_cube, H.arrow_compress_of_eq_zero_of_eq_one _
        ((cubeVertex_le_add_one v _).trans fun j ↦ by
          simpa using le_cubeVertex v (S.map (Embedding.subtype _)) j)
        (by simp [hv]) (by simp [hv]), show d a - 1 = 1 by omega,
      ChainHypercube.Hom.arrow_comp]
    simp only [ChainHypercube.Hom.arrow_negEquiv, arrow_sliceHom]
    refine H.compositeArrow_one_eq_sum (by simp [hv]) (by simp [hv, hd]) (fun j hj ↦ ?_)
      fun j hj ↦ ?_
    · simpa [update_of_ne hj] using le_cubeVertex v (S.map (Embedding.subtype _)) j
    · simpa [update_of_ne hj] using
        cubeVertex_le_add_one v (insert a (T.map (Embedding.subtype _))) j

end AddCommGroup

end TauCeti.ChainHyperbox
