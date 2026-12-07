/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Hypercube.Hyperbox
public import TauCeti.Algebra.Homology.Hypercube.MappingCone

/-!
# The layers of a hyperbox, and compression as composition

Fix a direction `a` of a hyperbox of chain complexes `H` and a lattice point `v`. For a set `S` of
the other directions, the lattice point `layerVertex a v k S` has `a`-th coordinate `k`, and the
coordinates of `v` in the other directions, raised by one in the directions of `S`. These points are
the vertices of a hypercube of chain complexes in the directions other than `a`, with the arrows of
`H`: the `k`-th layer of `H` in the direction `a` (`TauCeti.ChainHyperbox.layer`). The arrows of `H`
from the `k`-th layer to the `(k + 1)`-st form a map of hypercubes from the negative of the `k`-th
layer to the `(k + 1)`-st (`TauCeti.ChainHyperbox.layerMap`), the face map of the unit cubes
between them. So a hyperbox of length `m` in the direction `a` gives `m` maps of hypercubes between
consecutive layers, with the sign convention of `TauCeti.ChainHypercube.faceMap`.

**Compression as composition.** For a hyperbox of length two in the direction `a`, compressing along
`a` (`TauCeti.ChainHyperbox.compress`) composes these two maps: the unit cube of the compression
above `v`, for `v a = 0`, is the hypercube `TauCeti.ChainHypercube.ofFaceMap` of the composite of
the map from the layer `0` to the layer `1` with the map from the layer `1` to the layer `2`
(`TauCeti.ChainHyperbox.cube_compress_eq_ofFaceMap`). The sign of the second map is moved from its
source to its target by `TauCeti.ChainHypercube.Hom.negSwap`, so that the two maps compose; this
matches the sign `(-1)^(2 - 1)` that the compression puts on the arrows of the layer `2`. This is
the statement of Manolescu and Ozsváth that compressing a hyperbox of length two composes the maps
of hypercubes it is made of. The compression `TauCeti.ChainHyperbox.compression` of `H` along the
single direction `a` is by definition the unit cube above `0` of `H.compress a`, so it is described
by the case `v = 0`.

**Vertices given up to equality.** The vertex modules of a layer are `C (φ S)` for a function `φ`
that is only required to agree with `layerVertex a v k` up to equality. This lets the layers `0` and
`2` above be given on the vertices of the faces of the compression, which are equal but not
definitionally equal to `layerVertex a v 0` and `layerVertex a v 2`, so that the comparison is an
equality of hypercubes rather than one up to transport along these equalities.

## Main definitions

* `TauCeti.ChainHyperbox.layerVertex a v k S`: the vertices of the layers in the direction `a`.
* `TauCeti.ChainHyperbox.layer`: the hypercube of the `k`-th layer in the direction `a`.
* `TauCeti.ChainHyperbox.layerMap`: the map of hypercubes from the `k`-th layer to the
  `(k + 1)`-st given by the arrows of the hyperbox.

## Main results

* `TauCeti.ChainHyperbox.faceZero_cube_update`, `TauCeti.ChainHyperbox.faceOne_cube_update`,
  `TauCeti.ChainHyperbox.arrow_faceMap_cube_update`: the layers and the maps between them are the
  faces and the face maps of the unit cubes of the hyperbox.
* `TauCeti.ChainHyperbox.compositeArrow_one_eq_sum`: the composites across two layers are the
  components of the composite of the two layer maps.
* `TauCeti.ChainHyperbox.cube_compress_eq_ofFaceMap`: compressing a hyperbox of length two in a
  direction composes its two layer maps.

## References

* C. Manolescu and P. Ozsváth, *Heegaard Floer homology and integer surgeries on links*,
  arXiv:1011.1317, Section 3 (hyperboxes of chain complexes and their compression).
-/

public section

open Finset Function

namespace TauCeti.ChainHyperbox

variable {ι : Type*} [DecidableEq ι] (a : ι)

/-! ### The vertices of the layers -/

/-- The vertex of the `k`-th layer in the direction `a` above `v` given by a set `S` of the other
directions: the coordinates in `S` are raised by one, and the `a`-th coordinate is `k`. -/
def layerVertex (v : ι → ℕ) (k : ℕ) (S : Finset {b // b ≠ a}) : ι → ℕ :=
  update (cubeVertex v (S.map (Embedding.subtype _))) a k

@[simp]
theorem layerVertex_apply_self (v : ι → ℕ) (k : ℕ) (S : Finset {b // b ≠ a}) :
    layerVertex a v k S a = k :=
  update_self ..

@[simp]
theorem layerVertex_apply_coe (v : ι → ℕ) (k : ℕ) (S : Finset {b // b ≠ a}) (b : {b // b ≠ a}) :
    layerVertex a v k S b = if b ∈ S then v b + 1 else v b := by
  rw [layerVertex, update_of_ne b.property, cubeVertex_apply]
  exact if_congr (mem_map' (Embedding.subtype _)) rfl rfl

/-- Outside the direction `a`, the vertices of the layers lie in the unit cube above `v`. -/
theorem layerVertex_apply_mem_Icc (v : ι → ℕ) (k : ℕ) (S : Finset {b // b ≠ a}) {j : ι}
    (hj : j ≠ a) : layerVertex a v k S j ∈ Set.Icc (v j) (v j + 1) := by
  have := layerVertex_apply_coe a v k S ⟨j, hj⟩
  simp only at this
  rw [this]
  split_ifs <;> simp

/-- The vertices of the `0`-face in the direction `a` of the unit cube above `update v a k` are the
vertices of the `k`-th layer. -/
theorem cubeVertex_update_map_subtype (v : ι → ℕ) (k : ℕ) (S : Finset {b // b ≠ a}) :
    cubeVertex (update v a k) (S.map (Embedding.subtype _)) = layerVertex a v k S := by
  funext j
  by_cases hj : j = a
  · subst hj
    simp
  · simp [layerVertex, cubeVertex_apply, update_of_ne hj]

theorem layerVertex_injective (v : ι → ℕ) (k : ℕ) : Injective (layerVertex a v k) := by
  rw [show layerVertex a v k = fun S ↦ cubeVertex (update v a k) (S.map (Embedding.subtype _)) from
    funext fun S ↦ (cubeVertex_update_map_subtype a v k S).symm]
  exact (cubeVertex_injective _).comp (map_injective _)

/-- Every lattice point with `a`-th coordinate `k` that lies in the unit cube above `v` outside the
direction `a` is a vertex of the `k`-th layer. -/
theorem exists_layerVertex_eq [Finite ι] {v u : ι → ℕ} {k : ℕ} (hu : u a = k)
    (hvu : ∀ j, j ≠ a → v j ≤ u j) (huv : ∀ j, j ≠ a → u j ≤ v j + 1) :
    ∃ S, layerVertex a v k S = u := by
  obtain ⟨S, rfl⟩ := exists_cubeVertex_eq (v := update v a k) (u := u)
    (fun j ↦ by rcases eq_or_ne j a with rfl | hj <;> simp [*])
    (fun j ↦ by rcases eq_or_ne j a with rfl | hj <;> simp [*])
  have haS : a ∉ S := fun haS ↦ by simp [haS] at hu
  refine ⟨S.subtype (· ≠ a), ?_⟩
  rw [← cubeVertex_update_map_subtype,
    subtype_map_of_mem fun j hj ↦ show j ≠ a from fun h ↦ haS (h ▸ hj)]

/-- The vertices of the `1`-face in the direction `a` of the unit cube above `update v a k` are the
vertices of the `(k + 1)`-st layer. -/
theorem cubeVertex_update_insert_map_subtype (v : ι → ℕ) (k : ℕ) (S : Finset {b // b ≠ a}) :
    cubeVertex (update v a k) (insert a (S.map (Embedding.subtype _))) =
      layerVertex a v (k + 1) S := by
  funext j
  by_cases hj : j = a
  · subst hj
    simp
  · simp [layerVertex, cubeVertex_apply, hj]

/-- A function equal to `layerVertex a v k` is the function giving the vertices of the `0`-face in
the direction `a` of the unit cube above `update v a k`. -/
theorem eq_cubeVertex_update_map_subtype {v : ι → ℕ} {k : ℕ} {φ : Finset {b // b ≠ a} → ι → ℕ}
    (hφ : ∀ S, φ S = layerVertex a v k S) :
    φ = fun S ↦ cubeVertex (update v a k) (S.map (Embedding.subtype _)) :=
  funext fun S ↦ (hφ S).trans (cubeVertex_update_map_subtype a v k S).symm

/-- A function equal to `layerVertex a v (k + 1)` is the function giving the vertices of the
`1`-face in the direction `a` of the unit cube above `update v a k`. -/
theorem eq_cubeVertex_update_insert_map_subtype {v : ι → ℕ} {k : ℕ}
    {ψ : Finset {b // b ≠ a} → ι → ℕ} (hψ : ∀ S, ψ S = layerVertex a v (k + 1) S) :
    ψ = fun S ↦ cubeVertex (update v a k) (insert a (S.map (Embedding.subtype _))) :=
  funext fun S ↦ (hψ S).trans (cubeVertex_update_insert_map_subtype a v k S).symm

/-- The vertices of the `0`-face in the direction `a` of the unit cube above `v` of the compression
along `a`, read in the hyperbox, are the vertices of the layer `0`, if `v a = 0`. -/
theorem update_cubeVertex_map_subtype_mul {v : ι → ℕ} (hv : v a = 0) (m : ℕ)
    (S : Finset {b // b ≠ a}) :
    update (cubeVertex v (S.map (Embedding.subtype _))) a
        (cubeVertex v (S.map (Embedding.subtype _)) a * m) =
      layerVertex a v 0 S := by
  simp [layerVertex, hv]

/-- The vertices of the `1`-face in the direction `a` of the unit cube above `v` of the compression
along `a`, read in the hyperbox, are the vertices of the layer `m`, the last one, if `v a = 0`. -/
theorem update_cubeVertex_insert_map_subtype_mul {v : ι → ℕ} (hv : v a = 0) {m k : ℕ}
    (hm : m = k) (S : Finset {b // b ≠ a}) :
    update (cubeVertex v (insert a (S.map (Embedding.subtype _)))) a
        (cubeVertex v (insert a (S.map (Embedding.subtype _))) a * m) =
      layerVertex a v k S := by
  subst hm
  funext j
  by_cases hj : j = a
  · subst hj
    simp [layerVertex, hv]
  · simp [layerVertex, cubeVertex_apply, hj]

/-! ### The layers and the maps between them -/

variable [Fintype ι] {R : Type*} [Semiring R] {C : (ι → ℕ) → Type*}

section AddCommMonoid

variable [∀ v, AddCommMonoid (C v)] [∀ v, Module R (C v)] {d : ι → ℕ} (H : ChainHyperbox R C d)

/-- **The `k`-th layer of a hyperbox in the direction `a`** above `v`: the hypercube of chain
complexes in the directions other than `a` on the vertices `φ S = layerVertex a v k S`, with the
arrows of `H`. It is the `0`-face in the direction `a` of the unit cube above `update v a k`.

The vertices are given by any function `φ` equal to `layerVertex a v k`, so that the vertex modules
`C (φ S)` can be chosen to agree definitionally with those of another construction; take
`φ = layerVertex a v k` otherwise. -/
def layer {v : ι → ℕ} {k : ℕ} (φ : Finset {b // b ≠ a} → ι → ℕ)
    (hφ : ∀ S, φ S = layerVertex a v k S) : ChainHypercube R fun S ↦ C (φ S) where
  arrow S T := H.arrow (φ S) (φ T)
  arrow_eq_zero S T h := by
    obtain rfl := eq_cubeVertex_update_map_subtype a hφ
    simpa using ((H.cube (update v a k)).faceZero a).arrow_eq_zero h
  sum_arrow_comp_arrow_of_subset S T h := by
    obtain rfl := eq_cubeVertex_update_map_subtype a hφ
    simpa using ((H.cube (update v a k)).faceZero a).sum_arrow_comp_arrow_of_subset h

@[simp]
theorem arrow_layer {v : ι → ℕ} {k : ℕ} (φ : Finset {b // b ≠ a} → ι → ℕ)
    (hφ : ∀ S, φ S = layerVertex a v k S) (S T : Finset {b // b ≠ a}) :
    (H.layer a φ hφ).arrow S T = H.arrow (φ S) (φ T) :=
  (rfl)

/-- The `k`-th layer in the direction `a` above `v` is the `0`-face in the direction `a` of the unit
cube above `update v a k`. -/
theorem faceZero_cube_update (v : ι → ℕ) (k : ℕ) :
    (H.cube (update v a k)).faceZero a =
      H.layer a (fun S ↦ cubeVertex (update v a k) (S.map (Embedding.subtype _)))
        (cubeVertex_update_map_subtype a v k) := by
  ext S T : 3
  simp

/-- The `(k + 1)`-st layer in the direction `a` above `v` is the `1`-face in the direction `a` of
the unit cube above `update v a k`. -/
theorem faceOne_cube_update (v : ι → ℕ) (k : ℕ) :
    (H.cube (update v a k)).faceOne a =
      H.layer a (fun S ↦ cubeVertex (update v a k) (insert a (S.map (Embedding.subtype _))))
        (cubeVertex_update_insert_map_subtype a v k) := by
  ext S T : 3
  simp

/-! ### Composites across two layers -/

/-- **The composites across two layers are the components of the composite of the layer maps**:
from the vertex `p` of the `k`-th layer at `S` to the vertex `q` of the `(k + 2)`-nd layer at `T`,
the composite of the arrows of `H` across the two layers in the direction `a` is the sum over the
vertices of the `(k + 1)`-st layer of the composites of the arrows through them. -/
theorem compositeArrow_one_eq_sum {v p q : ι → ℕ} {k : ℕ} {S T : Finset {b // b ≠ a}}
    (hp : p = layerVertex a v k S) (hq : q = layerVertex a v (k + 2) T) :
    H.compositeArrow a 1 p q =
      ∑ U, H.arrow (layerVertex a v (k + 1) U) q ∘ₗ H.arrow p (layerVertex a v (k + 1) U) := by
  subst hp hq
  rw [← sum_image (f := fun u ↦ H.arrow u (layerVertex a v (k + 2) T) ∘ₗ
      H.arrow (layerVertex a v k S) u) fun U _ U' _ h ↦ layerVertex_injective a v (k + 1) h,
    H.compositeArrow_succ a 0]
  simp only [compositeArrow_zero]
  -- Both sums run over the lattice points between `p` and `q` in the `(k + 1)`-st layer.
  set s := Icc (layerVertex a v k S) (layerVertex a v (k + 2) T)
  set t := univ.image fun U ↦ layerVertex a v (k + 1) U
  rw [← sum_subset (inter_subset_left (s₁ := s) (s₂ := t)) fun u hu hu' ↦ ?_,
    ← sum_subset (inter_subset_right (s₁ := s) (s₂ := t)) fun u hu hu' ↦ ?_]
  · refine sum_congr rfl fun u hu ↦ ?_
    obtain ⟨U, -, rfl⟩ := mem_image.1 (mem_inter.1 hu).2
    rw [H.crossingArrow_eq_arrow (by simp), H.crossingArrow_eq_arrow (by simp)]
  · -- Outside the box between `p` and `q`, one of the two arrows vanishes.
    rcases not_and_or.1 (mt mem_Icc.2 fun h ↦ hu' (mem_inter.2 ⟨h, hu⟩)) with h | h
    · rw [H.arrow_eq_zero_of_not_le h, LinearMap.comp_zero]
    · rw [H.arrow_eq_zero_of_not_le h, LinearMap.zero_comp]
  · -- Off the `(k + 1)`-st layer, the first arrow does not cross a layer.
    obtain ⟨h₁, h₂⟩ := mem_Icc.1 hu
    rw [H.crossingArrow_eq_zero_of_ne (v := layerVertex a v k S) (w := u)
      fun hua ↦ hu' (mem_inter.2 ⟨hu, ?_⟩), LinearMap.comp_zero]
    obtain ⟨U, rfl⟩ := exists_layerVertex_eq a (k := k + 1) (by simpa using hua)
      (fun j hj ↦ (layerVertex_apply_mem_Icc a v k S hj).1.trans (h₁ j))
      (fun j hj ↦ (h₂ j).trans (layerVertex_apply_mem_Icc a v (k + 2) T hj).2)
    exact mem_image_of_mem _ (mem_univ U)

end AddCommMonoid

section AddCommGroup

variable [∀ v, AddCommGroup (C v)] [∀ v, Module R (C v)] {d : ι → ℕ} (H : ChainHyperbox R C d)

/-- **The map from the `k`-th layer of a hyperbox to the `(k + 1)`-st** in the direction `a`,
above `v`: the arrows `D_{φ S, ψ T}` of `H`, as a map of hypercubes from the negative of the `k`-th
layer to the `(k + 1)`-st. It is the face map (`TauCeti.ChainHypercube.faceMap`) in the direction
`a` of the unit cube above `update v a k`; the sign makes the hyperbox relation the chain map
relation. -/
def layerMap {v : ι → ℕ} {k : ℕ} (φ ψ : Finset {b // b ≠ a} → ι → ℕ)
    (hφ : ∀ S, φ S = layerVertex a v k S) (hψ : ∀ S, ψ S = layerVertex a v (k + 1) S) :
    ChainHypercube.Hom (-H.layer a φ hφ) (H.layer a ψ hψ) where
  arrow S T := H.arrow (φ S) (ψ T)
  arrow_eq_zero S T h := by
    obtain rfl := eq_cubeVertex_update_map_subtype a hφ
    obtain rfl := eq_cubeVertex_update_insert_map_subtype a hψ
    simpa using ((H.cube (update v a k)).faceMap a).arrow_eq_zero h
  sum_comp_arrow_eq_sum_arrow_comp_of_subset S T h := by
    obtain rfl := eq_cubeVertex_update_map_subtype a hφ
    obtain rfl := eq_cubeVertex_update_insert_map_subtype a hψ
    simpa using ((H.cube (update v a k)).faceMap a).sum_comp_arrow_eq_sum_arrow_comp_of_subset h

@[simp]
theorem arrow_layerMap {v : ι → ℕ} {k : ℕ} (φ ψ : Finset {b // b ≠ a} → ι → ℕ)
    (hφ : ∀ S, φ S = layerVertex a v k S) (hψ : ∀ S, ψ S = layerVertex a v (k + 1) S)
    (S T : Finset {b // b ≠ a}) :
    (H.layerMap a φ ψ hφ hψ).arrow S T = H.arrow (φ S) (ψ T) :=
  (rfl)

/-- The map from the `k`-th layer to the `(k + 1)`-st in the direction `a` above `v` has the
components of the face map in the direction `a` of the unit cube above `update v a k`. -/
theorem arrow_faceMap_cube_update (v : ι → ℕ) (k : ℕ) (S T : Finset {b // b ≠ a}) :
    ((H.cube (update v a k)).faceMap a).arrow S T =
      (H.layerMap a (fun S ↦ cubeVertex (update v a k) (S.map (Embedding.subtype _)))
        (fun S ↦ cubeVertex (update v a k) (insert a (S.map (Embedding.subtype _))))
        (cubeVertex_update_map_subtype a v k) (cubeVertex_update_insert_map_subtype a v k)).arrow
        S T := by
  simp

/-! ### Compression as composition -/

variable {a}

/-- **Compressing a hyperbox of length two composes its layer maps.** Let `H` be a hyperbox with
`d a = 2`, and `v` a lattice point with `v a = 0`. The unit cube above `v` of the compression of `H`
along `a` is the hypercube (`TauCeti.ChainHypercube.ofFaceMap`) of the composite of the map from the
layer `0` to the layer `1` with the map from the layer `1` to the layer `2`, whose sign is moved to
its target by `TauCeti.ChainHypercube.Hom.negSwap`. The layers `0` and `2` are given on the vertices
of the faces of the compression, so that both sides are hypercubes on the same modules. -/
theorem cube_compress_eq_ofFaceMap (hd : d a = 2) {v : ι → ℕ} (hv : v a = 0) :
    (H.compress a (by omega)).cube v =
      ChainHypercube.ofFaceMap
        ((ChainHypercube.Hom.negSwap (H.layerMap a (layerVertex a v 1) _ (fun _ ↦ rfl)
            (update_cubeVertex_insert_map_subtype_mul a hv hd))).comp
          (H.layerMap a _ (layerVertex a v 1) (update_cubeVertex_map_subtype_mul a hv (d a))
            fun _ ↦ rfl)) := by
  have hi : 0 < d a := by omega
  have hS (S : Finset {b // b ≠ a}) : cubeVertex v (S.map (Embedding.subtype _)) a = 0 := by
    simp [hv]
  have hS' (S : Finset {b // b ≠ a}) :
      cubeVertex v (insert a (S.map (Embedding.subtype _))) a = 1 := by
    simp [hv]
  refine ChainHypercube.ext_face a ?_ ?_ fun S T ↦ ?_
  · rw [ChainHypercube.faceZero_ofFaceMap]
    ext S T : 3
    simp [H.arrow_compress_of_eq_zero hi (hS T)]
  · rw [ChainHypercube.faceOne_ofFaceMap]
    ext S T : 3
    simp [H.arrow_compress_of_eq_one hi (hS' S), hd]
  · rw [ChainHypercube.arrow_faceMap_ofFaceMap, ChainHypercube.arrow_faceMap,
      arrow_cube, H.arrow_compress_of_eq_zero_of_eq_one hi (fun j ↦ by
        simp only [cubeVertex_apply, Pi.add_apply, Pi.one_apply]
        split_ifs <;> omega) (hS S) (hS' T), show d a - 1 = 1 by omega,
      ChainHypercube.Hom.arrow_comp]
    simp only [ChainHypercube.Hom.arrow_negSwap, arrow_layerMap]
    exact H.compositeArrow_one_eq_sum a (update_cubeVertex_map_subtype_mul a hv (d a) S)
      (update_cubeVertex_insert_map_subtype_mul a hv (by omega) T)

end AddCommGroup

end TauCeti.ChainHyperbox
