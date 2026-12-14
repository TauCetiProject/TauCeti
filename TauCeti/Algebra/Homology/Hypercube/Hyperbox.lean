/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Pi.Interval
public import TauCeti.Algebra.Homology.Hypercube.Basic

/-!
# Hyperboxes of chain complexes and their compression

A hyperbox of chain complexes of size `d ∈ ℕ^ι`, in the sense of Manolescu and Ozsváth, has a
module `C v` at every lattice point `v` of the box `0 ≤ v ≤ d`, and an arrow `D_{v,w} : C v → C w`
for every pair of vertices of a unit cube of the box, `v ≤ w ≤ v + 1`, subject to the hypercube
relation on every unit cube:

`∑_{v ≤ u ≤ w} D_{u,w} ∘ D_{v,u} = 0` for all `v ≤ w ≤ v + 1` with `w ≤ d`.

So a hyperbox is a family of hypercubes of chain complexes, one on each unit cube of the box, which
agree on their common faces. Surgery hypercubes of link Floer homology are built from hyperboxes:
their arrows count holomorphic polygons in sequences of Heegaard diagrams that are only related by
elementary moves one step at a time, and the hypercube of a surgery is obtained by *compressing*
the hyperbox, composing the arrows along each direction.

**Unit cubes.** The unit cube of the box above a vertex `v` is a hypercube of chain complexes on
the vertices `v + 1_S`, `S ⊆ ι` (`TauCeti.ChainHyperbox.cube`, with the vertices
`TauCeti.ChainHyperbox.cubeVertex v S`), with the arrows of the hyperbox
(`TauCeti.ChainHyperbox.sum_Icc_arrow_comp_arrow`). A hyperbox of size `1` is a hypercube, its unit
cube at the origin.

**Compression along one direction.** Let `i` be a direction with `m = d i > 0`. The arrows crossing
one layer in direction `i` (`TauCeti.ChainHyperbox.crossingArrow`) compose along chains of
vertices `v = u₀ ≤ u₁ ≤ ⋯ ≤ uₖ ≤ w` crossing `k + 1` successive layers
(`TauCeti.ChainHyperbox.compositeArrow`). The compression of `H` along `i`
(`TauCeti.ChainHyperbox.compress`) is the hyperbox of size `d` with `d i` replaced by `1`, whose
vertices at the layers `0` and `1` in direction `i` are those of `H` at the layers `0` and `m`. Its
arrows within the layer `0` are those of `H`, its arrows within the layer `1` are those of `H`
within the layer `m` multiplied by the sign `(-1)^(m - 1)`, and its arrows from the layer `0` to
the layer `1` are the composites across all `m` layers; in one dimension it is the single composite
`D_{m-1,m} ∘ ⋯ ∘ D_{0,1}`. The sign appears because composites of arrows that anticommute with the
vertex differentials commute with them when there is an even number of them
(`TauCeti.ChainHyperbox.arrow_compress_of_eq_one`). Over a ring of characteristic two this sign is
`1`, and the compression is that of Manolescu and Ozsváth, who work over `𝔽₂`.

**Compression into a hypercube.** Compressing along the directions of a list `l`, in order
(`TauCeti.ChainHyperbox.compressList`), gives a hyperbox whose size is `1` in each direction of `l`
(`TauCeti.ChainHyperbox.sizeList_apply`), with the vertices of the original box at the
corresponding corners (`TauCeti.ChainHyperbox.stretchList_apply`). When `l` lists every
direction, its unit cube at the origin is the compression of `H` into a hypercube of chain
complexes (`TauCeti.ChainHyperbox.compression`). The result may depend on the order of the
directions, through the chains that the successive composites count.

## Main definitions

* `TauCeti.ChainHyperbox R C d`: the hyperbox structures of size `d` on the modules `C v`.
* `TauCeti.ChainHyperbox.cube`: the hypercube on the unit cube above a vertex.
* `TauCeti.ChainHyperbox.crossingArrow`, `TauCeti.ChainHyperbox.compositeArrow`: the arrows
  crossing one layer in a direction, and their composites across several layers.
* `TauCeti.ChainHyperbox.compress`: the compression along one direction.
* `TauCeti.ChainHyperbox.compressList`, `TauCeti.ChainHyperbox.compression`: the compression along
  several directions, and into a hypercube.

## Main results

* `TauCeti.ChainHyperbox.sum_Icc_arrow_comp_arrow`: the hyperbox relation on every unit cube.
* `TauCeti.ChainHyperbox.arrow_comp_arrow_self`: the vertices of a hyperbox are chain complexes.
* `TauCeti.ChainHyperbox.compositeArrow_eq_zero`: a composite across `k + 1` layers vanishes
  unless it goes up by exactly `k + 1` in its direction and ends in the box.
* `TauCeti.ChainHyperbox.sum_compositeArrow_arrow_add_zsmul_sum_arrow_compositeArrow`: the
  compression identity, the relation between the composites across `k + 1` layers and the arrows.
* `TauCeti.ChainHyperbox.sizeList_eq_one`, `TauCeti.ChainHyperbox.stretchList_cubeVertex_zero`: the
  compression along every direction has size one, and its vertices are the corners of the box.
* `TauCeti.ChainHyperbox.arrow_compress_of_eq_zero`,
  `TauCeti.ChainHyperbox.arrow_compress_of_eq_one`,
  `TauCeti.ChainHyperbox.arrow_compress_of_eq_zero_of_eq_one`: the arrows of the compression.

## References

* C. Manolescu and P. Ozsváth, *Heegaard Floer homology and integer surgeries on links*,
  arXiv:1011.1317, Section 3 (hyperboxes of chain complexes and their compression).
-/

public section

open Finset

namespace TauCeti

variable {ι : Type*} [DecidableEq ι]

/-! ### Hyperboxes -/

section Hyperbox

variable [Fintype ι] (R : Type*) (C : (ι → ℕ) → Type*) [Semiring R] [∀ v, AddCommMonoid (C v)]
  [∀ v, Module R (C v)]

/-- A **hyperbox of chain complexes** of size `d` on the modules `C v` at the lattice points `v` of
the box `0 ≤ v ≤ d`: arrows `D_{v,w} : C v → C w`, vanishing unless `v ≤ w ≤ v + 1` and `w ≤ d`,
such that `∑_{v ≤ u ≤ w} D_{u,w} ∘ D_{v,u} = 0` on every unit cube `v ≤ w ≤ v + 1` of the box
(Manolescu–Ozsváth). The arrows are recorded for all pairs of lattice points, so that a hyperbox is
determined by its arrows. -/
@[ext]
structure ChainHyperbox (d : ι → ℕ) where
  /-- The arrow from the vertex `v` to the vertex `w`; it vanishes unless `v ≤ w ≤ v + 1` and
  `w ≤ d`. -/
  arrow (v w : ι → ℕ) : C v →ₗ[R] C w
  arrow_eq_zero ⦃v w : ι → ℕ⦄ : ¬(v ≤ w ∧ w ≤ v + 1 ∧ w ≤ d) → arrow v w = 0
  sum_Icc_arrow_comp_arrow_of_le ⦃v w : ι → ℕ⦄ : v ≤ w → w ≤ v + 1 → w ≤ d →
    ∑ u ∈ Icc v w, arrow u w ∘ₗ arrow v u = 0

end Hyperbox

namespace ChainHyperbox

/-! ### The vertices of a unit cube -/

/-- The vertex `v + 1_S` of the unit cube above `v` given by a set `S` of directions: the
coordinates in `S` are raised by one. -/
def cubeVertex (v : ι → ℕ) (S : Finset ι) : ι → ℕ :=
  fun j ↦ if j ∈ S then v j + 1 else v j

@[simp]
theorem cubeVertex_apply (v : ι → ℕ) (S : Finset ι) (j : ι) :
    cubeVertex v S j = if j ∈ S then v j + 1 else v j :=
  (rfl)

theorem le_cubeVertex (v : ι → ℕ) (S : Finset ι) : v ≤ cubeVertex v S := fun j ↦ by
  simp only [cubeVertex_apply]
  split_ifs <;> omega

theorem cubeVertex_le_add_one (v : ι → ℕ) (S : Finset ι) : cubeVertex v S ≤ v + 1 := fun j ↦ by
  simp only [cubeVertex_apply, Pi.add_apply, Pi.one_apply]
  split_ifs <;> omega

@[simp]
theorem cubeVertex_le_cubeVertex_iff {v : ι → ℕ} {S T : Finset ι} :
    cubeVertex v S ≤ cubeVertex v T ↔ S ⊆ T := by
  refine ⟨fun h j hj ↦ ?_, fun h j ↦ ?_⟩
  · have := h j
    simp only [cubeVertex_apply, hj, ↓reduceIte] at this
    by_contra hjT
    simp only [hjT, ↓reduceIte] at this
    omega
  · simp only [cubeVertex_apply]
    by_cases hjS : j ∈ S
    · simp [hjS, h hjS]
    · split_ifs <;> omega

theorem cubeVertex_injective (v : ι → ℕ) : Function.Injective (cubeVertex v) := fun _ _ h ↦
  (cubeVertex_le_cubeVertex_iff.1 h.le).antisymm (cubeVertex_le_cubeVertex_iff.1 h.ge)

/-- The vertices of a unit cube spanned by the directions other than `a` keep the coordinate of
their base in the direction `a`. -/
theorem cubeVertex_map_subtype_self {a : ι} (v : ι → ℕ) (S : Finset {b // b ≠ a}) :
    cubeVertex v (S.map (Function.Embedding.subtype _)) a = v a := by
  simp [S.notMem_map_subtype_of_not_property (not_not_intro rfl)]

/-- Raising a vertex of a unit cube in the direction `a` moves it to the cube one layer up. -/
theorem cubeVertex_insert_map_subtype {a : ι} (v : ι → ℕ) (S : Finset {b // b ≠ a}) :
    cubeVertex v (insert a (S.map (Function.Embedding.subtype _))) =
      cubeVertex (Function.update v a (v a + 1)) (S.map (Function.Embedding.subtype _)) := by
  funext j
  by_cases hj : j = a
  · subst hj
    simp
  · simp [hj]

/-- Raising a vertex of the unit cube above `v` with its `a`-coordinate set to `j` in the
direction `a` moves it to the cube above `v` with its `a`-coordinate set to `j + 1`. -/
theorem cubeVertex_update_insert_map_subtype {a : ι} (v : ι → ℕ) (j : ℕ)
    (S : Finset {b // b ≠ a}) :
    cubeVertex (Function.update v a j) (insert a (S.map (Function.Embedding.subtype _))) =
      cubeVertex (Function.update v a (j + 1)) (S.map (Function.Embedding.subtype _)) := by
  rw [cubeVertex_insert_map_subtype, Function.update_self, Function.update_idem]

/-- The vertex of the unit cube above `v` given by the empty set of directions is `v`. -/
@[simp]
theorem cubeVertex_empty (v : ι → ℕ) : cubeVertex v ∅ = v :=
  funext fun j ↦ by simp

variable [Fintype ι]

/-- The coordinates of the vertex `v + 1_S` of the unit cube above `v` sum to those of `v` plus the
number of directions in `S`. -/
theorem sum_cubeVertex (v : ι → ℕ) (S : Finset ι) : ∑ j, cubeVertex v S j = ∑ j, v j + #S := by
  have h (j : ι) : cubeVertex v S j = v j + if j ∈ S then 1 else 0 := by
    simp only [cubeVertex_apply]
    split_ifs <;> simp
  simp_rw [h, sum_add_distrib, sum_boole]
  simp

omit [Fintype ι] in
/-- Every lattice point between `v` and `v + 1` is a vertex of the unit cube above `v`. -/
theorem exists_cubeVertex_eq [Finite ι] {v u : ι → ℕ} (hvu : v ≤ u) (hu : u ≤ v + 1) :
    ∃ S, cubeVertex v S = u := by
  have := Fintype.ofFinite ι
  refine ⟨univ.filter fun j ↦ u j ≠ v j, funext fun j ↦ ?_⟩
  have h₁ : v j ≤ u j := hvu j
  have h₂ : u j ≤ v j + 1 := by simpa using hu j
  simp only [cubeVertex_apply, mem_filter, mem_univ, true_and]
  split_ifs <;> omega

omit [Fintype ι] in
/-- A lattice point between a vertex `w` and `w + 1` with the same coordinate as `w` in the
direction `a` is a vertex of the unit cube above `w` spanned by the other directions. -/
theorem exists_cubeVertex_map_subtype_eq [Finite ι] {a : ι} {w u : ι → ℕ} (hwu : w ≤ u)
    (huw : u ≤ w + 1) (ha : u a = w a) :
    ∃ U : Finset {b // b ≠ a}, cubeVertex w (U.map (Function.Embedding.subtype _)) = u := by
  obtain ⟨S, rfl⟩ := exists_cubeVertex_eq hwu huw
  have haS : a ∉ S := fun h ↦ by simp [h] at ha
  exact ⟨S.subtype (· ≠ a), by
    rw [subtype_map_of_mem fun _ hb ↦ ne_of_mem_of_not_mem hb haS]⟩

omit [Fintype ι] [DecidableEq ι] in
/-- A lattice point `w` lies below `v + 1` if it does so in a direction `i` and in every other
direction. -/
private theorem le_add_one_of_forall_ne {i : ι} {v w : ι → ℕ} (hw : ∀ j, j ≠ i → w j ≤ v j + 1)
    (hi : w i ≤ v i + 1) : w ≤ v + 1 := fun j ↦ by
  by_cases hj : j = i
  · subst hj
    simpa using hi
  · simpa using hw j hj

section Semiring

variable {R : Type*} {C : (ι → ℕ) → Type*} [Semiring R] [∀ v, AddCommMonoid (C v)]
  [∀ v, Module R (C v)] {d : ι → ℕ} (H : ChainHyperbox R C d)

/-- An arrow vanishes unless it goes up. -/
theorem arrow_eq_zero_of_not_le {v w : ι → ℕ} (h : ¬v ≤ w) : H.arrow v w = 0 :=
  H.arrow_eq_zero fun h' ↦ h h'.1

/-- **The hyperbox relation** on every unit cube `v ≤ w ≤ v + 1`; it holds trivially when `w`
does not lie in the box, since all arrows to `w` vanish. -/
theorem sum_Icc_arrow_comp_arrow {v w : ι → ℕ} (hw : w ≤ v + 1) :
    ∑ u ∈ Icc v w, H.arrow u w ∘ₗ H.arrow v u = 0 := by
  by_cases hvw : v ≤ w
  · by_cases hwd : w ≤ d
    · exact H.sum_Icc_arrow_comp_arrow_of_le hvw hw hwd
    · exact sum_eq_zero fun u _ ↦ by
        rw [H.arrow_eq_zero fun h ↦ hwd h.2.2, LinearMap.zero_comp]
  · rw [Icc_eq_empty hvw, sum_empty]

/-- Elementwise form of `TauCeti.ChainHyperbox.sum_Icc_arrow_comp_arrow`. -/
theorem sum_Icc_arrow_comp_arrow_apply {v w : ι → ℕ} (hw : w ≤ v + 1) (x : C v) :
    ∑ u ∈ Icc v w, H.arrow u w (H.arrow v u x) = 0 := by
  simpa using LinearMap.congr_fun (H.sum_Icc_arrow_comp_arrow hw) x

/-- **The vertices of a hyperbox are chain complexes**: the arrow `D_{v,v}` squares to zero. -/
@[simp]
theorem arrow_comp_arrow_self (v : ι → ℕ) : H.arrow v v ∘ₗ H.arrow v v = 0 := by
  simpa using H.sum_Icc_arrow_comp_arrow (v := v) (w := v) fun j ↦ by simp

/-- Elementwise form of `TauCeti.ChainHyperbox.arrow_comp_arrow_self`: `D_{v,v} (D_{v,v} x) = 0`. -/
@[simp]
theorem arrow_comp_arrow_self_apply (v : ι → ℕ) (x : C v) : H.arrow v v (H.arrow v v x) = 0 :=
  LinearMap.congr_fun (H.arrow_comp_arrow_self v) x

/-! ### Unit cubes -/

/-- **The unit cube of a hyperbox above a vertex `v`** is a hypercube of chain complexes on the
vertices `v + 1_S`, with the arrows of the hyperbox. If the unit cube does not lie in the box, the
arrows to its vertices outside the box vanish. -/
def cube (v : ι → ℕ) : ChainHypercube R (fun S ↦ C (cubeVertex v S)) where
  arrow S T := H.arrow (cubeVertex v S) (cubeVertex v T)
  arrow_eq_zero _ _ h := H.arrow_eq_zero_of_not_le (mt cubeVertex_le_cubeVertex_iff.1 h)
  sum_arrow_comp_arrow_of_subset S T _ := by
    rw [← H.sum_Icc_arrow_comp_arrow ((cubeVertex_le_add_one v T).trans fun j ↦ by
        simpa using le_cubeVertex v S j),
      ← sum_image (f := fun u ↦ H.arrow u (cubeVertex v T) ∘ₗ H.arrow (cubeVertex v S) u)
        (cubeVertex_injective v).injOn]
    refine (sum_subset (fun u hu ↦ ?_) fun u _ hu ↦ ?_).symm
    · obtain ⟨hSu, huT⟩ := mem_Icc.1 hu
      obtain ⟨U, rfl⟩ := exists_cubeVertex_eq ((le_cubeVertex v S).trans hSu)
        (huT.trans (cubeVertex_le_add_one v T))
      exact mem_image_of_mem _ (mem_univ U)
    · rw [mem_Icc, not_and_or] at hu
      rcases hu with hu | hu
      · rw [H.arrow_eq_zero_of_not_le hu, LinearMap.comp_zero]
      · rw [H.arrow_eq_zero_of_not_le hu, LinearMap.zero_comp]

@[simp]
theorem arrow_cube (v : ι → ℕ) (S T : Finset ι) :
    (H.cube v).arrow S T = H.arrow (cubeVertex v S) (cubeVertex v T) :=
  (rfl)

/-! ### Composites across layers -/

variable (i : ι)

/-- The arrows of a hyperbox **crossing one layer in direction `i`**: the arrow `D_{v,w}` when
`w i = v i + 1`, and `0` otherwise. -/
def crossingArrow (v w : ι → ℕ) : C v →ₗ[R] C w :=
  if w i = v i + 1 then H.arrow v w else 0

/-- The **composites across `k + 1` layers in direction `i`**: the sum of the composites
`D_{u_k,w} ∘ ⋯ ∘ D_{u_1,u_2} ∘ D_{v,u_1}` over the chains `v ≤ u_1 ≤ ⋯ ≤ u_k ≤ w` of vertices
each of whose steps crosses one layer in direction `i`. -/
def compositeArrow : ℕ → (v w : ι → ℕ) → C v →ₗ[R] C w
  | 0, v, w => H.crossingArrow i v w
  | k + 1, v, w => ∑ u ∈ Icc v w, H.crossingArrow i u w ∘ₗ compositeArrow k v u

variable {i}

theorem crossingArrow_eq_arrow {v w : ι → ℕ} (h : w i = v i + 1) :
    H.crossingArrow i v w = H.arrow v w := by
  simp [crossingArrow, h]

theorem crossingArrow_eq_zero_of_ne {v w : ι → ℕ} (h : w i ≠ v i + 1) :
    H.crossingArrow i v w = 0 := by
  simp [crossingArrow, h]

variable (i) in
@[simp]
theorem compositeArrow_zero (v w : ι → ℕ) : H.compositeArrow i 0 v w = H.crossingArrow i v w :=
  (rfl)

variable (i) in
theorem compositeArrow_succ (k : ℕ) (v w : ι → ℕ) :
    H.compositeArrow i (k + 1) v w =
      ∑ u ∈ Icc v w, H.crossingArrow i u w ∘ₗ H.compositeArrow i k v u :=
  (rfl)

theorem crossingArrow_eq_zero_of_not_le {v w : ι → ℕ} (h : ¬v ≤ w) :
    H.crossingArrow i v w = 0 := by
  rw [crossingArrow, H.arrow_eq_zero_of_not_le h, ite_self]

/-- **A composite across `k + 1` layers goes up by exactly `k + 1` in its direction**: it vanishes
unless `v ≤ w`, `w` lies in the box and `w i = v i + k + 1`. -/
theorem compositeArrow_eq_zero {k : ℕ} {v w : ι → ℕ}
    (h : ¬(v ≤ w ∧ w ≤ d ∧ w i = v i + k + 1)) : H.compositeArrow i k v w = 0 := by
  induction k generalizing w with
  | zero =>
    simp only [compositeArrow_zero, crossingArrow]
    split_ifs with hw
    · exact H.arrow_eq_zero fun h' ↦ h ⟨h'.1, h'.2.2, by omega⟩
    · rfl
  | succ k ih =>
    refine sum_eq_zero fun u hu ↦ ?_
    by_cases hk : u i = v i + k + 1 ∧ u ≤ d
    · rw [crossingArrow]
      split_ifs with hw
      · rw [H.arrow_eq_zero fun h' ↦ h ⟨(mem_Icc.1 hu).1.trans (mem_Icc.1 hu).2, h'.2.2,
          by omega⟩, LinearMap.zero_comp]
      · rw [LinearMap.zero_comp]
    · rw [ih fun h' ↦ hk ⟨h'.2.2, h'.2.1⟩, LinearMap.comp_zero]

/-- Inside a unit cube of the box crossing one layer in direction `i`, from `v` to `w`, every
composite of two arrows splits as the part crossing the layer on its second step and the part
crossing it on its first. -/
private theorem arrow_arrow_eq_crossingArrow_add_crossingArrow {v u w : ι → ℕ} (hvu : v ≤ u)
    (huw : u ≤ w) (hw : w i = v i + 1) (x : C v) :
    H.arrow u w (H.arrow v u x) =
      H.crossingArrow i u w (H.arrow v u x) + H.arrow u w (H.crossingArrow i v u x) := by
  have h₁ : v i ≤ u i := hvu i
  have h₂ : u i ≤ w i := huw i
  rcases (show u i = v i ∨ u i = v i + 1 by omega) with h | h
  · rw [H.crossingArrow_eq_arrow (by omega), H.crossingArrow_eq_zero_of_ne (by omega),
      LinearMap.zero_apply, map_zero, add_zero]
  · rw [H.crossingArrow_eq_zero_of_ne (by omega), H.crossingArrow_eq_arrow h, LinearMap.zero_apply,
      zero_add]

/-- **The hyperbox relation on a unit cube crossing one layer in direction `i`**, split by the
step on which the layer is crossed. -/
private theorem sum_crossingArrow_arrow_add_sum_arrow_crossingArrow {v w : ι → ℕ}
    (hw : ∀ j, j ≠ i → w j ≤ v j + 1) (hwi : w i = v i + 1) (x : C v) :
    ∑ u ∈ Icc v w, H.crossingArrow i u w (H.arrow v u x) +
      ∑ u ∈ Icc v w, H.arrow u w (H.crossingArrow i v u x) = 0 := by
  rw [← sum_add_distrib,
    ← H.sum_Icc_arrow_comp_arrow_apply (le_add_one_of_forall_ne hw hwi.le) x]
  exact sum_congr rfl fun u hu ↦
    (H.arrow_arrow_eq_crossingArrow_add_crossingArrow (mem_Icc.1 hu).1 (mem_Icc.1 hu).2 hwi
      x).symm

/-- A sum over the lattice points between `a` and `c` of a function vanishing at the points not
above `b ≥ a` is the sum over the lattice points between `b` and `c`. -/
private theorem sum_Icc_eq_sum_Icc_left {M : Type*} [AddCommMonoid M] {a b c : ι → ℕ}
    (hab : a ≤ b) {f : (ι → ℕ) → M} (hf : ∀ x, ¬b ≤ x → f x = 0) :
    ∑ x ∈ Icc b c, f x = ∑ x ∈ Icc a c, f x :=
  sum_subset (Icc_subset_Icc_left hab) fun x hx hx' ↦
    hf x fun h ↦ hx' (mem_Icc.2 ⟨h, (mem_Icc.1 hx).2⟩)

/-- A sum over the lattice points between `a` and `c` of a function vanishing at the points not
below `b ≤ c` is the sum over the lattice points between `a` and `b`. -/
private theorem sum_Icc_eq_sum_Icc_right {M : Type*} [AddCommMonoid M] {a b c : ι → ℕ}
    (hbc : b ≤ c) {f : (ι → ℕ) → M} (hf : ∀ x, ¬x ≤ b → f x = 0) :
    ∑ x ∈ Icc a b, f x = ∑ x ∈ Icc a c, f x :=
  sum_subset (Icc_subset_Icc_right hbc) fun x hx hx' ↦
    hf x fun h ↦ hx' (mem_Icc.2 ⟨(mem_Icc.1 hx).1, h⟩)

/-- Expanding the composites across `k + 2` layers into `v`'s outgoing arrows by their last step. -/
private theorem sum_compositeArrow_succ_arrow (k : ℕ) {v w : ι → ℕ} (x : C v) :
    ∑ u ∈ Icc v w, H.compositeArrow i (k + 1) u w (H.arrow v u x) =
      ∑ u' ∈ Icc v w, H.crossingArrow i u' w
        (∑ u ∈ Icc v w, H.compositeArrow i k u u' (H.arrow v u x)) := by
  simp_rw [map_sum]
  rw [sum_comm]
  refine sum_congr rfl fun u hu ↦ ?_
  rw [compositeArrow_succ, LinearMap.sum_apply]
  simp only [LinearMap.comp_apply]
  exact sum_Icc_eq_sum_Icc_left (mem_Icc.1 hu).1 fun u' hu' ↦ by
    rw [H.compositeArrow_eq_zero fun h ↦ hu' h.1, LinearMap.zero_apply, map_zero]

/-- A composite across `k + 2` layers from `v` to `u' ≤ w`, as a sum over the lattice points
between `v` and `w`. -/
private theorem compositeArrow_succ_apply (k : ℕ) {v u' w : ι → ℕ} (hu'w : u' ≤ w) (x : C v) :
    H.compositeArrow i (k + 1) v u' x =
      ∑ u ∈ Icc v w, H.crossingArrow i u u' (H.compositeArrow i k v u x) := by
  rw [compositeArrow_succ, LinearMap.sum_apply]
  simp only [LinearMap.comp_apply]
  exact sum_Icc_eq_sum_Icc_right hu'w fun u hu ↦ by
    rw [H.crossingArrow_eq_zero_of_not_le hu, LinearMap.zero_apply]

end Semiring

/-! ### The compression identity -/

section AddCommGroup

variable {R : Type*} {C : (ι → ℕ) → Type*} [Semiring R] [∀ v, AddCommGroup (C v)]
  [∀ v, Module R (C v)] {d : ι → ℕ} (H : ChainHyperbox R C d) {i : ι}

/-- **The compression identity.** Let `v` and `w` be lattice points with `w ≤ v + 1` in every
direction other than `i`, and `w i = v i + k + 1`. Then the composites across the `k + 1` layers
from `v` to `w` satisfy
`∑_u P_{u,w} ∘ D_{v,u} + (-1)^k ∑_u D_{u,w} ∘ P_{v,u} = 0`, where `P = H.compositeArrow i k`
and `D = H.arrow`. For `k = 0` this is the hyperbox relation on the unit cube from `v` to `w`. -/
theorem sum_compositeArrow_arrow_add_zsmul_sum_arrow_compositeArrow (k : ℕ)
    {v w : ι → ℕ} (hw : ∀ j, j ≠ i → w j ≤ v j + 1) (hk : w i = v i + k + 1) (x : C v) :
    ∑ u ∈ Icc v w, H.compositeArrow i k u w (H.arrow v u x) +
      (-1 : ℤ) ^ k • ∑ u ∈ Icc v w, H.arrow u w (H.compositeArrow i k v u x) = 0 := by
  induction k generalizing w with
  | zero =>
    rw [pow_zero, one_smul]
    exact H.sum_crossingArrow_arrow_add_sum_arrow_crossingArrow hw hk x
  | succ k ih =>
    -- Both sums reduce to `∑_{u'} D_{u',w} ∘ P_{v,u'}` up to the sign `(-1)^k`: expand
    -- `P_{u,w}` by its last step, apply the identity across `k + 1` layers to the first steps,
    -- and the hyperbox relation to the unit cube of the last step.
    suffices key : ∑ u ∈ Icc v w, H.compositeArrow i (k + 1) u w (H.arrow v u x) =
        (-1 : ℤ) ^ k • ∑ u ∈ Icc v w, H.arrow u w (H.compositeArrow i (k + 1) v u x) by
      rw [key, pow_succ, mul_neg_one, neg_smul, add_neg_cancel]
    rw [H.sum_compositeArrow_succ_arrow]
    calc ∑ u' ∈ Icc v w, H.crossingArrow i u' w
            (∑ u ∈ Icc v w, H.compositeArrow i k u u' (H.arrow v u x))
        = ∑ u' ∈ Icc v w, -((-1 : ℤ) ^ k • H.crossingArrow i u' w
            (∑ u'' ∈ Icc v w, H.arrow u'' u' (H.compositeArrow i k v u'' x))) := by
          refine sum_congr rfl fun u' hu' ↦ ?_
          have hu'w := (mem_Icc.1 hu').2
          by_cases hcross : w i = u' i + 1
          · have h := ih (w := u') (fun j hj ↦ (hu'w j).trans (hw j hj)) (by omega)
            rw [sum_Icc_eq_sum_Icc_right hu'w fun u hu ↦ by
                rw [H.compositeArrow_eq_zero fun h ↦ hu h.1, LinearMap.zero_apply],
              sum_Icc_eq_sum_Icc_right (f := fun u ↦ H.arrow u u' (H.compositeArrow i k v u x))
                hu'w fun u hu ↦ by rw [H.arrow_eq_zero_of_not_le hu, LinearMap.zero_apply]] at h
            rw [eq_neg_of_add_eq_zero_left h, map_neg, map_zsmul]
          · simp [H.crossingArrow_eq_zero_of_ne hcross]
      _ = -((-1 : ℤ) ^ k • ∑ u'' ∈ Icc v w, ∑ u' ∈ Icc v w,
            H.crossingArrow i u' w (H.arrow u'' u' (H.compositeArrow i k v u'' x))) := by
          rw [sum_neg_distrib, ← smul_sum, sum_comm]
          simp_rw [map_sum]
      _ = (-1 : ℤ) ^ k • ∑ u'' ∈ Icc v w, ∑ u' ∈ Icc v w,
            H.arrow u' w (H.crossingArrow i u'' u' (H.compositeArrow i k v u'' x)) := by
          rw [← smul_neg, ← sum_neg_distrib]
          refine congrArg ((-1 : ℤ) ^ k • ·) (sum_congr rfl fun u'' hu'' ↦ ?_)
          have hvu'' := (mem_Icc.1 hu'').1
          by_cases hlayer : u'' i = v i + k + 1
          · have h := H.sum_crossingArrow_arrow_add_sum_arrow_crossingArrow
              (fun j hj ↦ (hw j hj).trans (Nat.add_le_add_right (hvu'' j) 1)) (by omega)
              (H.compositeArrow i k v u'' x)
            rw [sum_Icc_eq_sum_Icc_left hvu'' fun u' hu' ↦ by
                rw [H.arrow_eq_zero_of_not_le hu', LinearMap.zero_apply, map_zero],
              sum_Icc_eq_sum_Icc_left hvu'' fun u' hu' ↦ by
                rw [H.crossingArrow_eq_zero_of_not_le hu', LinearMap.zero_apply, map_zero]] at h
            exact neg_eq_of_add_eq_zero_right h
          · simp [H.compositeArrow_eq_zero fun h ↦ hlayer h.2.2]
      _ = (-1 : ℤ) ^ k • ∑ u' ∈ Icc v w, H.arrow u' w (H.compositeArrow i (k + 1) v u' x) := by
          rw [sum_comm]
          refine congrArg ((-1 : ℤ) ^ k • ·) (sum_congr rfl fun u' hu' ↦ ?_)
          rw [H.compositeArrow_succ_apply k (mem_Icc.1 hu').2, map_sum]

/-! ### Compression along one direction -/

variable (i) in
/-- The arrows of the compression along `i`, read on the vertices of `H` at the layers `0` and
`d i` in direction `i`: the arrows of `H` within the layer `0`, those within the layer `d i` with
the sign `(-1)^(d i - 1)`, and the composites across all layers from the layer `0` to the layer
`d i`. -/
private def compressArrow (v w : ι → ℕ) : C v →ₗ[R] C w :=
  if v i = w i then (if v i = 0 then H.arrow v w else (-1 : ℤ) ^ (d i - 1) • H.arrow v w)
  else if v i = 0 ∧ w i = d i then H.compositeArrow i (d i - 1) v w else 0

/-- The hyperbox relation for the arrows of the compression, on the vertices of `H`. -/
private theorem sum_Icc_compressArrow_compressArrow (hi : 0 < d i) {a b : ι → ℕ} (hab : a ≤ b)
    (hb : ∀ j, j ≠ i → b j ≤ a j + 1) (ha : a i = 0 ∨ a i = d i)
    (hb' : b i = 0 ∨ b i = d i) (x : C a) :
    ∑ u ∈ Icc a b, H.compressArrow i u b (H.compressArrow i a u x) = 0 := by
  have hai : a i ≤ b i := hab i
  by_cases hab' : a i = b i
  · -- Within a layer, both arrows carry the same sign, which squares to one.
    rw [← H.sum_Icc_arrow_comp_arrow_apply (le_add_one_of_forall_ne hb (by omega)) x]
    refine sum_congr rfl fun u hu ↦ ?_
    have hu₁ : a i ≤ u i := (mem_Icc.1 hu).1 i
    have hu₂ : u i ≤ b i := (mem_Icc.1 hu).2 i
    have hub : u i = b i := by omega
    by_cases hb₀ : b i = 0
    · simp [compressArrow, hab', hub, hb₀]
    · have hsq : (-1 : ℤ) ^ (d i - 1) * (-1) ^ (d i - 1) = 1 := by
        rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
      simp [compressArrow, hab', hub, hb₀, smul_smul, hsq]
  · -- Across the layers, this is the compression identity across `d i` layers.
    have ha₀ : a i = 0 := by omega
    have hbd' : b i = d i := by omega
    rw [← H.sum_compositeArrow_arrow_add_zsmul_sum_arrow_compositeArrow (d i - 1) hb (by omega)
      x, smul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun u hu ↦ ?_
    have hu₂ : u i ≤ b i := (mem_Icc.1 hu).2 i
    have hP₁ : u i ≠ 0 → H.compositeArrow i (d i - 1) u b = 0 := fun h ↦
      H.compositeArrow_eq_zero fun h' ↦ h (by omega)
    have hP₂ : u i ≠ d i → H.compositeArrow i (d i - 1) a u = 0 := fun h ↦
      H.compositeArrow_eq_zero fun h' ↦ h (by omega)
    have hd₀ : d i ≠ 0 := hi.ne'
    have hd₀' : 0 ≠ d i := hi.ne
    by_cases hu₀ : u i = 0
    · simp [compressArrow, ha₀, hu₀, hbd', hd₀', hP₂ (by omega)]
    · by_cases hud : u i = d i
      · simp [compressArrow, ha₀, hud, hbd', hd₀, hd₀', hP₁ hu₀]
      · simp [compressArrow, ha₀, hu₀, hud, hbd', hP₁ hu₀, hP₂ hud]

omit [Fintype ι] in
/-- Stretching by `d i` in direction `i` is monotone. -/
private theorem update_mul_le_update_mul {u u' : ι → ℕ} (h : u ≤ u') :
    Function.update u i (u i * d i) ≤ Function.update u' i (u' i * d i) :=
  update_le_update_iff.2 ⟨Nat.mul_le_mul_right _ (h i), fun j _ ↦ h j⟩

omit [Fintype ι] in
private theorem le_of_update_mul_le (hi : 0 < d i) {v w : ι → ℕ}
    (h : Function.update v i (v i * d i) ≤ Function.update w i (w i * d i)) : v ≤ w := by
  obtain ⟨h₁, h₂⟩ := update_le_update_iff.1 h
  rw [← Function.update_eq_self i v, ← Function.update_eq_self i w]
  exact update_le_update_iff.2 ⟨Nat.le_of_mul_le_mul_right h₁ hi, h₂⟩

omit [Fintype ι] in
private theorem le_add_one_of_update_mul_le (hi : 0 < d i) {v w : ι → ℕ}
    (h : Function.update w i (w i * d i) ≤ Function.update v i (v i * d i) + 1) :
    w ≤ v + 1 := by
  obtain ⟨h₁, h₂⟩ := update_le_iff.1 h
  rw [← Function.update_eq_self i (v + 1)]
  refine le_update_iff.2 ⟨?_, fun j hj ↦ by simpa [hj] using h₂ j hj⟩
  have h₁ : w i * d i ≤ v i * d i + 1 := by simpa using h₁
  have : w i < v i + 2 := Nat.lt_of_mul_lt_mul_right (a := d i) (by rw [add_mul]; omega)
  simp only [Pi.add_apply, Pi.one_apply]
  omega

omit [Fintype ι] in
private theorem le_update_one_of_update_mul_le (hi : 0 < d i) {w : ι → ℕ}
    (h : Function.update w i (w i * d i) ≤ d) : w ≤ Function.update d i 1 := by
  obtain ⟨h₁, h₂⟩ := update_le_iff.1 h
  exact le_update_iff.2 ⟨Nat.le_of_mul_le_mul_right (by rwa [one_mul]) hi, h₂⟩

/-- Summing over the lattice points between `v` and `w` the values of a function at their
stretches by `d i` in direction `i` is summing it over the lattice points between the stretches of
`v` and `w`, if it vanishes at the points whose `i`-th coordinate is not a multiple of `d i`. -/
private theorem sum_Icc_update_mul {M : Type*} [AddCommMonoid M] (hi : 0 < d i) (v w : ι → ℕ)
    {f : (ι → ℕ) → M} (hf : ∀ u ∈ Icc (Function.update v i (v i * d i))
      (Function.update w i (w i * d i)), ¬d i ∣ u i → f u = 0) :
    ∑ u ∈ Icc v w, f (Function.update u i (u i * d i)) =
      ∑ u ∈ Icc (Function.update v i (v i * d i)) (Function.update w i (w i * d i)), f u := by
  rw [← sum_image fun u _ u' _ h ↦ ?_]
  · refine sum_subset (fun u hu ↦ ?_) fun u hu hu' ↦ hf u hu fun hdvd ↦ hu' ?_
    · obtain ⟨u', hu', rfl⟩ := mem_image.1 hu
      exact mem_Icc.2 ⟨update_mul_le_update_mul (mem_Icc.1 hu').1,
        update_mul_le_update_mul (mem_Icc.1 hu').2⟩
    · obtain ⟨hvu, huw⟩ := mem_Icc.1 hu
      obtain ⟨hvu₁, hvu₂⟩ := update_le_iff.1 hvu
      obtain ⟨huw₁, huw₂⟩ := le_update_iff.1 huw
      refine mem_image.2 ⟨Function.update u i (u i / d i), mem_Icc.2
        ⟨le_update_iff.2 ⟨(Nat.le_div_iff_mul_le hi).2 hvu₁, hvu₂⟩,
          update_le_iff.2 ⟨Nat.div_le_of_le_mul (by rwa [mul_comm]), huw₂⟩⟩, ?_⟩
      rw [Function.update_self, Function.update_idem, Nat.div_mul_cancel hdvd,
        Function.update_eq_self]
  · exact le_antisymm (le_of_update_mul_le hi h.le) (le_of_update_mul_le hi h.ge)

variable (i) in
/-- **The compression of a hyperbox along the direction `i`**, for `d i > 0`: the hyperbox of size
`d` with `d i` replaced by `1`, whose vertex `v` is the vertex of `H` with the same coordinates
except the `i`-th, multiplied by `d i`. So its layers `0` and `1` in direction `i` are the layers
`0` and `d i` of `H`. Its arrows within the layer `0` are those of `H`
(`TauCeti.ChainHyperbox.arrow_compress_of_eq_zero`), those within the layer `1` are those of `H`
with the sign `(-1)^(d i - 1)` (`TauCeti.ChainHyperbox.arrow_compress_of_eq_one`), and those from
the layer `0` to the layer `1` are the composites of the arrows of `H` across all `d i` layers
(`TauCeti.ChainHyperbox.arrow_compress_of_eq_zero_of_eq_one`). -/
def compress (hi : 0 < d i) :
    ChainHyperbox R (fun v ↦ C (Function.update v i (v i * d i))) (Function.update d i 1) where
  arrow v w := if v ≤ w ∧ w ≤ v + 1 ∧ w ≤ Function.update d i 1 then
    H.compressArrow i (Function.update v i (v i * d i)) (Function.update w i (w i * d i)) else 0
  arrow_eq_zero _ _ h := by simp only [h, ↓reduceIte]
  sum_Icc_arrow_comp_arrow_of_le v w hvw hwv hwd := by
    ext x
    rw [LinearMap.sum_apply, LinearMap.zero_apply]
    have hwi : w i ≤ 1 := by simpa using hwd i
    -- Every pair of vertices of the unit cube from `v` to `w` is a step of the compression.
    have hstep : ∀ u ∈ Icc v w, (v ≤ u ∧ u ≤ v + 1 ∧ u ≤ Function.update d i 1) ∧
        (u ≤ w ∧ w ≤ u + 1 ∧ w ≤ Function.update d i 1) := fun u hu ↦
      ⟨⟨(mem_Icc.1 hu).1, (mem_Icc.1 hu).2.trans hwv, (mem_Icc.1 hu).2.trans hwd⟩,
        ⟨(mem_Icc.1 hu).2, hwv.trans fun j ↦ by simpa using (mem_Icc.1 hu).1 j, hwd⟩⟩
    let f : (ι → ℕ) → C (Function.update w i (w i * d i)) := fun u ↦ H.compressArrow i u
      (Function.update w i (w i * d i)) (H.compressArrow i (Function.update v i (v i * d i)) u x)
    rw [sum_congr rfl (g := fun u ↦ f (Function.update u i (u i * d i))) fun u hu ↦ by
      simp only [LinearMap.comp_apply, (hstep u hu).1, (hstep u hu).2, and_self, ↓reduceIte, f]]
    rw [sum_Icc_update_mul hi v w fun u _ hdvd ↦ ?_]
    · refine H.sum_Icc_compressArrow_compressArrow hi (update_mul_le_update_mul hvw)
        (fun j hj ↦ ?_) ?_ ?_ x
      · simpa [Function.update_of_ne hj] using hwv j
      · have : v i ≤ w i := hvw i
        rcases (show v i = 0 ∨ v i = 1 by omega) with h | h <;> simp [h]
      · rcases (show w i = 0 ∨ w i = 1 by omega) with h | h <;> simp [h]
    · -- The arrows of the compression vanish at the points that are not stretches.
      have hv : H.compressArrow i (Function.update v i (v i * d i)) u = 0 := by
        have h₁ : u i ≠ v i * d i := fun h ↦ hdvd ⟨v i, by rw [h, mul_comm]⟩
        have h₂ : u i ≠ d i := fun h ↦ hdvd (h ▸ dvd_rfl)
        simp [compressArrow, h₁.symm, h₂]
      simp [f, hv]

private theorem arrow_compress_of_le (hi : 0 < d i) {v w : ι → ℕ} (hvw : v ≤ w)
    (hwv : w ≤ v + 1) (hwd : w ≤ Function.update d i 1) :
    (H.compress i hi).arrow v w = H.compressArrow i (Function.update v i (v i * d i))
      (Function.update w i (w i * d i)) := by
  simp only [compress, hvw, hwv, hwd, and_self, ↓reduceIte]

/-- The arrows of the compression along `i` within the layer `0` are those of `H`. -/
theorem arrow_compress_of_eq_zero (hi : 0 < d i) {v w : ι → ℕ} (hw : w i = 0) :
    (H.compress i hi).arrow v w =
      H.arrow (Function.update v i (v i * d i)) (Function.update w i (w i * d i)) := by
  by_cases hstep : v ≤ w ∧ w ≤ v + 1 ∧ w ≤ Function.update d i 1
  · have hv : v i = 0 := Nat.eq_zero_of_le_zero (hw ▸ hstep.1 i)
    simp [H.arrow_compress_of_le hi hstep.1 hstep.2.1 hstep.2.2, compressArrow, hv, hw]
  · rw [(H.compress i hi).arrow_eq_zero hstep, H.arrow_eq_zero fun h ↦ hstep
      ⟨le_of_update_mul_le hi h.1, le_add_one_of_update_mul_le hi h.2.1,
        le_update_one_of_update_mul_le hi h.2.2⟩]

/-- The arrows of the compression along `i` within the layer `1` are those of `H` within the layer
`d i`, with the sign `(-1)^(d i - 1)`. -/
theorem arrow_compress_of_eq_one (hi : 0 < d i) {v w : ι → ℕ} (hv : v i = 1) :
    (H.compress i hi).arrow v w = (-1 : ℤ) ^ (d i - 1) •
      H.arrow (Function.update v i (v i * d i)) (Function.update w i (w i * d i)) := by
  by_cases hstep : v ≤ w ∧ w ≤ v + 1 ∧ w ≤ Function.update d i 1
  · have hw : w i = 1 := le_antisymm (by simpa using hstep.2.2 i) (hv ▸ hstep.1 i)
    simp [H.arrow_compress_of_le hi hstep.1 hstep.2.1 hstep.2.2, compressArrow, hv, hw, hi.ne']
  · rw [(H.compress i hi).arrow_eq_zero hstep, H.arrow_eq_zero fun h ↦ hstep
      ⟨le_of_update_mul_le hi h.1, le_add_one_of_update_mul_le hi h.2.1,
        le_update_one_of_update_mul_le hi h.2.2⟩, smul_zero]

/-- The arrows of the compression along `i` from the layer `0` to the layer `1` are the composites
of the arrows of `H` across all `d i` layers in direction `i`. -/
theorem arrow_compress_of_eq_zero_of_eq_one (hi : 0 < d i) {v w : ι → ℕ} (hwv : w ≤ v + 1)
    (hv : v i = 0) (hw : w i = 1) :
    (H.compress i hi).arrow v w = H.compositeArrow i (d i - 1)
      (Function.update v i (v i * d i)) (Function.update w i (w i * d i)) := by
  by_cases hstep : v ≤ w ∧ w ≤ Function.update d i 1
  · simp [H.arrow_compress_of_le hi hstep.1 hwv hstep.2, compressArrow, hv, hw, hi.ne]
  · rw [(H.compress i hi).arrow_eq_zero fun h ↦ hstep ⟨h.1, h.2.2⟩, H.compositeArrow_eq_zero
      fun h ↦ hstep ⟨le_of_update_mul_le hi h.1, le_update_one_of_update_mul_le hi h.2.1⟩]

end AddCommGroup

/-! ### Compression along several directions -/

/-- The vertex of the box of size `d` corresponding to the vertex `v` of its compression along the
directions of `l`, in order: the coordinate in each direction `i ∈ l` is multiplied by `d i`
(`TauCeti.ChainHyperbox.stretchList_apply`). The body is exposed because the vertex modules of the
compression are those of `H` at these vertices, which consumers must be able to unfold. -/
@[expose] def stretchList : List ι → (ι → ℕ) → (ι → ℕ) → ι → ℕ
  | [], _, v => v
  | i :: l, d, v => Function.update (stretchList l (Function.update d i 1) v) i
      (stretchList l (Function.update d i 1) v i * d i)

/-- The size of the compression of a box of size `d` along the directions of `l`: the size in each
direction of `l` becomes `1` (`TauCeti.ChainHyperbox.sizeList_apply`). The body is exposed for the
same reason as that of `TauCeti.ChainHyperbox.stretchList`. -/
@[expose] def sizeList : List ι → (ι → ℕ) → ι → ℕ
  | [], d => d
  | i :: l, d => sizeList l (Function.update d i 1)

omit [Fintype ι] in
@[simp]
theorem sizeList_apply (l : List ι) (d : ι → ℕ) (j : ι) :
    sizeList l d j = if j ∈ l then 1 else d j := by
  induction l generalizing d with
  | nil => simp [sizeList]
  | cons i l ih =>
    simp only [sizeList, ih, List.mem_cons]
    by_cases hj : j = i
    · subst hj
      simp
    · simp [hj]

omit [Fintype ι] in
/-- When `l` lists every direction, the compression along `l` has size `1` in every direction. -/
theorem sizeList_eq_one {l : List ι} (hl : ∀ i, i ∈ l) (d : ι → ℕ) : sizeList l d = 1 :=
  funext fun j ↦ by simp [hl j]

omit [Fintype ι] in
@[simp]
theorem stretchList_apply (l : List ι) (d v : ι → ℕ) (j : ι) :
    stretchList l d v j = if j ∈ l then v j * d j else v j := by
  induction l generalizing d with
  | nil => simp [stretchList]
  | cons i l ih =>
    simp only [stretchList, List.mem_cons]
    by_cases hj : j = i
    · subst hj
      simp only [Function.update_self, ih, true_or, ↓reduceIte]
      split_ifs <;> simp
    · simp [hj, ih]

universe u

variable {R : Type*} [Semiring R]

/-- **The compression of a hyperbox along the directions of a list `l`, in order**: compress along
the first direction of `l` (`TauCeti.ChainHyperbox.compress`), then along the others. Its vertex
`v` is the vertex `stretchList l d v` of `H`, and its size is `1` in each direction of `l`. -/
def compressList : (l : List ι) → {C : (ι → ℕ) → Type u} → [∀ v, AddCommGroup (C v)] →
    [∀ v, Module R (C v)] → {d : ι → ℕ} → ChainHyperbox R C d → (∀ i ∈ l, 0 < d i) →
    ChainHyperbox R (fun v ↦ C (stretchList l d v)) (sizeList l d)
  | [], _, _, _, _, H, _ => H
  | i :: l, _, _, _, d, H, hd =>
    compressList l (H.compress i (hd i List.mem_cons_self)) fun j hj ↦ by
      rw [Function.update_apply]
      split_ifs
      exacts [Nat.one_pos, hd j (List.mem_cons_of_mem i hj)]

variable {C : (ι → ℕ) → Type u} [∀ v, AddCommGroup (C v)] [∀ v, Module R (C v)] {d : ι → ℕ}
  (H : ChainHyperbox R C d)

@[simp]
theorem compressList_nil (hd : ∀ i ∈ ([] : List ι), 0 < d i) : H.compressList [] hd = H :=
  (rfl)

theorem compressList_cons (i : ι) (l : List ι) (hd : ∀ j ∈ i :: l, 0 < d j) (hi : 0 < d i)
    (hd' : ∀ j ∈ l, 0 < Function.update d i 1 j) :
    H.compressList (i :: l) hd = (H.compress i hi).compressList l hd' :=
  (rfl)

/-- The unit cube at the origin of the compression `H.compressList l` along the directions of a
list `l`, in order. Its vertex at `S ⊆ ι` is the vertex `stretchList l d (cubeVertex 0 S)` of `H`:
in a direction `j ∈ l` its coordinate is `d j` if `j ∈ S` and `0` otherwise, while in a direction
`j ∉ l`, which is not compressed, it is `1` if `j ∈ S` and `0` otherwise.

When `l` lists every direction, this is **the compression of `H` into a hypercube**: the
compression along `l` then has size `1` in every direction
(`TauCeti.ChainHyperbox.sizeList_eq_one`), so this hypercube is all of it, and its vertex at
`S ⊆ ι` is the corner of the box of `H` with the coordinates `d j` for `j ∈ S` and `0` for `j ∉ S`
(`TauCeti.ChainHyperbox.stretchList_cubeVertex_zero`). -/
def compression (l : List ι) (hd : ∀ i ∈ l, 0 < d i) :
    ChainHypercube R (fun S ↦ C (stretchList l d (cubeVertex 0 S))) :=
  (H.compressList l hd).cube 0

@[simp]
theorem arrow_compression (l : List ι) (hd : ∀ i ∈ l, 0 < d i) (S T : Finset ι) :
    (H.compression l hd).arrow S T =
      (H.compressList l hd).arrow (cubeVertex 0 S) (cubeVertex 0 T) :=
  (rfl)

omit [Fintype ι] in
/-- When `l` lists every direction, the vertex of the compression along `l` at `S ⊆ ι` is the
corner of the box with the coordinates `d j` for `j ∈ S` and `0` for `j ∉ S`. -/
theorem stretchList_cubeVertex_zero {l : List ι} (hl : ∀ i, i ∈ l) (S : Finset ι) :
    stretchList l d (cubeVertex 0 S) = fun j ↦ if j ∈ S then d j else 0 :=
  funext fun j ↦ by by_cases hj : j ∈ S <;> simp [hl j, hj]

end ChainHyperbox

end TauCeti
