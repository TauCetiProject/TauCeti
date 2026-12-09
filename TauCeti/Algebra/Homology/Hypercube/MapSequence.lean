/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Hypercube.Compression

/-!
# The hyperbox of a sequence of maps of hypercubes

In the sense of Manolescu and Ozsváth, a map of hypercubes of chain complexes is a hypercube of one
dimension more, and a sequence of `m` composable maps of hypercubes is a hyperbox of length `m` in
the new direction. This file constructs that hyperbox and shows that it is the general hyperbox of
width one in every direction but one.

Fix a direction `a`. The lattice points of the box of size `1` in every direction but `a` and `m`
in the direction `a` (`Function.update (1 : ι → ℕ) a m`) are the vertices `k e_a + 1_S`
(`TauCeti.ChainHyperbox.layerVertex a k S`), for a layer `0 ≤ k ≤ m` and a set `S` of the other
directions. Let `H k` be hypercubes of chain complexes, indexed by the sets of the directions other
than `a`, on the modules at the vertices of the layer `k`, and `F k` maps of hypercubes from `-H k`
to `H (k + 1)`, the convention of the face maps of `TauCeti.ChainHypercube.faceMap`. The hyperbox
`TauCeti.ChainHyperbox.ofHoms H F m` has the arrows of `H k` within the layer `k`
(`TauCeti.ChainHyperbox.arrow_ofHoms_layerVertex`) and the components of `F k` from the layer `k`
to the layer `k + 1` (`TauCeti.ChainHyperbox.arrow_ofHoms_layerVertex_add_one`). Its slices are the
hypercubes `H k` (`TauCeti.ChainHyperbox.slice_ofHoms`), the components of its slice maps are those
of the maps `F k` (`TauCeti.ChainHyperbox.arrow_sliceHom_ofHoms`), and conversely every hyperbox of
this size is the hyperbox of its slices and slice maps
(`TauCeti.ChainHyperbox.ofHoms_slice_sliceHom`).

The composites across two layers of this hyperbox are the components of the composites of two
consecutive maps (`TauCeti.ChainHyperbox.compositeArrow_ofHoms`). For `m = 2`, these composites are
the arrows from the layer `0` to the layer `1` of the compression along `a`
(`TauCeti.ChainHyperbox.arrow_compress_of_eq_zero_of_eq_one`). Over a ring of characteristic two
the signs disappear, and this is the composition of maps of hypercubes of Manolescu and Ozsváth.

## Main definitions

* `TauCeti.ChainHyperbox.layerVertex`: the vertex `k e_a + 1_S`.
* `TauCeti.ChainHyperbox.ofHoms`: the hyperbox of a sequence of maps of hypercubes.

## Main results

* `TauCeti.ChainHyperbox.arrow_ofHoms_layerVertex`,
  `TauCeti.ChainHyperbox.arrow_ofHoms_layerVertex_add_one`: the arrows of the hyperbox.
* `TauCeti.ChainHyperbox.slice_ofHoms`, `TauCeti.ChainHyperbox.arrow_sliceHom_ofHoms`,
  `TauCeti.ChainHyperbox.ofHoms_slice_sliceHom`: the construction is inverse to reading off the
  slices and slice maps of a hyperbox.
* `TauCeti.ChainHyperbox.compositeArrow_ofHoms`: the composites across two layers are the
  composites of two consecutive maps of hypercubes.

## References

* C. Manolescu and P. Ozsváth, *Heegaard Floer homology and integer surgeries on links*,
  arXiv:1011.1317, Section 3 (hyperboxes of chain complexes, and chain maps of hypercubes as
  hypercubes of one dimension more).
-/

public section

open Finset Function

namespace TauCeti.ChainHyperbox

variable {ι : Type*} [DecidableEq ι] {a : ι}

/-! ### The vertices of a box of width one in every direction but one -/

variable (a) in
/-- The vertex `k e_a + 1_S` at the layer `k` in the direction `a`: its coordinate in the direction
`a` is `k`, and its other coordinates are `1` on `S` and `0` off `S`. It is the vertex of the unit
cube above `k e_a` given by the directions of `S`. -/
def layerVertex (k : ℕ) (S : Finset {b // b ≠ a}) : ι → ℕ :=
  cubeVertex (Pi.single a k) (S.map (Embedding.subtype _))

/-- The vertex `k e_a + 1_S` is the vertex of the unit cube above `k e_a` given by the directions
of `S`. -/
theorem layerVertex_def (k : ℕ) (S : Finset {b // b ≠ a}) :
    layerVertex a k S = cubeVertex (Pi.single a k) (S.map (Embedding.subtype _)) :=
  (rfl)

@[simp]
theorem layerVertex_apply_self (k : ℕ) (S : Finset {b // b ≠ a}) : layerVertex a k S a = k := by
  simp [layerVertex]

@[simp]
theorem layerVertex_apply_of_ne (k : ℕ) (S : Finset {b // b ≠ a}) {j : ι} (hj : j ≠ a) :
    layerVertex a k S j = if ⟨j, hj⟩ ∈ S then 1 else 0 := by
  simp [layerVertex, hj]

/-- The vertices `k e_a + 1_S` are ordered by their layers and their sets of directions. -/
@[simp]
theorem layerVertex_le_layerVertex_iff {k l : ℕ} {S T : Finset {b // b ≠ a}} :
    layerVertex a k S ≤ layerVertex a l T ↔ k ≤ l ∧ S ⊆ T := by
  refine ⟨fun h ↦ ⟨by simpa using h a, fun b hb ↦ ?_⟩, fun h j ↦ ?_⟩
  · have := h b
    simp only [layerVertex_apply_of_ne _ _ b.property, hb, ↓reduceIte] at this
    by_contra hbT
    simp [hbT] at this
  · by_cases hj : j = a
    · subst hj
      simpa using h.1
    · simp only [layerVertex_apply_of_ne _ _ hj]
      split_ifs with h₁ h₂ <;> first | omega | exact absurd (h.2 h₁) h₂

/-- A vertex `k e_a + 1_S` determines its layer `k` and its set of directions `S`. -/
theorem layerVertex_injective :
    Injective fun p : ℕ × Finset {b // b ≠ a} ↦ layerVertex a p.1 p.2 :=
  fun _ _ h ↦
    have h₁ := layerVertex_le_layerVertex_iff.1 h.le
    have h₂ := layerVertex_le_layerVertex_iff.1 h.ge
    Prod.ext (le_antisymm h₁.1 h₂.1) (h₁.2.antisymm h₂.2)

/-- The vertex `(k + 1) e_a + 1_S` is the vertex of the unit cube above `k e_a` given by the
directions `a` and those of `S`. -/
theorem layerVertex_add_one (k : ℕ) (S : Finset {b // b ≠ a}) :
    layerVertex a (k + 1) S =
      cubeVertex (Pi.single a k) (insert a (S.map (Embedding.subtype _))) := by
  funext j
  by_cases hj : j = a
  · subst hj
    simp
  · simp [layerVertex, hj]

@[simp]
theorem layerVertex_le_update_one_iff {k m : ℕ} {S : Finset {b // b ≠ a}} :
    layerVertex a k S ≤ update (1 : ι → ℕ) a m ↔ k ≤ m := by
  refine ⟨fun h ↦ by simpa using h a, fun h j ↦ ?_⟩
  by_cases hj : j = a
  · subst hj
    simpa using h
  · rw [layerVertex_apply_of_ne _ _ hj]
    split_ifs <;> simp [update_of_ne hj]

/-- A vertex `l e_a + 1_T` lies below `k e_a + 1_S + 1` exactly when `l ≤ k + 1`. -/
@[simp]
theorem layerVertex_le_layerVertex_add_one_iff {k l : ℕ} {S T : Finset {b // b ≠ a}} :
    layerVertex a l T ≤ layerVertex a k S + 1 ↔ l ≤ k + 1 := by
  refine ⟨fun h ↦ by simpa using h a, fun h j ↦ ?_⟩
  by_cases hj : j = a
  · subst hj
    simpa using h
  · simp only [Pi.add_apply, layerVertex_apply_of_ne _ _ hj, Pi.one_apply]
    split_ifs <;> omega

/-- The set of the directions other than `a` in which a lattice point has a nonzero coordinate. -/
private def vertexSet [Fintype ι] (v : ι → ℕ) : Finset {b // b ≠ a} :=
  univ.filter fun b ↦ v b ≠ 0

private theorem vertexSet_layerVertex [Fintype ι] (k : ℕ) (S : Finset {b // b ≠ a}) :
    vertexSet (layerVertex a k S) = S := by
  ext b
  simp [vertexSet, layerVertex_apply_of_ne _ _ b.property]

private theorem layerVertex_vertexSet [Fintype ι] {m : ℕ} {v : ι → ℕ}
    (hv : v ≤ update (1 : ι → ℕ) a m) :
    layerVertex a (v a) (vertexSet v) = v := by
  funext j
  by_cases hj : j = a
  · subst hj
    simp
  · have : v j ≤ 1 := by simpa [update_of_ne hj] using hv j
    simp only [layerVertex_apply_of_ne _ _ hj, vertexSet, mem_filter, mem_univ, true_and]
    split_ifs <;> omega

/-- **The lattice points of the box of size `1` in every direction but `a` and `m` in the direction
`a`** are the vertices `k e_a + 1_S` with `k ≤ m`. -/
theorem exists_layerVertex_eq [Finite ι] {m : ℕ} {v : ι → ℕ}
    (hv : v ≤ update (1 : ι → ℕ) a m) :
    ∃ k S, layerVertex a k S = v :=
  have := Fintype.ofFinite ι
  ⟨_, _, layerVertex_vertexSet hv⟩

/-- The two corners `v ≤ w ≤ v + 1` of a unit cube in the box of size `1` in every direction but `a`
and `m` in the direction `a` are vertices `k e_a + 1_S` and `l e_a + 1_T`, with `w` either in the
layer `k ≤ m` of `v` or in the next layer `k + 1 ≤ m`. -/
private theorem exists_layerVertex_eq_of_le_of_le_add_one [Finite ι] {m : ℕ} {v w : ι → ℕ}
    (hvw : v ≤ w) (hwv : w ≤ v + 1) (hwd : w ≤ update (1 : ι → ℕ) a m) :
    ∃ k l S T, layerVertex a k S = v ∧ layerVertex a l T = w ∧
      (l = k ∧ k ≤ m ∨ l = k + 1 ∧ k < m) := by
  obtain ⟨l, T, rfl⟩ := exists_layerVertex_eq hwd
  obtain ⟨k, S, rfl⟩ := exists_layerVertex_eq (hvw.trans hwd)
  have hkl := (layerVertex_le_layerVertex_iff.1 hvw).1
  have hlk := layerVertex_le_layerVertex_add_one_iff.1 hwv
  have hlm := layerVertex_le_update_one_iff.1 hwd
  exact ⟨k, l, S, T, rfl, rfl, by omega⟩

/-- A sum over the lattice points between two vertices `k e_a + 1_S ≤ l e_a + 1_T` of a function
vanishing at the vertices not between them is the sum over the layers `k ≤ j ≤ l` and the sets
`U` of the other directions of its values at `j e_a + 1_U`. -/
private theorem sum_Icc_layerVertex [Fintype ι] {M : Type*} [AddCommMonoid M] {k l : ℕ}
    {S T : Finset {b // b ≠ a}} (g : (ι → ℕ) → M)
    (hg : ∀ j U, layerVertex a j U ∉ Icc (layerVertex a k S) (layerVertex a l T) →
      g (layerVertex a j U) = 0) :
    ∑ u ∈ Icc (layerVertex a k S) (layerVertex a l T), g u =
      ∑ j ∈ Icc k l, ∑ U, g (layerVertex a j U) := by
  rw [← sum_product',
    ← sum_image (g := fun p : ℕ × Finset {b // b ≠ a} ↦ layerVertex a p.1 p.2)
      layerVertex_injective.injOn]
  refine sum_subset (fun u hu ↦ ?_) fun u hu hu' ↦ ?_
  · obtain ⟨hSu, huT⟩ := mem_Icc.1 hu
    have hu' : u ≤ update (1 : ι → ℕ) a l :=
      huT.trans (layerVertex_le_update_one_iff.2 le_rfl)
    refine mem_image.2 ⟨(u a, vertexSet u),
      mem_product.2 ⟨mem_Icc.2 ⟨?_, ?_⟩, mem_univ _⟩, layerVertex_vertexSet hu'⟩
    · simpa using hSu a
    · simpa using huT a
  · obtain ⟨⟨j, U⟩, -, rfl⟩ := mem_image.1 hu
    exact hg j U hu'

/-! ### The hyperbox of a sequence of maps of hypercubes -/

variable {R : Type*} {C : (ι → ℕ) → Type*} [Semiring R] [∀ v, AddCommGroup (C v)]
  [∀ v, Module R (C v)] [Fintype ι]
  (H : (k : ℕ) → ChainHypercube R fun S : Finset {b // b ≠ a} ↦ C (layerVertex a k S))
  (F : (k : ℕ) → ChainHypercube.Hom (-H k) (H (k + 1))) (m : ℕ)

/-- The arrows of `H k'` between vertices equal to those of `H k`, transported to `H k`. -/
private theorem cast_comp_arrow_comp_cast {k k' : ℕ} {S S' T T' : Finset {b // b ≠ a}}
    (hk : k' = k) (hS : S' = S) (hT : T' = T) (h₁ : layerVertex a k S = layerVertex a k' S')
    (h₂ : layerVertex a k' T' = layerVertex a k T) :
    (LinearEquiv.cast (R := R) (M := C) h₂).toLinearMap ∘ₗ (H k').arrow S' T' ∘ₗ
      (LinearEquiv.cast (R := R) (M := C) h₁).toLinearMap = (H k).arrow S T := by
  subst hk hS hT
  ext x
  simp

/-- The components of `F k'` between vertices equal to those of `F k`, transported to `F k`. -/
private theorem cast_comp_hom_arrow_comp_cast {k k' : ℕ} {S S' T T' : Finset {b // b ≠ a}}
    (hk : k' = k) (hS : S' = S) (hT : T' = T) (h₁ : layerVertex a k S = layerVertex a k' S')
    (h₂ : layerVertex a (k' + 1) T' = layerVertex a (k + 1) T) :
    (LinearEquiv.cast (R := R) (M := C) h₂).toLinearMap ∘ₗ (F k').arrow S' T' ∘ₗ
      (LinearEquiv.cast (R := R) (M := C) h₁).toLinearMap = (F k).arrow S T := by
  subst hk hS hT
  ext x
  simp

/-- The arrows of the hyperbox of a sequence of maps of hypercubes: from `v` to `w` in the same
layer `k`, the arrow of `H k`, and from the layer `k` to the layer `k + 1`, the component of
`F k`, between the sets of directions other than `a` of `v` and `w`. -/
private def homsArrow (v w : ι → ℕ) : C v →ₗ[R] C w :=
  if h : v ≤ w ∧ w ≤ v + 1 ∧ w ≤ update (1 : ι → ℕ) a m then
    if hw : w a = v a then
      (LinearEquiv.cast (R := R) (M := C)
          (by rw [← hw]; exact layerVertex_vertexSet h.2.2)).toLinearMap ∘ₗ
        (H (v a)).arrow (vertexSet v) (vertexSet w) ∘ₗ
        (LinearEquiv.cast (R := R) (M := C)
          (layerVertex_vertexSet (h.1.trans h.2.2)).symm).toLinearMap
    else
      (LinearEquiv.cast (R := R) (M := C) (by
        rw [show v a + 1 = w a by
          have : w a ≤ v a + 1 := by simpa using h.2.1 a
          have : v a ≤ w a := h.1 a
          omega]
        exact layerVertex_vertexSet h.2.2)).toLinearMap
        ∘ₗ (F (v a)).arrow (vertexSet v) (vertexSet w) ∘ₗ
        (LinearEquiv.cast (R := R) (M := C)
          (layerVertex_vertexSet (h.1.trans h.2.2)).symm).toLinearMap
  else 0

private theorem homsArrow_eq_zero {v w : ι → ℕ}
    (h : ¬(v ≤ w ∧ w ≤ v + 1 ∧ w ≤ update (1 : ι → ℕ) a m)) :
    homsArrow H F m v w = 0 :=
  dite_eq_right h

private theorem homsArrow_layerVertex {k : ℕ} (hk : k ≤ m) (S T : Finset {b // b ≠ a}) :
    homsArrow H F m (layerVertex a k S) (layerVertex a k T) = (H k).arrow S T := by
  by_cases hST : S ⊆ T
  · rw [homsArrow, dite_eq_left ⟨layerVertex_le_layerVertex_iff.2 ⟨le_rfl, hST⟩,
      layerVertex_le_layerVertex_add_one_iff.2 (by omega), layerVertex_le_update_one_iff.2 hk⟩,
      dite_eq_left (by simp)]
    exact cast_comp_arrow_comp_cast H (by simp) (vertexSet_layerVertex k S)
      (vertexSet_layerVertex k T) _ _
  · rw [homsArrow_eq_zero H F m (by simp [hST]), (H k).arrow_eq_zero hST]

private theorem homsArrow_layerVertex_add_one {k : ℕ} (hk : k < m) (S T : Finset {b // b ≠ a}) :
    homsArrow H F m (layerVertex a k S) (layerVertex a (k + 1) T) = (F k).arrow S T := by
  by_cases hST : S ⊆ T
  · rw [homsArrow, dite_eq_left ⟨layerVertex_le_layerVertex_iff.2 ⟨by omega, hST⟩,
      layerVertex_le_layerVertex_add_one_iff.2 le_rfl, layerVertex_le_update_one_iff.2 hk⟩,
      dite_eq_right (by simp)]
    exact cast_comp_hom_arrow_comp_cast H F (by simp) (vertexSet_layerVertex k S)
      (vertexSet_layerVertex (k + 1) T) _ _
  · rw [homsArrow_eq_zero H F m (by simp [hST]), (F k).arrow_eq_zero hST]

/-- **The hyperbox of a sequence of maps of hypercubes.** Let `H k` be hypercubes of chain
complexes on the vertices `k e_a + 1_S` of the layer `k` in the direction `a`, and `F k` maps of
hypercubes from `-H k` to `H (k + 1)`. Their hyperbox of length `m` in the direction `a`, and of
length `1` in the other directions, has the arrows of `H k` within the layer `k`, for `k ≤ m`
(`TauCeti.ChainHyperbox.arrow_ofHoms_layerVertex`), and the components of `F k` from the layer `k`
to the layer `k + 1` (`TauCeti.ChainHyperbox.arrow_ofHoms_layerVertex_add_one`), for `k < m`. The
hypercube relation on a unit cube from the layer `k` to the layer `k + 1` is the chain map relation
of `F k`. -/
def ofHoms : ChainHyperbox R C (update (1 : ι → ℕ) a m) where
  arrow := homsArrow H F m
  arrow_eq_zero _ _ h := homsArrow_eq_zero H F m h
  sum_Icc_arrow_comp_arrow_of_le v w hvw hwv hwd := by
    obtain ⟨k, l, S, T, rfl, rfl, hl⟩ := exists_layerVertex_eq_of_le_of_le_add_one hvw hwv hwd
    rw [sum_Icc_layerVertex (fun u ↦ homsArrow H F m u _ ∘ₗ homsArrow H F m _ u)
      fun j U hU ↦ ?_]
    · rcases hl with ⟨rfl, hk⟩ | ⟨rfl, hk⟩
      · rw [Icc_self, sum_singleton]
        simp only [homsArrow_layerVertex H F m hk]
        exact (H l).sum_arrow_comp_arrow S T
      · -- Across one layer, this is the chain map relation of `F k`.
        rw [sum_Icc_succ_top (by omega), Icc_self, sum_singleton]
        simp only [homsArrow_layerVertex H F m hk, homsArrow_layerVertex H F m hk.le,
          homsArrow_layerVertex_add_one H F m hk,
          (F k).sum_comp_arrow_eq_sum_arrow_comp, ChainHypercube.arrow_neg, LinearMap.comp_neg,
          sum_neg_distrib, add_neg_cancel]
    · rw [mem_Icc, not_and_or] at hU
      rcases hU with hU | hU
      · rw [homsArrow_eq_zero H F m fun h ↦ hU h.1, LinearMap.comp_zero]
      · rw [homsArrow_eq_zero H F m fun h ↦ hU h.1, LinearMap.zero_comp]

/-- The arrows of the hyperbox of a sequence of maps of hypercubes within the layer `k` are those
of `H k`. -/
@[simp]
theorem arrow_ofHoms_layerVertex {k : ℕ} (hk : k ≤ m) (S T : Finset {b // b ≠ a}) :
    (ofHoms H F m).arrow (layerVertex a k S) (layerVertex a k T) = (H k).arrow S T :=
  homsArrow_layerVertex H F m hk S T

/-- The arrows of the hyperbox of a sequence of maps of hypercubes from the layer `k` to the layer
`k + 1` are the components of `F k`. -/
@[simp]
theorem arrow_ofHoms_layerVertex_add_one {k : ℕ} (hk : k < m) (S T : Finset {b // b ≠ a}) :
    (ofHoms H F m).arrow (layerVertex a k S) (layerVertex a (k + 1) T) = (F k).arrow S T :=
  homsArrow_layerVertex_add_one H F m hk S T

/-- **The slices of the hyperbox of a sequence of maps of hypercubes** are the hypercubes `H k`. -/
theorem slice_ofHoms {k : ℕ} (hk : k ≤ m) :
    (ofHoms H F m).slice a (layerVertex a k) ⟨Pi.single a k, layerVertex_def k⟩ = H k :=
  ChainHypercube.ext (funext₂ fun S T ↦ by rw [arrow_slice, arrow_ofHoms_layerVertex H F m hk])

/-- **The slice maps of the hyperbox of a sequence of maps of hypercubes** are the maps `F k`: the
slice map from the layer `k` to the layer `k + 1` has the components of `F k`. -/
theorem arrow_sliceHom_ofHoms {k : ℕ} (hk : k < m) (S T : Finset {b // b ≠ a}) :
    ((ofHoms H F m).sliceHom a (layerVertex a k) (layerVertex a (k + 1)) (Pi.single a k)
      (layerVertex_def k) (layerVertex_add_one k)).arrow S T = (F k).arrow S T := by
  rw [arrow_sliceHom, arrow_ofHoms_layerVertex_add_one H F m hk]

/-- **Every hyperbox of length `m` in the direction `a` and `1` in the others is the hyperbox of a
sequence of maps of hypercubes**: that of its slices on the layers `k` and of its slice maps from
each layer to the next. -/
theorem ofHoms_slice_sliceHom (X : ChainHyperbox R C (update (1 : ι → ℕ) a m)) :
    ofHoms (fun k ↦ X.slice a (layerVertex a k) ⟨Pi.single a k, layerVertex_def k⟩)
      (fun k ↦ X.sliceHom a (layerVertex a k) (layerVertex a (k + 1)) (Pi.single a k)
        (layerVertex_def k) (layerVertex_add_one k)) m = X := by
  refine ChainHyperbox.ext (funext₂ fun v w ↦ ?_)
  by_cases h : v ≤ w ∧ w ≤ v + 1 ∧ w ≤ update (1 : ι → ℕ) a m
  · obtain ⟨k, l, S, T, rfl, rfl, ⟨rfl, hk⟩ | ⟨rfl, hk⟩⟩ :=
      exists_layerVertex_eq_of_le_of_le_add_one h.1 h.2.1 h.2.2
    · rw [arrow_ofHoms_layerVertex _ _ m hk, arrow_slice]
    · rw [arrow_ofHoms_layerVertex_add_one _ _ m hk, arrow_sliceHom]
  · rw [(ofHoms _ _ m).arrow_eq_zero h, X.arrow_eq_zero h]

/-- **The composites across two layers of the hyperbox of a sequence of maps of hypercubes are the
composites of two consecutive maps**: from the vertex `k e_a + 1_S` to the vertex
`(k + 2) e_a + 1_T`, the composite of `F k` and `F (k + 1)`, the latter read as a map from
`H (k + 1)` to `-H (k + 2)` (`TauCeti.ChainHypercube.Hom.negEquiv`). For `m = 2` and `k = 0`, these
are the arrows of the compression along `a` from its layer `0` to its layer `1`
(`TauCeti.ChainHyperbox.arrow_compress_of_eq_zero_of_eq_one`). -/
theorem compositeArrow_ofHoms {k : ℕ} (hk : k + 2 ≤ m) (S T : Finset {b // b ≠ a}) :
    (ofHoms H F m).compositeArrow a 1 (layerVertex a k S) (layerVertex a (k + 2) T) =
      ((ChainHypercube.Hom.negEquiv (F (k + 1))).comp (F k)).arrow S T := by
  rw [(ofHoms H F m).compositeArrow_one_eq_sum (w := Pi.single a (k + 1)) (by simp) (by simp)
    (fun j hj ↦ ?_) (fun j hj ↦ ?_), ChainHypercube.Hom.arrow_comp]
  · refine sum_congr rfl fun U _ ↦ ?_
    rw [← layerVertex_def, arrow_ofHoms_layerVertex_add_one H F m (k := k) (by omega),
      ChainHypercube.Hom.arrow_negEquiv]
    -- The vertex `(k + 2) e_a + 1_T` is `(k + 1 + 1) e_a + 1_T`: `k + 2 = k + 1 + 1` by `Nat.add`.
    exact congrArg (· ∘ₗ _) (arrow_ofHoms_layerVertex_add_one H F m (k := k + 1) (by omega) U T)
  · simp [hj]
  · simp only [Pi.single_eq_of_ne hj, layerVertex_apply_of_ne _ _ hj]
    split_ifs <;> omega

end TauCeti.ChainHyperbox
