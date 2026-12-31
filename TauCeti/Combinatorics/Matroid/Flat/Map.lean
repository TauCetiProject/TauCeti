/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Matroid.Map
public import TauCeti.Combinatorics.Matroid.Flat.Lattice

/-!
# Flats of the image and of the preimage of a matroid

Relabelling the ground set of a matroid `M` along a function `f` injective on it carries the
lattice of flats of `M` isomorphically onto that of `M.map f`, by `F ↦ f '' F`
(`Matroid.Flat.mapOrderIso`). In particular invariants of the lattice of flats are invariant under
isomorphisms of matroids.

Dually, pulling back a matroid `N` along a function `f` whose range contains the ground set of `N`
does not change the lattice of flats: `F ↦ f '' F` is an isomorphism from the lattice of flats of
`N.comap f` onto that of `N`, with inverse `F ↦ f ⁻¹' F` (`Matroid.Flat.comapOrderIso`). The
function need not be injective, so repeating elements of a matroid in parallel does not change its
lattice of flats.
-/

public section

open Set

namespace Matroid

variable {α β : Type*} {M : Matroid α} {N : Matroid β} {f : α → β}

/-- The image of a flat under a function injective on the ground set is a flat of the image
matroid. -/
lemma IsFlat.map {F : Set α} (hF : M.IsFlat F) (hf : InjOn f M.E) :
    (M.map f hf).IsFlat (f '' F) := by
  rw [isFlat_iff_closure_eq, map_closure_eq, ← closure_inter_ground,
    hf.preimage_image_inter hF.subset_ground, hF.closure]

/-- The preimage of a flat is a flat of the preimage matroid. -/
lemma IsFlat.comap {F : Set β} (hF : N.IsFlat F) (f : α → β) : (N.comap f).IsFlat (f ⁻¹' F) := by
  rw [isFlat_iff_closure_eq, comap_closure_eq]
  refine Subset.antisymm (preimage_mono ?_) fun x hx ↦
    N.mem_closure_of_mem' (mem_image_of_mem f hx) (hF.subset_ground hx)
  exact (N.closure_subset_closure (image_preimage_subset f F)).trans_eq hF.closure

/-- A flat of the preimage matroid is a union of fibres: it contains every element with the same
image as one of its elements. -/
lemma IsFlat.preimage_image_of_comap {F : Set α} (hF : (N.comap f).IsFlat F) :
    f ⁻¹' (f '' F) = F := by
  refine Subset.antisymm (fun x hx ↦ ?_) (subset_preimage_image f F)
  rw [← hF.closure, comap_closure_eq]
  exact N.mem_closure_of_mem hx (image_subset_iff.2 hF.subset_ground)

/-- The image of a flat of the preimage matroid is a flat, if the range of the function contains
the ground set. -/
lemma IsFlat.image_of_comap {F : Set α} (hF : (N.comap f).IsFlat F) (hf : N.E ⊆ range f) :
    N.IsFlat (f '' F) := by
  rw [isFlat_iff_closure_eq, ← image_preimage_eq_of_subset ((N.closure_subset_ground _).trans hf),
    ← comap_closure_eq, hF.closure]

/-- The image of a loopless matroid under a function injective on the ground set is loopless. -/
instance [M.Loopless] (hf : InjOn f M.E) : (M.map f hf).Loopless :=
  ⟨by rw [map_loops, M.loops_eq_empty, image_empty]⟩

namespace Flat

/-- Relabelling the ground set along a function injective on it is an order isomorphism of
lattices of flats, sending `F` to `f '' F`. -/
def mapOrderIso (hf : InjOn f M.E) : M.Flat ≃o (M.map f hf).Flat where
  toFun F := ⟨f '' F, F.isFlat.map hf⟩
  invFun X := Flat.closure M (f ⁻¹' X)
  left_inv F := SetLike.coe_injective <| by
    rw [coe_closure, coe_mk, ← closure_inter_ground,
      hf.preimage_image_inter F.coe_subset_ground, F.isFlat.closure]
  right_inv X := SetLike.coe_injective <| by
    rw [coe_mk, coe_closure, ← map_closure_eq M f hf, X.isFlat.closure]
  map_rel_iff' {F G} := by
    simpa only [Equiv.coe_fn_mk, ← SetLike.coe_subset_coe, coe_mk] using
      hf.image_subset_image_iff F.coe_subset_ground G.coe_subset_ground

@[simp] lemma coe_mapOrderIso (hf : InjOn f M.E) (F : M.Flat) :
    (mapOrderIso hf F : Set β) = f '' F := (rfl)

@[simp] lemma coe_mapOrderIso_symm (hf : InjOn f M.E) (X : (M.map f hf).Flat) :
    ((mapOrderIso hf).symm X : Set α) = M.closure (f ⁻¹' X) := (rfl)

/-- Pulling back a matroid along a function whose range contains the ground set is an order
isomorphism of lattices of flats, sending `F` to `f '' F`, with inverse `F ↦ f ⁻¹' F`. -/
def comapOrderIso (hf : N.E ⊆ range f) : (N.comap f).Flat ≃o N.Flat where
  toFun F := ⟨f '' F, F.isFlat.image_of_comap hf⟩
  invFun F := ⟨f ⁻¹' F, F.isFlat.comap f⟩
  left_inv F := SetLike.coe_injective F.isFlat.preimage_image_of_comap
  right_inv F := SetLike.coe_injective <|
    image_preimage_eq_of_subset (F.coe_subset_ground.trans hf)
  map_rel_iff' {F G} := by
    simp only [Equiv.coe_fn_mk, ← SetLike.coe_subset_coe, coe_mk]
    rw [image_subset_iff, G.isFlat.preimage_image_of_comap]

@[simp] lemma coe_comapOrderIso (hf : N.E ⊆ range f) (F : (N.comap f).Flat) :
    (comapOrderIso hf F : Set β) = f '' F := (rfl)

@[simp] lemma mem_comapOrderIso (hf : N.E ⊆ range f) {F : (N.comap f).Flat} {y : β} :
    y ∈ comapOrderIso hf F ↔ ∃ x ∈ F, f x = y := (Iff.rfl)

@[simp] lemma coe_comapOrderIso_symm (hf : N.E ⊆ range f) (F : N.Flat) :
    ((comapOrderIso hf).symm F : Set α) = f ⁻¹' F := (rfl)

@[simp] lemma mem_comapOrderIso_symm (hf : N.E ⊆ range f) {F : N.Flat} {x : α} :
    x ∈ (comapOrderIso hf).symm F ↔ f x ∈ F := (Iff.rfl)

end Flat

end Matroid
