/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Matroid.Map
public import TauCeti.Combinatorics.Matroid.Flat.Lattice

/-!
# Flats of the image of a matroid

Relabelling the ground set of a matroid `M` along a function `f` injective on it carries the
lattice of flats of `M` isomorphically onto that of `M.map f`, by `F ↦ f '' F`
(`Matroid.Flat.mapOrderIso`). In particular invariants of the lattice of flats are invariant under
isomorphisms of matroids.
-/

public section

open Set

namespace Matroid

variable {α β : Type*} {M : Matroid α} {f : α → β}

/-- The image of a flat under a function injective on the ground set is a flat of the image
matroid. -/
lemma IsFlat.map {F : Set α} (hF : M.IsFlat F) (hf : InjOn f M.E) :
    (M.map f hf).IsFlat (f '' F) := by
  rw [isFlat_iff_closure_eq, map_closure_eq, ← closure_inter_ground,
    hf.preimage_image_inter hF.subset_ground, hF.closure]

/-- The image of a loopless matroid under a function injective on the ground set is loopless. -/
instance [M.Loopless] (hf : InjOn f M.E) : (M.map f hf).Loopless :=
  ⟨by rw [loops, map_closure_eq, preimage_empty, closure_empty, M.loops_eq_empty, image_empty]⟩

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

end Flat

end Matroid
