/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.CategoryTheory.Preadditive.Basic

/-!
# Unipotent automorphisms over an object

In a preadditive category, let `Y ⟶ M ⟶ Z` be morphisms `k` and `u` with `k ≫ u = 0`. For
`a : Z ⟶ Y` the endomorphism `u ≫ a ≫ k` of `M` has square zero and vanishes after composition with
`u`, so `𝟙 + u ≫ a ≫ k` is an automorphism of `M` over `Z`. This gives a group homomorphism from
`Hom(Z, Y)` to the automorphisms of `M` over `Z`.

## Main definitions

* `CategoryTheory.Over.unipotentAut`: the homomorphism `Hom(Z, Y) → Aut (Over.mk u)`.

## Main results

* `CategoryTheory.Over.unipotentAut_injective`: it is injective if `u` is an epimorphism and `k` is
  a monomorphism.
-/

public section

namespace CategoryTheory

variable {C : Type*} [Category* C] [Preadditive C] {Y M Z : C} {k : Y ⟶ M} {u : M ⟶ Z}

/-- If `k ≫ u = 0`, the endomorphisms `𝟙 + u ≫ a ≫ k` compose by adding the morphisms `a`. -/
theorem Preadditive.id_add_comp_id_add_of_comp_eq_zero (hk : k ≫ u = 0) (a b : Z ⟶ Y) :
    (𝟙 M + u ≫ a ≫ k) ≫ (𝟙 M + u ≫ b ≫ k) = 𝟙 M + u ≫ (a + b) ≫ k := by
  simp [reassoc_of% hk, add_assoc]

namespace Over

/-- For morphisms `k : Y ⟶ M` and `u : M ⟶ Z` with `k ≫ u = 0`, the homomorphism sending
`a : Z ⟶ Y` to the automorphism `𝟙 + u ≫ a ≫ k` of `M` over `Z`. -/
def unipotentAut (hk : k ≫ u = 0) : Multiplicative (Z ⟶ Y) →* Aut (Over.mk u) where
  toFun a := .of <| Over.isoMk (f := Over.mk u) (g := Over.mk u)
    { hom := 𝟙 M + u ≫ a.toAdd ≫ k
      inv := 𝟙 M + u ≫ (-a.toAdd) ≫ k
      hom_inv_id := (Preadditive.id_add_comp_id_add_of_comp_eq_zero hk _ _).trans (by simp)
      inv_hom_id := (Preadditive.id_add_comp_id_add_of_comp_eq_zero hk _ _).trans (by simp) }
    (by simp [hk])
  map_one' := by ext; simp
  map_mul' a b := by
    ext
    exact (congrArg (𝟙 M + u ≫ · ≫ k) (add_comm _ _)).trans
      (Preadditive.id_add_comp_id_add_of_comp_eq_zero hk _ _).symm

/-- The endomorphism of `M` underlying `unipotentAut hk a` is `𝟙 + u ≫ a ≫ k`. -/
@[simp]
theorem unipotentAut_apply_asIso_hom_left (hk : k ≫ u = 0) (a : Multiplicative (Z ⟶ Y)) :
    (unipotentAut hk a).asIso.hom.left = 𝟙 M + u ≫ a.toAdd ≫ k :=
  (rfl)

/-- The inverse of the endomorphism of `M` underlying `unipotentAut hk a` is `𝟙 - u ≫ a ≫ k`. -/
@[simp]
theorem unipotentAut_apply_asIso_inv_left (hk : k ≫ u = 0) (a : Multiplicative (Z ⟶ Y)) :
    (unipotentAut hk a).asIso.inv.left = 𝟙 M - u ≫ a.toAdd ≫ k :=
  .trans (b := 𝟙 M + u ≫ (-a.toAdd) ≫ k) (rfl) (by simp [sub_eq_add_neg])

/-- `unipotentAut` is injective if `u` is an epimorphism and `k` is a monomorphism. -/
theorem unipotentAut_injective (hk : k ≫ u = 0) [Epi u] [Mono k] :
    Function.Injective (unipotentAut hk) := fun a b hab ↦ by
  have := congr(($hab).asIso.hom.left)
  simpa [cancel_epi, cancel_mono] using this

end Over

end CategoryTheory
