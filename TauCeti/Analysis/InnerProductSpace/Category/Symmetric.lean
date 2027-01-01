/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
public import TauCeti.Analysis.InnerProductSpace.Category.Monoidal

/-!
# The flip braiding of finite-dimensional Hilbert spaces

The flips `x ⊗ y ↦ y ⊗ x` make the tensor category `TauCeti.FDHilbertCat 𝕜` of finite-dimensional
Hilbert spaces a symmetric monoidal category with unitary braiding, and the forgetful functor to
`ModuleCat 𝕜` is braided.

## Main declarations

* `TauCeti.FDHilbertCat.symmetricCategory`: the flip braiding, with
  `TauCeti.FDHilbertCat.braiding_hom_hom` and `TauCeti.FDHilbertCat.braiding_inv_hom`. Its values on
  `x ⊗ y` are `TauCeti.FDHilbertCat.braiding_hom_hom_tmul` and
  `TauCeti.FDHilbertCat.braiding_inv_hom_tmul`.
* `TauCeti.FDHilbertCat.isUnitary_braiding_hom`, `TauCeti.FDHilbertCat.isUnitary_braiding_inv`: the
  braiding and its inverse are unitary.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory TensorProduct

universe u

namespace TauCeti.FDHilbertCat

variable {𝕜 : Type u} [RCLike 𝕜] (X Y : FDHilbertCat.{u, u} 𝕜)

open Functor.LaxMonoidal in
/-- The forgetful functor sends the flip of Hilbert spaces to the flip of modules. -/
private theorem forgetToModule_μ_comp_map_commIsometry :
    μ forgetToModule X Y ≫ forgetToModule.map (commIsometry 𝕜 X Y).toFDHilbertCatIso.hom =
      (β_ (forgetToModule.obj X) (forgetToModule.obj Y)).hom ≫ μ forgetToModule Y X := by
  have h : ModuleCat.ofHom (commIsometry 𝕜 X Y : X ⊗[𝕜] Y →L[𝕜] Y ⊗[𝕜] X).toLinearMap =
      (β_ (ModuleCat.of 𝕜 X) (ModuleCat.of 𝕜 Y)).hom := by
    refine ModuleCat.hom_ext (TensorProduct.ext' fun x y ↦ ?_)
    -- Both sides are the flip at `x ⊗ₜ y`, once the coercion of `commIsometry` to a linear map is
    -- unfolded. `rw` does not apply, because the target of the braiding of `ModuleCat 𝕜` has
    -- carrier `Y ⊗[𝕜] X` only after unfolding.
    exact ((commIsometry_apply (E := X) (F := Y) (x ⊗ₜ[𝕜] y)).trans
      (TensorProduct.comm_tmul 𝕜 X Y x y)).trans (ModuleCat.MonoidalCategory.braiding_hom_apply
        (M := ModuleCat.of 𝕜 X) (N := ModuleCat.of 𝕜 Y) x y).symm
  simp only [forgetToModule_μ, forgetToModule_map, LinearIsometryEquiv.toFDHilbertCatIso_hom_hom]
  -- The comparisons are identities of `X ⊗[𝕜] Y` and `Y ⊗[𝕜] X`, whose types match those of the
  -- other arrows only after unfolding the tensor product of `FDHilbertCat`, so `rw` does not apply.
  exact (Category.id_comp _).trans (h.trans (Category.comp_id _).symm)

/-- The flip braiding of finite-dimensional Hilbert spaces, `TensorProduct.commIsometry`. -/
instance braidedCategory : BraidedCategory (FDHilbertCat.{u, u} 𝕜) :=
  .ofFaithful forgetToModule (fun X Y ↦ (commIsometry 𝕜 X Y).toFDHilbertCatIso) fun X Y ↦ by
    exact forgetToModule_μ_comp_map_commIsometry X Y

/-- The braiding is the unitary isomorphism of `TensorProduct.commIsometry`. -/
theorem braiding_eq_toFDHilbertCatIso :
    β_ X Y = (commIsometry 𝕜 X Y).toFDHilbertCatIso (X := X ⊗ Y) (Y := Y ⊗ X) := (rfl)

/-- The braiding is `TensorProduct.commIsometry`. -/
@[simp] theorem braiding_hom_hom :
    (β_ X Y).hom.hom = (commIsometry 𝕜 X Y : X ⊗[𝕜] Y →L[𝕜] Y ⊗[𝕜] X) := by
  rw [braiding_eq_toFDHilbertCatIso]
  exact LinearIsometryEquiv.toFDHilbertCatIso_hom_hom _

/-- The inverse braiding is `TensorProduct.commIsometry` in the other direction. -/
@[simp] theorem braiding_inv_hom :
    (β_ X Y).inv.hom = (commIsometry 𝕜 Y X : Y ⊗[𝕜] X →L[𝕜] X ⊗[𝕜] Y) := by
  rw [braiding_eq_toFDHilbertCatIso, ← commIsometry_symm]
  exact LinearIsometryEquiv.toFDHilbertCatIso_inv_hom _

variable {X Y} in
/-- The braiding sends `x ⊗ y` to `y ⊗ x`. -/
@[simp↓] theorem braiding_hom_hom_tmul (x : X) (y : Y) :
    ((β_ X Y).hom.hom : X ⊗[𝕜] Y →L[𝕜] Y ⊗[𝕜] X) (x ⊗ₜ y) = y ⊗ₜ x := by
  rw [braiding_hom_hom]
  -- Here `commIsometry` is coerced to a continuous linear map. `rw` does not remove the coercion,
  -- because the carrier of `X ⊗ Y` is `X ⊗[𝕜] Y` only after unfolding.
  exact (commIsometry_apply (E := X) (F := Y) (x ⊗ₜ[𝕜] y)).trans
    (TensorProduct.comm_tmul 𝕜 X Y x y)

variable {X Y} in
/-- The inverse braiding sends `y ⊗ x` to `x ⊗ y`. -/
@[simp↓] theorem braiding_inv_hom_tmul (x : X) (y : Y) :
    ((β_ X Y).inv.hom : Y ⊗[𝕜] X →L[𝕜] X ⊗[𝕜] Y) (y ⊗ₜ x) = x ⊗ₜ y := by
  rw [braiding_inv_hom]
  -- The coercion of `commIsometry` stays for the same reason as in `braiding_hom_hom_tmul`.
  exact (commIsometry_apply (E := Y) (F := X) (y ⊗ₜ[𝕜] x)).trans
    (TensorProduct.comm_tmul 𝕜 Y X y x)

/-- The forgetful functor to `𝕜`-modules is braided. -/
instance : (forgetToModule (𝕜 := 𝕜) : FDHilbertCat.{u, u} 𝕜 ⥤ _).Braided where
  braided X Y := by
    rw [braiding_eq_toFDHilbertCatIso]
    exact forgetToModule_μ_comp_map_commIsometry X Y

/-- Finite-dimensional Hilbert spaces form a symmetric monoidal category under the flip. -/
instance symmetricCategory : SymmetricCategory (FDHilbertCat.{u, u} 𝕜) :=
  .ofFaithful forgetToModule

/-- The flip braiding is unitary. -/
@[simp] theorem isUnitary_braiding_hom : IsUnitary (β_ X Y).hom := by
  rw [braiding_eq_toFDHilbertCatIso]
  exact LinearIsometryEquiv.isUnitary_toFDHilbertCatIso_hom _

/-- The dagger of the flip braiding is its inverse. -/
@[simp, grind =] theorem dagger_braiding_hom : dagger (β_ X Y).hom = (β_ X Y).inv :=
  (β_ X Y).dagger_hom_eq_inv_of_isUnitary (isUnitary_braiding_hom X Y)

/-- The inverse of the flip braiding is unitary. -/
@[simp] theorem isUnitary_braiding_inv : IsUnitary (β_ X Y).inv := by
  rw [← IsIso.Iso.inv_hom]
  exact (isUnitary_inv_iff _).2 (isUnitary_braiding_hom X Y)

/-- The dagger of the inverse of the flip braiding is the braiding. -/
@[simp, grind =] theorem dagger_braiding_inv : dagger (β_ X Y).inv = (β_ X Y).hom :=
  (β_ X Y).symm.dagger_hom_eq_inv_of_isUnitary (isUnitary_braiding_inv X Y)

end TauCeti.FDHilbertCat
