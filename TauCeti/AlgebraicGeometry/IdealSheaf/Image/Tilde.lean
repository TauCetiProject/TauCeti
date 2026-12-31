/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.Image.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
public import Mathlib.AlgebraicGeometry.Modules.Tilde

import TauCeti.AlgebraicGeometry.Modules.Tilde.Basic
import TauCeti.CategoryTheory.Thin

/-!
# The image ideal sheaf of a linear map to the ring

A linear map `ℓ : M → A` over a commutative ring `A` gives a morphism of quasi-coherent sheaves
`M~ ⟶ 𝒪_{Spec A}`. Its image ideal sheaf is the one of the ideal `ℓ(M)` of `A`
(`AlgebraicGeometry.imageIdealSheaf_tilde_map_comp_tildeSelf_hom`).
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- The image ideal sheaf of the morphism `M~ ⟶ 𝒪_{Spec A}` given by a linear map `ℓ : M → A` is
the ideal sheaf of the image of `ℓ`. -/
theorem imageIdealSheaf_tilde_map_comp_tildeSelf_hom {A : CommRingCat.{u}} {M : ModuleCat.{u} A}
    (ℓ : M ⟶ ModuleCat.of A A) :
    Scheme.Modules.Hom.imageIdealSheaf (tilde.map ℓ ≫ tildeSelf.hom) =
      Scheme.IdealSheafData.ofIdealSpec (LinearMap.range ℓ.hom) := by
  -- On global sections, the morphism is `ℓ` followed by `A ≅ Γ(Spec A, ⊤)`.
  have key (m : M) : (tilde.map ℓ ≫ tildeSelf.hom).app ⊤ (tilde.toOpen M ⊤ m) =
      (Scheme.ΓSpecIso A).inv.hom (ℓ.hom m) := by
    have h := TauCeti.AlgebraicGeometry.tilde_map_val_app_toOpen (N := ModuleCat.of A A) ℓ ⊤ m
    rw [TauCeti.AlgebraicGeometry.tilde_toOpen_self, Functor.map_apply_eq_self] at h
    -- `tildeSelf` is `Iso.refl`, so composing with it does not change the value.
    exact h
  have h : Scheme.Modules.Hom.imageIdeal (tilde.map ℓ ≫ tildeSelf.hom) ⊤ =
      Ideal.map (Scheme.ΓSpecIso A).inv.hom (LinearMap.range ℓ.hom) := by
    ext s
    rw [Scheme.Modules.Hom.mem_imageIdeal, Ideal.mem_map_iff_of_surjective _
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso A).inv).surjective]
    constructor
    · rintro ⟨t, rfl⟩
      obtain ⟨m, rfl⟩ := (ConcreteCategory.bijective_of_isIso (tilde.toOpen M ⊤)).surjective t
      exact ⟨ℓ.hom m, ⟨m, rfl⟩, (key m).symm⟩
    · rintro ⟨_, ⟨m, rfl⟩, rfl⟩
      exact ⟨tilde.toOpen M ⊤ m, key m⟩
  apply Scheme.IdealSheafData.ext_of_isAffine
  rw [Scheme.Modules.Hom.imageIdealSheaf_ideal, Scheme.IdealSheafData.ofIdealTop_ideal]
  simpa using h

end AlgebraicGeometry
