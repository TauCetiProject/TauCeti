/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.Image.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Quasicoherent
public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Affine
public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Quasicoherent

import TauCeti.AlgebraicGeometry.IdealSheaf.Image.Tilde

/-!
# Functionals on the differential forms of an affine scheme

For an `R`-algebra `A`, a linear map `⋀ᵈ Ω[A⁄R] → A` gives a morphism `⋀ᵈ Ω_{Spec A/R} ⟶ 𝒪_{Spec A}`
of quasi-coherent sheaves, whose image is the ideal sheaf of the image of the linear map.

## Main definitions

* `TauCeti.AlgebraicGeometry.specFormsHomUnit`: the morphism `⋀ᵈ Ω_{Spec A/R} ⟶ 𝒪_{Spec A}` given by
  a linear map `⋀ᵈ Ω[A⁄R] → A`.

## Main results

* `TauCeti.AlgebraicGeometry.specFormsHomUnit_app_exteriorPowerMk_d`: its value on the form
  `da₁ ∧ ⋯ ∧ da_d` given by elements of `A`.
* `TauCeti.AlgebraicGeometry.imageIdealSheaf_specFormsHomUnit`: its image ideal sheaf.
-/

public section

open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry Scheme.Modules KaehlerDifferential

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

variable (R : Type u) [CommRing R]

/-- The morphism `⋀ᵈ Ω_{Spec A/R} ⟶ 𝒪_{Spec A}` of quasi-coherent sheaves given by a linear map
`ℓ : ⋀ᵈ Ω[A⁄R] → A`. -/
def specFormsHomUnit (A : CommRingCat.{u}) [Algebra R A] {d : ℕ} (ℓ : ⋀[A]^d Ω[A⁄R] →ₗ[A] A) :
    (exteriorPower d).obj ((Spec A).relativeDifferentials R) ⟶ 𝟙_ (Spec A).Modules :=
  (exteriorPower d).map (relativeDifferentialsSpecIso R A).hom ≫
    (tildeExteriorPowerIso d (.of A Ω[A⁄R])).inv ≫
      tilde.map (N := .of A A) (ModuleCat.ofHom ℓ) ≫ tildeSelf.hom

/-- The definition of `specFormsHomUnit`: through `Ω_{Spec A/R} ≅ Ω[A⁄R]~` and the compatibility of
exterior powers with `M ↦ M~`, it is the morphism of sheaves associated with `ℓ`. -/
theorem specFormsHomUnit_def (A : CommRingCat.{u}) [Algebra R A] {d : ℕ}
    (ℓ : ⋀[A]^d Ω[A⁄R] →ₗ[A] A) :
    specFormsHomUnit R A ℓ = (exteriorPower d).map (relativeDifferentialsSpecIso R A).hom ≫
      (tildeExteriorPowerIso d (.of A Ω[A⁄R])).inv ≫
        tilde.map (N := .of A A) (ModuleCat.ofHom ℓ) ≫ tildeSelf.hom :=
  (rfl)

/-- On sections over any open `U`, `specFormsHomUnit R A ℓ` sends the form `da₁ ∧ ⋯ ∧ da_d` given
by elements `a₁, …, a_d` of `A` to the restriction to `U` of the function
`ℓ (da₁ ∧ ⋯ ∧ da_d)`. -/
@[simp↓] -- Apply the formula before `simp` moves the restriction to `U` out of the differentials.
theorem specFormsHomUnit_app_exteriorPowerMk_d (A : CommRingCat.{u}) [Algebra R A] {d : ℕ}
    (ℓ : ⋀[A]^d Ω[A⁄R] →ₗ[A] A) (U : (Spec A).Opens) (a : Fin d → A) :
    (specFormsHomUnit R A ℓ).app U
        (((Spec A).relativeDifferentials R).exteriorPowerMk (R := (Spec A).sheaf) (op U) fun i ↦
          ((Spec A).universalDerivation R).d
            ((Spec A).presheaf.map U.leTop.op ((Scheme.ΓSpecIso A).inv (a i)))) =
      (Spec A).presheaf.map U.leTop.op
        ((Scheme.ΓSpecIso A).inv (ℓ (exteriorPower.ιMulti A d fun i ↦ D R A (a i)))) := by
  -- The four factors of `specFormsHomUnit` are evaluated in turn.
  have h₁ := (SheafOfModules.exteriorPower_map_val_app_mk (R := (Spec A).sheaf) d
    (relativeDifferentialsSpecIso R A).hom (op U) fun i ↦
      ((Spec A).universalDerivation R).d
        ((Spec A).presheaf.map U.leTop.op ((Scheme.ΓSpecIso A).inv (a i)))).trans
    (congrArg ((tilde (.of A Ω[A⁄R])).exteriorPowerMk (R := (Spec A).sheaf) (op U))
      (funext fun i ↦ relativeDifferentialsSpecIso_hom_app_d R A U (a i)))
  have h₂ := tildeExteriorPowerIso_inv_toOpen_mk d (.of A Ω[A⁄R]) U fun i ↦ D R A (a i)
  have h₃ := tilde_map_val_app_toOpen (M := (ModuleCat.of A Ω[A⁄R]).exteriorPower d)
    (N := .of A A) (ModuleCat.ofHom ℓ) U (exteriorPower.ιMulti A d fun i ↦ D R A (a i))
  rw [specFormsHomUnit_def]
  -- A composite of morphisms of sheaves of modules acts on sections by the successive maps, and
  -- `tildeSelf` acts as the identity, both by definition.
  exact (congrArg _ (congrArg _ h₁)).trans ((congrArg _ h₂).trans
    (h₃.trans (tilde_toOpen_self A U _)))

/-- The image ideal sheaf of `specFormsHomUnit R A ℓ` is the ideal sheaf of the image of `ℓ`. -/
@[simp]
theorem imageIdealSheaf_specFormsHomUnit (A : CommRingCat.{u}) [Algebra R A] {d : ℕ}
    (ℓ : ⋀[A]^d Ω[A⁄R] →ₗ[A] A) :
    (specFormsHomUnit R A ℓ).imageIdealSheaf = .ofIdealSpec (LinearMap.range ℓ) := by
  rw [specFormsHomUnit_def]
  -- `⋀[A]^d Ω[A⁄R]` is the module underlying `(ModuleCat.of A Ω[A⁄R]).exteriorPower d` by
  -- definition; `rw` does not see through this, so the steps are chained as terms.
  exact (Hom.imageIdealSheaf_comp_iso _
    ((exteriorPower d).mapIso (relativeDifferentialsSpecIso R A))).trans
      ((Hom.imageIdealSheaf_comp_iso _ (tildeExteriorPowerIso d (.of A Ω[A⁄R])).symm).trans
        (imageIdealSheaf_tilde_map_comp_tildeSelf_hom
          (M := (ModuleCat.of A Ω[A⁄R]).exteriorPower d) (ModuleCat.ofHom ℓ)))

end

end TauCeti.AlgebraicGeometry
