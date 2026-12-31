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

* `TauCeti.AlgebraicGeometry.imageIdealSheaf_specFormsHomUnit`: its image ideal sheaf.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry Scheme.Modules KaehlerDifferential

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
