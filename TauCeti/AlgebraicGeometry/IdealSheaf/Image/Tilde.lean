/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.Image.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
public import Mathlib.AlgebraicGeometry.Modules.Tilde

import TauCeti.AlgebraicGeometry.Modules.FittingIdeal.Cokernel
import TauCeti.AlgebraicGeometry.Modules.FittingIdeal.Image

/-!
# The image ideal sheaf of a linear map to the ring

A linear map `ℓ : M → A` over a commutative ring `A` gives a morphism of quasi-coherent sheaves
`M~ ⟶ 𝒪_{Spec A}`. Its image ideal sheaf is the one of the ideal `ℓ(M)` of `A`
(`AlgebraicGeometry.imageIdealSheaf_tilde_map_comp_tildeSelf_hom`).
-/

public section

open CategoryTheory MonoidalCategory

universe u

namespace AlgebraicGeometry

/-- The image ideal sheaf of the morphism `M~ ⟶ 𝒪_{Spec A}` given by a linear map `ℓ : M → A` is
the ideal sheaf of the image of `ℓ`. -/
@[simp]
theorem imageIdealSheaf_tilde_map_comp_tildeSelf_hom {A : CommRingCat.{u}} {M : ModuleCat.{u} A}
    (ℓ : M ⟶ ModuleCat.of A A) :
    Scheme.Modules.Hom.imageIdealSheaf (tilde.map ℓ ≫ tildeSelf.hom) =
      Scheme.IdealSheafData.ofIdealSpec (LinearMap.range ℓ.hom) := by
  have h : (tilde.map ℓ ≫ tildeSelf.hom) ≫ tildeSelf.inv = 𝟙 _ ≫ tilde.map ℓ :=
    ((Iso.comp_inv_eq tildeSelf).mpr rfl).trans (Category.id_comp _).symm
  rw [Scheme.Modules.Hom.imageIdealSheaf_eq_fittingIdeal_cokernel,
    Scheme.Modules.fittingIdeal_cokernel_congr (N := 𝟙_ (Spec A).Modules) (Iso.refl _)
      tildeSelf.symm h,
    Scheme.Modules.fittingIdeal_cokernel_tilde, TauCeti.fittingIdeal_quotient_zero]

end AlgebraicGeometry
