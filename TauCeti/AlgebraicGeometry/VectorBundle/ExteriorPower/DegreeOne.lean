/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.DegreeOne
public import TauCeti.AlgebraicGeometry.VectorBundle.ExteriorPower.Pullback
-- Proof-only: identify the full-subcategory lifts with their underlying module functors.
import all TauCeti.AlgebraicGeometry.VectorBundle.ExteriorPower.Basic
import all TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree

/-!
# The first exterior power of a finite locally free sheaf

This file records the natural isomorphism `⋀¹ E ≅ E` for finite locally free sheaves
(`TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.exteriorPowerOneIso`), whose components are the
isomorphisms `AlgebraicGeometry.Scheme.Modules.exteriorPowerOneIso` of the underlying modules, and
its compatibility with pullback.
-/

public section

noncomputable section

universe u

open CategoryTheory

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

open _root_.AlgebraicGeometry

variable {X Y : Scheme.{u}}

variable (X) in
/-- The first exterior power of finite locally free sheaves is the identity functor: `⋀¹ E ≅ E`,
naturally in `E`. -/
def exteriorPowerOneIso : exteriorPower X 1 ≅ 𝟭 (FiniteLocallyFreeSheaf X) :=
  NatIso.ofComponents (fun E ↦ ObjectProperty.isoMk _ (E.obj.exteriorPowerOneIso :))
    -- On underlying modules `exteriorPower X 1` is the corresponding full-subcategory lift.
    fun f ↦ ObjectProperty.hom_ext _ (Scheme.Modules.exteriorPowerOneIso_hom_naturality f.hom)

/-- On underlying modules, `⋀¹ E ≅ E` is `AlgebraicGeometry.Scheme.Modules.exteriorPowerOneIso`. -/
@[simp]
theorem exteriorPowerOneIso_hom_app_hom (E : FiniteLocallyFreeSheaf X) :
    ((exteriorPowerOneIso X).hom.app E).hom =
      eqToHom (exteriorPower_obj_obj 1 E) ≫ E.obj.exteriorPowerOneIso.hom :=
  -- The transport is an identity because `exteriorPower X 1` is a full-subcategory lift.
  (Category.id_comp _).symm

/-- On underlying modules, the inverse of `⋀¹ E ≅ E` is that of
`AlgebraicGeometry.Scheme.Modules.exteriorPowerOneIso`. -/
@[simp]
theorem exteriorPowerOneIso_inv_app_hom (E : FiniteLocallyFreeSheaf X) :
    ((exteriorPowerOneIso X).inv.app E).hom =
      E.obj.exteriorPowerOneIso.inv ≫ eqToHom (exteriorPower_obj_obj 1 E).symm :=
  -- The transport is an identity because `exteriorPower X 1` is a full-subcategory lift.
  (Category.comp_id _).symm

/-- `⋀¹ E ≅ E` is compatible with pullback. -/
@[reassoc]
theorem pullbackExteriorPowerIso_hom_app_comp_exteriorPowerOneIso_hom_app (f : X ⟶ Y)
    (E : FiniteLocallyFreeSheaf Y) :
    (pullbackExteriorPowerIso f 1).hom.app E ≫
        (exteriorPowerOneIso X).hom.app ((pullback f).obj E) =
      (pullback f).map ((exteriorPowerOneIso Y).hom.app E) := by
  ext1
  simp only [ObjectProperty.FullSubcategory.comp_hom, pullbackExteriorPowerIso_hom_app_hom,
    exteriorPowerOneIso_hom_app_hom, pullback_map_hom]
  -- The full-subcategory transports are identities, leaving the equation for modules.
  have h := Scheme.Modules.pullbackExteriorPowerIso_hom_comp_exteriorPowerOneIso_hom f E.obj
  rw [Scheme.Modules.pullbackExteriorPowerIso_hom] at h
  exact h

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
