/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.BaseChange

/-!
# Base change of the structure-sheaf quotient

For an affine morphism `f`, the cokernel of `𝒪 ⟶ f_*𝒪` commutes with arbitrary base change.
The isomorphism `pullbackCokernelUnitToPushforwardIso` and its inverse intertwine the
cokernel projections. In particular the pullback to a point is the quotient for the fibre.
For rewriting, specify the target of the structure map as `(pushforward f).obj (𝟙_ X.Modules)`
in `cokernel` and `cokernel.π` so that the projections lie in the scheme module category.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry

universe u

namespace CategoryTheory.IsPullback

open AlgebraicGeometry.Scheme.Modules

variable {X Y X' Y' : Scheme.{u}} {f : X ⟶ Y} {f' : X' ⟶ Y'} {g : Y' ⟶ Y} {g' : X' ⟶ X}

/-- The structure-sheaf quotient of an affine morphism commutes with any base change. -/
def pullbackCokernelUnitToPushforwardIso (H : IsPullback g' f' f g) [IsAffineHom f] :
    (Scheme.Modules.pullback g).obj (cokernel (X := (pushforward f).obj (𝟙_ X.Modules))
      (SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom)) ≅
      cokernel (X := (pushforward f').obj (𝟙_ X'.Modules))
        (SheafOfModules.unitToPushforwardObjUnit f'.toRingCatSheafHom) :=
  -- The unit isomorphisms, stated with `𝟙_`, fit the structure maps: `𝟙_` is the unit sheaf.
  PreservesCokernel.iso (Scheme.Modules.pullback g) _ ≪≫
    cokernel.mapIso _ _ (pullbackObjUnitIso g) H.pullbackPushforwardUnitIso
      H.pullback_map_unitToPushforwardObjUnit_comp_pullbackPushforwardUnitIso_hom

/-- The base change isomorphism on quotients intertwines the two cokernel projections
via the comparison of direct images `pullbackPushforwardUnitIso`. -/
@[reassoc (attr := simp), simp]
theorem pullback_map_π_comp_pullbackCokernelUnitToPushforwardIso_hom
    (H : IsPullback g' f' f g) [IsAffineHom f] :
    (Scheme.Modules.pullback g).map (cokernel.π (X := (pushforward f).obj (𝟙_ X.Modules))
        (SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom)) ≫
        H.pullbackCokernelUnitToPushforwardIso.hom =
      H.pullbackPushforwardUnitIso.hom ≫
        cokernel.π (X := (pushforward f').obj (𝟙_ X'.Modules))
          (SheafOfModules.unitToPushforwardObjUnit f'.toRingCatSheafHom) := by
  -- The cokernel projections are stated in the underlying sheaf category.
  erw [pullbackCokernelUnitToPushforwardIso, Iso.trans_hom, PreservesCokernel.π_iso_hom_assoc,
    cokernel.mapIso_hom, cokernel.π_desc]

/-- Transporting the new cokernel projection back gives the pulled-back projection
precomposed with the inverse comparison of direct images. -/
@[reassoc (attr := simp), simp]
theorem π_comp_pullbackCokernelUnitToPushforwardIso_inv
    (H : IsPullback g' f' f g) [IsAffineHom f] :
    cokernel.π (X := (pushforward f').obj (𝟙_ X'.Modules))
      (SheafOfModules.unitToPushforwardObjUnit f'.toRingCatSheafHom) ≫
        H.pullbackCokernelUnitToPushforwardIso.inv =
      H.pullbackPushforwardUnitIso.inv ≫
        (Scheme.Modules.pullback g).map (cokernel.π (X := (pushforward f).obj (𝟙_ X.Modules))
          (SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom)) := by
  rw [Iso.comp_inv_eq, Category.assoc,
    H.pullback_map_π_comp_pullbackCokernelUnitToPushforwardIso_hom, Iso.inv_hom_id_assoc]

end CategoryTheory.IsPullback
