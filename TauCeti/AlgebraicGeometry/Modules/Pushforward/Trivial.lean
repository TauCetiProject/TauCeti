/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.TensorProduct
public import TauCeti.AlgebraicGeometry.Modules.Pushforward.Unit

/-!
# The structure sheaf as a direct image

For `c : C ⟶ D` an isomorphism on functions over every open of `D`, for instance a contraction,
`𝒪_D ≅ c_* 𝒪_C` as modules (`AlgebraicGeometry.Scheme.Hom.trivialIsoPushforwardTrivial`).
-/

public section

open CategoryTheory TauCeti.AlgebraicGeometry
universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {C D : Scheme.{u}} (c : C ⟶ D) (hf : ∀ U, IsIso (c.app U))

/-- If `c : C ⟶ D` is an isomorphism on functions over every open of `D`, then `𝒪_D ≅ c_* 𝒪_C`. -/
noncomputable def trivialIsoPushforwardTrivial : (InvertibleSheaf.trivial D).obj ≅
    (Scheme.Modules.pushforward c).obj (InvertibleSheaf.trivial C).obj :=
  InvertibleSheaf.trivialObjIsoUnit D ≪≫
    @asIso _ _ _ _ (SheafOfModules.unitToPushforwardObjUnit c.toRingCatSheafHom)
      (c.isIso_unitToPushforwardObjUnit_of_isIso_app hf) ≪≫
    (Scheme.Modules.pushforward c).mapIso (InvertibleSheaf.trivialObjIsoUnit C).symm

/-- The isomorphism `𝒪_D ≅ c_* 𝒪_C` is the canonical map between the unit modules. -/
theorem trivialIsoPushforwardTrivial_hom :
    (c.trivialIsoPushforwardTrivial hf).hom = (InvertibleSheaf.trivialObjIsoUnit D).hom ≫
      SheafOfModules.unitToPushforwardObjUnit c.toRingCatSheafHom ≫
        (Scheme.Modules.pushforward c).map (InvertibleSheaf.trivialObjIsoUnit C).inv :=
  (rfl)

end AlgebraicGeometry.Scheme.Hom
