/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Pullback.Basic

/-!
# The first exterior power of a module on a scheme

For a module `E` on a scheme `X`, this file records the isomorphism `⋀¹ E ≅ E` in the category of
modules on `X` (`AlgebraicGeometry.Scheme.Modules.exteriorPowerOneIso`), as a component of
`SheafOfModules.exteriorPowerOneIso`. It is natural in `E` and compatible with pullback.
-/

public section

noncomputable section

universe u

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- The identification `⋀¹ E ≅ E` for a module on a scheme. -/
def exteriorPowerOneIso (E : X.Modules) : (exteriorPower 1).obj E ≅ E :=
  (SheafOfModules.exteriorPowerOneIso X.sheaf).app E

/-- `⋀¹ E ≅ E` is the component at `E` of `SheafOfModules.exteriorPowerOneIso`. -/
theorem exteriorPowerOneIso_def (E : X.Modules) :
    E.exteriorPowerOneIso = (SheafOfModules.exteriorPowerOneIso X.sheaf).app E :=
  (rfl)

/-- `⋀¹ E ≅ E` is natural in `E`. -/
@[reassoc]
theorem exteriorPowerOneIso_hom_naturality {E F : X.Modules} (f : E ⟶ F) :
    (exteriorPower 1).map f ≫ F.exteriorPowerOneIso.hom = E.exteriorPowerOneIso.hom ≫ f :=
  (SheafOfModules.exteriorPowerOneIso X.sheaf).hom.naturality f

/-- `⋀¹ E ≅ E` is compatible with pullback. -/
@[reassoc]
theorem pullbackExteriorPowerIso_hom_comp_exteriorPowerOneIso_hom {Y : Scheme.{u}} (f : Y ⟶ X)
    (E : X.Modules) :
    (E.pullbackExteriorPowerIso f 1).hom ≫ ((pullback f).obj E).exteriorPowerOneIso.hom =
      (pullback f).map E.exteriorPowerOneIso.hom :=
  (congrArg (· ≫ _) (pullbackExteriorPowerIso_hom f 1 E)).trans
    (pullbackExteriorPowerComparison_app_comp_exteriorPowerOneIso f E)

end AlgebraicGeometry.Scheme.Modules
