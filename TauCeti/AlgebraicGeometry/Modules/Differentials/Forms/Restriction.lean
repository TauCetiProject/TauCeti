/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Differentials.Forms.Basic
public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Restriction

/-!
# Restriction of relative differential forms

Relative forms restrict along open immersions by restricting the cotangent sheaf
and commuting restriction with exterior powers.
-/

public section

open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

variable (R : Type u) [CommRing R]
section OpenImmersion

variable {U X : Scheme.{u}} [X.Over (Spec (.of R))] [U.Over (Spec (.of R))]
  (j : U ⟶ X) [j.IsOver (Spec (.of R))]

/-- Relative differential `p`-forms commute with restriction along an open immersion over
`Spec R`. -/
def differentialFormsRestrictIso [IsOpenImmersion j] (p : ℕ) :
    (differentialForms R (X ↘ Spec (.of R)) p).restrict j ≅
      differentialForms R (U ↘ Spec (.of R)) p :=
  (Scheme.Modules.restrictFunctor j).mapIso (eqToIso (differentialForms_def R X p)) ≪≫
    (restrictExteriorPowerIso j p).symm.app (X.relativeDifferentials R) ≪≫
    (SheafOfModules.exteriorPower U.sheaf p).mapIso (relativeDifferentialsRestrictIso R j) ≪≫
    eqToIso (differentialForms_def R U p).symm

theorem differentialFormsRestrictIso_hom [IsOpenImmersion j] (p : ℕ) :
    (differentialFormsRestrictIso R j p).hom =
      (Scheme.Modules.restrictFunctor j).map (eqToHom (differentialForms_def R X p)) ≫
        (restrictExteriorPowerIso j p).inv.app (X.relativeDifferentials R) ≫
        (SheafOfModules.exteriorPower U.sheaf p).map (relativeDifferentialsRestrictIso R j).hom ≫
        eqToHom (differentialForms_def R U p).symm := (rfl)

theorem differentialFormsRestrictIso_inv [IsOpenImmersion j] (p : ℕ) :
    (differentialFormsRestrictIso R j p).inv =
      ((eqToHom (differentialForms_def R U p) ≫
        (SheafOfModules.exteriorPower U.sheaf p).map (relativeDifferentialsRestrictIso R j).inv) ≫
        (restrictExteriorPowerIso j p).hom.app (X.relativeDifferentials R)) ≫
        (Scheme.Modules.restrictFunctor j).map (eqToHom (differentialForms_def R X p).symm) := (rfl)

end OpenImmersion

end

end TauCeti.AlgebraicGeometry
