/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.DeRham
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Relative.Basic

-- Use the defining sheafification models of the relative differential sheaves in the degree
-- comparisons, whose codomains are expressed using the named differential sheaves.
import all TauCeti.AlgebraicGeometry.Modules.Differentials.Basic
import all TauCeti.AlgebraicGeometry.Modules.Differentials.Relative.Basic

/-!
# The relative de Rham complex of a scheme morphism

Sheafifying the sectionwise de Rham complex for the map from the inverse-image structure
presheaf to the structure presheaf gives a complex over the inverse-image structure sheaf.
Its terms are the exterior powers of the relative differential sheaf, with scalars
restricted to the inverse-image structure sheaf.

See the Stacks Project, Tags 0FKF and 0FL6.
-/

public section

open CategoryTheory Opposite TopologicalSpace

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme

namespace Hom

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- The relative de Rham complex, linear over the inverse-image structure sheaf. -/
abbrev relativeDeRhamComplex : CochainComplex
    (SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf f.inverseImageStructureSheaf)) ℕ :=
  (Opens.grothendieckTopology X).sheafifiedDeRhamComplex f.inverseImageStructurePresheafHom

/-- Degree `n` of the relative de Rham complex is the sheaf of exterior `n`-forms
with scalars restricted to the inverse-image structure sheaf. -/
def relativeDeRhamComplexXIso (n : ℕ) :
    f.relativeDeRhamComplex.X n ≅
      (SheafOfModules.restrictScalars
        (X.sheaf.sheafifyLiftToRingCat f.inverseImageStructurePresheafHom)).obj
        ((SheafOfModules.exteriorPower X.sheaf n).obj f.relativeDifferentials) :=
  X.sheaf.sheafifiedDeRhamComplexXIso f.inverseImageStructurePresheafHom n

/-- The sheafification unit of the relative presheaf de Rham complex. -/
abbrev relativeDeRhamComplexUnit :=
  (Opens.grothendieckTopology X).sheafifiedDeRhamComplexUnit f.inverseImageStructurePresheafHom

/-- Under the comparison with the exterior power of the relative differential sheaf,
elementary forms map to the corresponding coefficient times the wedge of universal
differentials. -/
@[simp↓]
theorem relativeDeRhamComplexXIso_hom_val_app_unit_elementary (n : ℕ) (U : X.Opensᵒᵖ)
    (c : X.presheaf.obj U) (b : Fin n → X.presheaf.obj U) :
    let : Algebra (f.inverseImageStructurePresheaf.obj U) (X.presheaf.obj U) :=
      (f.inverseImageStructurePresheafHom.app U).hom.toAlgebra
    (f.relativeDeRhamComplexXIso n).hom.val.app U
        ((f.relativeDeRhamComplexUnit.f n).app U
          (TauCeti.DeRham.elementary (f.inverseImageStructurePresheaf.obj U)
            (B := X.presheaf.obj U) c b)) =
      c • f.relativeDifferentials.exteriorPowerMk (R := X.sheaf) U
        (fun i ↦ f.universalDerivation.d (b i)) := by
  unfold relativeDeRhamComplexXIso universalDerivation
  refine (X.sheaf.sheafifiedDeRhamComplexXIso_hom_val_app_unit_elementary
    f.inverseImageStructurePresheafHom n U c b).trans ?_
  refine congrArg (fun m ↦ c • f.relativeDifferentials.exteriorPowerMk (R := X.sheaf) U m)
    (funext fun i ↦ ?_)
  -- The degree comparison uses the defining sheafification, so the transport is an identity.
  exact (X.universalDerivationOfPresheaf_d f.inverseImageStructurePresheafHom (b i)).symm

end Hom

end AlgebraicGeometry.Scheme

end
