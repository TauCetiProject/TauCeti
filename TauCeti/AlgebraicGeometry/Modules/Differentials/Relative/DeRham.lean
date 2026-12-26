/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Presheaf.DeRham
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.Sheafification
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Relative.Basic
public import Mathlib.Algebra.Homology.Additive

/-!
# The relative de Rham complex of a scheme morphism

Sheafifying the sectionwise de Rham complex for the map from the inverse-image structure
presheaf to the structure presheaf gives a complex over the inverse-image structure sheaf.
Its underlying sheaves in each degree are the exterior powers of the relative differential
sheaf.

See the Stacks Project, Tags 0FKF and 0FL6.
-/

public section

open CategoryTheory Opposite TopologicalSpace

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} (f : X ⟶ S)

open PresheafOfModulesOfCommRing

/-- The inverse-image structure sheaf, realized by sheafifying the inverse-image
presheaf of commutative rings. -/
abbrev inverseImageStructureSheaf : TopCat.Sheaf CommRingCat.{u} X :=
  (presheafToSheaf _ CommRingCat.{u}).obj f.inverseImageStructurePresheaf

/-- The sheafification model agrees with pullback of the structure sheaf. -/
def inverseImageStructureSheafIso :
    f.inverseImageStructureSheaf ≅ (TopCat.Sheaf.pullback CommRingCat.{u} f.base).obj S.sheaf :=
  ((TopCat.Sheaf.pullbackIso CommRingCat.{u} f.base).app S.sheaf).symm

/-- The unit from the inverse-image structure presheaf to the inverse-image structure sheaf,
viewed as presheaves of rings. -/
abbrev inverseImageStructureSheafUnit :
    (f.inverseImageStructurePresheaf ⋙ forget₂ CommRingCat RingCat) ⟶
      (TauCeti.SheafOfModules.ringCatSheaf f.inverseImageStructureSheaf).obj :=
  Functor.whiskerRight (CategoryTheory.toSheafify _ f.inverseImageStructurePresheaf)
    (forget₂ CommRingCat RingCat)

instance : Presheaf.IsLocallyInjective (Opens.grothendieckTopology (X : TopCat))
    f.inverseImageStructureSheafUnit where
  equalizerSieve_mem x y h :=
    Presheaf.equalizerSieve_mem _
      (CategoryTheory.toSheafify _ f.inverseImageStructurePresheaf) x y h

instance : Presheaf.IsLocallySurjective (Opens.grothendieckTopology (X : TopCat))
    f.inverseImageStructureSheafUnit where
  imageSieve_mem s :=
    Presheaf.imageSieve_mem _ (CategoryTheory.toSheafify _ f.inverseImageStructurePresheaf) s

/-- The relative de Rham complex, with its differential linear over the inverse-image base
structure sheaf. -/
def relativeDeRhamComplex : CochainComplex
    (SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf f.inverseImageStructureSheaf)) ℕ :=
  ((PresheafOfModules.sheafification f.inverseImageStructureSheafUnit).mapHomologicalComplex _).obj
    (deRhamComplex f.inverseImageStructurePresheafHom)

/-- The underlying additive sheaf in degree `n` is the sheaf of relative exterior `n`-forms. -/
def relativeDeRhamComplexXIso (n : ℕ) :
    (SheafOfModules.toSheaf _).obj (f.relativeDeRhamComplex.X n) ≅
      (SheafOfModules.toSheaf X.ringCatSheaf).obj
        ((SheafOfModules.exteriorPower X.sheaf n).obj f.relativeDifferentials) := by
  -- Degree evaluation of the mapped complex is definitionally degreewise sheafification.
  change (SheafOfModules.toSheaf _).obj
    ((PresheafOfModules.sheafification f.inverseImageStructureSheafUnit).obj
      ((deRhamComplex f.inverseImageStructurePresheafHom).X n)) ≅ _
  rw [deRhamComplex_X, f.relativeDifferentials_eq_sheafification]
  let P := deRhamForms f.inverseImageStructurePresheafHom n
  let α := Functor.whiskerRight f.inverseImageStructurePresheafHom (forget₂ CommRingCat RingCat)
  exact ((PresheafOfModules.sheafificationCompToSheaf f.inverseImageStructureSheafUnit).app
      ((PresheafOfModules.restrictScalars α).obj P)) ≪≫
    (presheafToSheaf _ AddCommGrpCat.{u}).mapIso
      ((PresheafOfModules.restrictScalarsCompToPresheaf α).app P) ≪≫
    ((PresheafOfModules.sheafificationCompToSheaf (𝟙 X.ringCatSheaf.obj)).app P).symm ≪≫
    (SheafOfModules.toSheaf X.ringCatSheaf).mapIso
      (PresheafOfModules.sheafificationExteriorPowerIso X.sheaf
        (DifferentialsConstruction.relativeDifferentials' f.inverseImageStructurePresheafHom) n)

/-- The map from the sectionwise de Rham complex to the underlying complex of presheaves
of the relative de Rham complex, induced by sheafification. -/
def relativeDeRhamComplexUnit :
    deRhamComplex f.inverseImageStructurePresheafHom ⟶
      ((SheafOfModules.forget _ ⋙
          PresheafOfModules.restrictScalars f.inverseImageStructureSheafUnit).mapHomologicalComplex
            (.up ℕ)).obj f.relativeDeRhamComplex :=
  let adj := PresheafOfModules.sheafificationAdjunction f.inverseImageStructureSheafUnit
  (Functor.mapHomologicalComplexIdIso _ (.up ℕ)).inv.app _ ≫
    (adj.unit.mapHomologicalComplex (.up ℕ)).app _

/-- Exterior differentiation on the image of a presheaf section is induced by the
ordinary exterior differential of the map on sections. -/
theorem relativeDeRhamComplex_d_unit (n : ℕ) (U : X.Opensᵒᵖ)
    (ω : (deRhamForms f.inverseImageStructurePresheafHom n).obj U) :
    let : Algebra (f.inverseImageStructurePresheaf.obj U) (X.presheaf.obj U) :=
      (f.inverseImageStructurePresheafHom.app U).hom.toAlgebra
    (f.relativeDeRhamComplex.d n (n + 1)).val.app U
        ((f.relativeDeRhamComplexUnit.f n).app U ω) =
      (f.relativeDeRhamComplexUnit.f (n + 1)).app U
        (TauCeti.DeRham.d (f.inverseImageStructurePresheaf.obj U) (X.presheaf.obj U) n ω) := by
  let : Algebra (f.inverseImageStructurePresheaf.obj U) (X.presheaf.obj U) :=
    (f.inverseImageStructurePresheafHom.app U).hom.toAlgebra
  have h := f.relativeDeRhamComplexUnit.comm n (n + 1)
  rw [deRhamComplex_d] at h
  have hU := congrArg (fun g ↦ g.app U ω) h
  exact hU.trans (congrArg (fun v ↦ (f.relativeDeRhamComplexUnit.f (n + 1)).app U v)
    (deRhamD_app_apply f.inverseImageStructurePresheafHom n U ω))

end AlgebraicGeometry.Scheme.Hom

end
