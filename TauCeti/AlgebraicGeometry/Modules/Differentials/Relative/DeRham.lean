/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import TauCeti.Algebra.Category.ModuleCat.Presheaf.DeRham
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.Sheafification
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Relative.Basic
public import TauCeti.Algebra.Homology.Adjunction
public import TauCeti.CategoryTheory.Sites.CommRingCat

-- Use the defining sheafification models of the relative differential sheaves in the degree
-- comparisons, whose codomains are expressed using the named differential sheaves.
import all TauCeti.AlgebraicGeometry.Modules.Differentials.Basic
import all TauCeti.AlgebraicGeometry.Modules.Differentials.Relative.Basic

/-!
# The relative de Rham complex of a scheme morphism

Sheafifying the sectionwise de Rham complex for the map from the inverse-image structure
presheaf to the structure presheaf gives a complex over the inverse-image structure sheaf.
Its terms are the exterior powers of the relative differential sheaf, with scalars
restricted to the inverse-image structure sheaf. The construction also applies to an arbitrary
morphism of presheaves of commutative rings into the structure presheaf of the source scheme.

See the Stacks Project, Tags 0FKF and 0FL6.
-/

public section

open CategoryTheory Opposite TopologicalSpace

universe u

noncomputable section

open PresheafOfModulesOfCommRing

namespace AlgebraicGeometry.Scheme

section

variable (X : Scheme.{u}) {A : X.Opensᵒᵖ ⥤ CommRingCat.{u}} (φ : A ⟶ X.presheaf)

local notation "J" => Opens.grothendieckTopology (X : TopCat)
local notation "Rₐ" => TauCeti.SheafOfModules.ringCatSheaf
  (Functor.obj (presheafToSheaf J CommRingCat) A)
local notation "η" => (Functor.whiskerRight (toSheafify J A) (forget₂ CommRingCat RingCat) :
  A ⋙ forget₂ CommRingCat RingCat ⟶ ObjectProperty.FullSubcategory.obj Rₐ)

/-- The relative de Rham complex for a map of presheaves into the structure presheaf of a
scheme, linear over the sheafification of the source presheaf. -/
-- Expose degree evaluation for the dependent types of the differential and unit formulas.
@[expose]
def deRhamComplexOfPresheaf : CochainComplex (SheafOfModules.{u} Rₐ) ℕ :=
  ((PresheafOfModules.sheafification (R := Rₐ) η).mapHomologicalComplex _).obj (deRhamComplex φ)

/-- Each term is the sheafification of the corresponding term of the presheaf complex. -/
@[simp]
theorem deRhamComplexOfPresheaf_X (n : ℕ) :
    (X.deRhamComplexOfPresheaf φ).X n =
      (PresheafOfModules.sheafification (R := Rₐ) η).obj ((deRhamComplex φ).X n) :=
  (rfl)

/-- The differential in consecutive degrees is the sheafification of the presheaf
differential. -/
@[simp]
theorem deRhamComplexOfPresheaf_d (n : ℕ) :
    (X.deRhamComplexOfPresheaf φ).d n (n + 1) =
      (PresheafOfModules.sheafification (R := Rₐ) η).map (deRhamD φ n) := by
  simp only [deRhamComplexOfPresheaf, Functor.mapHomologicalComplex_obj_d, deRhamComplex_d]
  rfl

/-- The map from the sheafification of the base presheaf to the structure sheaf. -/
def deRhamComplexBaseHom : Rₐ ⟶ X.ringCatSheaf :=
  (sheafCompose J (forget₂ CommRingCat RingCat)).map
    ⟨sheafifyLift J φ X.sheaf.property⟩

private theorem deRhamComplexBaseHom_fac (U : X.Opensᵒᵖ) (r : A.obj U) :
    (X.deRhamComplexBaseHom φ).hom.app U ((toSheafify J A).app U r) = φ.app U r :=
  congrArg (fun (g : A ⟶ X.presheaf) ↦ g.app U r)
    (toSheafify_sheafifyLift J φ X.sheaf.property)

local notation "F" => PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)
local notation "res" => PresheafOfModules.restrictScalars
  (Functor.whiskerRight φ (forget₂ CommRingCat RingCat))
local notation "resSheaf" => SheafOfModules.restrictScalars (X.deRhamComplexBaseHom φ)

-- Restrict the unit along the commutative square of ring maps obtained by sheafifying φ.
private def deRhamSheafificationUnit (P : PresheafOfModulesOfCommRing X.presheaf) :
    (res).obj P ⟶ (PresheafOfModules.restrictScalars η).obj ((resSheaf).obj ((F).obj P)).val :=
  PresheafOfModules.homMk (toSheafify J P.presheaf) fun U r m ↦ by
    let u : P ⟶ ((F).obj P).val :=
      (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app P
    change u.app U (φ.app U r • (show P.obj U from m)) =
      (X.deRhamComplexBaseHom φ).hom.app U ((toSheafify J A).app U r) • u.app U m
    rw [deRhamComplexBaseHom_fac]
    exact (u.app U).hom.map_smul _ _

private def deRhamSheafificationHom (P : PresheafOfModulesOfCommRing X.presheaf) :
    (PresheafOfModules.sheafification (R := Rₐ) η).obj ((res).obj P) ⟶ (resSheaf).obj ((F).obj P) :=
  (PresheafOfModules.sheafificationHomEquiv (R := Rₐ) η).symm (X.deRhamSheafificationUnit φ P)

-- Scalar restriction and module sheafification use the same underlying additive sheaf.
private theorem toSheaf_map_deRhamSheafificationHom
    (P : PresheafOfModulesOfCommRing X.presheaf) :
    (SheafOfModules.toSheaf Rₐ).map (X.deRhamSheafificationHom φ P) =
      𝟙 ((SheafOfModules.toSheaf Rₐ).obj
        ((PresheafOfModules.sheafification (R := Rₐ) η).obj ((res).obj P))) := by
  refine (PresheafOfModules.toSheaf_map_sheafificationHomEquiv_symm (R := Rₐ) η _).trans ?_
  -- The restricted unit was constructed from the additive sheafification unit.
  exact (CategoryTheory.sheafificationAdjunction J AddCommGrpCat).homEquiv_symm_unit P.presheaf

private def deRhamSheafificationIso (P : PresheafOfModulesOfCommRing X.presheaf) :
    (PresheafOfModules.sheafification (R := Rₐ) η).obj ((res).obj P) ≅ (resSheaf).obj ((F).obj P) :=
  have : IsIso (X.deRhamSheafificationHom φ P) := by
    let G := SheafOfModules.toSheaf Rₐ
    let g := X.deRhamSheafificationHom φ P
    have hid : IsIso (𝟙 (G.obj ((PresheafOfModules.sheafification (R := Rₐ) η).obj
      ((res).obj P)))) := inferInstance
    have : IsIso (G.map g) := (X.toSheaf_map_deRhamSheafificationHom φ P).symm ▸ hid
    exact isIso_of_reflects_iso g G
  asIso (X.deRhamSheafificationHom φ P)

/-- Degree `n` is the sheaf of relative exterior `n`-forms with scalars restricted to the
sheafification of the base presheaf. -/
def deRhamComplexOfPresheafXIso (n : ℕ) :
    (X.deRhamComplexOfPresheaf φ).X n ≅
      (resSheaf).obj ((SheafOfModules.exteriorPower X.sheaf n).obj
        (X.relativeDifferentialsOfPresheaf φ)) :=
  X.deRhamSheafificationIso φ (deRhamForms φ n) ≪≫
    (resSheaf).mapIso
      (PresheafOfModules.sheafificationExteriorPowerIso X.sheaf
        (DifferentialsConstruction.relativeDifferentials' φ) n)

/-- The unit of sheafification on the relative presheaf de Rham complex. -/
def deRhamComplexOfPresheafUnit :
    deRhamComplex φ ⟶
      ((SheafOfModules.forget Rₐ ⋙ PresheafOfModules.restrictScalars η).mapHomologicalComplex
        (.up ℕ)).obj (X.deRhamComplexOfPresheaf φ) := by
  let adj := PresheafOfModules.sheafificationAdjunction (R := Rₐ) η
  -- Mapping the complex by the composite functor is definitionally iterated mapping.
  change deRhamComplex φ ⟶
    ((SheafOfModules.forget Rₐ ⋙ PresheafOfModules.restrictScalars η).mapHomologicalComplex
      (.up ℕ)).obj (((PresheafOfModules.sheafification (R := Rₐ) η).mapHomologicalComplex
        (.up ℕ)).obj (deRhamComplex φ))
  exact (adj.mapHomologicalComplex (.up ℕ)).unit.app (deRhamComplex φ)

/-- In each degree the complex unit is the unit of module sheafification. -/
@[simp]
theorem deRhamComplexOfPresheafUnit_f (n : ℕ) :
    (X.deRhamComplexOfPresheafUnit φ).f n =
      (PresheafOfModules.sheafificationAdjunction (R := Rₐ) η).unit.app ((deRhamComplex φ).X n) :=
  Adjunction.mapHomologicalComplex_unit_app_f _ _ _ _

/-- Exterior differentiation on the image of a presheaf section is induced by the
ordinary exterior differential of the map on sections. -/
theorem deRhamComplexOfPresheaf_d_unit (n : ℕ) (U : X.Opensᵒᵖ)
    (ω : (deRhamForms φ n).obj U) :
    let : Algebra (A.obj U) (X.presheaf.obj U) := (φ.app U).hom.toAlgebra
    ((X.deRhamComplexOfPresheaf φ).d n (n + 1)).val.app U
        (((X.deRhamComplexOfPresheafUnit φ).f n).app U ω) =
      ((X.deRhamComplexOfPresheafUnit φ).f (n + 1)).app U
        (TauCeti.DeRham.d (A.obj U) (X.presheaf.obj U) n ω) := by
  let : Algebra (A.obj U) (X.presheaf.obj U) := (φ.app U).hom.toAlgebra
  have h := (X.deRhamComplexOfPresheafUnit φ).comm n (n + 1)
  rw [Functor.mapHomologicalComplex_obj_d, deRhamComplex_d] at h
  have hU := congrArg (fun g ↦ (g.app U).hom ω) h
  simp only [PresheafOfModules.comp_app, ModuleCat.hom_comp] at hU
  -- Forgetting and restricting scalars leave the differential's section maps unchanged.
  exact hU.trans (congrArg (fun v ↦ ((X.deRhamComplexOfPresheafUnit φ).f (n + 1)).app U v)
    (deRhamD_app_apply φ n U ω))

/-- The comparison sends an elementary presheaf form to the coefficient times the local
wedge of the universal differentials of its factors. -/
theorem deRhamComplexOfPresheafXIso_hom_val_app_unit_elementary (n : ℕ) (U : X.Opensᵒᵖ)
    (c : X.presheaf.obj U) (b : Fin n → X.presheaf.obj U) :
    let : Algebra (A.obj U) (X.presheaf.obj U) := (φ.app U).hom.toAlgebra
    (X.deRhamComplexOfPresheafXIso φ n).hom.val.app U
        (((X.deRhamComplexOfPresheafUnit φ).f n).app U
          (TauCeti.DeRham.elementary (A.obj U) (B := X.presheaf.obj U) c b)) =
      c • (X.relativeDifferentialsOfPresheaf φ).exteriorPowerMk (R := X.sheaf) U
        (fun i ↦ (X.universalDerivationOfPresheaf φ).d (b i)) := by
  let : Algebra (A.obj U) (X.presheaf.obj U) := (φ.app U).hom.toAlgebra
  let P := DifferentialsConstruction.relativeDifferentials' φ
  rw [deRhamComplexOfPresheafUnit_f]
  -- The scalar-restricted maps act on the same sections as the maps over the structure sheaf.
  change (PresheafOfModules.sheafificationExteriorPowerIso X.sheaf P n).hom.val.app U
    ((X.deRhamSheafificationHom φ (deRhamForms φ n)).val.app U
      (((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app
        (deRhamForms φ n)).app U
          (TauCeti.DeRham.elementary (A.obj U) (B := X.presheaf.obj U) c b))) = _
  have happ (z : ((F).obj (deRhamForms φ n)).val.obj U) :
      (X.deRhamSheafificationHom φ (deRhamForms φ n)).val.app U z = z :=
    congrArg (fun g ↦ g.hom.app U z)
      (X.toSheaf_map_deRhamSheafificationHom φ (deRhamForms φ n))
  refine (congrArg (fun z : ((F).obj (deRhamForms φ n)).val.obj U ↦
    (PresheafOfModules.sheafificationExteriorPowerIso X.sheaf P n).hom.val.app U z)
    (happ _)).trans ?_
  -- The presheaf of forms uses the algebraic exterior power on sections.
  erw [TauCeti.DeRham.elementary_def, map_smul, map_smul,
    PresheafOfModules.sheafificationExteriorPowerIso_hom_val_app_unit_mk]
  exact congrArg (fun m ↦ c • (X.relativeDifferentialsOfPresheaf φ).exteriorPowerMk
    (R := X.sheaf) U m)
    (funext fun i ↦ (eq_of_heq (X.universalDerivationOfPresheaf_d φ (b i))).symm)

end

namespace Hom

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- The relative de Rham complex, linear over the inverse-image structure sheaf. -/
abbrev relativeDeRhamComplex : CochainComplex
    (SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf f.inverseImageStructureSheaf)) ℕ :=
  X.deRhamComplexOfPresheaf f.inverseImageStructurePresheafHom

/-- Degree `n` of the relative de Rham complex is the sheaf of exterior `n`-forms
with scalars restricted to the inverse-image structure sheaf. -/
def relativeDeRhamComplexXIso (n : ℕ) :
    f.relativeDeRhamComplex.X n ≅
      (SheafOfModules.restrictScalars
        (X.deRhamComplexBaseHom f.inverseImageStructurePresheafHom)).obj
        ((SheafOfModules.exteriorPower X.sheaf n).obj f.relativeDifferentials) :=
  X.deRhamComplexOfPresheafXIso f.inverseImageStructurePresheafHom n

/-- The sheafification unit of the relative presheaf de Rham complex. -/
abbrev relativeDeRhamComplexUnit :=
  X.deRhamComplexOfPresheafUnit f.inverseImageStructurePresheafHom

/-- Under the comparison with the exterior power of the relative differential sheaf,
elementary forms map to the corresponding coefficient times the wedge of universal
differentials. -/
theorem relativeDeRhamComplexXIso_hom_val_app_unit_elementary (n : ℕ) (U : X.Opensᵒᵖ)
    (c : X.presheaf.obj U) (b : Fin n → X.presheaf.obj U) :
    let : Algebra (f.inverseImageStructurePresheaf.obj U) (X.presheaf.obj U) :=
      (f.inverseImageStructurePresheafHom.app U).hom.toAlgebra
    (f.relativeDeRhamComplexXIso n).hom.val.app U
        ((f.relativeDeRhamComplexUnit.f n).app U
          (TauCeti.DeRham.elementary (f.inverseImageStructurePresheaf.obj U) c b)) =
      c • f.relativeDifferentials.exteriorPowerMk (R := X.sheaf) U
        (fun i ↦ f.universalDerivation.d (b i)) := by
  unfold relativeDeRhamComplexXIso universalDerivation
  exact X.deRhamComplexOfPresheafXIso_hom_val_app_unit_elementary
    f.inverseImageStructurePresheafHom n U c b

end Hom

end AlgebraicGeometry.Scheme

end
