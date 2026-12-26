/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Presheaf.DeRham
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.Sheafification
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Relative.Basic
public import TauCeti.Algebra.Homology.Adjunction

-- Identify the relative differential sheaves and their derivations with the sheafification model.
import all TauCeti.AlgebraicGeometry.Modules.Differentials.Basic
import all TauCeti.AlgebraicGeometry.Modules.Differentials.Relative.Basic

/-!
# The relative de Rham complex of a scheme morphism

Sheafifying the sectionwise de Rham complex for the map from the inverse-image structure
presheaf to the structure presheaf gives a complex over the inverse-image structure sheaf.
Its underlying sheaves in each degree are the exterior powers of the relative differential
sheaf. The construction also applies to an arbitrary morphism of presheaves of
commutative rings into the structure presheaf of the source scheme.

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
theorem deRhamComplexOfPresheaf_X (n : ℕ) :
    (X.deRhamComplexOfPresheaf φ).X n =
      (PresheafOfModules.sheafification (R := Rₐ) η).obj ((deRhamComplex φ).X n) :=
  (rfl)

/-- The differential in consecutive degrees is the sheafification of the presheaf
differential. -/
theorem deRhamComplexOfPresheaf_d (n : ℕ) :
    (X.deRhamComplexOfPresheaf φ).d n (n + 1) =
      (PresheafOfModules.sheafification (R := Rₐ) η).map (deRhamD φ n) := by
  change (PresheafOfModules.sheafification (R := Rₐ) η).map ((deRhamComplex φ).d n (n + 1)) = _
  exact congrArg (fun g ↦ (PresheafOfModules.sheafification (R := Rₐ) η).map g)
    (deRhamComplex_d φ n)

/-- The underlying additive sheaf in degree `n` is the sheaf of relative exterior `n`-forms. -/
def deRhamComplexOfPresheafXIso (n : ℕ) :
    (SheafOfModules.toSheaf Rₐ).obj ((X.deRhamComplexOfPresheaf φ).X n) ≅
      (SheafOfModules.toSheaf X.ringCatSheaf).obj
        ((SheafOfModules.exteriorPower X.sheaf n).obj (X.relativeDifferentialsOfPresheaf φ)) := by
  let P := DifferentialsConstruction.relativeDifferentials' φ
  -- The additive sheafification is definitionally independent of scalar restriction.
  change (SheafOfModules.toSheaf X.ringCatSheaf).obj
    ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj (deRhamForms φ n)) ≅
    (SheafOfModules.toSheaf X.ringCatSheaf).obj ((SheafOfModules.exteriorPower X.sheaf n).obj
      ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj P))
  exact (SheafOfModules.toSheaf X.ringCatSheaf).mapIso
    (PresheafOfModules.sheafificationExteriorPowerIso X.sheaf P n)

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
  -- Forgetting and restricting scalars leave the differential's section maps unchanged.
  have hU := congrArg (fun g ↦ g.app U ω) h
  exact hU.trans (congrArg (fun v ↦ ((X.deRhamComplexOfPresheafUnit φ).f (n + 1)).app U v)
    (deRhamD_app_apply φ n U ω))

/-- The comparison sends an elementary presheaf form to the coefficient times the local
wedge of the universal differentials of its factors. -/
theorem deRhamComplexOfPresheafXIso_hom_unit_elementary (n : ℕ) (U : X.Opensᵒᵖ)
    (c : X.presheaf.obj U) (b : Fin n → X.presheaf.obj U) :
    let : Algebra (A.obj U) (X.presheaf.obj U) := (φ.app U).hom.toAlgebra
    (X.deRhamComplexOfPresheafXIso φ n).hom.hom.app U
        (((X.deRhamComplexOfPresheafUnit φ).f n).app U
          (TauCeti.DeRham.elementary (A.obj U) c b)) =
      c • (X.relativeDifferentialsOfPresheaf φ).exteriorPowerMk (R := X.sheaf) U
        (fun i ↦ (X.universalDerivationOfPresheaf φ).d (b i)) := by
  let : Algebra (A.obj U) (X.presheaf.obj U) := (φ.app U).hom.toAlgebra
  let F := PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)
  let adj := PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)
  let P := DifferentialsConstruction.relativeDifferentials' φ
  let Q := (PresheafOfModulesOfCommRing.exteriorPower n).obj (F.obj P).val
  let g : deRhamForms φ n ⟶ Q :=
    (PresheafOfModulesOfCommRing.exteriorPower n).map (adj.unit.app P)
  let e := (SheafOfModules.exteriorPowerIso n (F.obj P)).inv
  let w : (deRhamForms φ n).obj U := TauCeti.DeRham.elementary (A.obj U) c b
  rw [deRhamComplexOfPresheafUnit_f, deRhamComplexOfPresheafXIso]
  -- Scalar restriction and the additive sheafification comparisons preserve the section maps.
  change ((PresheafOfModules.sheafificationExteriorPowerIso X.sheaf P n).hom).val.app U
    ((adj.unit.app (deRhamForms φ n)).app U w) = _
  rw [PresheafOfModules.sheafificationExteriorPowerIso_hom]
  change e.val.app U ((F.map g).val.app U
    ((adj.unit.app (deRhamForms φ n)).app U w)) = _
  have h := congrArg (fun k ↦ k.app U w) (adj.unit.naturality g)
  change (adj.unit.app Q).app U (g.app U w) =
    (F.map g).val.app U ((adj.unit.app (deRhamForms φ n)).app U w) at h
  rw [← h]
  rw [SheafOfModules.exteriorPowerMk_def (R := X.sheaf)
    (X.relativeDifferentialsOfPresheaf φ) U (fun i ↦ (X.universalDerivationOfPresheaf φ).d (b i))]
  dsimp only [w]
  -- The algebraic elementary form uses the exterior power of the same section module.
  erw [TauCeti.DeRham.elementary_def]
  erw [map_smul, map_smul, map_smul, exteriorPower_map_app, ModuleCat.exteriorPower.map_mk]
  -- The universal derivation is the presheaf derivation followed by the sheafification unit.
  rfl

end

namespace Hom

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- The relative de Rham complex, linear over the inverse-image structure sheaf. -/
abbrev relativeDeRhamComplex : CochainComplex
    (SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf f.inverseImageStructureSheaf)) ℕ :=
  X.deRhamComplexOfPresheaf f.inverseImageStructurePresheafHom

/-- The underlying additive sheaf in degree `n` is the sheaf of relative exterior `n`-forms. -/
def relativeDeRhamComplexXIso (n : ℕ) :
    (SheafOfModules.toSheaf _).obj (f.relativeDeRhamComplex.X n) ≅
      (SheafOfModules.toSheaf X.ringCatSheaf).obj
        ((SheafOfModules.exteriorPower X.sheaf n).obj f.relativeDifferentials) := by
  unfold relativeDifferentials
  exact X.deRhamComplexOfPresheafXIso f.inverseImageStructurePresheafHom n

/-- The sheafification unit of the relative presheaf de Rham complex. -/
abbrev relativeDeRhamComplexUnit :=
  X.deRhamComplexOfPresheafUnit f.inverseImageStructurePresheafHom

/-- Exterior differentiation on the image of a presheaf section is induced by the
ordinary exterior differential of the inverse-image structure presheaf map. -/
theorem relativeDeRhamComplex_d_unit (n : ℕ) (U : X.Opensᵒᵖ)
    (ω : (deRhamForms f.inverseImageStructurePresheafHom n).obj U) :
    let : Algebra (f.inverseImageStructurePresheaf.obj U) (X.presheaf.obj U) :=
      (f.inverseImageStructurePresheafHom.app U).hom.toAlgebra
    (f.relativeDeRhamComplex.d n (n + 1)).val.app U
        ((f.relativeDeRhamComplexUnit.f n).app U ω) =
      (f.relativeDeRhamComplexUnit.f (n + 1)).app U
        (TauCeti.DeRham.d (f.inverseImageStructurePresheaf.obj U) (X.presheaf.obj U) n ω) :=
  X.deRhamComplexOfPresheaf_d_unit f.inverseImageStructurePresheafHom n U ω

/-- Under the comparison with the exterior power of the relative differential sheaf,
elementary forms map to the corresponding coefficient times the wedge of universal
differentials. -/
theorem relativeDeRhamComplexXIso_hom_unit_elementary (n : ℕ) (U : X.Opensᵒᵖ)
    (c : X.presheaf.obj U) (b : Fin n → X.presheaf.obj U) :
    let : Algebra (f.inverseImageStructurePresheaf.obj U) (X.presheaf.obj U) :=
      (f.inverseImageStructurePresheafHom.app U).hom.toAlgebra
    (f.relativeDeRhamComplexXIso n).hom.hom.app U
        ((f.relativeDeRhamComplexUnit.f n).app U
          (TauCeti.DeRham.elementary (f.inverseImageStructurePresheaf.obj U) c b)) =
      c • f.relativeDifferentials.exteriorPowerMk (R := X.sheaf) U
        (fun i ↦ f.universalDerivation.d (b i)) := by
  unfold relativeDeRhamComplexXIso universalDerivation
  exact X.deRhamComplexOfPresheafXIso_hom_unit_elementary f.inverseImageStructurePresheafHom n U c b

end Hom

end AlgebraicGeometry.Scheme

end
