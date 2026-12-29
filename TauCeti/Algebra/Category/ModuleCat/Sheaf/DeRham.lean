/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Presheaf.DeRham
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.Sheafification
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Sheafification
public import TauCeti.Algebra.Homology.Adjunction

/-!
# Sheafified relative de Rham complexes

For a map from a presheaf of commutative rings to a sheaf of commutative rings on a site,
the sectionwise relative de Rham complex sheafifies to a complex linear over the sheafification
of the source. On a topological space, its terms identify with exterior powers of the sheafified
relative differentials, with scalars restricted to the sheafified source.
-/

public section

open CategoryTheory Opposite TopologicalSpace

universe u v w

noncomputable section

open PresheafOfModulesOfCommRing

namespace CategoryTheory.Sheaf

section Site

variable {C : Type v} [Category.{w} C] {J : GrothendieckTopology C}
  (B : Sheaf J CommRingCat.{u}) {A : Cᵒᵖ ⥤ CommRingCat.{u}} (φ : A ⟶ B.obj)
  [HasWeakSheafify J CommRingCat.{u}] [J.WEqualsLocallyBijective CommRingCat.{u}]
  [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

local notation "Rₐ" => TauCeti.SheafOfModules.ringCatSheaf
  (Functor.obj (presheafToSheaf J CommRingCat) A)
local notation "η" => (Functor.whiskerRight (toSheafify J A) (forget₂ CommRingCat RingCat) :
  A ⋙ forget₂ CommRingCat RingCat ⟶ ObjectProperty.FullSubcategory.obj Rₐ)

/-- The relative de Rham complex for a map of presheaves into a sheaf of
commutative rings on a site, linear over the sheafification of the source presheaf. -/
-- Expose degree evaluation for the dependent types of the differential and unit formulas.
@[expose]
def sheafifiedDeRhamComplex : CochainComplex (SheafOfModules.{u} Rₐ) ℕ :=
  ((PresheafOfModules.sheafification (R := Rₐ) η).mapHomologicalComplex _).obj (deRhamComplex φ)

/-- Each term is the sheafification of the corresponding term of the presheaf complex. -/
@[simp]
theorem sheafifiedDeRhamComplex_X (n : ℕ) :
    (B.sheafifiedDeRhamComplex φ).X n =
      (PresheafOfModules.sheafification (R := Rₐ) η).obj ((deRhamComplex φ).X n) :=
  (rfl)

/-- The differential in consecutive degrees is the sheafification of the presheaf
differential. -/
@[simp]
theorem sheafifiedDeRhamComplex_d (n : ℕ) :
    (B.sheafifiedDeRhamComplex φ).d n (n + 1) =
      (PresheafOfModules.sheafification (R := Rₐ) η).map (deRhamD φ n) := by
  simp only [sheafifiedDeRhamComplex, Functor.mapHomologicalComplex_obj_d, deRhamComplex_d]
  -- Both maps use the same sectionwise differential after restricting the degree objects.
  rfl

/-- The unit of sheafification on the relative presheaf de Rham complex. -/
def sheafifiedDeRhamComplexUnit :
    deRhamComplex φ ⟶
      ((SheafOfModules.forget Rₐ ⋙ PresheafOfModules.restrictScalars η).mapHomologicalComplex
        (.up ℕ)).obj (B.sheafifiedDeRhamComplex φ) := by
  let adj := PresheafOfModules.sheafificationAdjunction (R := Rₐ) η
  -- Mapping the complex by the composite functor is definitionally iterated mapping.
  change deRhamComplex φ ⟶
    ((SheafOfModules.forget Rₐ ⋙ PresheafOfModules.restrictScalars η).mapHomologicalComplex
      (.up ℕ)).obj (((PresheafOfModules.sheafification (R := Rₐ) η).mapHomologicalComplex
        (.up ℕ)).obj (deRhamComplex φ))
  exact (adj.mapHomologicalComplex (.up ℕ)).unit.app (deRhamComplex φ)

/-- In each degree the complex unit is the unit of module sheafification. -/
@[simp]
theorem sheafifiedDeRhamComplexUnit_f (n : ℕ) :
    (B.sheafifiedDeRhamComplexUnit φ).f n =
      (PresheafOfModules.sheafificationAdjunction (R := Rₐ) η).unit.app ((deRhamComplex φ).X n) :=
  Adjunction.mapHomologicalComplex_unit_app_f _ _ _ _

/-- Exterior differentiation on the image of a presheaf section is induced by the
ordinary exterior differential of the map on sections. -/
@[simp↓]
theorem sheafifiedDeRhamComplex_d_unit (n : ℕ) (U : Cᵒᵖ) :
    let : Algebra (A.obj U) (B.obj.obj U) := (φ.app U).hom.toAlgebra
    ∀ ω : TauCeti.DeRham.Forms (A.obj U) (B.obj.obj U) n,
      ((B.sheafifiedDeRhamComplex φ).d n (n + 1)).val.app U
          (((B.sheafifiedDeRhamComplexUnit φ).f n).app U ω) =
        ((B.sheafifiedDeRhamComplexUnit φ).f (n + 1)).app U
          (TauCeti.DeRham.d (A.obj U) (B.obj.obj U) n ω) := by
  dsimp only
  intro ω
  let : Algebra (A.obj U) (B.obj.obj U) := (φ.app U).hom.toAlgebra
  have h := (B.sheafifiedDeRhamComplexUnit φ).comm n (n + 1)
  rw [Functor.mapHomologicalComplex_obj_d, deRhamComplex_d] at h
  have hU := congrArg (fun g ↦ (g.app U).hom ω) h
  simp only [PresheafOfModules.comp_app, ModuleCat.hom_comp] at hU
  -- Forgetting and restricting scalars leave the differential's section maps unchanged.
  exact hU.trans (congrArg (fun v ↦ ((B.sheafifiedDeRhamComplexUnit φ).f (n + 1)).app U v)
    (deRhamD_app_apply φ n U ω))

end Site

variable {X : TopCat.{u}} (B : TopCat.Sheaf CommRingCat.{u} X)
  {A : X.Presheaf CommRingCat.{u}} (φ : A ⟶ B.obj)

local notation "Rᵦ" => TauCeti.SheafOfModules.ringCatSheaf B
local notation "F" => PresheafOfModules.sheafification (𝟙 (ObjectProperty.FullSubcategory.obj Rᵦ))
local notation "resSheaf" => SheafOfModules.restrictScalars (B.sheafifyLiftToRingCat φ)

/-- Degree `n` is the sheaf of relative exterior `n`-forms with scalars restricted to the
sheafification of the base presheaf. -/
def sheafifiedDeRhamComplexXIso (n : ℕ) :
    (B.sheafifiedDeRhamComplex φ).X n ≅
      (resSheaf).obj ((SheafOfModules.exteriorPower B n).obj
        ((F).obj (DifferentialsConstruction.relativeDifferentials' φ))) :=
  PresheafOfModules.sheafificationRestrictScalarsIso B φ (deRhamForms φ n) ≪≫
    (resSheaf).mapIso
      (PresheafOfModules.sheafificationExteriorPowerIso B
        (DifferentialsConstruction.relativeDifferentials' φ) n)

/-- The comparison sends an elementary presheaf form to the coefficient times the local
wedge of the sheafified differentials of its factors. -/
@[simp↓]
theorem sheafifiedDeRhamComplexXIso_hom_val_app_unit_elementary (n : ℕ) (U : (Opens X)ᵒᵖ)
    (c : B.obj.obj U) (b : Fin n → B.obj.obj U) :
    let : Algebra (A.obj U) (B.obj.obj U) := (φ.app U).hom.toAlgebra
    (B.sheafifiedDeRhamComplexXIso φ n).hom.val.app U
        (((B.sheafifiedDeRhamComplexUnit φ).f n).app U
          (TauCeti.DeRham.elementary (A.obj U) (B := B.obj.obj U) c b)) =
      c • ((F).obj (DifferentialsConstruction.relativeDifferentials' φ)).exteriorPowerMk (R := B) U
        (fun i ↦ ((PresheafOfModules.sheafificationAdjunction (𝟙 (Rᵦ).obj)).unit.app
          (DifferentialsConstruction.relativeDifferentials' φ)).app U
            ((DifferentialsConstruction.derivation' φ).d (b i))) := by
  let : Algebra (A.obj U) (B.obj.obj U) := (φ.app U).hom.toAlgebra
  let P := DifferentialsConstruction.relativeDifferentials' φ
  rw [sheafifiedDeRhamComplexUnit_f]
  let e := PresheafOfModules.sheafificationRestrictScalarsIso B φ (deRhamForms φ n)
  -- The scalar-restricted maps act on the same sections as the maps over the target ring sheaf.
  change (PresheafOfModules.sheafificationExteriorPowerIso B P n).hom.val.app U
    (e.hom.val.app U
      (((PresheafOfModules.sheafificationAdjunction (𝟙 (Rᵦ).obj)).unit.app
        (deRhamForms φ n)).app U
          (TauCeti.DeRham.elementary (A.obj U) (B := B.obj.obj U) c b))) = _
  have happ (z : ((F).obj (deRhamForms φ n)).val.obj U) : e.hom.val.app U z = z :=
    congrArg (fun g ↦ g.hom.app U z)
      (PresheafOfModules.toSheaf_map_sheafificationRestrictScalarsIso_hom B φ (deRhamForms φ n))
  refine (congrArg (fun z : ((F).obj (deRhamForms φ n)).val.obj U ↦
    (PresheafOfModules.sheafificationExteriorPowerIso B P n).hom.val.app U z)
    (happ _)).trans ?_
  -- The presheaf of forms uses the algebraic exterior power on sections.
  erw [TauCeti.DeRham.elementary_def, map_smul, map_smul,
    PresheafOfModules.sheafificationExteriorPowerIso_hom_val_app_unit_mk]
  -- The presheaf derivation is the Kähler differential on each open.
  rfl

end CategoryTheory.Sheaf

end
