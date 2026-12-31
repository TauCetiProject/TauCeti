/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.CategoryTheory.Sites.Adjunction
public import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
public import TauCeti.CategoryTheory.Sites.ConstantSheaf
public import TauCeti.CategoryTheory.Sites.Limits
public import TauCeti.CategoryTheory.Sites.Preadditive
public import TauCeti.CategoryTheory.Sites.Whiskering

/-!
# Restriction of scalars for sheaves of modules

Restriction of scalars of module-valued sheaves is sectionwise restriction of the module
structures. It is a left adjoint to sectionwise coextension, by restricting the
module-category adjunction to sheaves. In conjunction with the sectionwise preservation
of finite limits, this proves that it is exact.

Sectionwise restriction along the identity is the identity functor
(`CategoryTheory.GrothendieckTopology.sheafComposeRestrictScalarsIdIso`), and sectionwise
restriction along a composite is the composite of the restrictions
(`CategoryTheory.GrothendieckTopology.sheafComposeRestrictScalarsCompIso`).

Restriction commutes with the underlying additive sheaf. Compatibility with sections is
provided by the existing `CategoryTheory.Sheaf.ΓCompIsoSheafComposeCompΓ`, applied to
`ModuleCat.restrictScalars`. The adjunction supplies preservation of finite colimits;
sectionwise finite-limit preservation then gives exactness of coefficient restriction.

A linear map into a restricted module induces a map of constant sheaves, and a ring
homomorphism acts on their constant sections by applying the homomorphism. These maps
respect identities and composition.

The proofs are adapted from Paul-Lez/HodgeConjecture, PR 184, commit
8e2c6e031559b77a70734c30de60f6df95fc7eba,
`HodgeConjecture/Mathlib/Algebra/Category/ModuleCat/Sheaf/ChangeOfRings.lean`.
The constant-module coefficient map is adapted from
[HodgeConjecture, Filtration](https://github.com/Paul-Lez/HodgeConjecture/blob/8e2c6e031559b77a70734c30de60f6df95fc7eba/HodgeConjecture/Definitions/AlgebraicGeometry/Hodge/Filtration.lean#L284-L303).
-/

public section

open CategoryTheory Limits

universe u₁ u₂ u₃ t w v v'

namespace CategoryTheory.GrothendieckTopology

open Sheaf

variable {C : Type w} [Category.{v} C] (J : GrothendieckTopology C)

/-- The sectionwise restriction and coextension of scalars on sheaves are adjoint,
by restriction of the module-category adjunction. -/
noncomputable def restrictCoextendScalarsAdj {R : Type u₁} {S : Type u₂}
    [Ring R] [Ring S] (f : R →+* S)
    [J.HasSheafCompose (ModuleCat.restrictScalars.{max u₂ t} f)]
    [J.HasSheafCompose (ModuleCat.coextendScalars.{u₁, u₂, max u₂ t} f)] :
    sheafCompose J (ModuleCat.restrictScalars.{max u₂ t} f) ⊣
      sheafCompose J (ModuleCat.coextendScalars.{u₁, u₂, max u₂ t} f) :=
  ((ModuleCat.restrictCoextendScalarsAdj f).whiskerRight Cᵒᵖ).restrictFullyFaithful
    (fullyFaithfulSheafToPresheaf J _) (fullyFaithfulSheafToPresheaf J _)
    (Iso.refl _) (Iso.refl _)

/-- The unit on a sheaf is the sectionwise unit of the coefficient adjunction. -/
@[simp]
lemma restrictCoextendScalarsAdj_unit_app_hom
    {R : Type u₁} {S : Type u₂} [Ring R] [Ring S] (f : R →+* S)
    [J.HasSheafCompose (ModuleCat.restrictScalars.{max u₂ t} f)]
    [J.HasSheafCompose (ModuleCat.coextendScalars.{u₁, u₂, max u₂ t} f)]
    (F : Sheaf J (ModuleCat.{max u₂ t} S)) :
    ((restrictCoextendScalarsAdj J f).unit.app F).hom =
      ((ModuleCat.restrictCoextendScalarsAdj f).whiskerRight Cᵒᵖ).unit.app F.obj := by
  rw [← ObjectProperty.ι_map]
  rw [restrictCoextendScalarsAdj, Adjunction.map_restrictFullyFaithful_unit_app]
  simp

/-- The counit on a sheaf is the sectionwise counit of the coefficient adjunction. -/
@[simp]
lemma restrictCoextendScalarsAdj_counit_app_hom
    {R : Type u₁} {S : Type u₂} [Ring R] [Ring S] (f : R →+* S)
    [J.HasSheafCompose (ModuleCat.restrictScalars.{max u₂ t} f)]
    [J.HasSheafCompose (ModuleCat.coextendScalars.{u₁, u₂, max u₂ t} f)]
    (F : Sheaf J (ModuleCat.{max u₂ t} R)) :
    ((restrictCoextendScalarsAdj J f).counit.app F).hom =
      ((ModuleCat.restrictCoextendScalarsAdj f).whiskerRight Cᵒᵖ).counit.app F.obj := by
  rw [← ObjectProperty.ι_map]
  rw [restrictCoextendScalarsAdj, Adjunction.map_restrictFullyFaithful_counit_app]
  simp

/-- Restriction of scalars on module-valued sheaves is a left adjoint. In particular it
preserves colimits. -/
noncomputable instance isLeftAdjoint_sheafCompose_restrictScalars
    {R : Type u₁} {S : Type u₂} [Ring R] [Ring S] (f : R →+* S)
    [J.HasSheafCompose (ModuleCat.restrictScalars.{max u₂ t} f)] :
    (sheafCompose J (ModuleCat.restrictScalars.{max u₂ t} f)).IsLeftAdjoint := by
  have : J.HasSheafCompose (ModuleCat.coextendScalars.{u₁, u₂, max u₂ t} f) :=
    hasSheafCompose_of_preservesLimitsOfSize _
  exact (restrictCoextendScalarsAdj J f).isLeftAdjoint

/-- Sectionwise restriction of scalars along the identity of `R` is isomorphic to the identity
functor of sheaves of `R`-modules. -/
noncomputable def sheafComposeRestrictScalarsIdIso (R : Type u₁) [Ring R]
    [J.HasSheafCompose (ModuleCat.restrictScalars.{v'} (RingHom.id R))] :
    sheafCompose J (ModuleCat.restrictScalars.{v'} (RingHom.id R)) ≅
      𝟭 (Sheaf J (ModuleCat.{v'} R)) :=
  NatIso.ofComponents (fun A ↦ (fullyFaithfulSheafToPresheaf _ _).preimageIso
    (Functor.isoWhiskerLeft A.obj (ModuleCat.restrictScalarsId R) ≪≫ A.obj.rightUnitor))
    -- Naturality holds on elements by definition: the components of
    -- `ModuleCat.restrictScalarsId` are identity maps of the underlying abelian groups.
    (fun _ ↦ by ext; rfl)

@[simp]
lemma sheafComposeRestrictScalarsIdIso_hom_app_hom_app (R : Type u₁) [Ring R]
    [J.HasSheafCompose (ModuleCat.restrictScalars.{v'} (RingHom.id R))]
    (A : Sheaf J (ModuleCat.{v'} R)) (X : Cᵒᵖ) :
    ((J.sheafComposeRestrictScalarsIdIso R).hom.app A).hom.app X =
      (ModuleCat.restrictScalarsId R).hom.app (A.obj.obj X) :=
  (rfl)

@[simp]
lemma sheafComposeRestrictScalarsIdIso_inv_app_hom_app (R : Type u₁) [Ring R]
    [J.HasSheafCompose (ModuleCat.restrictScalars.{v'} (RingHom.id R))]
    (A : Sheaf J (ModuleCat.{v'} R)) (X : Cᵒᵖ) :
    ((J.sheafComposeRestrictScalarsIdIso R).inv.app A).hom.app X =
      (ModuleCat.restrictScalarsId R).inv.app (A.obj.obj X) :=
  (rfl)

/-- Sectionwise restriction of scalars along a composite `g.comp f` is isomorphic to sectionwise
restriction along `g` followed by sectionwise restriction along `f`. -/
noncomputable def sheafComposeRestrictScalarsCompIso {R₁ : Type u₁} {R₂ : Type u₂}
    {R₃ : Type u₃} [Ring R₁] [Ring R₂] [Ring R₃] (f : R₁ →+* R₂) (g : R₂ →+* R₃)
    [J.HasSheafCompose (ModuleCat.restrictScalars.{v'} f)]
    [J.HasSheafCompose (ModuleCat.restrictScalars.{v'} g)]
    [J.HasSheafCompose (ModuleCat.restrictScalars.{v'} (g.comp f))] :
    sheafCompose J (ModuleCat.restrictScalars.{v'} (g.comp f)) ≅
      sheafCompose J (ModuleCat.restrictScalars.{v'} g) ⋙
        sheafCompose J (ModuleCat.restrictScalars.{v'} f) :=
  NatIso.ofComponents (fun A ↦ (fullyFaithfulSheafToPresheaf _ _).preimageIso
    (Functor.isoWhiskerLeft A.obj (ModuleCat.restrictScalarsComp f g)))
    -- Naturality holds on elements by definition: the components of
    -- `ModuleCat.restrictScalarsComp` are identity maps of the underlying abelian groups.
    (fun _ ↦ by ext; rfl)

@[simp]
lemma sheafComposeRestrictScalarsCompIso_hom_app_hom_app {R₁ : Type u₁} {R₂ : Type u₂}
    {R₃ : Type u₃} [Ring R₁] [Ring R₂] [Ring R₃] (f : R₁ →+* R₂) (g : R₂ →+* R₃)
    [J.HasSheafCompose (ModuleCat.restrictScalars.{v'} f)]
    [J.HasSheafCompose (ModuleCat.restrictScalars.{v'} g)]
    [J.HasSheafCompose (ModuleCat.restrictScalars.{v'} (g.comp f))]
    (A : Sheaf J (ModuleCat.{v'} R₃)) (X : Cᵒᵖ) :
    ((J.sheafComposeRestrictScalarsCompIso f g).hom.app A).hom.app X =
      (ModuleCat.restrictScalarsComp f g).hom.app (A.obj.obj X) :=
  (rfl)

@[simp]
lemma sheafComposeRestrictScalarsCompIso_inv_app_hom_app {R₁ : Type u₁} {R₂ : Type u₂}
    {R₃ : Type u₃} [Ring R₁] [Ring R₂] [Ring R₃] (f : R₁ →+* R₂) (g : R₂ →+* R₃)
    [J.HasSheafCompose (ModuleCat.restrictScalars.{v'} f)]
    [J.HasSheafCompose (ModuleCat.restrictScalars.{v'} g)]
    [J.HasSheafCompose (ModuleCat.restrictScalars.{v'} (g.comp f))]
    (A : Sheaf J (ModuleCat.{v'} R₃)) (X : Cᵒᵖ) :
    ((J.sheafComposeRestrictScalarsCompIso f g).inv.app A).hom.app X =
      (ModuleCat.restrictScalarsComp f g).inv.app (A.obj.obj X) :=
  (rfl)

variable {R : Type u₁} {S : Type u₂} [Ring R] [Ring S] (f : R →+* S)
  [J.HasSheafCompose (ModuleCat.restrictScalars.{v'} f)]
  [J.HasSheafCompose (forget₂ (ModuleCat.{v'} R) AddCommGrpCat.{v'})]
  [J.HasSheafCompose (forget₂ (ModuleCat.{v'} S) AddCommGrpCat.{v'})]

/-- Restriction of coefficients leaves the underlying additive sheaf unchanged,
with identity components. -/
noncomputable def sheafComposeRestrictScalarsCompForget₂Iso :
    sheafCompose J (ModuleCat.restrictScalars.{v'} f) ⋙
        sheafCompose J (forget₂ (ModuleCat.{v'} R) AddCommGrpCat.{v'}) ≅
      sheafCompose J (forget₂ (ModuleCat.{v'} S) AddCommGrpCat.{v'}) := Iso.refl _

/-- The forward comparison acts by the identity on the underlying additive sheaf. -/
@[simp]
lemma sheafComposeRestrictScalarsCompForget₂Iso_hom_app (X : Sheaf J (ModuleCat.{v'} S)) :
    (J.sheafComposeRestrictScalarsCompForget₂Iso f).hom.app X =
      𝟙 ((sheafCompose J (forget₂ (ModuleCat.{v'} R) AddCommGrpCat.{v'})).obj
        ((sheafCompose J (ModuleCat.restrictScalars.{v'} f)).obj X)) := (rfl)

/-- The inverse comparison acts by the identity on the underlying additive sheaf. -/
@[simp]
lemma sheafComposeRestrictScalarsCompForget₂Iso_inv_app (X : Sheaf J (ModuleCat.{v'} S)) :
    (J.sheafComposeRestrictScalarsCompForget₂Iso f).inv.app X =
      𝟙 ((sheafCompose J (forget₂ (ModuleCat.{v'} R) AddCommGrpCat.{v'})).obj
        ((sheafCompose J (ModuleCat.restrictScalars.{v'} f)).obj X)) := (rfl)

end CategoryTheory.GrothendieckTopology

namespace CategoryTheory

section ModuleCoefficients

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  {R S : Type w} [Ring R] [Ring S]
  [HasWeakSheafify J (ModuleCat.{w} R)] [HasWeakSheafify J (ModuleCat.{w} S)]

/-- Restriction of scalars preserves sheafification by its adjunction with coextension.
Use the adjunction directly to avoid a search through adjoint functor instances. -/
instance preservesSheafification_restrictScalars (f : R →+* S) :
    J.PreservesSheafification (ModuleCat.restrictScalars.{w} f) :=
  Sheaf.preservesSheafification_of_adjunction J (ModuleCat.restrictCoextendScalarsAdj.{w, w, w} f)

/-- A linear map to a restricted module induces a map of constant sheaves. -/
noncomputable def constantModuleSheafMap (f : R →+* S)
    [J.HasSheafCompose (ModuleCat.restrictScalars.{w} f)]
    {M : ModuleCat.{w} R} {N : ModuleCat.{w} S}
    (φ : M ⟶ (ModuleCat.restrictScalars.{w} f).obj N) :
    (constantSheaf J (ModuleCat R)).obj M ⟶
      (sheafCompose J (ModuleCat.restrictScalars.{w} f)).obj
        ((constantSheaf J (ModuleCat S)).obj N) :=
  (constantSheaf J (ModuleCat R)).map φ ≫
    (constantCommuteCompose J (ModuleCat.restrictScalars.{w} f)).inv.app N

/-- The induced map sends the constant section with value `m` to the one with value `φ m`. -/
@[simp]
lemma constantModuleSheafMap_app_const (f : R →+* S)
    [J.HasSheafCompose (ModuleCat.restrictScalars.{w} f)]
    {M : ModuleCat.{w} R} {N : ModuleCat.{w} S}
    (φ : M ⟶ (ModuleCat.restrictScalars.{w} f).obj N) (U : Cᵒᵖ) (m : M) :
    dsimp% only [sheafCompose_obj_obj, Functor.comp_obj, Functor.const_obj_obj]
    ((constantModuleSheafMap J f φ).hom.app U
        ((toSheafify J ((Functor.const Cᵒᵖ).obj M)).app U m) =
      (toSheafify J ((Functor.const Cᵒᵖ).obj N)).app U (φ m)) := by
  have h := toSheafify_comp_constantSheaf_map_hom_assoc J φ
    ((constantCommuteCompose J (ModuleCat.restrictScalars.{w} f)).inv.app N).hom
  rw [toSheafify_comp_constantCommuteCompose_inv_app_hom] at h
  have hApp := congr($(h).app U m)
  -- The composite in the underlying presheaf evaluates sectionwise. The constant
  -- comparison and restriction of scalars leave the underlying elements unchanged.
  change (constantModuleSheafMap J f φ).hom.app U
      ((toSheafify J ((Functor.const Cᵒᵖ).obj M)).app U m) =
    (toSheafify J ((Functor.const Cᵒᵖ).obj N)).app U (φ m) at hApp
  exact hApp

end ModuleCoefficients

end CategoryTheory

namespace RingHom

open CategoryTheory

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  {R S T : Type w} [Ring R] [Ring S] [Ring T]
  [HasWeakSheafify J (ModuleCat.{w} R)] [HasWeakSheafify J (ModuleCat.{w} S)]

/-- A ring homomorphism induces a map of constant sheaves of regular modules, with the
target viewed over the source ring. -/
noncomputable def constantModuleSheafMap (f : R →+* S)
    [J.HasSheafCompose (ModuleCat.restrictScalars.{w} f)] :
    (constantSheaf J (ModuleCat R)).obj (ModuleCat.of R R) ⟶
      (sheafCompose J (ModuleCat.restrictScalars.{w} f)).obj
        ((constantSheaf J (ModuleCat S)).obj (ModuleCat.of S S)) :=
  CategoryTheory.constantModuleSheafMap J f (ModuleCat.unitToRestrictScalars f)

/-- A constant section with value `r` is sent to the constant section with value `f r`. -/
@[simp]
lemma constantModuleSheafMap_app_const (f : R →+* S)
    [J.HasSheafCompose (ModuleCat.restrictScalars.{w} f)] (U : Cᵒᵖ) (r : R) :
    dsimp% only [sheafCompose_obj_obj, Functor.comp_obj, Functor.const_obj_obj]
    ((f.constantModuleSheafMap J).hom.app U
        ((toSheafify J ((Functor.const Cᵒᵖ).obj (ModuleCat.of R R))).app U r) =
      (toSheafify J ((Functor.const Cᵒᵖ).obj (ModuleCat.of S S))).app U (f r)) := by
  rw [← ModuleCat.unitToRestrictScalars_apply f r]
  exact CategoryTheory.constantModuleSheafMap_app_const J f (ModuleCat.unitToRestrictScalars f) U r

/-- The identity coefficient map is the identity under the restriction-of-scalars identification. -/
lemma constantModuleSheafMap_id
    [J.HasSheafCompose (ModuleCat.restrictScalars.{w} (RingHom.id R))] :
    (RingHom.id R).constantModuleSheafMap J ≫
      (J.sheafComposeRestrictScalarsIdIso R).hom.app _ =
    𝟙 ((constantSheaf J (ModuleCat R)).obj (ModuleCat.of R R)) := by
  apply constantSheaf_hom_ext
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  -- The identity comparison acts as the identity on each section.
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, ModuleCat.comp_apply,
    GrothendieckTopology.sheafComposeRestrictScalarsIdIso_hom_app_hom_app]
  exact constantModuleSheafMap_app_const J (RingHom.id R) U r

/-- Successive changes of coefficients induce the map of the composite ring homomorphism,
under the canonical identification of restrictions of scalars. -/
lemma constantModuleSheafMap_comp (f : R →+* S) (g : S →+* T)
    [HasWeakSheafify J (ModuleCat.{w} T)]
    [J.HasSheafCompose (ModuleCat.restrictScalars.{w} f)]
    [J.HasSheafCompose (ModuleCat.restrictScalars.{w} g)]
    [J.HasSheafCompose (ModuleCat.restrictScalars.{w} (g.comp f))] :
    (g.comp f).constantModuleSheafMap J ≫
      (J.sheafComposeRestrictScalarsCompIso f g).hom.app _ =
    f.constantModuleSheafMap J ≫
      (sheafCompose J (ModuleCat.restrictScalars.{w} f)).map (g.constantModuleSheafMap J) := by
  apply constantSheaf_hom_ext
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  have h := constantModuleSheafMap_app_const J (g.comp f) U r
  have hf := constantModuleSheafMap_app_const J f U r
  have hg := constantModuleSheafMap_app_const J g U (f r)
  -- The comparison is the identity on sections, and restriction leaves the
  -- underlying map of a module morphism unchanged.
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, ModuleCat.comp_apply,
    GrothendieckTopology.sheafComposeRestrictScalarsCompIso_hom_app_hom_app,
    sheafCompose_map_hom, Functor.whiskerRight_app]
  exact h.trans (hg.symm.trans (congrArg ((g.constantModuleSheafMap J).hom.app U) hf.symm))

end RingHom
