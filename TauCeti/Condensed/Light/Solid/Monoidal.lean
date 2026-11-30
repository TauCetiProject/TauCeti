/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Localization.Bousfield
public import Mathlib.CategoryTheory.Localization.Monoidal.Braided
public import Mathlib.Condensed.Discrete.Basic
public import TauCeti.CategoryTheory.Monoidal.Closed.Functor
public import TauCeti.Condensed.Light.Solid.Reflection

import TauCeti.Condensed.Light.Solid.Discrete

/-!
# Closed symmetric monoidal reflection of light solid modules

Internal Hom into a light solid module is solid. Consequently the morphisms inverted by
solidification are stable under tensoring, and Mathlib's `LocalizedMonoidal` equips the full
subcategory with a symmetric monoidal structure. Solidification is strong braided monoidal,
and `CategoryTheory.Monoidal.Reflective.monoidalClosed` supplies its closed structure.

This is the commutative-coefficient version of the monoidal assertion in Rodríguez Camargo,
[*Notes on Solid Geometry*](https://arxiv.org/abs/2603.03012v1), Theorem 3.2.4(3) and
Proposition 3.2.5. The solid tensor product is the solidification of the ambient tensor
product. Its unit is the discrete coefficient ring, and internal Hom is the ambient internal Hom.
-/

public section

universe u

open CategoryTheory Category MonoidalCategory

namespace TauCeti

variable (R : Type u) [CommRing R]

/-- Solid objects are exactly the objects in the range of their inclusion. -/
private lemma isLightSolid_eq_range : IsLightSolid (R := R) =
    (fun X ↦ X ∈ Set.range (IsLightSolid (R := R)).ι.obj) := by
  ext X
  exact ⟨fun h ↦ ⟨⟨X, h⟩, rfl⟩, fun ⟨Y, h⟩ ↦ h ▸ Y.property⟩

/-- Solidification is localization at the maps inducing bijections into all solid objects. -/
instance isLightSolid_leftAdjoint_isLocalization :
    (IsLightSolid (R := R)).ι.leftAdjoint.IsLocalization
      (IsLightSolid (R := R)).isLocal := by
  rw [congrArg ObjectProperty.isLocal (isLightSolid_eq_range R)]
  exact ObjectProperty.isLocalization_isLocal
    (Adjunction.ofIsRightAdjoint (IsLightSolid (R := R)).ι)

/-- A solid equivalence remains a solid equivalence after tensoring on the left. -/
private lemma isLightSolid_isLocal_whiskerLeft (X : LightCondMod R)
    {Y Z : LightCondMod R} (f : Y ⟶ Z) (hf : (IsLightSolid (R := R)).isLocal f) :
    (IsLightSolid (R := R)).isLocal (X ◁ f) := by
  intro M hM
  let eY := (ihom.adjunction X).homEquiv Y M
  let eZ := (ihom.adjunction X).homEquiv Z M
  have h : (fun g : X ⊗ Z ⟶ M ↦ (X ◁ f) ≫ g) =
      eY.symm ∘ (fun g ↦ f ≫ g) ∘ eZ := by
    funext g
    apply eY.injective
    simpa only [Equiv.apply_symm_apply, Function.comp_apply, eY, eZ,
      MonoidalClosed.homEquiv_apply_eq] using MonoidalClosed.curry_natural_left f g
  rw [h, Equiv.comp_bijective, Equiv.bijective_comp]
  exact hf _ (isLightSolid_ihom X hM)

/-- The maps inverted by solidification form a monoidal morphism property. -/
instance isLightSolid_isLocal_isMonoidal : (IsLightSolid (R := R)).isLocal.IsMonoidal where
  whiskerLeft X _ _ f hf := isLightSolid_isLocal_whiskerLeft R X f hf
  whiskerRight {X Y} f hf Z := by
    exact ((IsLightSolid (R := R)).isLocal.arrow_mk_iso_iff
      (Arrow.isoMk (β_ X Z) (β_ Y Z))).2
        (isLightSolid_isLocal_whiskerLeft R Z f hf)

/-- The reflective counit identifies the solidification of the ambient unit with the discrete
coefficient ring, viewed as a solid module. -/
noncomputable abbrev lightSolidUnitIso :
    (IsLightSolid (R := R)).ι.leftAdjoint.obj (𝟙_ (LightCondMod R)) ≅
      (⟨(LightCondensed.discrete (ModuleCat R)).obj (ModuleCat.of R R),
        by exact ModuleCat.isLightSolid_discrete (ModuleCat.of R R)⟩ :
        (IsLightSolid (R := R)).FullSubcategory) :=
  let unit : (IsLightSolid (R := R)).FullSubcategory :=
    ⟨(LightCondensed.discrete (ModuleCat R)).obj (ModuleCat.of R R),
      by exact ModuleCat.isLightSolid_discrete (ModuleCat.of R R)⟩
  let unitIso := asIso ((Adjunction.ofIsRightAdjoint (IsLightSolid (R := R)).ι).counit.app unit)
  -- The ambient unit sheafifies the pointwise unit, the constant presheaf at `ModuleCat.of R R`.
  unitIso

/-- The symmetric monoidal tensor product of light solid modules, obtained by solidification. -/
noncomputable instance isLightSolidMonoidalCategory :
    MonoidalCategory (IsLightSolid (R := R)).FullSubcategory :=
  inferInstanceAs (MonoidalCategory
    (LocalizedMonoidal (L := (IsLightSolid (R := R)).ι.leftAdjoint)
      (W := (IsLightSolid (R := R)).isLocal) (lightSolidUnitIso R)))

/-- The localized monoidal structure takes the explicit target of `lightSolidUnitIso` as its
tensor unit. -/
private lemma lightSolid_tensorUnit_eq :
    𝟙_ (IsLightSolid (R := R)).FullSubcategory =
      ⟨(LightCondensed.discrete (ModuleCat R)).obj (ModuleCat.of R R),
        ModuleCat.isLightSolid_discrete (ModuleCat.of R R)⟩ := rfl

/-- The symmetry of the solid tensor product is induced by the ambient symmetry. -/
noncomputable instance isLightSolidSymmetricCategory :
    SymmetricCategory (IsLightSolid (R := R)).FullSubcategory :=
  inferInstanceAs (SymmetricCategory
    (LocalizedMonoidal (L := (IsLightSolid (R := R)).ι.leftAdjoint)
      (W := (IsLightSolid (R := R)).isLocal) (lightSolidUnitIso R)))

/-- The existing solidification reflector is strong monoidal. -/
noncomputable instance isLightSolidLeftAdjointMonoidal :
    (IsLightSolid (R := R)).ι.leftAdjoint.Monoidal :=
  inferInstanceAs (Localization.Monoidal.toMonoidalCategory
    (L := (IsLightSolid (R := R)).ι.leftAdjoint)
    (W := (IsLightSolid (R := R)).isLocal) (lightSolidUnitIso R)).Monoidal

/-- The existing solidification reflector preserves braidings. -/
noncomputable instance isLightSolidLeftAdjointBraided :
    (IsLightSolid (R := R)).ι.leftAdjoint.Braided :=
  inferInstanceAs (Localization.Monoidal.toMonoidalCategory
    (L := (IsLightSolid (R := R)).ι.leftAdjoint)
    (W := (IsLightSolid (R := R)).isLocal) (lightSolidUnitIso R)).Braided

/-- The solid tensor unit has the discrete coefficient ring as its ambient object. -/
@[simp]
lemma lightSolid_tensorUnit_obj :
    (𝟙_ (IsLightSolid (R := R)).FullSubcategory).obj =
      (LightCondensed.discrete (ModuleCat R)).obj (ModuleCat.of R R) :=
  congrArg (fun X ↦ X.obj) (lightSolid_tensorUnit_eq R)

/-- Light solid modules are closed symmetric monoidal under their reflected tensor product. -/
noncomputable instance isLightSolidMonoidalClosed :
    MonoidalClosed (IsLightSolid (R := R)).FullSubcategory :=
  Monoidal.Reflective.monoidalClosed
    (Adjunction.ofIsRightAdjoint (IsLightSolid (R := R)).ι)

/-- Light solid modules admit a closed symmetric monoidal structure for which their existing
reflection is a strong braided monoidal functor. -/
theorem isLightSolid_closed_monoidal_reflection :
    ∃ (m : MonoidalCategory (IsLightSolid (R := R)).FullSubcategory)
      (s : @SymmetricCategory (IsLightSolid (R := R)).FullSubcategory _ m),
      Nonempty (@MonoidalClosed (IsLightSolid (R := R)).FullSubcategory _ m) ∧
        ∃ L : LightCondMod R ⥤ (IsLightSolid (R := R)).FullSubcategory,
          Nonempty (L ⊣ (IsLightSolid (R := R)).ι) ∧
            Nonempty (@Functor.Braided _ _ _ _ _ _ m s.toBraidedCategory L) := by
  exact ⟨inferInstance, inferInstance, ⟨inferInstance⟩,
    (IsLightSolid (R := R)).ι.leftAdjoint,
    ⟨Adjunction.ofIsRightAdjoint (IsLightSolid (R := R)).ι⟩, ⟨inferInstance⟩⟩

/-- The inclusion has the lax monoidal structure of the right adjoint of solidification. -/
noncomputable instance isLightSolidInclusionLaxMonoidal : (IsLightSolid (R := R)).ι.LaxMonoidal :=
  (Adjunction.ofIsRightAdjoint (IsLightSolid (R := R)).ι).rightAdjointLaxMonoidal

/-- Internal Hom in solid modules agrees with the ambient internal Hom. -/
instance isIso_lightSolid_ι_ihomComparison
    (X : (IsLightSolid (R := R)).FullSubcategory) :
    IsIso ((IsLightSolid (R := R)).ι.ihomComparison X) :=
  Monoidal.Reflective.isIso_ihomComparison
    (Adjunction.ofIsRightAdjoint (IsLightSolid (R := R)).ι) X

/-- The solid tensor product is the solidification of the ambient tensor product. -/
noncomputable def lightSolidTensorIso (X Y : (IsLightSolid (R := R)).FullSubcategory) :
    X ⊗ Y ≅ (IsLightSolid (R := R)).ι.leftAdjoint.obj (X.obj ⊗ Y.obj) :=
  let adj := Adjunction.ofIsRightAdjoint (IsLightSolid (R := R)).ι
  (asIso (adj.counit.app X) ⊗ᵢ asIso (adj.counit.app Y)).symm ≪≫
    Functor.Monoidal.μIso (IsLightSolid (R := R)).ι.leftAdjoint _ _

/-- The tensor comparison is given by inverse reflection counits and the strong tensor map. -/
lemma lightSolidTensorIso_hom (X Y : (IsLightSolid (R := R)).FullSubcategory) :
    (lightSolidTensorIso R X Y).hom =
      (inv ((Adjunction.ofIsRightAdjoint (IsLightSolid (R := R)).ι).counit.app X) ⊗ₘ
        inv ((Adjunction.ofIsRightAdjoint (IsLightSolid (R := R)).ι).counit.app Y)) ≫
      Functor.LaxMonoidal.μ (IsLightSolid (R := R)).ι.leftAdjoint X.obj Y.obj := by
  simp only [lightSolidTensorIso, Iso.trans_hom, Iso.symm_hom, tensorIso_inv, asIso_inv,
    Functor.Monoidal.μIso_hom, ObjectProperty.ι_obj]

end TauCeti
