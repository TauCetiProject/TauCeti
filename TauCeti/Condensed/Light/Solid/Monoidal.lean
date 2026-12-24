/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.Condensed.Discrete.Basic
public import TauCeti.CategoryTheory.Monoidal.Closed.Functor
public import TauCeti.CategoryTheory.Sites.Monoidal
public import TauCeti.Condensed.Light.Solid.Reflection

import TauCeti.CategoryTheory.Localization.Monoidal.Closed
import TauCeti.CategoryTheory.Localization.Monoidal.Unique
import TauCeti.Condensed.Light.Solid.Discrete

/-!
# Closed symmetric monoidal reflection of light solid modules

Internal Hom into a light solid module is solid. Consequently the morphisms inverted by
solidification are stable under tensoring, and Mathlib's `LocalizedMonoidal` equips the full
subcategory with a symmetric monoidal structure. Solidification is strong braided monoidal,
and `CategoryTheory.Monoidal.Reflective.monoidalClosed` supplies its closed structure.

This extends the light solid tensor product of Clausen and Scholze,
[*Analytic Stacks*, Lecture 5](https://www.youtube.com/watch?v=bdQ-_CZ5tl8), to commutative
coefficients. The argument follows Rodríguez Camargo's account in
[*Notes on Solid Geometry*](https://arxiv.org/abs/2603.03012v1), Theorem 3.2.4(3) and
Proposition 3.2.5. The solid tensor product is the solidification of the ambient tensor
product. Its unit is the discrete coefficient ring, and internal Hom is the ambient internal Hom.

The solid tensor product is the only monoidal structure for which solidification is strong
monoidal: for any other one, and any reflection that is strong monoidal for it, the identity
functor carries exactly one strong monoidal structure compatible with the two reflections
(`TauCeti.isLightSolid_monoidal_reflection_unique`), and this structure is braided when the
reflection is (`TauCeti.isLightSolid_braided_reflection_unique`).
-/

public section

universe u

open CategoryTheory Category MonoidalCategory

namespace TauCeti

variable (R : Type u) [CommRing R]

/-- The maps inverted by solidification form a monoidal morphism property. -/
instance isLightSolid_isLocal_isMonoidal : (IsLightSolid (R := R)).isLocal.IsMonoidal :=
  (IsLightSolid (R := R)).isLocal_isMonoidal_of_ihom isLightSolid_ihom

/-- The solidification of the ambient unit is the discrete coefficient ring as a solid module.
The comparison comes from the constant-sheaf unit isomorphism and the reflective counit. -/
noncomputable def lightSolidUnitIso :
    (IsLightSolid (R := R)).ι.leftAdjoint.obj (𝟙_ (LightCondMod R)) ≅
      (⟨(LightCondensed.discrete (ModuleCat R)).obj (ModuleCat.of R R),
        by exact ModuleCat.isLightSolid_discrete (ModuleCat.of R R)⟩ :
        (IsLightSolid (R := R)).FullSubcategory) :=
  -- `LightCondensed.discrete` is definitionally `constantSheaf`, and the tensor unit
  -- of `ModuleCat R` is definitionally `ModuleCat.of R R`.
  (IsLightSolid (R := R)).ι.leftAdjoint.mapIso
    (Sheaf.tensorUnitIsoConstantSheaf (coherentTopology LightProfinite.{u}) (ModuleCat R)) ≪≫
    (asIso (Adjunction.ofIsRightAdjoint (IsLightSolid (R := R)).ι).counit).app
      ⟨_, by exact ModuleCat.isLightSolid_discrete (ModuleCat.of R R)⟩

/-- The unit comparison is the reflected constant-sheaf unit map followed by the counit. -/
lemma lightSolidUnitIso_hom :
    (lightSolidUnitIso R).hom =
      (IsLightSolid (R := R)).ι.leftAdjoint.map
        (Sheaf.tensorUnitIsoConstantSheaf (coherentTopology LightProfinite.{u}) (ModuleCat R)).hom ≫
      (Adjunction.ofIsRightAdjoint (IsLightSolid (R := R)).ι).counit.app
        ⟨_, by exact ModuleCat.isLightSolid_discrete (ModuleCat.of R R)⟩ := by
  unfold lightSolidUnitIso
  rfl

/-- The symmetric monoidal tensor product of light solid modules, obtained by solidification. -/
noncomputable instance isLightSolidMonoidalCategory :
    MonoidalCategory (IsLightSolid (R := R)).FullSubcategory :=
  inferInstanceAs (MonoidalCategory
    (LocalizedMonoidal (L := (IsLightSolid (R := R)).ι.leftAdjoint)
      (W := (IsLightSolid (R := R)).isLocal) (lightSolidUnitIso R)))

/-- `Localization.Monoidal.monoidalCategoryStruct` takes the target of `lightSolidUnitIso` as
its tensor unit. -/
private lemma lightSolid_tensorUnit_eq :
    𝟙_ (IsLightSolid (R := R)).FullSubcategory =
      ⟨(LightCondensed.discrete (ModuleCat R)).obj (ModuleCat.of R R),
        ModuleCat.isLightSolid_discrete (ModuleCat.of R R)⟩ :=
  rfl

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
  (Adjunction.ofIsRightAdjoint (IsLightSolid (R := R)).ι).tensorIsoOfIsIsoCounit X Y

/-- The tensor comparison is given by inverse reflection counits and the strong tensor map. -/
lemma lightSolidTensorIso_hom (X Y : (IsLightSolid (R := R)).FullSubcategory) :
    (lightSolidTensorIso R X Y).hom =
      (inv ((Adjunction.ofIsRightAdjoint (IsLightSolid (R := R)).ι).counit.app X) ⊗ₘ
        inv ((Adjunction.ofIsRightAdjoint (IsLightSolid (R := R)).ι).counit.app Y)) ≫
      Functor.LaxMonoidal.μ (IsLightSolid (R := R)).ι.leftAdjoint X.obj Y.obj := by
  simpa only [lightSolidTensorIso, ObjectProperty.ι_obj] using
    (Adjunction.ofIsRightAdjoint (IsLightSolid (R := R)).ι).tensorIsoOfIsIsoCounit_hom X Y

/-- The inverse tensor comparison is given by the inverse tensor map and reflection counits. -/
lemma lightSolidTensorIso_inv (X Y : (IsLightSolid (R := R)).FullSubcategory) :
    (lightSolidTensorIso R X Y).inv =
      Functor.OplaxMonoidal.δ (IsLightSolid (R := R)).ι.leftAdjoint X.obj Y.obj ≫
        ((Adjunction.ofIsRightAdjoint (IsLightSolid (R := R)).ι).counit.app X ⊗ₘ
          (Adjunction.ofIsRightAdjoint (IsLightSolid (R := R)).ι).counit.app Y) := by
  simpa only [lightSolidTensorIso, ObjectProperty.ι_obj, Functor.Monoidal.inv_μ] using
    (Adjunction.ofIsRightAdjoint (IsLightSolid (R := R)).ι).tensorIsoOfIsIsoCounit_inv X Y

section Uniqueness

open Functor Monoidal.Reflective

/-- **Uniqueness of the solid tensor product.** Let `m` be a monoidal structure on light solid
modules for which a left adjoint `L` of the inclusion is strong monoidal. Then there is exactly one
strong monoidal structure on the identity functor, from the solid tensor product to `m`, for which
the canonical isomorphism from solidification to `L` is monoidal. In particular the identity is a
monoidal equivalence between the two structures. -/
theorem isLightSolid_monoidal_reflection_unique
    (m : MonoidalCategory (IsLightSolid (R := R)).FullSubcategory)
    {L : LightCondMod R ⥤ (IsLightSolid (R := R)).FullSubcategory}
    (adj : L ⊣ (IsLightSolid (R := R)).ι) [hL : @Functor.Monoidal _ _ _ _ _ m L] :
    ∃! h : @Functor.Monoidal _ _ (isLightSolidMonoidalCategory R) _ _ m (𝟭 _),
      @NatTrans.IsMonoidal _ _ _ _ _ m ((IsLightSolid (R := R)).ι.leftAdjoint ⋙ 𝟭 _) L
        ((IsLightSolid (R := R)).ι.leftAdjoint.rightUnitor ≪≫
          (Adjunction.ofIsRightAdjoint (IsLightSolid (R := R)).ι).leftAdjointUniq adj).hom
        (@LaxMonoidal.comp _ _ _ _ _ (isLightSolidMonoidalCategory R) _ _ m _ (𝟭 _)
          inferInstance h.toLaxMonoidal) hL.toLaxMonoidal :=
  let adj₀ := Adjunction.ofIsRightAdjoint (IsLightSolid (R := R)).ι
  ⟨idMonoidal adj₀ adj _ m, isMonoidal_idMonoidal adj₀ adj _ m,
    fun h he ↦ eq_idMonoidal adj₀ adj _ m h he⟩

/-- **Uniqueness of the solid symmetric monoidal structure.** Let `m` be a monoidal structure on
light solid modules with a braiding `b`, for which a left adjoint `L` of the inclusion is braided
monoidal. Then there is exactly one braided monoidal structure on the identity functor, from the
solid tensor product to `m`, for which the canonical isomorphism from solidification to `L` is
monoidal. -/
theorem isLightSolid_braided_reflection_unique
    (m : MonoidalCategory (IsLightSolid (R := R)).FullSubcategory)
    (b : @BraidedCategory (IsLightSolid (R := R)).FullSubcategory _ m)
    {L : LightCondMod R ⥤ (IsLightSolid (R := R)).FullSubcategory}
    (adj : L ⊣ (IsLightSolid (R := R)).ι) [hL : @Functor.Braided _ _ _ _ _ _ m b L] :
    ∃! h : @Functor.Braided _ _ (isLightSolidMonoidalCategory R) inferInstance _ _ m b (𝟭 _),
      @NatTrans.IsMonoidal _ _ _ _ _ m ((IsLightSolid (R := R)).ι.leftAdjoint ⋙ 𝟭 _) L
        ((IsLightSolid (R := R)).ι.leftAdjoint.rightUnitor ≪≫
          (Adjunction.ofIsRightAdjoint (IsLightSolid (R := R)).ι).leftAdjointUniq adj).hom
        (@LaxMonoidal.comp _ _ _ _ _ (isLightSolidMonoidalCategory R) _ _ m _ (𝟭 _)
          inferInstance h.toLaxMonoidal) hL.toLaxMonoidal := by
  let adj₀ := Adjunction.ofIsRightAdjoint (IsLightSolid (R := R)).ι
  refine ⟨idBraided adj₀ adj _ m _ b, ?_, fun h he ↦ ?_⟩
  · dsimp only
    rw [idBraided_toMonoidal]
    exact isMonoidal_idMonoidal adj₀ adj _ m
  · exact @Braided.toMonoidal_injective _ _ (isLightSolidMonoidalCategory R) _ _ _ m b (𝟭 _) h _
      ((eq_idMonoidal adj₀ adj _ m h.toMonoidal he).trans
        (idBraided_toMonoidal adj₀ adj _ m _ b (hL := isLightSolidLeftAdjointBraided R)).symm)

end Uniqueness

end TauCeti
