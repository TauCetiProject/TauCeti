/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Localization.Monoidal.Braided
public import TauCeti.Algebra.Homology.Monoidal.KFlat.LeftDerivedTensor.Basic
public import TauCeti.CategoryTheory.Localization.Monoidal.Functor

/-!
# The symmetric monoidal structure on the derived category

Let `C` be an abelian braided monoidal category such that the unbounded derived category `D(C)` is
the localization of the category of K-flat complexes at the quasi-isomorphisms, that is,
`CochainComplex.KFlat.localizerMorphism C` is a localized equivalence. This holds if K-flat
complexes form a left derivability structure. K-flat complexes are closed under tensor products and
contain the unit, and tensor products of quasi-isomorphisms between them are quasi-isomorphisms. So
`D(C)` inherits a monoidal structure from the tensor product of K-flat complexes, with its
associator, unitors and coherences (`DerivedCategory.instMonoidalCategory`). Its unit is `𝟙_ C`
placed in degree `0`. It is braided, and symmetric if `C` is.

If K-flat complexes form a left derivability structure, then the tensor product of `D(C)` is the
derived tensor product `TauCeti.derivedTensor C`, naturally in both variables
(`TauCeti.derivedTensorIsoCurriedTensor`). The isomorphism takes the braiding and the unitors of the
derived tensor product to those of the monoidal structure
(`TauCeti.derivedTensorIsoCurriedTensor_braiding`,
`TauCeti.derivedTensorIsoCurriedTensor_leftUnitor`,
`TauCeti.derivedTensorIsoCurriedTensor_rightUnitor`). In this way the derived tensor product is
associative, and its braiding is symmetric if that of `C` is.

Modules over a commutative ring satisfy the hypotheses.

## References

* N. Spaltenstein, *Resolutions of unbounded complexes*, Compositio Math. 65 (1988), 121–154.
* [Stacks Project, Tag 06Y4](https://stacks.math.columbia.edu/tag/06Y4) and
  [Stacks Project, Tag 064M](https://stacks.math.columbia.edu/tag/064M).
* The localized monoidal structure is Mathlib's `CategoryTheory.LocalizedMonoidal`, by J. Riou and
  D. Asgeirsson.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Functor MonoidalCategory CochainComplex

attribute [local instance] GradedObject.hasTensor₄ObjExt_of_hasGoodTensorTensor₂₃

universe w

variable (C : Type*) [Category* C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [∀ X Y : GradedObject ℤ C, GradedObject.HasTensor X Y]
  [∀ X Y Z : GradedObject ℤ C, GradedObject.HasGoodTensorTensor₂₃ X Y Z]
  [HasDerivedCategory.{w} C]

namespace DerivedCategory

section Braided

variable [BraidedCategory C] [(KFlat.localizerMorphism C).IsLocalizedEquivalence]

/-- The image in the derived category of the unit of the K-flat complexes is `𝟙_ C` placed in degree
`0`. This isomorphism is the identity; it chooses the second expression as the unit of the derived
category. -/
def kFlatUnitIso :
    (KFlat.toDerivedCategory C).obj (𝟙_ (KFlat C)) ≅ (singleFunctor C 0).obj (𝟙_ C) :=
  Iso.refl _

/-- The **monoidal structure on the derived category**, localized from the tensor product of K-flat
complexes. Its unit is `𝟙_ C` placed in degree `0`. -/
instance instMonoidalCategory : MonoidalCategory (DerivedCategory C) :=
  inferInstanceAs (MonoidalCategory
    (LocalizedMonoidal (KFlat.toDerivedCategory C) (KFlat.quasiIso C) (kFlatUnitIso C)))

/-- The braiding of the derived category, localized from the Koszul braiding of complexes. -/
instance instBraidedCategory : BraidedCategory (DerivedCategory C) :=
  inferInstanceAs (BraidedCategory
    (LocalizedMonoidal (KFlat.toDerivedCategory C) (KFlat.quasiIso C) (kFlatUnitIso C)))

/-- The functor from K-flat complexes to the derived category is monoidal: the tensor product of the
images of `K` and `L` is the image of `K ⊗ L`. -/
instance instMonoidalToDerivedCategory : (KFlat.toDerivedCategory C).Monoidal :=
  inferInstanceAs (Localization.Monoidal.toMonoidalCategory
    (KFlat.toDerivedCategory C) (KFlat.quasiIso C) (kFlatUnitIso C)).Monoidal

/-- The functor from K-flat complexes to the derived category is braided monoidal. -/
instance instBraidedToDerivedCategory : (KFlat.toDerivedCategory C).Braided :=
  inferInstanceAs (Localization.Monoidal.toMonoidalCategory
    (KFlat.toDerivedCategory C) (KFlat.quasiIso C) (kFlatUnitIso C)).Braided

/-- The unit of the derived category is `𝟙_ C` placed in degree `0`. -/
theorem tensorUnit_eq : 𝟙_ (DerivedCategory C) = (singleFunctor C 0).obj (𝟙_ C) := (rfl)

/-- The unit comparison of the functor from K-flat complexes to the derived category is the
identity of `𝟙_ C` placed in degree `0`. -/
@[simp]
theorem _root_.CochainComplex.KFlat.toDerivedCategory_ε :
    LaxMonoidal.ε (KFlat.toDerivedCategory C) = 𝟙 _ := (rfl)

end Braided

/-- If `C` is symmetric monoidal, then so is its derived category. -/
instance instSymmetricCategory [SymmetricCategory C]
    [(KFlat.localizerMorphism C).IsLocalizedEquivalence] : SymmetricCategory (DerivedCategory C) :=
  inferInstanceAs (SymmetricCategory
    (LocalizedMonoidal (KFlat.toDerivedCategory C) (KFlat.quasiIso C) (kFlatUnitIso C)))

end DerivedCategory

namespace TauCeti

open DerivedCategory

variable [BraidedCategory C] [(KFlat.localizerMorphism C).IsLeftDerivabilityStructure]

/-- On K-flat complexes, the derived tensor product is the tensor product of complexes, naturally in
both variables, by the universal counit `TauCeti.derivedTensorCounit`. -/
def derivedTensorKFlatIso :
    (((whiskeringLeft₂ _).obj (KFlat.toDerivedCategory C)).obj (KFlat.toDerivedCategory C)).obj
        (derivedTensor C) ≅
      curriedTensor (KFlat C) ⋙ (whiskeringRight _ _ _).obj (KFlat.toDerivedCategory C) :=
  -- Both naturality proofs are the naturality of the counit on complexes. By definition of
  -- `KFlat.toDerivedCategory` and of the tensor product of a full subcategory, the functors here
  -- have the same values and maps as those on complexes. The components are isomorphisms between
  -- values of the latter, so `simp` and `rw` do not match them, and the last steps unfold these
  -- definitions.
  NatIso.ofComponents
    (fun K ↦ NatIso.ofComponents
      (fun L ↦ derivedTensorKFlatLeftIso K.obj L.obj)
      fun g ↦ by
        rw [derivedTensorKFlatLeftIso_hom, derivedTensorKFlatLeftIso_hom]
        exact ((derivedTensorCounit C).app K.obj).naturality g.hom)
    fun {K K'} f ↦ by
      ext L
      refine congr(_ ≫ $(derivedTensorKFlatLeftIso_hom K'.obj L.obj)).trans ?_
      refine .trans ?_ congr($(derivedTensorKFlatLeftIso_hom K.obj L.obj) ≫ _).symm
      exact NatTrans.congr_app ((derivedTensorCounit C).naturality f.hom) L.obj

variable {C} in
/-- The components of `derivedTensorKFlatIso` are those of the universal counit. -/
@[simp]
lemma derivedTensorKFlatIso_hom_app_app (K L : KFlat C) :
    ((derivedTensorKFlatIso C).hom.app K).app L = ((derivedTensorCounit C).app K.obj).app L.obj :=
  derivedTensorKFlatLeftIso_hom K.obj L.obj

/-- **The derived tensor product is the tensor product of the monoidal category `D(C)`**, naturally
in both variables. -/
def derivedTensorIsoCurriedTensor : derivedTensor C ≅ curriedTensor (DerivedCategory C) :=
  Localization.Monoidal.isoCurriedTensor (KFlat.toDerivedCategory C) (KFlat.quasiIso C)
    (derivedTensorKFlatIso C)

variable {C}

/-- On K-flat complexes, `derivedTensorIsoCurriedTensor` is the universal counit
`Q K ⊗^L Q L ⟶ Q (K ⊗ L)` followed by the inverse tensorator of the monoidal functor from K-flat
complexes to the derived category. -/
theorem derivedTensorIsoCurriedTensor_hom_app_app (K L : KFlat C) :
    ((derivedTensorIsoCurriedTensor C).hom.app ((KFlat.toDerivedCategory C).obj K)).app
        ((KFlat.toDerivedCategory C).obj L) =
      ((derivedTensorCounit C).app K.obj).app L.obj ≫
        OplaxMonoidal.δ (KFlat.toDerivedCategory C) K L :=
  (Localization.Monoidal.isoCurriedTensor_hom_app_app ..).trans
    congr($(derivedTensorKFlatIso_hom_app_app K L) ≫ _)

/-- The isomorphism `derivedTensorIsoCurriedTensor` is natural in both variables at once: it takes
the map of derived tensor products induced by `f` and `g` to `f ⊗ₘ g`. -/
@[reassoc]
theorem derivedTensorIsoCurriedTensor_hom_app_app_comp_tensorHom {X X' Y Y' : DerivedCategory C}
    (f : X ⟶ X') (g : Y ⟶ Y') :
    ((derivedTensorIsoCurriedTensor C).hom.app X).app Y ≫ (f ⊗ₘ g) =
      ((derivedTensor C).map f).app Y ≫ ((derivedTensor C).obj X').map g ≫
        ((derivedTensorIsoCurriedTensor C).hom.app X').app Y' := by
  have h₁ := NatTrans.congr_app ((derivedTensorIsoCurriedTensor C).hom.naturality f) Y
  have h₂ := ((derivedTensorIsoCurriedTensor C).hom.app X').naturality g
  simp only [NatTrans.comp_app, curriedTensor_map_app, curriedTensor_obj_map] at h₁ h₂
  rw [tensorHom_def, ← reassoc_of% h₁, h₂]

/-- The isomorphism `derivedTensorIsoCurriedTensor` takes the braiding of the derived tensor product
to the braiding of the derived category. -/
@[reassoc]
theorem derivedTensorIsoCurriedTensor_braiding (X Y : DerivedCategory C) :
    ((derivedTensorIsoCurriedTensor C).hom.app X).app Y ≫ (β_ X Y).hom =
      ((derivedTensorBraiding C).hom.app X).app Y ≫
        ((derivedTensorIsoCurriedTensor C).hom.app Y).app X :=
  Localization.Monoidal.isoCurriedTensor_braiding _ _ (derivedTensorKFlatIso C)
    (derivedTensorBraiding C).hom
    (fun K L ↦ by
      rw [derivedTensorKFlatIso_hom_app_app, derivedTensorKFlatIso_hom_app_app,
        KFlat.toDerivedCategory_map]
      -- The braiding of K-flat complexes is that of complexes, by definition of the braiding on a
      -- full subcategory.
      exact derivedTensorBraiding_hom_app_app_comp_counit K.obj L.obj) X Y

/-- The isomorphism `derivedTensorIsoCurriedTensor` takes the left unitor of the derived tensor
product to that of the derived category. -/
@[reassoc]
theorem derivedTensorIsoCurriedTensor_leftUnitor (X : DerivedCategory C) :
    ((derivedTensorIsoCurriedTensor C).hom.app (𝟙_ (DerivedCategory C))).app X ≫ (λ_ X).hom =
      (derivedTensorLeftUnitor C).hom.app X := by
  refine Localization.Monoidal.isoCurriedTensor_leftUnitor _ _ (derivedTensorKFlatIso C)
    (derivedTensorLeftUnitor C).hom (fun K ↦ ?_) X
  have hε : (derivedTensor C).map (LaxMonoidal.ε (KFlat.toDerivedCategory C)) = 𝟙 _ := by
    rw [KFlat.toDerivedCategory_ε]
    -- The image of the unit of K-flat complexes is the unit of `D(C)` by definition
    -- (`kFlatUnitIso`), but not syntactically, so `rw` does not find the identity.
    exact (derivedTensor C).map_id _
  rw [hε, derivedTensorKFlatIso_hom_app_app, KFlat.toDerivedCategory_map]
  -- The unit and the left unitor of K-flat complexes are those of complexes, by definition of the
  -- monoidal structure on a full subcategory.
  exact (derivedTensorLeftUnitor_hom_app_Q C K.obj).trans (Category.id_comp _).symm

/-- The isomorphism `derivedTensorIsoCurriedTensor` takes the right unitor of the derived tensor
product to that of the derived category. -/
@[reassoc]
theorem derivedTensorIsoCurriedTensor_rightUnitor (X : DerivedCategory C) :
    ((derivedTensorIsoCurriedTensor C).hom.app X).app (𝟙_ (DerivedCategory C)) ≫ (ρ_ X).hom =
      (derivedTensorRightUnitor C).hom.app X := by
  refine Localization.Monoidal.isoCurriedTensor_rightUnitor _ _ (derivedTensorKFlatIso C)
    (derivedTensorRightUnitor C).hom (fun K ↦ ?_) X
  have hε : ((derivedTensor C).obj ((KFlat.toDerivedCategory C).obj K)).map
      (LaxMonoidal.ε (KFlat.toDerivedCategory C)) = 𝟙 _ := by
    rw [KFlat.toDerivedCategory_ε]
    -- The image of the unit of K-flat complexes is the unit of `D(C)` by definition
    -- (`kFlatUnitIso`), but not syntactically, so `rw` does not find the identity.
    exact ((derivedTensor C).obj _).map_id _
  rw [hε, derivedTensorKFlatIso_hom_app_app, KFlat.toDerivedCategory_map]
  -- The unit and the right unitor of K-flat complexes are those of complexes, by definition of the
  -- monoidal structure on a full subcategory.
  exact (derivedTensorRightUnitor_hom_app_Q C K.obj).trans (Category.id_comp _).symm

end TauCeti
