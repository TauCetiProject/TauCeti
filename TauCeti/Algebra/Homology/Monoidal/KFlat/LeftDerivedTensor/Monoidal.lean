/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Localization.Monoidal.Braided
public import TauCeti.Algebra.Homology.Monoidal.KFlat.LeftDerivedTensor.Linear
public import TauCeti.CategoryTheory.Localization.Monoidal.Functor
import TauCeti.CategoryTheory.Monoidal.Preadditive.OfAdditive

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
associative, and its braiding is symmetric if that of `C` is
(`TauCeti.derivedTensorBraiding_hom_app_app_comp_hom_app_app`).

The localization functor `Q` from all complexes to `D(C)` is lax braided
(`DerivedCategory.instLaxMonoidalQ`, `DerivedCategory.instLaxBraidedQ`). Its tensor comparison
`Q K ⊗ Q L ⟶ Q (K ⊗ L)` corresponds to the universal counit of the derived tensor product, and is an
isomorphism if `K` or `L` is K-flat. The tensor product of `D(C)` is additive, and `R`-linear if
that of `C` is.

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

/-- The braiding of the derived tensor product of the unit with itself is the identity. -/
@[simp]
theorem derivedTensorBraiding_hom_app_unit_app_unit :
    ((derivedTensorBraiding C).hom.app ((DerivedCategory.singleFunctor C 0).obj (𝟙_ C))).app
        ((DerivedCategory.singleFunctor C 0).obj (𝟙_ C)) = 𝟙 _ := by
  have h : (β_ (𝟙_ (DerivedCategory C)) (𝟙_ (DerivedCategory C))).hom = 𝟙 _ := by
    rw [← cancel_mono (λ_ (𝟙_ (DerivedCategory C))).hom, braiding_leftUnitor, Category.id_comp,
      unitors_equal]
  have h' := derivedTensorIsoCurriedTensor_braiding (𝟙_ (DerivedCategory C)) (𝟙_ _)
  rw [h] at h'
  rw [← cancel_mono (((derivedTensorIsoCurriedTensor C).hom.app _).app _), Category.id_comp]
  -- The unit of the derived category is that of `C` in degree `0`, by definition.
  exact h'.symm.trans (Category.comp_id _)

/-- If the braiding of `D` is symmetric, so is that of the derived tensor product. -/
@[reassoc (attr := simp)]
theorem derivedTensorBraiding_hom_app_app_comp_hom_app_app {D : Type*} [Category* D] [Abelian D]
    [MonoidalCategory D] [MonoidalPreadditive D]
    [∀ X Y : GradedObject ℤ D, GradedObject.HasTensor X Y]
    [∀ X Y Z : GradedObject ℤ D, GradedObject.HasGoodTensorTensor₂₃ X Y Z]
    [SymmetricCategory D] [HasDerivedCategory.{w} D]
    [(KFlat.localizerMorphism D).IsLeftDerivabilityStructure] (X Y : DerivedCategory D) :
    ((derivedTensorBraiding D).hom.app X).app Y ≫ ((derivedTensorBraiding D).hom.app Y).app X =
      𝟙 (((derivedTensor D).obj X).obj Y) := by
  rw [← cancel_mono (((derivedTensorIsoCurriedTensor D).hom.app X).app Y), Category.assoc,
    ← derivedTensorIsoCurriedTensor_braiding, ← derivedTensorIsoCurriedTensor_braiding_assoc,
    SymmetricCategory.symmetry, Category.id_comp]
  exact Category.comp_id _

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

/-! ### Linearity -/

section Linear

-- `X ◁ -` and `- ▷ Y` are isomorphic to the partial functors of the derived tensor product, which
-- are additive and linear.
private instance additive_curriedTensor_obj (X : DerivedCategory C) :
    ((curriedTensor (DerivedCategory C)).obj X).Additive :=
  additive_of_iso ((derivedTensorIsoCurriedTensor C).app X)

private instance additive_curriedTensor_flip_obj (Y : DerivedCategory C) :
    ((curriedTensor (DerivedCategory C)).flip.obj Y).Additive :=
  additive_of_iso (F := (derivedTensor C).flip.obj Y)
    (((flipFunctor _ _ _).mapIso (derivedTensorIsoCurriedTensor C)).app Y)

/-- The tensor product of the derived category is additive in each variable. -/
instance _root_.DerivedCategory.instMonoidalPreadditive :
    MonoidalPreadditive (DerivedCategory C) :=
  monoidalPreadditive_of_additive _

/-- The tensor product of the derived category is `R`-linear in each variable if that of `C` is. -/
instance _root_.DerivedCategory.instMonoidalLinear (R : Type*) [Ring R] [Linear R C]
    [MonoidalLinear R C] : MonoidalLinear R (DerivedCategory C) where
  whiskerLeft_smul X _ _ r f :=
    have := linear_of_iso R ((derivedTensorIsoCurriedTensor C).app X)
    ((curriedTensor (DerivedCategory C)).obj X).map_smul r f
  smul_whiskerRight r _ _ f Y :=
    have : ((curriedTensor (DerivedCategory C)).flip.obj Y).Linear R :=
      linear_of_iso R (F := (derivedTensor C).flip.obj Y)
        (((flipFunctor _ _ _).mapIso (derivedTensorIsoCurriedTensor C)).app Y)
    ((curriedTensor (DerivedCategory C)).flip.obj Y).map_smul r f

end Linear

/-! ### The localization functor is lax braided -/

section LaxMonoidal

/-- The tensor comparison `Q K ⊗ Q L ⟶ Q (K ⊗ L)` for all complexes. -/
private def tensorComparison (K L : CochainComplex C ℤ) : Q.obj K ⊗ Q.obj L ⟶ Q.obj (K ⊗ L) :=
  ((derivedTensorIsoCurriedTensor C).inv.app (Q.obj K)).app (Q.obj L) ≫
    ((derivedTensorCounit C).app K).app L

/-- The tensor comparisons, as a natural transformation of bifunctors. -/
private def tensorComparisonNatTrans :
    (((whiskeringLeft₂ (DerivedCategory C)).obj Q).obj Q).obj (curriedTensor (DerivedCategory C)) ⟶
      curriedTensor (CochainComplex C ℤ) ⋙ (whiskeringRight _ _ _).obj Q :=
  (((whiskeringLeft₂ _).obj Q).obj Q).map (derivedTensorIsoCurriedTensor C).inv ≫
    derivedTensorCounit C

private lemma tensorComparison_natural_left {K K' : CochainComplex C ℤ} (f : K ⟶ K')
    (L : CochainComplex C ℤ) :
    Q.map f ▷ Q.obj L ≫ tensorComparison K' L = tensorComparison K L ≫ Q.map (f ▷ L) :=
  NatTrans.naturality_app tensorComparisonNatTrans L f

private lemma tensorComparison_natural_right (K : CochainComplex C ℤ) {L L' : CochainComplex C ℤ}
    (g : L ⟶ L') :
    Q.obj K ◁ Q.map g ≫ tensorComparison K L' = tensorComparison K L ≫ Q.map (K ◁ g) :=
  NatTrans.app_naturality tensorComparisonNatTrans K g

@[reassoc]
private lemma tensorHom_comp_tensorComparison {K K' L L' : CochainComplex C ℤ} (f : K ⟶ K')
    (g : L ⟶ L') :
    (Q.map f ⊗ₘ Q.map g) ≫ tensorComparison K' L' = tensorComparison K L ≫ Q.map (f ⊗ₘ g) := by
  rw [tensorHom_def, Category.assoc, tensorComparison_natural_right,
    reassoc_of% tensorComparison_natural_left f, ← Q.map_comp, ← tensorHom_def]

/-- On K-flat complexes, the comparison is the tensorator of `KFlat.toDerivedCategory`. -/
private lemma tensorComparison_kFlat (K L : KFlat C) :
    tensorComparison K.obj L.obj = LaxMonoidal.μ (KFlat.toDerivedCategory C) K L := by
  refine (Iso.inv_comp_eq (((derivedTensorIsoCurriedTensor C).app _).app _)).2 ?_
  refine Eq.trans ?_ (congr($(derivedTensorIsoCurriedTensor_hom_app_app K L) ≫ _)).symm
  -- The values of `KFlat.toDerivedCategory` are those of `Q`, by definition.
  exact ((Category.assoc _ _ _).trans
    (congr(_ ≫ $(Monoidal.δ_μ (KFlat.toDerivedCategory C) K L)).trans (Category.comp_id _))).symm

private lemma tensorComparison_associativity (K L M : CochainComplex C ℤ) :
    tensorComparison K L ▷ Q.obj M ≫ tensorComparison (K ⊗ L) M ≫ Q.map (α_ K L M).hom =
      (α_ (Q.obj K) (Q.obj L) (Q.obj M)).hom ≫ Q.obj K ◁ tensorComparison L M ≫
        tensorComparison K (L ⊗ M) := by
  -- Resolve the three complexes by K-flat ones and use naturality.
  obtain ⟨P, p, _, _⟩ := exists_quasiIso_isKFlat_of_hasLeftResolutions K
  obtain ⟨R, r, _, _⟩ := exists_quasiIso_isKFlat_of_hasLeftResolutions L
  obtain ⟨S, s, _, _⟩ := exists_quasiIso_isKFlat_of_hasLeftResolutions M
  have h : tensorComparison P R ▷ Q.obj S ≫ tensorComparison (P ⊗ R) S ≫ Q.map (α_ P R S).hom =
      (α_ (Q.obj P) (Q.obj R) (Q.obj S)).hom ≫ Q.obj P ◁ tensorComparison R S ≫
        tensorComparison P (R ⊗ S) := by
    let P' : KFlat C := ⟨P, (kFlat_iff P).2 ‹_›⟩
    let R' : KFlat C := ⟨R, (kFlat_iff R).2 ‹_›⟩
    let S' : KFlat C := ⟨S, (kFlat_iff S).2 ‹_›⟩
    have h := LaxMonoidal.associativity (KFlat.toDerivedCategory C) P' R' S'
    rw [← tensorComparison_kFlat, ← tensorComparison_kFlat, ← tensorComparison_kFlat,
      ← tensorComparison_kFlat] at h
    -- The tensor product and the associator of K-flat complexes are those of complexes.
    exact h
  rw [← cancel_epi ((Q.map p ⊗ₘ Q.map r) ⊗ₘ Q.map s), associator_naturality_assoc,
    tensorHom_comp_whiskerLeft_assoc, tensorHom_comp_tensorComparison,
    tensorHom_comp_whiskerRight_assoc, tensorHom_comp_tensorComparison,
    ← whiskerLeft_comp_tensorHom_assoc, ← whiskerRight_comp_tensorHom_assoc,
    tensorHom_comp_tensorComparison, tensorHom_comp_tensorComparison_assoc, ← Q.map_comp,
    associator_naturality, Q.map_comp, reassoc_of% h]

-- The common step of the two unit laws of the localization functor: `l` is the unitor, `w` the
-- whiskered unit comparison and `c` the counit.
private lemma eq_comp_of_iso_hom_comp_eq {E : Type*} [Category* E] {X Y Z W : E} (i : X ≅ Y)
    {l : Y ⟶ W} {w : Y ⟶ Y} {c : X ⟶ Z} {u : Z ⟶ W} (hw : w = 𝟙 Y) (h : i.hom ≫ l = c ≫ u) :
    l = w ≫ (i.inv ≫ c) ≫ u := by
  simp [hw, ← h]

/-- **The localization functor is lax monoidal** on all complexes. Its tensor comparison
`Q K ⊗ Q L ⟶ Q (K ⊗ L)` corresponds to the universal counit `TauCeti.derivedTensorCounit`
(`TauCeti.derivedTensorIsoCurriedTensor_hom_app_app_comp_μ_Q`). -/
instance _root_.DerivedCategory.instLaxMonoidalQ :
    (Q : CochainComplex C ℤ ⥤ DerivedCategory C).LaxMonoidal where
  ε := 𝟙 (Q.obj (𝟙_ (CochainComplex C ℤ)))
  -- This is `tensorComparison K L`; a private definition cannot occur in a public instance.
  μ K L := ((derivedTensorIsoCurriedTensor C).inv.app (Q.obj K)).app (Q.obj L) ≫
    ((derivedTensorCounit C).app K).app L
  μ_natural_left f L := by
    simpa only [tensorComparison] using tensorComparison_natural_left f L
  μ_natural_right K g := by
    simpa only [tensorComparison] using tensorComparison_natural_right K g
  associativity K L M := by
    simpa only [tensorComparison] using tensorComparison_associativity K L M
  -- The units of complexes and of the derived category agree by definition
  -- (`DerivedCategory.tensorUnit_eq`), so the unit comparison is whiskered to an identity.
  left_unitality K := by
    have h := derivedTensorIsoCurriedTensor_leftUnitor (Q.obj K)
    rw [derivedTensorLeftUnitor_hom_app_Q] at h
    exact eq_comp_of_iso_hom_comp_eq (((derivedTensorIsoCurriedTensor C).app _).app _)
      (id_whiskerRight _ _) h
  right_unitality K := by
    have h := derivedTensorIsoCurriedTensor_rightUnitor (Q.obj K)
    rw [derivedTensorRightUnitor_hom_app_Q] at h
    exact eq_comp_of_iso_hom_comp_eq (((derivedTensorIsoCurriedTensor C).app _).app _)
      (whiskerLeft_id _ _) h

/-- The unit comparison of the localization functor is the identity of `𝟙_ C` in degree `0`. -/
@[simp]
theorem _root_.DerivedCategory.ε_Q :
    LaxMonoidal.ε (Q : CochainComplex C ℤ ⥤ DerivedCategory C) = 𝟙 _ := (rfl)

/-- The tensor comparison of the localization functor corresponds to the counit of the derived
tensor product. -/
@[reassoc (attr := simp)]
theorem derivedTensorIsoCurriedTensor_hom_app_app_comp_μ_Q (K L : CochainComplex C ℤ) :
    ((derivedTensorIsoCurriedTensor C).hom.app (Q.obj K)).app (Q.obj L) ≫ LaxMonoidal.μ Q K L =
      ((derivedTensorCounit C).app K).app L :=
  -- By definition, `μ Q K L` is the inverse of the first factor followed by the counit.
  Iso.hom_inv_id_assoc (((derivedTensorIsoCurriedTensor C).app _).app _) _

-- `tensorComparison` is the formula in `DerivedCategory.instLaxMonoidalQ`.
private lemma μ_Q_eq_tensorComparison (K L : CochainComplex C ℤ) :
    LaxMonoidal.μ Q K L = tensorComparison K L := rfl

/-- On K-flat complexes, the tensor comparison of the localization functor is that of the monoidal
functor `KFlat.toDerivedCategory`. -/
theorem _root_.DerivedCategory.μ_Q_kFlat (K L : KFlat C) :
    LaxMonoidal.μ Q K.obj L.obj = LaxMonoidal.μ (KFlat.toDerivedCategory C) K L := by
  rw [μ_Q_eq_tensorComparison, tensorComparison_kFlat]

/-- The tensor comparison of the localization functor is an isomorphism if the first complex is
K-flat. -/
instance _root_.DerivedCategory.isIso_μ_Q_of_isKFlat_left (K L : CochainComplex C ℤ) [K.IsKFlat] :
    IsIso (LaxMonoidal.μ Q K L) := by
  rw [← isIso_comp_left_iff (((derivedTensorIsoCurriedTensor C).hom.app (Q.obj K)).app (Q.obj L)),
    derivedTensorIsoCurriedTensor_hom_app_app_comp_μ_Q]
  infer_instance

/-- The tensor comparison of the localization functor is an isomorphism if the second complex is
K-flat. -/
instance _root_.DerivedCategory.isIso_μ_Q_of_isKFlat_right (K L : CochainComplex C ℤ) [L.IsKFlat] :
    IsIso (LaxMonoidal.μ Q K L) := by
  rw [← isIso_comp_left_iff (((derivedTensorIsoCurriedTensor C).hom.app (Q.obj K)).app (Q.obj L)),
    derivedTensorIsoCurriedTensor_hom_app_app_comp_μ_Q]
  infer_instance

/-- The localization functor is lax braided. -/
instance _root_.DerivedCategory.instLaxBraidedQ :
    (Q : CochainComplex C ℤ ⥤ DerivedCategory C).LaxBraided where
  braided K L := by
    rw [← cancel_epi (((derivedTensorIsoCurriedTensor C).hom.app (Q.obj K)).app (Q.obj L)),
      derivedTensorIsoCurriedTensor_hom_app_app_comp_μ_Q_assoc,
      derivedTensorIsoCurriedTensor_braiding_assoc,
      derivedTensorIsoCurriedTensor_hom_app_app_comp_μ_Q,
      derivedTensorBraiding_hom_app_app_comp_counit]

end LaxMonoidal

end TauCeti
