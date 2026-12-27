/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Monoidal.KFlat.LeftDerivedTensor.Monoidal
public import TauCeti.CategoryTheory.Monoidal.TensorBifunctor

/-!
# The associator of the derived tensor product

Let `D` be an abelian braided monoidal category whose K-flat complexes form a left derivability
structure. This file constructs the associator `(X ⊗ᴸ Y) ⊗ᴸ Z ≅ X ⊗ᴸ (Y ⊗ᴸ Z)` of the derived tensor
product `TauCeti.derivedTensor D`, natural in the three variables. It corresponds to the associator
of the monoidal category `DerivedCategory D` under `TauCeti.derivedTensorIsoCurriedTensor`, and it
satisfies the pentagon, triangle and hexagon identities with the existing unitors and braiding of
`derivedTensor D`.

On the images of complexes, the associator is induced by that of the total tensor product, through
the universal counit `Q K ⊗ᴸ Q L ⟶ Q (K ⊗ L)`. No flatness is needed for this statement.

## Main declarations

* `TauCeti.derivedTensorAssociator`: the associator, as an isomorphism of trifunctors.
* `TauCeti.derivedTensorIsoCurriedTensor_associator`: comparison with the monoidal category
  `DerivedCategory D`.
* `CochainComplex.derivedTensorAssociator_hom_app_app_app_comp_counit`: the associator on complexes.
* `TauCeti.derivedTensorAssociator_pentagon`, `TauCeti.derivedTensorAssociator_triangle`,
  `TauCeti.derivedTensorAssociator_hexagon_forward`,
  `TauCeti.derivedTensorAssociator_hexagon_reverse`: the coherence identities.
* `TauCeti.derivedTensorBraiding_hom_app_app_comp_hom_app_app`: the braiding is symmetric if that of
  `D` is.

## References

* The Stacks Project, More on Algebra, Section 15.60, Tags 06Y2 and 064M.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Functor MonoidalCategory DerivedCategory
open CochainComplex hiding singleFunctor

attribute [local instance] GradedObject.hasTensor₄ObjExt_of_hasGoodTensorTensor₂₃

universe w

namespace TauCeti

section Associator

variable (D : Type*) [Category* D] [Abelian D] [MonoidalCategory D] [MonoidalPreadditive D]
  [∀ X Y : GradedObject ℤ D, GradedObject.HasTensor X Y]
  [∀ X Y Z : GradedObject ℤ D, GradedObject.HasGoodTensorTensor₂₃ X Y Z]
  [BraidedCategory D] [HasDerivedCategory.{w} D]
  [(KFlat.localizerMorphism D).IsLeftDerivabilityStructure]

/-- **The associator of the derived tensor product**, `(X ⊗ᴸ Y) ⊗ᴸ Z ≅ X ⊗ᴸ (Y ⊗ᴸ Z)`, natural in
the three variables. -/
def derivedTensorAssociator :
    bifunctorComp₁₂ (derivedTensor D) (derivedTensor D) ≅
      bifunctorComp₂₃ (derivedTensor D) (derivedTensor D) :=
  associatorOfIsoCurriedTensor (derivedTensorIsoCurriedTensor D)

variable {D}

/-- The isomorphism `derivedTensorIsoCurriedTensor` takes the associator of the derived tensor
product to that of the derived category. -/
@[reassoc]
theorem derivedTensorIsoCurriedTensor_associator (X Y Z : DerivedCategory D) :
    (((derivedTensorAssociator D).hom.app X).app Y).app Z ≫
        ((derivedTensor D).obj X).map (((derivedTensorIsoCurriedTensor D).hom.app Y).app Z) ≫
          ((derivedTensorIsoCurriedTensor D).hom.app X).app (Y ⊗ Z) =
      ((derivedTensor D).map (((derivedTensorIsoCurriedTensor D).hom.app X).app Y)).app Z ≫
        ((derivedTensorIsoCurriedTensor D).hom.app (X ⊗ Y)).app Z ≫ (α_ X Y Z).hom :=
  associatorOfIsoCurriedTensor_hom_comp _ X Y Z

/-- The associator of the derived tensor product satisfies the pentagon identity. -/
@[reassoc]
theorem derivedTensorAssociator_pentagon (W X Y Z : DerivedCategory D) :
    ((derivedTensor D).map ((((derivedTensorAssociator D).hom.app W).app X).app Y)).app Z ≫
        (((derivedTensorAssociator D).hom.app W).app (((derivedTensor D).obj X).obj Y)).app Z ≫
          ((derivedTensor D).obj W).map
            ((((derivedTensorAssociator D).hom.app X).app Y).app Z) =
      (((derivedTensorAssociator D).hom.app (((derivedTensor D).obj W).obj X)).app Y).app Z ≫
        (((derivedTensorAssociator D).hom.app W).app X).app (((derivedTensor D).obj Y).obj Z) :=
  associatorOfIsoCurriedTensor_pentagon _ W X Y Z

/-- The associator and the unitors of the derived tensor product satisfy the triangle identity. -/
@[reassoc]
theorem derivedTensorAssociator_triangle (X Y : DerivedCategory D) :
    (((derivedTensorAssociator D).hom.app X).app ((singleFunctor D 0).obj (𝟙_ D))).app Y ≫
        ((derivedTensor D).obj X).map ((derivedTensorLeftUnitor D).hom.app Y) =
      ((derivedTensor D).map ((derivedTensorRightUnitor D).hom.app X)).app Y :=
  associatorOfIsoCurriedTensor_triangle _ (derivedTensorIsoCurriedTensor_leftUnitor Y)
    (derivedTensorIsoCurriedTensor_rightUnitor X)

/-- The associator of the derived tensor product is compatible with the left unitors. -/
@[reassoc]
theorem derivedTensorAssociator_leftUnitor (X Y : DerivedCategory D) :
    (((derivedTensorAssociator D).hom.app ((singleFunctor D 0).obj (𝟙_ D))).app X).app Y ≫
        (derivedTensorLeftUnitor D).hom.app (((derivedTensor D).obj X).obj Y) =
      ((derivedTensor D).map ((derivedTensorLeftUnitor D).hom.app X)).app Y :=
  associatorOfIsoCurriedTensor_leftUnitor _ (derivedTensorIsoCurriedTensor_leftUnitor X)
    (derivedTensorIsoCurriedTensor_leftUnitor _)

/-- The first hexagon identity for the associator and the braiding of the derived tensor
product. -/
@[reassoc]
theorem derivedTensorAssociator_hexagon_forward (X Y Z : DerivedCategory D) :
    (((derivedTensorAssociator D).hom.app X).app Y).app Z ≫
        ((derivedTensorBraiding D).hom.app X).app (((derivedTensor D).obj Y).obj Z) ≫
          (((derivedTensorAssociator D).hom.app Y).app Z).app X =
      ((derivedTensor D).map (((derivedTensorBraiding D).hom.app X).app Y)).app Z ≫
        (((derivedTensorAssociator D).hom.app Y).app X).app Z ≫
          ((derivedTensor D).obj Y).map (((derivedTensorBraiding D).hom.app X).app Z) :=
  associatorOfIsoCurriedTensor_hexagon_forward _
    (b := fun X Y ↦ ((derivedTensorBraiding D).hom.app X).app Y)
    derivedTensorIsoCurriedTensor_braiding X Y Z

/-- The second hexagon identity for the associator and the braiding of the derived tensor
product. -/
@[reassoc]
theorem derivedTensorAssociator_hexagon_reverse (X Y Z : DerivedCategory D) :
    (((derivedTensorAssociator D).inv.app X).app Y).app Z ≫
        ((derivedTensorBraiding D).hom.app (((derivedTensor D).obj X).obj Y)).app Z ≫
          (((derivedTensorAssociator D).inv.app Z).app X).app Y =
      ((derivedTensor D).obj X).map (((derivedTensorBraiding D).hom.app Y).app Z) ≫
        (((derivedTensorAssociator D).inv.app X).app Z).app Y ≫
          ((derivedTensor D).map (((derivedTensorBraiding D).hom.app X).app Z)).app Y :=
  associatorOfIsoCurriedTensor_hexagon_reverse _
    (b := fun X Y ↦ ((derivedTensorBraiding D).hom.app X).app Y)
    derivedTensorIsoCurriedTensor_braiding X Y Z

/-- The braiding of the derived tensor product of the unit with itself is the identity. -/
@[simp]
theorem derivedTensorBraiding_hom_app_unit_app_unit :
    ((derivedTensorBraiding D).hom.app ((singleFunctor D 0).obj (𝟙_ D))).app
        ((singleFunctor D 0).obj (𝟙_ D)) = 𝟙 _ := by
  have h : (β_ (𝟙_ (DerivedCategory D)) (𝟙_ (DerivedCategory D))).hom = 𝟙 _ := by
    rw [← cancel_mono (λ_ (𝟙_ (DerivedCategory D))).hom, braiding_leftUnitor, Category.id_comp,
      unitors_equal]
  have h' := derivedTensorIsoCurriedTensor_braiding (𝟙_ (DerivedCategory D)) (𝟙_ _)
  rw [h] at h'
  rw [← cancel_mono (((derivedTensorIsoCurriedTensor D).hom.app _).app _), Category.id_comp]
  -- The unit of the derived category is that of `D` in degree `0`, by definition.
  exact h'.symm.trans (Category.comp_id _)

/-- On complexes, the associator of the derived tensor product intertwines the counits with the
associator of the total tensor product. No flatness is assumed. -/
@[reassoc]
theorem _root_.CochainComplex.derivedTensorAssociator_hom_app_app_app_comp_counit
    (K L M : CochainComplex D ℤ) :
    (((derivedTensorAssociator D).hom.app (Q.obj K)).app (Q.obj L)).app (Q.obj M) ≫
        ((derivedTensor D).obj (Q.obj K)).map (((derivedTensorCounit D).app L).app M) ≫
          ((derivedTensorCounit D).app K).app (L ⊗ M) =
      ((derivedTensor D).map (((derivedTensorCounit D).app K).app L)).app (Q.obj M) ≫
        ((derivedTensorCounit D).app (K ⊗ L)).app M ≫ Q.map (α_ K L M).hom := by
  have h₁ := ((derivedTensorIsoCurriedTensor D).hom.app (Q.obj K)).naturality (LaxMonoidal.μ Q L M)
  have h₂ := NatTrans.congr_app ((derivedTensorIsoCurriedTensor D).hom.naturality
    (LaxMonoidal.μ Q K L)) (Q.obj M)
  dsimp at h₁ h₂
  simp only [← derivedTensorIsoCurriedTensor_hom_app_app_comp_μ_Q, Functor.map_comp,
    NatTrans.comp_app, Category.assoc]
  rw [reassoc_of% h₁, reassoc_of% h₂, derivedTensorIsoCurriedTensor_associator_assoc,
    LaxMonoidal.associativity]

end Associator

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

end TauCeti
