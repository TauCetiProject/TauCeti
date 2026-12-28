/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.Mat

/-!
# Projections and inclusions for the additive extension to matrices

Let `F : C ⥤ E` be an additive functor to a category with finite biproducts. Its extension
`CategoryTheory.Functor.liftToBiproducts` to the matrix category sends a finite family to the
biproduct of the images of its terms. This file gives the projections and the inclusions of this
biproduct. In these terms the extension acts on morphisms by matrix multiplication.

## Main declarations

* `CategoryTheory.Functor.liftToBiproductsπ`, `CategoryTheory.Functor.liftToBiproductsι`: the
  projections to the images of the terms, and the inclusions.
* `CategoryTheory.Functor.liftToBiproducts_hom_ext`,
  `CategoryTheory.Functor.liftToBiproducts_hom_ext'`: morphisms to and from the image of a family
  are determined by their components.
* `CategoryTheory.Functor.liftToBiproducts_map_comp_π`,
  `CategoryTheory.Functor.liftToBiproductsι_map`,
  `CategoryTheory.Functor.liftToBiproductsι_map_comp_π`: the components and the entries of the image
  of a morphism.
-/

public section

noncomputable section

namespace CategoryTheory.Functor

open Limits

variable {C E : Type*} [Category* C] [Preadditive C]
  [Category* E] [Preadditive E] [HasFiniteBiproducts E] (F : C ⥤ E) [F.Additive]

/-- The projection of the image of a finite family to the image of one of its terms. -/
def liftToBiproductsπ (X : Mat_ C) (i : X.ι) : F.liftToBiproducts.obj X ⟶ F.obj (X.X i) :=
  (F.liftToBiproductsObjIso X).hom ≫ biproduct.π _ i

/-- The inclusion of the image of a term of a finite family in the image of the family. -/
def liftToBiproductsι (X : Mat_ C) (i : X.ι) : F.obj (X.X i) ⟶ F.liftToBiproducts.obj X :=
  biproduct.ι (fun i ↦ F.obj (X.X i)) i ≫ (F.liftToBiproductsObjIso X).inv

@[reassoc]
theorem liftToBiproductsObjIso_hom_comp_π (X : Mat_ C) (i : X.ι) :
    (F.liftToBiproductsObjIso X).hom ≫ biproduct.π (fun i ↦ F.obj (X.X i)) i =
      F.liftToBiproductsπ X i := (rfl)

@[reassoc]
theorem ι_comp_liftToBiproductsObjIso_inv (X : Mat_ C) (i : X.ι) :
    biproduct.ι (fun i ↦ F.obj (X.X i)) i ≫ (F.liftToBiproductsObjIso X).inv =
      F.liftToBiproductsι X i := (rfl)

variable {F}

/-- Morphisms to the image of a finite family are determined by their components. -/
@[ext]
theorem liftToBiproducts_hom_ext {X : Mat_ C} {W : E} {f g : W ⟶ F.liftToBiproducts.obj X}
    (h : ∀ i, f ≫ F.liftToBiproductsπ X i = g ≫ F.liftToBiproductsπ X i) : f = g := by
  rw [← cancel_mono (F.liftToBiproductsObjIso X).hom]
  refine biproduct.hom_ext _ _ fun i ↦ ?_
  simpa only [liftToBiproductsπ, Category.assoc] using h i

/-- Morphisms from the image of a finite family are determined by their components. -/
@[ext]
theorem liftToBiproducts_hom_ext' {X : Mat_ C} {W : E} {f g : F.liftToBiproducts.obj X ⟶ W}
    (h : ∀ i, F.liftToBiproductsι X i ≫ f = F.liftToBiproductsι X i ≫ g) : f = g := by
  rw [← cancel_epi (F.liftToBiproductsObjIso X).inv]
  refine biproduct.hom_ext' _ _ fun i ↦ ?_
  simpa only [liftToBiproductsι, Category.assoc] using h i

variable (F)

@[reassoc (attr := simp)]
theorem liftToBiproductsι_π_self (X : Mat_ C) (i : X.ι) :
    F.liftToBiproductsι X i ≫ F.liftToBiproductsπ X i = 𝟙 _ := by
  simp [liftToBiproductsι, liftToBiproductsπ]

@[reassoc]
theorem liftToBiproductsι_π_ne (X : Mat_ C) {i j : X.ι} (h : i ≠ j) :
    F.liftToBiproductsι X i ≫ F.liftToBiproductsπ X j = 0 := by
  simp [liftToBiproductsι, liftToBiproductsπ, biproduct.ι_π_ne _ h]

/-- The image of a finite family is the direct sum of the images of its terms. -/
@[simp]
theorem liftToBiproducts_total (X : Mat_ C) :
    ∑ i, F.liftToBiproductsπ X i ≫ F.liftToBiproductsι X i = 𝟙 _ := by
  calc _ = (F.liftToBiproductsObjIso X).hom ≫ (∑ i, biproduct.π (fun i ↦ F.obj (X.X i)) i ≫
        biproduct.ι (fun i ↦ F.obj (X.X i)) i) ≫ (F.liftToBiproductsObjIso X).inv := by
        simp only [liftToBiproductsπ, liftToBiproductsι, Preadditive.comp_sum,
          Preadditive.sum_comp, Category.assoc]
    _ = _ := by rw [biproduct.total, Category.id_comp, Iso.hom_inv_id]

/-- The extension acts on the components of a morphism by matrix multiplication. -/
@[reassoc (attr := simp)]
theorem liftToBiproducts_map_comp_π {X Y : Mat_ C} (f : X ⟶ Y) (j : Y.ι) :
    F.liftToBiproducts.map f ≫ F.liftToBiproductsπ Y j =
      ∑ i, F.liftToBiproductsπ X i ≫ F.map (f i j) := by
  have h := congrArg (fun g ↦ (F.liftToBiproductsObjIso X).hom ≫ g ≫ biproduct.π _ j)
    (F.liftToBiproducts_map f)
  simp only [Category.assoc, Iso.hom_inv_id_assoc, biproduct.matrix_π, biproduct.desc_eq,
    Preadditive.comp_sum] at h
  simpa only [liftToBiproductsπ, Category.assoc] using h

/-- The extension acts on the inclusions of the terms by matrix multiplication. -/
@[reassoc (attr := simp)]
theorem liftToBiproductsι_map {X Y : Mat_ C} (f : X ⟶ Y) (i : X.ι) :
    F.liftToBiproductsι X i ≫ F.liftToBiproducts.map f =
      ∑ j, F.map (f i j) ≫ F.liftToBiproductsι Y j := by
  have h := congrArg (fun g ↦ biproduct.ι _ i ≫ g ≫ (F.liftToBiproductsObjIso Y).inv)
    (F.liftToBiproducts_map f)
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, biproduct.ι_matrix_assoc,
    biproduct.lift_eq, Preadditive.sum_comp] at h
  simpa only [liftToBiproductsι, Category.assoc] using h

/-- The entries of the image of a morphism are the images of its entries. This is a simplification
rule that applies before the two rules above, which expand the composite into a sum. -/
@[reassoc (attr := simp↓)]
theorem liftToBiproductsι_map_comp_π {X Y : Mat_ C} (f : X ⟶ Y) (i : X.ι) (j : Y.ι) :
    F.liftToBiproductsι X i ≫ F.liftToBiproducts.map f ≫ F.liftToBiproductsπ Y j =
      F.map (f i j) := by
  rw [liftToBiproducts_map_comp_π, Preadditive.comp_sum, Finset.sum_eq_single i]
  · exact F.liftToBiproductsι_π_self_assoc X i _
  · intro k _ hk
    rw [liftToBiproductsι_π_ne_assoc F X hk.symm, zero_comp]
  · simp

/-- The component of the image of a monomial isomorphism. -/
@[reassoc]
theorem liftToBiproducts_map_isoOfEquiv_hom_comp_π {X Y : Mat_ C} (e : X.ι ≃ Y.ι)
    (φ : ∀ i, X.X i ≅ Y.X (e i)) (i : X.ι) :
    F.liftToBiproducts.map (Mat_.isoOfEquiv e φ).hom ≫ F.liftToBiproductsπ Y (e i) =
      F.liftToBiproductsπ X i ≫ F.map (φ i).hom := by
  rw [liftToBiproducts_map_comp_π, Finset.sum_eq_single i, Mat_.isoOfEquiv_hom_apply_self]
  · intro j _ hj
    rw [Mat_.isoOfEquiv_hom_apply, dite_eq_right (e.injective.ne hj), Functor.map_zero, comp_zero]
  · simp

end CategoryTheory.Functor

namespace CategoryTheory.Mat_

open Limits

universe v u

variable {C E : Type u} [Category.{v} C] [Preadditive C]
  [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E] (F : C ⥤ E) [F.Additive]

/-- The value of the original matrix lift is its defining biproduct. -/
@[expose] def liftObjIso (X : Mat_ C) : (Mat_.lift F).obj X ≅ ⨁ fun i ↦ F.obj (X.X i) :=
  Iso.refl _

@[simp]
theorem liftObjIso_hom (X : Mat_ C) : (liftObjIso F X).hom = 𝟙 _ := rfl

@[simp]
theorem liftObjIso_inv (X : Mat_ C) : (liftObjIso F X).inv = 𝟙 _ := rfl

/-- Projection from the original matrix lift to a summand, through the canonical comparison with
the universe-polymorphic biproduct lift. -/
@[expose] def liftπ (X : Mat_ C) (i : X.ι) :
    (Mat_.lift F).obj X ⟶ F.obj (X.X i) :=
  (liftComparison F).hom.app X ≫ F.liftToBiproductsπ X i

/-- The transported projection is the projection from the defining biproduct of the original
matrix lift. -/
@[reassoc (attr := simp)]
theorem liftComparison_hom_app_comp_liftToBiproductsπ (X : Mat_ C) (i : X.ι) :
    (liftComparison F).hom.app X ≫ F.liftToBiproductsπ X i = biproduct.π _ i := by
  simp only [liftComparison, Functor.liftToBiproductsπ,
    Functor.liftToBiproductsObjIso]
  -- Both comparisons are identities between the equal object formulas
  -- `⨁ fun i ↦ F.obj (X.X i)` of `Mat_.lift F` and `F.liftToBiproducts`; their objects agree only
  -- definitionally, hence `erw` for the unit laws.
  repeat' erw [Category.id_comp]

/-- The transported projection is the actual projection from the defining biproduct. -/
@[simp]
theorem liftπ_eq_biproduct_π (X : Mat_ C) (i : X.ι) :
    liftπ F X i = biproduct.π _ i :=
  liftComparison_hom_app_comp_liftToBiproductsπ F X i

end CategoryTheory.Mat_
