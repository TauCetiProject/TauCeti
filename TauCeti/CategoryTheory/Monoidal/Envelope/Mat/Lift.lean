/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
public import TauCeti.CategoryTheory.Monoidal.Envelope.Mat.Basic

/-!
# The monoidal extension of a functor to the matrix category

Let `C` be a monoidal preadditive category and let `E` be a monoidal preadditive category with
finite biproducts. A strong monoidal additive functor `F : C ⥤ E` extends to the matrix category
`Mat_ C` by taking biproducts (`CategoryTheory.Functor.liftToBiproducts`). This file gives the
extension a strong monoidal structure for the Kronecker tensor product of `Mat_ C`
(`CategoryTheory.Mat_.instMonoidalCategory`). Its tensorator is the distributivity isomorphism
`(⨁ F Xᵢ) ⊗ (⨁ F Yⱼ) ≅ ⨁ F (Xᵢ ⊗ Yⱼ)`, whose entries are the tensorators of `F`.

## Main declarations

* `CategoryTheory.Functor.liftToBiproductsMonoidal`: the strong monoidal structure.
* `CategoryTheory.Functor.liftToBiproducts_ε_comp_π`,
  `CategoryTheory.Functor.liftToBiproducts_μ_comp_π`: its unit and its tensorator, in terms of the
  projections `CategoryTheory.Functor.liftToBiproductsπ` to the summands.
* The isomorphism `CategoryTheory.Functor.embeddingLiftToBiproductsIso`, which restricts the
  extension to one-term families, is monoidal.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory

namespace CategoryTheory.Functor

variable {C E : Type*} [Category* C] [Preadditive C] [Category* E] [Preadditive E]
  [HasFiniteBiproducts E] (F : C ⥤ E) [F.Additive]

/-! ### Projections and inclusions -/

/-- The projection of the image of a finite family to the image of one of its terms. -/
def liftToBiproductsπ (X : Mat_ C) (i : X.ι) : F.liftToBiproducts.obj X ⟶ F.obj (X.X i) :=
  (F.liftToBiproductsObjIso X).hom ≫ biproduct.π _ i

/-- The inclusion of the image of a term of a finite family in the image of the family. -/
def liftToBiproductsι (X : Mat_ C) (i : X.ι) : F.obj (X.X i) ⟶ F.liftToBiproducts.obj X :=
  biproduct.ι (fun i ↦ F.obj (X.X i)) i ≫ (F.liftToBiproductsObjIso X).inv

variable {F}

/-- Morphisms to the image of a finite family are determined by their components. -/
theorem liftToBiproducts_hom_ext {X : Mat_ C} {W : E} {f g : W ⟶ F.liftToBiproducts.obj X}
    (h : ∀ i, f ≫ F.liftToBiproductsπ X i = g ≫ F.liftToBiproductsπ X i) : f = g := by
  rw [← cancel_mono (F.liftToBiproductsObjIso X).hom]
  refine biproduct.hom_ext _ _ fun i ↦ ?_
  simpa only [liftToBiproductsπ, Category.assoc] using h i

variable (F)

@[reassoc (attr := simp)]
theorem liftToBiproductsι_π_self (X : Mat_ C) (i : X.ι) :
    F.liftToBiproductsι X i ≫ F.liftToBiproductsπ X i = 𝟙 _ := by
  simp [liftToBiproductsι, liftToBiproductsπ]

@[reassoc]
theorem liftToBiproductsι_π_of_ne (X : Mat_ C) {i j : X.ι} (h : i ≠ j) :
    F.liftToBiproductsι X i ≫ F.liftToBiproductsπ X j = 0 := by
  simp [liftToBiproductsι, liftToBiproductsπ, biproduct.ι_π_ne _ h]

/-- The image of a finite family is the direct sum of the images of its terms. -/
theorem sum_liftToBiproductsπ_ι (X : Mat_ C) :
    ∑ i, F.liftToBiproductsπ X i ≫ F.liftToBiproductsι X i = 𝟙 _ := by
  calc _ = (F.liftToBiproductsObjIso X).hom ≫ (∑ i, biproduct.π (fun i ↦ F.obj (X.X i)) i ≫
        biproduct.ι (fun i ↦ F.obj (X.X i)) i) ≫ (F.liftToBiproductsObjIso X).inv := by
        simp only [liftToBiproductsπ, liftToBiproductsι, Preadditive.comp_sum,
          Preadditive.sum_comp, Category.assoc]
    _ = _ := by rw [biproduct.total, Category.id_comp, Iso.hom_inv_id]

/-- The extension acts on the components of a morphism by matrix multiplication. -/
@[reassoc]
theorem liftToBiproducts_map_comp_π {X Y : Mat_ C} (f : X ⟶ Y) (j : Y.ι) :
    F.liftToBiproducts.map f ≫ F.liftToBiproductsπ Y j =
      ∑ i, F.liftToBiproductsπ X i ≫ F.map (f i j) := by
  have h := congrArg (fun g ↦ (F.liftToBiproductsObjIso X).hom ≫ g ≫ biproduct.π _ j)
    (F.liftToBiproducts_map f)
  simp only [Category.assoc, Iso.hom_inv_id_assoc, biproduct.matrix_π, biproduct.desc_eq,
    Preadditive.comp_sum] at h
  simpa only [liftToBiproductsπ, Category.assoc] using h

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

variable [MonoidalCategory C]

private theorem map_associator_hom_comp_π (X Y Z : Mat_ C) (i : X.ι) (j : Y.ι) (k : Z.ι) :
    F.liftToBiproducts.map (α_ X Y Z).hom ≫ F.liftToBiproductsπ (X ⊗ Y ⊗ Z) (i, j, k) =
      F.liftToBiproductsπ ((X ⊗ Y) ⊗ Z) ((i, j), k) ≫
        F.map (α_ (X.X i) (Y.X j) (Z.X k)).hom :=
  F.liftToBiproducts_map_isoOfEquiv_hom_comp_π (X := (X ⊗ Y) ⊗ Z) (Y := X ⊗ Y ⊗ Z)
    (Equiv.prodAssoc X.ι Y.ι Z.ι) (fun p ↦ α_ (X.X p.1.1) (Y.X p.1.2) (Z.X p.2)) ((i, j), k)

private theorem map_leftUnitor_hom_comp_π (X : Mat_ C) (i : X.ι) :
    F.liftToBiproducts.map (λ_ X).hom ≫ F.liftToBiproductsπ X i =
      F.liftToBiproductsπ (𝟙_ (Mat_ C) ⊗ X) (PUnit.unit, i) ≫ F.map (λ_ (X.X i)).hom :=
  F.liftToBiproducts_map_isoOfEquiv_hom_comp_π (X := 𝟙_ _ ⊗ X) (Y := X)
    (Equiv.punitProd X.ι) (fun p ↦ λ_ (X.X p.2)) (PUnit.unit, i)

private theorem map_rightUnitor_hom_comp_π (X : Mat_ C) (i : X.ι) :
    F.liftToBiproducts.map (ρ_ X).hom ≫ F.liftToBiproductsπ X i =
      F.liftToBiproductsπ (X ⊗ 𝟙_ (Mat_ C)) (i, PUnit.unit) ≫ F.map (ρ_ (X.X i)).hom :=
  F.liftToBiproducts_map_isoOfEquiv_hom_comp_π (X := X ⊗ 𝟙_ _) (Y := X)
    (Equiv.prodPUnit X.ι) (fun p ↦ ρ_ (X.X p.1)) (i, PUnit.unit)

/-! ### The tensorator and the unit -/

variable [MonoidalCategory E] [F.Monoidal]

/-- The tensorator of the extension, in the direction from the tensor product. -/
private def tensorMor (X Y : Mat_ C) :
    F.liftToBiproducts.obj X ⊗ F.liftToBiproducts.obj Y ⟶ F.liftToBiproducts.obj (X ⊗ Y) :=
  biproduct.lift (f := fun p : (X ⊗ Y).ι ↦ F.obj ((X ⊗ Y).X p)) (fun p : X.ι × Y.ι ↦
    (F.liftToBiproductsπ X p.1 ⊗ₘ F.liftToBiproductsπ Y p.2) ≫
      LaxMonoidal.μ F (X.X p.1) (Y.X p.2)) ≫ (F.liftToBiproductsObjIso (X ⊗ Y)).inv

@[reassoc]
private theorem tensorMor_comp_π (X Y : Mat_ C) (p : X.ι × Y.ι) :
    F.tensorMor X Y ≫ F.liftToBiproductsπ (X ⊗ Y) p =
      (F.liftToBiproductsπ X p.1 ⊗ₘ F.liftToBiproductsπ Y p.2) ≫
        LaxMonoidal.μ F (X.X p.1) (Y.X p.2) := by
  rw [tensorMor, liftToBiproductsπ, Category.assoc, Iso.inv_hom_id_assoc]
  exact biproduct.lift_π _ _

/-- The inverse of the tensorator. -/
private def tensorInv (X Y : Mat_ C) :
    F.liftToBiproducts.obj (X ⊗ Y) ⟶ F.liftToBiproducts.obj X ⊗ F.liftToBiproducts.obj Y :=
  ∑ p : X.ι × Y.ι, F.liftToBiproductsπ (X ⊗ Y) p ≫ OplaxMonoidal.δ F (X.X p.1) (Y.X p.2) ≫
    (F.liftToBiproductsι X p.1 ⊗ₘ F.liftToBiproductsι Y p.2)

/-- The unit of the extension. -/
private def unitIso : 𝟙_ E ≅ F.liftToBiproducts.obj (𝟙_ (Mat_ C)) :=
  Monoidal.εIso F ≪≫ F.embeddingLiftToBiproductsIso.symm.app (𝟙_ C)

private theorem unitIso_hom_comp_π :
    F.unitIso.hom ≫ F.liftToBiproductsπ (𝟙_ (Mat_ C)) PUnit.unit = LaxMonoidal.ε F := by
  have h : F.embeddingLiftToBiproductsIso.hom.app (𝟙_ C) =
      F.liftToBiproductsπ (𝟙_ (Mat_ C)) PUnit.unit :=
    F.embeddingLiftToBiproductsIso_hom_app (𝟙_ C)
  rw [← h]
  change (LaxMonoidal.ε F ≫ F.embeddingLiftToBiproductsIso.inv.app (𝟙_ C)) ≫
    F.embeddingLiftToBiproductsIso.hom.app (𝟙_ C) = _
  rw [Category.assoc, Iso.inv_hom_id_app]
  exact Category.comp_id _

variable [MonoidalPreadditive E]

/-- The tensorator of the extension. -/
private def tensorIso (X Y : Mat_ C) :
    F.liftToBiproducts.obj X ⊗ F.liftToBiproducts.obj Y ≅ F.liftToBiproducts.obj (X ⊗ Y) where
  hom := F.tensorMor X Y
  inv := F.tensorInv X Y
  hom_inv_id := by
    rw [tensorInv, Preadditive.comp_sum]
    calc _ = ∑ p : X.ι × Y.ι, (F.liftToBiproductsπ X p.1 ≫ F.liftToBiproductsι X p.1) ⊗ₘ
          (F.liftToBiproductsπ Y p.2 ≫ F.liftToBiproductsι Y p.2) := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [tensorMor_comp_π_assoc, Monoidal.μ_δ_assoc, tensorHom_comp_tensorHom]
      _ = 𝟙 _ := by
          rw [Fintype.sum_prod_type]
          simp only [← tensor_sum, ← sum_tensor, sum_liftToBiproductsπ_ι, id_tensorHom_id]
  inv_hom_id := by
    refine liftToBiproducts_hom_ext fun (q : X.ι × Y.ι) ↦ ?_
    rw [Category.id_comp, Category.assoc, tensorMor_comp_π, tensorInv, Preadditive.sum_comp]
    refine (Finset.sum_eq_single q ?_ (by simp)).trans ?_
    rotate_left
    · rw [Category.assoc, Category.assoc, tensorHom_comp_tensorHom_assoc,
        liftToBiproductsι_π_self, liftToBiproductsι_π_self, id_tensorHom_id, Category.id_comp,
        Monoidal.δ_μ]
      exact Category.comp_id _
    · intro p _ hp
      have h : (F.liftToBiproductsι X p.1 ⊗ₘ F.liftToBiproductsι Y p.2) ≫
          (F.liftToBiproductsπ X q.1 ⊗ₘ F.liftToBiproductsπ Y q.2) = 0 := by
        rw [tensorHom_comp_tensorHom]
        by_cases h1 : p.1 = q.1
        · rw [F.liftToBiproductsι_π_of_ne Y fun h2 ↦ hp (Prod.ext h1 h2),
            MonoidalPreadditive.tensor_zero]
        · rw [F.liftToBiproductsι_π_of_ne X h1, MonoidalPreadditive.zero_tensor]
      rw [Category.assoc, Category.assoc, reassoc_of% h, zero_comp, comp_zero, comp_zero]

/-! ### The monoidal structure -/

private theorem map_tensorHom_map_comp_tensorMor {X X' Y Y' : Mat_ C} (f : X ⟶ X') (g : Y ⟶ Y') :
    (F.liftToBiproducts.map f ⊗ₘ F.liftToBiproducts.map g) ≫ F.tensorMor X' Y' =
      F.tensorMor X Y ≫ F.liftToBiproducts.map (f ⊗ₘ g) := by
  refine liftToBiproducts_hom_ext fun q ↦ ?_
  rw [Category.assoc, Category.assoc, tensorMor_comp_π, liftToBiproducts_map_comp_π,
    tensorHom_comp_tensorHom_assoc, liftToBiproducts_map_comp_π, liftToBiproducts_map_comp_π,
    Preadditive.comp_sum]
  calc _ = ∑ p : X.ι × Y.ι, ((F.liftToBiproductsπ X p.1 ≫ F.map (f p.1 q.1)) ⊗ₘ
        (F.liftToBiproductsπ Y p.2 ≫ F.map (g p.2 q.2))) ≫ LaxMonoidal.μ F _ _ := by
        rw [Fintype.sum_prod_type_right]
        simp only [sum_tensor, tensor_sum, Preadditive.sum_comp]
    _ = _ := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [tensorMor_comp_π_assoc, ← tensorHom_comp_tensorHom, Category.assoc,
          LaxMonoidal.μ_natural]
        rfl

omit [MonoidalPreadditive E] in
private theorem tensorMor_associativity (X Y Z : Mat_ C) :
    F.tensorMor X Y ▷ F.liftToBiproducts.obj Z ≫ F.tensorMor (X ⊗ Y) Z ≫
        F.liftToBiproducts.map (α_ X Y Z).hom =
      (α_ _ _ _).hom ≫ F.liftToBiproducts.obj X ◁ F.tensorMor Y Z ≫ F.tensorMor X (Y ⊗ Z) := by
  refine liftToBiproducts_hom_ext fun ⟨i, j, k⟩ ↦ ?_
  have h1 := F.tensorMor_comp_π X Y (i, j)
  have h2 := F.tensorMor_comp_π Y Z (j, k)
  have h3 := F.tensorMor_comp_π (X ⊗ Y) Z ((i, j), k)
  have h4 := F.tensorMor_comp_π X (Y ⊗ Z) (i, j, k)
  dsimp only at h1 h2 h3 h4
  simp only [Category.assoc]
  rw [map_associator_hom_comp_π, reassoc_of% h3, h4, whiskerRight_comp_tensorHom_assoc, h1,
    whiskerLeft_comp_tensorHom_assoc, h2, ← tensorHom_comp_whiskerRight_assoc,
    ← tensorHom_comp_whiskerLeft_assoc, ← associator_naturality_assoc]
  exact congrArg _ (LaxMonoidal.associativity F (X.X i) (Y.X j) (Z.X k))

omit [MonoidalPreadditive E] in
private theorem tensorMor_left_unitality (X : Mat_ C) :
    (λ_ (F.liftToBiproducts.obj X)).hom = F.unitIso.hom ▷ F.liftToBiproducts.obj X ≫
      F.tensorMor (𝟙_ (Mat_ C)) X ≫ F.liftToBiproducts.map (λ_ X).hom := by
  refine liftToBiproducts_hom_ext fun i ↦ ?_
  have h := F.tensorMor_comp_π (𝟙_ (Mat_ C)) X (PUnit.unit, i)
  dsimp only at h
  simp only [Category.assoc]
  rw [map_leftUnitor_hom_comp_π, reassoc_of% h, whiskerRight_comp_tensorHom_assoc,
    unitIso_hom_comp_π, ← leftUnitor_naturality, LaxMonoidal.left_unitality F (X.X i),
    tensorHom_def'_assoc]
  rfl

omit [MonoidalPreadditive E] in
private theorem tensorMor_right_unitality (X : Mat_ C) :
    (ρ_ (F.liftToBiproducts.obj X)).hom = F.liftToBiproducts.obj X ◁ F.unitIso.hom ≫
      F.tensorMor X (𝟙_ (Mat_ C)) ≫ F.liftToBiproducts.map (ρ_ X).hom := by
  refine liftToBiproducts_hom_ext fun i ↦ ?_
  have h := F.tensorMor_comp_π X (𝟙_ (Mat_ C)) (i, PUnit.unit)
  dsimp only at h
  simp only [Category.assoc]
  rw [map_rightUnitor_hom_comp_π, reassoc_of% h, whiskerLeft_comp_tensorHom_assoc,
    unitIso_hom_comp_π, ← rightUnitor_naturality, LaxMonoidal.right_unitality F (X.X i),
    tensorHom_def_assoc]
  rfl

variable [MonoidalPreadditive C]

/-- **The extension of a strong monoidal additive functor to the matrix category is strong
monoidal**, for the Kronecker tensor product. -/
@[no_expose]
instance liftToBiproductsMonoidal : F.liftToBiproducts.Monoidal :=
  CoreMonoidal.toMonoidal
    { εIso := unitIso F
      μIso := tensorIso F
      μIso_hom_natural_left := fun f X' ↦ by
        have h := F.map_tensorHom_map_comp_tensorMor f (𝟙 X')
        rwa [CategoryTheory.Functor.map_id, tensorHom_id, tensorHom_id] at h
      μIso_hom_natural_right := fun X' f ↦ by
        have h := F.map_tensorHom_map_comp_tensorMor (𝟙 X') f
        rwa [CategoryTheory.Functor.map_id, id_tensorHom, id_tensorHom] at h
      associativity := tensorMor_associativity F
      left_unitality := tensorMor_left_unitality F
      right_unitality := tensorMor_right_unitality F }

/-- The unit of the extension, followed by the only projection, is the unit of the functor. -/
@[reassoc]
theorem liftToBiproducts_ε_comp_π :
    LaxMonoidal.ε F.liftToBiproducts ≫ F.liftToBiproductsπ (𝟙_ (Mat_ C)) PUnit.unit =
      LaxMonoidal.ε F :=
  F.unitIso_hom_comp_π

/-- The components of the tensorator of the extension are the tensorators of the functor. -/
@[reassoc]
theorem liftToBiproducts_μ_comp_π (X Y : Mat_ C) (p : X.ι × Y.ι) :
    LaxMonoidal.μ F.liftToBiproducts X Y ≫ F.liftToBiproductsπ (X ⊗ Y) p =
      (F.liftToBiproductsπ X p.1 ⊗ₘ F.liftToBiproductsπ Y p.2) ≫
        LaxMonoidal.μ F (X.X p.1) (Y.X p.2) :=
  F.tensorMor_comp_π X Y p

/-- The restriction of the extension to one-term families is the functor, as a monoidal functor. -/
instance : NatTrans.IsMonoidal F.embeddingLiftToBiproductsIso.hom where
  unit := by
    have h : F.embeddingLiftToBiproductsIso.hom.app (𝟙_ C) =
        F.liftToBiproductsπ (𝟙_ (Mat_ C)) PUnit.unit :=
      F.embeddingLiftToBiproductsIso_hom_app (𝟙_ C)
    rw [LaxMonoidal.comp_ε, Mat_.embedding_ε, h]
    refine (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) ?_).trans F.liftToBiproducts_ε_comp_π)
    exact (congrArg (· ≫ F.liftToBiproductsπ (𝟙_ (Mat_ C)) PUnit.unit)
      (CategoryTheory.Functor.map_id _ _)).trans (Category.id_comp _)
  tensor X Y := by
    have h (Z : C) : F.embeddingLiftToBiproductsIso.hom.app Z =
        F.liftToBiproductsπ ((Mat_.embedding C).obj Z) PUnit.unit :=
      F.embeddingLiftToBiproductsIso_hom_app Z
    have h' : F.liftToBiproducts.map (Mat_.embeddingTensorIso X Y).hom ≫
        F.liftToBiproductsπ ((Mat_.embedding C).obj (X ⊗ Y)) PUnit.unit =
          F.liftToBiproductsπ ((Mat_.embedding C).obj X ⊗ (Mat_.embedding C).obj Y)
            (PUnit.unit, PUnit.unit) := by
      refine (F.liftToBiproducts_map_comp_π (Mat_.embeddingTensorIso X Y).hom PUnit.unit).trans ?_
      let _ : Unique ((Mat_.embedding C).obj X ⊗ (Mat_.embedding C).obj Y).ι :=
        { default := (PUnit.unit, PUnit.unit), uniq := fun _ ↦ rfl }
      refine (Fintype.sum_unique _).trans ?_
      refine (congrArg (_ ≫ F.map ·) (Mat_.embeddingTensorIso_hom_apply X Y _ _)).trans ?_
      exact (congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id F _)).trans (Category.comp_id _)
    rw [LaxMonoidal.comp_μ, Mat_.embedding_μ, h, h, h]
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h').trans ?_)
    exact F.liftToBiproducts_μ_comp_π ((Mat_.embedding C).obj X) ((Mat_.embedding C).obj Y)
      (PUnit.unit, PUnit.unit)

end CategoryTheory.Functor
