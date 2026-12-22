/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
public import TauCeti.CategoryTheory.Monoidal.Envelope.Mat.Basic
public import TauCeti.CategoryTheory.Preadditive.Mat.Components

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

private theorem map_embeddingTensorIso_hom_comp_π (X Y : C) :
    F.liftToBiproducts.map (Mat_.embeddingTensorIso X Y).hom ≫
        F.liftToBiproductsπ ((Mat_.embedding C).obj (X ⊗ Y)) PUnit.unit =
      F.liftToBiproductsπ ((Mat_.embedding C).obj X ⊗ (Mat_.embedding C).obj Y)
        (PUnit.unit, PUnit.unit) := by
  -- The tensor product of two one-term families is a one-term family, over `PUnit × PUnit`.
  let _ : Unique ((Mat_.embedding C).obj X ⊗ (Mat_.embedding C).obj Y).ι :=
    { default := (PUnit.unit, PUnit.unit), uniq := fun _ ↦ rfl }
  have h : F.map ((Mat_.embeddingTensorIso X Y).hom (PUnit.unit, PUnit.unit) PUnit.unit) =
      𝟙 (F.obj (X ⊗ Y)) :=
    (congrArg F.map (Mat_.embeddingTensorIso_hom_apply X Y _ _)).trans (F.map_id _)
  refine (F.liftToBiproducts_map_comp_π (Mat_.embeddingTensorIso X Y).hom PUnit.unit).trans ?_
  refine (Fintype.sum_unique _).trans ?_
  exact (congrArg (F.liftToBiproductsπ _ _ ≫ ·) h).trans (Category.comp_id _)

/-! ### The tensorator and the unit -/

variable [MonoidalCategory E] [F.Monoidal]

/-- The unit of the extension. -/
private def unitIso : 𝟙_ E ≅ F.liftToBiproducts.obj (𝟙_ (Mat_ C)) :=
  Monoidal.εIso F ≪≫ F.embeddingLiftToBiproductsIso.symm.app (𝟙_ C)

private theorem unitIso_hom_comp_π :
    F.unitIso.hom ≫ F.liftToBiproductsπ (𝟙_ (Mat_ C)) PUnit.unit = LaxMonoidal.ε F := by
  have h : (LaxMonoidal.ε F ≫ F.embeddingLiftToBiproductsIso.inv.app (𝟙_ C)) ≫
      F.embeddingLiftToBiproductsIso.hom.app (𝟙_ C) = LaxMonoidal.ε F := by
    rw [Category.assoc, Iso.inv_hom_id_app]
    exact Category.comp_id _
  rw [embeddingLiftToBiproductsIso_hom_app_eq_π] at h
  -- `𝟙_ (Mat_ C)` is by definition the one-term family on `𝟙_ C`.
  exact h

variable [MonoidalPreadditive E]

omit [MonoidalCategory E] [MonoidalPreadditive E] in
private theorem whiskerEquiv_hom_comp_π {J K : Type} [Finite J] [Finite K] {f : J → E} {g : K → E}
    (e : J ≃ K) (w : ∀ j, g (e j) ≅ f j) (j : J) :
    (biproduct.whiskerEquiv e w).hom ≫ biproduct.π g (e j) = biproduct.π f j ≫ (w j).inv := by
  classical
  refine biproduct.hom_ext' _ _ fun k ↦ ?_
  by_cases h : k = j
  · subst h
    simp
  · simp [biproduct.ι_π_ne_assoc _ h, biproduct.ι_π_ne _ (e.injective.ne h)]

/-- The tensorator of the extension: the tensor product distributes over the two biproducts, the
iterated biproduct is a biproduct over pairs, and the terms are compared by the tensorator of the
functor. -/
private def tensorIso (X Y : Mat_ C) :
    F.liftToBiproducts.obj X ⊗ F.liftToBiproducts.obj Y ≅ F.liftToBiproducts.obj (X ⊗ Y) :=
  (F.liftToBiproductsObjIso X ⊗ᵢ F.liftToBiproductsObjIso Y) ≪≫
    rightDistributor _ _ ≪≫ biproduct.mapIso (fun _ ↦ leftDistributor _ _) ≪≫
    biproductBiproductIso _ (fun i j ↦ F.obj (X.X i) ⊗ F.obj (Y.X j)) ≪≫
    biproduct.whiskerEquiv (g := fun p ↦ F.obj ((X ⊗ Y).X p)) (Equiv.sigmaEquivProd X.ι Y.ι)
      (fun p ↦ (Monoidal.μIso F (X.X p.1) (Y.X p.2)).symm) ≪≫
    (F.liftToBiproductsObjIso (X ⊗ Y)).symm

@[reassoc]
private theorem tensorIso_hom_comp_π (X Y : Mat_ C) (p : X.ι × Y.ι) :
    (F.tensorIso X Y).hom ≫ F.liftToBiproductsπ (X ⊗ Y) p =
      (F.liftToBiproductsπ X p.1 ⊗ₘ F.liftToBiproductsπ Y p.2) ≫
        LaxMonoidal.μ F (X.X p.1) (Y.X p.2) := by
  obtain ⟨i, j⟩ := p
  have h : (biproduct.whiskerEquiv (g := fun p ↦ F.obj ((X ⊗ Y).X p)) (Equiv.sigmaEquivProd X.ι Y.ι)
      (fun p ↦ (Monoidal.μIso F (X.X p.1) (Y.X p.2)).symm)).hom ≫ biproduct.π _ (i, j) =
        biproduct.π _ (⟨i, j⟩ : Σ _ : X.ι, Y.ι) ≫ LaxMonoidal.μ F (X.X i) (Y.X j) :=
    whiskerEquiv_hom_comp_π _ _ (⟨i, j⟩ : Σ _ : X.ι, Y.ι)
  simp only [tensorIso, ← liftToBiproductsObjIso_hom_comp_π, Iso.trans_hom, Iso.symm_hom,
    Category.assoc, Iso.inv_hom_id_assoc]
  rw [h]
  simp [biproductBiproductIso, tensorHom_def, whisker_exchange_assoc]

/-! ### The monoidal structure -/

private theorem map_tensorHom_map_comp_tensorIso_hom {X X' Y Y' : Mat_ C} (f : X ⟶ X')
    (g : Y ⟶ Y') :
    (F.liftToBiproducts.map f ⊗ₘ F.liftToBiproducts.map g) ≫ (F.tensorIso X' Y').hom =
      (F.tensorIso X Y).hom ≫ F.liftToBiproducts.map (f ⊗ₘ g) := by
  refine liftToBiproducts_hom_ext fun q ↦ ?_
  rw [Category.assoc, Category.assoc, tensorIso_hom_comp_π, liftToBiproducts_map_comp_π,
    tensorHom_comp_tensorHom_assoc, liftToBiproducts_map_comp_π, liftToBiproducts_map_comp_π,
    Preadditive.comp_sum]
  calc _ = ∑ p : X.ι × Y.ι, ((F.liftToBiproductsπ X p.1 ≫ F.map (f p.1 q.1)) ⊗ₘ
        (F.liftToBiproductsπ Y p.2 ≫ F.map (g p.2 q.2))) ≫ LaxMonoidal.μ F _ _ := by
        rw [Fintype.sum_prod_type_right]
        simp only [sum_tensor, tensor_sum, Preadditive.sum_comp]
    _ = _ := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [tensorIso_hom_comp_π_assoc, ← tensorHom_comp_tensorHom, Category.assoc,
          LaxMonoidal.μ_natural]
        dsimp only [Mat_.tensorObj_X, Mat_.tensorHom_apply]

private theorem tensorIso_hom_associativity (X Y Z : Mat_ C) :
    (F.tensorIso X Y).hom ▷ F.liftToBiproducts.obj Z ≫ (F.tensorIso (X ⊗ Y) Z).hom ≫
        F.liftToBiproducts.map (α_ X Y Z).hom =
      (α_ _ _ _).hom ≫ F.liftToBiproducts.obj X ◁ (F.tensorIso Y Z).hom ≫
        (F.tensorIso X (Y ⊗ Z)).hom := by
  refine liftToBiproducts_hom_ext fun ⟨i, j, k⟩ ↦ ?_
  have h1 := F.tensorIso_hom_comp_π X Y (i, j)
  have h2 := F.tensorIso_hom_comp_π Y Z (j, k)
  have h3 := F.tensorIso_hom_comp_π (X ⊗ Y) Z ((i, j), k)
  have h4 := F.tensorIso_hom_comp_π X (Y ⊗ Z) (i, j, k)
  dsimp only at h1 h2 h3 h4
  simp only [Category.assoc]
  rw [map_associator_hom_comp_π, reassoc_of% h3, h4, whiskerRight_comp_tensorHom_assoc, h1,
    whiskerLeft_comp_tensorHom_assoc, h2, ← tensorHom_comp_whiskerRight_assoc,
    ← tensorHom_comp_whiskerLeft_assoc, ← associator_naturality_assoc]
  exact congrArg _ (LaxMonoidal.associativity F (X.X i) (Y.X j) (Z.X k))

private theorem tensorIso_hom_left_unitality (X : Mat_ C) :
    (λ_ (F.liftToBiproducts.obj X)).hom = F.unitIso.hom ▷ F.liftToBiproducts.obj X ≫
      (F.tensorIso (𝟙_ (Mat_ C)) X).hom ≫ F.liftToBiproducts.map (λ_ X).hom := by
  refine liftToBiproducts_hom_ext fun i ↦ ?_
  have h := F.tensorIso_hom_comp_π (𝟙_ (Mat_ C)) X (PUnit.unit, i)
  dsimp only at h
  simp only [Category.assoc]
  rw [map_leftUnitor_hom_comp_π, reassoc_of% h, whiskerRight_comp_tensorHom_assoc,
    unitIso_hom_comp_π, ← leftUnitor_naturality, LaxMonoidal.left_unitality F (X.X i),
    tensorHom_def'_assoc]
  dsimp only [Mat_.tensorUnit_X]

private theorem tensorIso_hom_right_unitality (X : Mat_ C) :
    (ρ_ (F.liftToBiproducts.obj X)).hom = F.liftToBiproducts.obj X ◁ F.unitIso.hom ≫
      (F.tensorIso X (𝟙_ (Mat_ C))).hom ≫ F.liftToBiproducts.map (ρ_ X).hom := by
  refine liftToBiproducts_hom_ext fun i ↦ ?_
  have h := F.tensorIso_hom_comp_π X (𝟙_ (Mat_ C)) (i, PUnit.unit)
  dsimp only at h
  simp only [Category.assoc]
  rw [map_rightUnitor_hom_comp_π, reassoc_of% h, whiskerLeft_comp_tensorHom_assoc,
    unitIso_hom_comp_π, ← rightUnitor_naturality, LaxMonoidal.right_unitality F (X.X i),
    tensorHom_def_assoc]
  dsimp only [Mat_.tensorUnit_X]

variable [MonoidalPreadditive C]

/-- **The extension of a strong monoidal additive functor to the matrix category is strong
monoidal**, for the Kronecker tensor product. -/
@[no_expose]
instance liftToBiproductsMonoidal : F.liftToBiproducts.Monoidal :=
  CoreMonoidal.toMonoidal
    { εIso := unitIso F
      μIso := tensorIso F
      μIso_hom_natural_left := fun f X' ↦ by
        have h := F.map_tensorHom_map_comp_tensorIso_hom f (𝟙 X')
        rwa [CategoryTheory.Functor.map_id, tensorHom_id, tensorHom_id] at h
      μIso_hom_natural_right := fun X' f ↦ by
        have h := F.map_tensorHom_map_comp_tensorIso_hom (𝟙 X') f
        rwa [CategoryTheory.Functor.map_id, id_tensorHom, id_tensorHom] at h
      associativity := tensorIso_hom_associativity F
      left_unitality := tensorIso_hom_left_unitality F
      right_unitality := tensorIso_hom_right_unitality F }

/-- The unit of the extension, followed by the only projection, is the unit of the functor. -/
@[reassoc (attr := simp)]
theorem liftToBiproducts_ε_comp_π :
    LaxMonoidal.ε F.liftToBiproducts ≫ F.liftToBiproductsπ (𝟙_ (Mat_ C)) PUnit.unit =
      LaxMonoidal.ε F :=
  F.unitIso_hom_comp_π

/-- The components of the tensorator of the extension are the tensorators of the functor. -/
@[reassoc (attr := simp)]
theorem liftToBiproducts_μ_comp_π (X Y : Mat_ C) (p : X.ι × Y.ι) :
    LaxMonoidal.μ F.liftToBiproducts X Y ≫ F.liftToBiproductsπ (X ⊗ Y) p =
      (F.liftToBiproductsπ X p.1 ⊗ₘ F.liftToBiproductsπ Y p.2) ≫
        LaxMonoidal.μ F (X.X p.1) (Y.X p.2) :=
  F.tensorIso_hom_comp_π X Y p

/-- The restriction of the extension to one-term families is the functor, as a monoidal functor. -/
instance : NatTrans.IsMonoidal F.embeddingLiftToBiproductsIso.hom where
  unit := by
    have h : (LaxMonoidal.ε F.liftToBiproducts ≫ F.liftToBiproducts.map (𝟙 (𝟙_ (Mat_ C)))) ≫
        F.liftToBiproductsπ (𝟙_ (Mat_ C)) PUnit.unit = LaxMonoidal.ε F := by simp
    rw [LaxMonoidal.comp_ε, Mat_.embedding_ε, embeddingLiftToBiproductsIso_hom_app_eq_π]
    -- `(Mat_.embedding C).obj (𝟙_ C)` is by definition `𝟙_ (Mat_ C)`.
    exact h
  tensor X Y := by
    have h : (LaxMonoidal.μ F.liftToBiproducts ((Mat_.embedding C).obj X)
        ((Mat_.embedding C).obj Y) ≫ F.liftToBiproducts.map (Mat_.embeddingTensorIso X Y).hom) ≫
          F.liftToBiproductsπ ((Mat_.embedding C).obj (X ⊗ Y)) PUnit.unit =
        (F.liftToBiproductsπ ((Mat_.embedding C).obj X) PUnit.unit ⊗ₘ
          F.liftToBiproductsπ ((Mat_.embedding C).obj Y) PUnit.unit) ≫ LaxMonoidal.μ F X Y := by
      rw [Category.assoc, map_embeddingTensorIso_hom_comp_π]
      exact F.liftToBiproducts_μ_comp_π ((Mat_.embedding C).obj X) ((Mat_.embedding C).obj Y)
        (PUnit.unit, PUnit.unit)
    rw [LaxMonoidal.comp_μ, Mat_.embedding_μ]
    simp only [embeddingLiftToBiproductsIso_hom_app_eq_π]
    -- The values of the composite functor are by definition those of the extension.
    exact h

end CategoryTheory.Functor
