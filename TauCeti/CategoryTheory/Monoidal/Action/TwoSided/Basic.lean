/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Linear.DeligneProduct.Basic
public import TauCeti.CategoryTheory.Monoidal.Opposite.Linear
public import TauCeti.CategoryTheory.Linear.FunctorCategory
public import Mathlib.CategoryTheory.Functor.Trifunctor
import Mathlib.CategoryTheory.Limits.FunctorCategory.Finite

/-!
# Two-sided tensoring through the Deligne product

The bifunctor sending `(X, Y)` to `Z ↦ X ⊗ (Z ⊗ unmop Y)` is scalar-linear in
both variables. It therefore extends to an additive scalar-linear functor from
`DeligneProduct k C Cᴹᵒᵖ` to endofunctors of `C`.

For finite split semisimple categories this is the underlying functor of the canonical
Deligne-product action used to define the canonical algebra. Its comparison maps and
coherence laws are developed in the other `TwoSided` modules.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15],
  Definition 2.1.5, Example 7.4.2, and Example 7.9.14.
-/

public section

open CategoryTheory MonoidalCategory MonoidalOpposite Limits

namespace TauCeti.DeligneProduct

universe w v u

section Bifunctor

variable (k : Type w) [Semiring k] (C : Type u) [Category.{v} C]
  [Preadditive C] [CategoryTheory.Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C]

/-- Tensoring on both sides, with the second factor in the monoidal opposite. -/
def twoSidedTensorBifunctor : C ⥤ Cᴹᵒᵖ ⥤ C ⥤ C :=
  bifunctorComp₂₃ (curriedTensor C) (unmopFunctor C ⋙ (curriedTensor C).flip)

omit [Preadditive C] [MonoidalPreadditive C] in
/-- The pure two-sided functor is tensoring first on the right, then on the left. -/
theorem twoSidedTensorBifunctor_obj_obj (X : C) (Y : Cᴹᵒᵖ) :
    ((twoSidedTensorBifunctor C).obj X).obj Y =
      tensorRight (unmop Y) ⋙ tensorLeft X := by
  exact (Eq.refl _).symm

omit [Preadditive C] [MonoidalPreadditive C] in
/-- The object formula for pure two-sided tensoring. -/
@[simp]
theorem twoSidedTensorBifunctor_obj_obj_obj (X : C) (Y : Cᴹᵒᵖ) (Z : C) :
    (((twoSidedTensorBifunctor C).obj X).obj Y).obj Z = X ⊗ (Z ⊗ unmop Y) := by
  exact congrArg (fun F : C ⥤ C ↦ F.obj Z) (twoSidedTensorBifunctor_obj_obj C X Y)

omit [Preadditive C] [MonoidalPreadditive C] in
/-- A morphism of the acted-on category is whiskered on both sides, with the object
comparisons identifying its source and target. -/
@[simp]
theorem twoSidedTensorBifunctor_obj_obj_map (X : C) (Y : Cᴹᵒᵖ)
    {Z Z' : C} (h : Z ⟶ Z') :
    (((twoSidedTensorBifunctor C).obj X).obj Y).map h =
      eqToHom (twoSidedTensorBifunctor_obj_obj_obj C X Y Z) ≫
        X ◁ (h ▷ unmop Y) ≫ eqToHom (twoSidedTensorBifunctor_obj_obj_obj C X Y Z').symm := by
  -- The defining carrier comparisons are identities.
  change X ◁ (h ▷ unmop Y) = 𝟙 _ ≫ X ◁ (h ▷ unmop Y) ≫ 𝟙 _
  simp only [Category.id_comp, Category.comp_id]

instance (X : C) (Y : Cᴹᵒᵖ) : (((twoSidedTensorBifunctor C).obj X).obj Y).Additive := by
  rw [twoSidedTensorBifunctor_obj_obj]
  infer_instance

instance (X : C) (Y : Cᴹᵒᵖ) : (((twoSidedTensorBifunctor C).obj X).obj Y).Linear k := by
  rw [twoSidedTensorBifunctor_obj_obj]
  infer_instance

omit [Preadditive C] [MonoidalPreadditive C] in
/-- The first-variable map is right whiskering, with the object comparisons identifying
its source and target. -/
@[simp]
theorem twoSidedTensorBifunctor_map_app_app {X X' : C} (f : X ⟶ X')
    (Y : Cᴹᵒᵖ) (Z : C) :
    (((twoSidedTensorBifunctor C).map f).app Y).app Z =
      eqToHom (twoSidedTensorBifunctor_obj_obj_obj C X Y Z) ≫
        f ▷ (Z ⊗ unmop Y) ≫ eqToHom (twoSidedTensorBifunctor_obj_obj_obj C X' Y Z).symm := by
  -- The defining carrier comparisons are identities.
  change f ▷ (Z ⊗ unmop Y) = 𝟙 _ ≫ f ▷ (Z ⊗ unmop Y) ≫ 𝟙 _
  simp only [Category.id_comp, Category.comp_id]

omit [Preadditive C] [MonoidalPreadditive C] in
/-- The second-variable map is left whiskering, with the object comparisons identifying
its source and target. -/
@[simp]
theorem twoSidedTensorBifunctor_obj_map_app (X : C) {Y Y' : Cᴹᵒᵖ} (g : Y ⟶ Y') (Z : C) :
    (((twoSidedTensorBifunctor C).obj X).map g).app Z =
      eqToHom (twoSidedTensorBifunctor_obj_obj_obj C X Y Z) ≫
        X ◁ (Z ◁ g.unmop) ≫ eqToHom (twoSidedTensorBifunctor_obj_obj_obj C X Y' Z).symm := by
  -- The defining carrier comparisons are identities.
  change X ◁ (Z ◁ g.unmop) = 𝟙 _ ≫ X ◁ (Z ◁ g.unmop) ≫ 𝟙 _
  simp only [Category.id_comp, Category.comp_id]

instance (X : C) : ((twoSidedTensorBifunctor C).obj X).Additive where
  map_add := by
    intro Y Y' f g
    apply NatTrans.ext
    funext Z
    simp only [NatTrans.app_add, twoSidedTensorBifunctor_obj_map_app,
      unmop_add, MonoidalPreadditive.whiskerLeft_add, Preadditive.comp_add,
      Preadditive.add_comp]

instance (X : C) : ((twoSidedTensorBifunctor C).obj X).Linear k where
  map_smul := by
    intro Y Y' f a
    apply NatTrans.ext
    funext Z
    -- Evaluate the curried component in C, where unmop and whiskering preserve scalars.
    change X ◁ (Z ◁ (a • f).unmop) = a • X ◁ (Z ◁ f.unmop)
    rw [unmop_smul, MonoidalLinear.whiskerLeft_smul, MonoidalLinear.whiskerLeft_smul]

instance : (twoSidedTensorBifunctor C).Additive where
  map_add := by
    intro X X' f g
    apply NatTrans.ext
    funext Y
    apply NatTrans.ext
    funext Z
    simp only [NatTrans.app_add, twoSidedTensorBifunctor_map_app_app,
      MonoidalPreadditive.add_whiskerRight, Preadditive.comp_add, Preadditive.add_comp]

instance : (twoSidedTensorBifunctor C).Linear k where
  map_smul := by
    intro X X' f a
    apply NatTrans.ext
    funext Y
    apply NatTrans.ext
    funext Z
    -- The outer curried component is whiskering a scalar multiple on the right.
    change (a • f) ▷ (Z ⊗ unmop Y) = a • f ▷ (Z ⊗ unmop Y)
    exact MonoidalLinear.smul_whiskerRight _ _ _

end Bifunctor

variable (k : Type w) [CommSemiring k] (C : Type u) [Category.{u} C]
  [Preadditive C] [CategoryTheory.Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [HasFiniteBiproducts C]

local instance : HasFiniteBiproducts (C ⥤ C) :=
  HasFiniteBiproducts.of_hasFiniteProducts

/-- The scalar-linear extension of two-sided tensoring to the Deligne product. -/
noncomputable def twoSidedTensorFunctor : DeligneProduct k C Cᴹᵒᵖ ⥤ C ⥤ C :=
  lift k (twoSidedTensorBifunctor C)

/-- The extension sends a finite family to the biproduct of its pure two-sided functors. -/
@[simp]
theorem twoSidedTensorFunctor_obj (M : DeligneProduct k C Cᴹᵒᵖ) :
    (twoSidedTensorFunctor k C).obj M =
      ⨁ fun i ↦ ((twoSidedTensorBifunctor C).obj (M.X i).fst).obj (M.X i).snd := by
  exact (Eq.refl _).symm

/-- The extension sends a matrix to the matrix of its pure tensor images, with the
object comparisons identifying the chosen biproducts. -/
@[simp]
theorem twoSidedTensorFunctor_map {M N : DeligneProduct k C Cᴹᵒᵖ} (f : M ⟶ N) :
    (twoSidedTensorFunctor k C).map f =
      eqToHom (twoSidedTensorFunctor_obj k C M) ≫
        biproduct.matrix (fun i j ↦
          (LinearTensor.lift k (twoSidedTensorBifunctor C)).map (f i j)) ≫
            eqToHom (twoSidedTensorFunctor_obj k C N).symm := by
  -- In the defining module both object comparisons identify the same chosen biproduct.
  change biproduct.matrix _ = 𝟙 _ ≫ biproduct.matrix _ ≫ 𝟙 _
  simp only [Category.id_comp, Category.comp_id]

instance : (twoSidedTensorFunctor k C).Additive := by
  dsimp [twoSidedTensorFunctor]
  infer_instance

instance : (twoSidedTensorFunctor k C).Linear k := by
  dsimp [twoSidedTensorFunctor]
  infer_instance

/-- Every finite-family two-sided endofunctor is additive in the acted-on object. -/
instance (M : DeligneProduct k C Cᴹᵒᵖ) :
    ((twoSidedTensorFunctor k C).obj M).Additive := by
  rw [twoSidedTensorFunctor_obj]
  infer_instance

/-- Every finite-family two-sided endofunctor is scalar-linear in the acted-on object. -/
instance (M : DeligneProduct k C Cᴹᵒᵖ) :
    ((twoSidedTensorFunctor k C).obj M).Linear k := by
  rw [twoSidedTensorFunctor_obj]
  exact Limits.biproductFunctor_linear k _

/-- On a pair, the Deligne extension agrees with tensoring on the two sides. -/
noncomputable def twoSidedTensorPairIso (X : C) (Y : Cᴹᵒᵖ) :
    (twoSidedTensorFunctor k C).obj ((bifunctor k C Cᴹᵒᵖ).obj X |>.obj Y) ≅
      tensorRight (unmop Y) ⋙ tensorLeft X :=
  ((bifunctorCompLiftIso k (twoSidedTensorBifunctor C)).app X).app Y

/-- The pair comparison projects from the one-term biproduct. -/
theorem twoSidedTensorPairIso_hom (X : C) (Y : Cᴹᵒᵖ) :
    (twoSidedTensorPairIso k C X Y).hom =
      eqToHom (twoSidedTensorFunctor_obj k C (((bifunctor k C Cᴹᵒᵖ).obj X).obj Y)) ≫
        biproduct.desc (fun _ : PUnit ↦ eqToHom (twoSidedTensorBifunctor_obj_obj C X Y)) := by
  -- The object comparison is the identity at the defining biproduct carrier.
  change ((bifunctorCompLiftIso k (twoSidedTensorBifunctor C)).hom.app X).app Y =
    𝟙 _ ≫ biproduct.desc _
  rw [Category.id_comp]
  exact bifunctorCompLiftIso_hom_app_app (k := k) (twoSidedTensorBifunctor C) X Y

/-- The inverse pair comparison includes the unique summand. -/
theorem twoSidedTensorPairIso_inv (X : C) (Y : Cᴹᵒᵖ) :
    (twoSidedTensorPairIso k C X Y).inv =
      biproduct.lift (fun _ : PUnit ↦ eqToHom (twoSidedTensorBifunctor_obj_obj C X Y).symm) ≫
        eqToHom (twoSidedTensorFunctor_obj k C (((bifunctor k C Cᴹᵒᵖ).obj X).obj Y)).symm := by
  -- The object comparison is the identity at the defining biproduct carrier.
  change ((bifunctorCompLiftIso k (twoSidedTensorBifunctor C)).inv.app X).app Y =
    biproduct.lift _ ≫ 𝟙 _
  rw [Category.comp_id]
  exact bifunctorCompLiftIso_inv_app_app (k := k) (twoSidedTensorBifunctor C) X Y

/-- The pair comparison on an acted-on object is its biproduct projection. -/
@[simp]
theorem twoSidedTensorPairIso_hom_app (X : C) (Y : Cᴹᵒᵖ) (Z : C) :
    (twoSidedTensorPairIso k C X Y).hom.app Z =
      (eqToHom (twoSidedTensorFunctor_obj k C (((bifunctor k C Cᴹᵒᵖ).obj X).obj Y))).app Z ≫
        (biproduct.desc (fun _ : PUnit ↦
          eqToHom (twoSidedTensorBifunctor_obj_obj C X Y))).app Z := by
  -- Evaluate the public natural-transformation formula through its semireducible carriers.
  erw [twoSidedTensorPairIso_hom, NatTrans.comp_app]
  exact (Eq.refl _).symm

/-- The inverse pair comparison on an acted-on object is its biproduct inclusion. -/
@[simp]
theorem twoSidedTensorPairIso_inv_app (X : C) (Y : Cᴹᵒᵖ) (Z : C) :
    (twoSidedTensorPairIso k C X Y).inv.app Z =
      (biproduct.lift (fun _ : PUnit ↦
        eqToHom (twoSidedTensorBifunctor_obj_obj C X Y).symm)).app Z ≫
          (eqToHom (twoSidedTensorFunctor_obj k C
            (((bifunctor k C Cᴹᵒᵖ).obj X).obj Y)).symm).app Z := by
  -- Evaluate the inverse natural-transformation formula through its semireducible carriers.
  erw [twoSidedTensorPairIso_inv, NatTrans.comp_app]
  exact (Eq.refl _).symm

/-- Every object is obtained by applying a pure two-sided tensor functor to the tensor unit. -/
noncomputable def twoSidedTensorUnitGeneratorIso (Z : C) :
    ((twoSidedTensorFunctor k C).obj
      ((bifunctor k C Cᴹᵒᵖ).obj Z |>.obj (mop (𝟙_ C)))).obj (𝟙_ C) ≅ Z :=
  (twoSidedTensorPairIso k C Z (mop (𝟙_ C))).app (𝟙_ C) ≪≫
    (Iso.refl Z ⊗ᵢ (λ_ (𝟙_ C))) ≪≫ ρ_ Z

/-- The generator comparison is the pair comparison followed by the two unitors. -/
@[simp]
theorem twoSidedTensorUnitGeneratorIso_hom (Z : C) :
    (twoSidedTensorUnitGeneratorIso k C Z).hom =
      (twoSidedTensorPairIso k C Z (mop (𝟙_ C))).hom.app (𝟙_ C) ≫
        Z ◁ (λ_ (𝟙_ C)).hom ≫ (ρ_ Z).hom := by
  simp only [twoSidedTensorUnitGeneratorIso, Iso.trans_hom, Iso.app_hom,
    tensorIso_hom, Iso.refl_hom, tensorHom_def, id_whiskerRight,
    Category.id_comp]

/-- The inverse generator comparison reverses the unitors and the pair comparison. -/
@[simp]
theorem twoSidedTensorUnitGeneratorIso_inv (Z : C) :
    (twoSidedTensorUnitGeneratorIso k C Z).inv =
      (ρ_ Z).inv ≫ Z ◁ (λ_ (𝟙_ C)).inv ≫
        (twoSidedTensorPairIso k C Z (mop (𝟙_ C))).inv.app (𝟙_ C) := by
  simp only [twoSidedTensorUnitGeneratorIso, Iso.trans_inv, Iso.app_inv,
    tensorIso_inv, Iso.refl_inv, tensorHom_def, id_whiskerRight,
    Category.id_comp, Category.assoc]

/-- The tensor unit generates by quotients under the underlying Deligne tensor functor. -/
theorem twoSidedTensor_quotient_generator :
    ∀ Z : C, ∃ B : DeligneProduct k C Cᴹᵒᵖ,
      ∃ p : ((twoSidedTensorFunctor k C).obj B).obj (𝟙_ C) ⟶ Z, Epi p := by
  intro Z
  exact ⟨((bifunctor k C Cᴹᵒᵖ).obj Z).obj (mop (𝟙_ C)),
    (twoSidedTensorUnitGeneratorIso k C Z).hom, inferInstance⟩

end TauCeti.DeligneProduct
