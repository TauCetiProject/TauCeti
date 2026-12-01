/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplexCategory.Augmented.Monoidal
public import TauCeti.AlgebraicTopology.SimplexCategory.Augmented

/-!
# Ordinal sums with a nonempty factor

Ordinal sum is nonempty whenever either factor is nonempty. Restrict Robin Carlier's
monoidal structure on `AugmentedSimplexCategory` to obtain functors with codomain
`SimplexCategory`. The comparison with the augmented tensor product characterizes
their maps, including maps out of the empty ordinal. The object and functor
definitions compute so that vertex formulas have literal finite ordinals as their
domains and codomains; their map formulas are also exported explicitly.
-/

public section

open CategoryTheory MonoidalCategory Simplicial AugmentedSimplexCategory
open scoped CategoryTheory.Prod

namespace SimplexCategory

/-- On the first vertex block, ordinal sum applies the first map. -/
@[simp]
lemma tensorHomOf_apply_castAdd {X Y A B : SimplexCategory} (f : X ⟶ Y) (g : A ⟶ B)
    (i : Fin (X.len + 1)) :
    (tensorHomOf f g).toOrderHom
        ((i.castAdd (A.len + 1)).cast (Nat.succ_add X.len (A.len + 1))) =
      ((f.toOrderHom i).castAdd (B.len + 1)).cast (Nat.succ_add Y.len (B.len + 1)) := by
  ext
  simp [tensorHomOf, Fin.addCases]

/-- On the second vertex block, ordinal sum applies the second map. -/
@[simp]
lemma tensorHomOf_apply_natAdd {X Y A B : SimplexCategory} (f : X ⟶ Y) (g : A ⟶ B)
    (i : Fin (A.len + 1)) :
    (tensorHomOf f g).toOrderHom
        ((i.natAdd (X.len + 1)).cast (Nat.succ_add X.len (A.len + 1))) =
      ((g.toOrderHom i).natAdd (Y.len + 1)).cast (Nat.succ_add Y.len (B.len + 1)) := by
  ext
  simp [tensorHomOf, Fin.addCases]

/-- The ordinal sum of a nonempty ordinal and a possibly empty ordinal. -/
@[expose]
def ordinalSumRightObj (X : SimplexCategory) : AugmentedSimplexCategory → SimplexCategory
  | .star => X
  | .of Y => tensorObjOf X Y

/-- Including a right ordinal sum recovers the augmented tensor product. -/
lemma of_ordinalSumRightObj (X : SimplexCategory) (Y : AugmentedSimplexCategory) :
    WithInitial.incl.obj (ordinalSumRightObj X Y) = WithInitial.incl.obj X ⊗ Y := by
  cases Y <;> rfl

/-- Ordinal sum, with a nonempty left factor and a possibly empty right factor. -/
@[expose]
noncomputable def ordinalSumRight :
    SimplexCategory × AugmentedSimplexCategory ⥤ SimplexCategory where
  obj X := ordinalSumRightObj X.1 X.2
  map {X Y} f := WithInitial.incl.preimage (eqToHom (of_ordinalSumRightObj X.1 X.2) ≫
    (WithInitial.incl.map f.1 ⊗ₘ f.2) ≫ eqToHom (of_ordinalSumRightObj Y.1 Y.2).symm)
  map_id X := by
    -- Compute the nonempty boundary when applying the inclusion equations.
    apply WithInitial.incl.map_injective
    erw [Functor.map_preimage, MonoidalCategory.id_tensorHom_id]
    simp only [Category.id_comp, eqToHom_trans, eqToHom_refl]
    rfl
  map_comp f g := by
    apply WithInitial.incl.map_injective
    erw [Functor.map_preimage]
    conv_rhs => erw [Functor.map_comp]
    erw [Functor.map_preimage, Functor.map_preimage]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    erw [Functor.map_comp, ← MonoidalCategory.tensorHom_comp_tensorHom]
    simp only [Category.assoc]

@[simp]
lemma ordinalSumRight_obj (X : SimplexCategory) (Y : AugmentedSimplexCategory) :
    ordinalSumRight.obj (X, Y) = ordinalSumRightObj X Y := (rfl)

@[simp]
lemma ordinalSumRightObj_star (X : SimplexCategory) : ordinalSumRightObj X .star = X := (rfl)

@[simp]
lemma ordinalSumRightObj_of (X Y : SimplexCategory) :
    ordinalSumRightObj X (.of Y) = tensorObjOf X Y := (rfl)

/-- Including ordinal sum on maps gives the augmented tensor map, after the
specified boundary identifications. -/
lemma inclusion_map_ordinalSumRight {X Y : SimplexCategory}
    {A B : AugmentedSimplexCategory} (f : X ⟶ Y) (g : A ⟶ B) :
    WithInitial.incl.map (ordinalSumRight.map (f ×ₘ g)) =
      eqToHom (of_ordinalSumRightObj X A) ≫ (WithInitial.incl.map f ⊗ₘ g) ≫
        eqToHom (of_ordinalSumRightObj Y B).symm :=
  Functor.map_preimage _ _

@[simp]
lemma ordinalSumRight_map_star {X Y : SimplexCategory} (f : X ⟶ Y) :
    ordinalSumRight.map (f ×ₘ 𝟙 (.star : AugmentedSimplexCategory)) = f := by
  apply WithInitial.incl.map_injective
  erw [Functor.map_preimage]
  erw [eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

@[simp]
lemma ordinalSumRight_map_of {X Y A B : SimplexCategory} (f : X ⟶ Y) (g : A ⟶ B) :
    ordinalSumRight.map (f ×ₘ WithInitial.incl.map g) = tensorHomOf f g := by
  apply WithInitial.incl.map_injective
  erw [Functor.map_preimage]
  rfl

/-- The ordinal sum of a possibly empty ordinal and a nonempty ordinal. -/
@[expose]
def ordinalSumLeftObj (Y : SimplexCategory) : AugmentedSimplexCategory → SimplexCategory
  | .star => Y
  | .of X => tensorObjOf X Y

/-- Including a left ordinal sum recovers the augmented tensor product. -/
lemma of_ordinalSumLeftObj (Y : SimplexCategory) (X : AugmentedSimplexCategory) :
    WithInitial.incl.obj (ordinalSumLeftObj Y X) = X ⊗ WithInitial.incl.obj Y := by
  cases X <;> rfl

/-- Ordinal sum, with a possibly empty left factor and a nonempty right factor. -/
@[expose]
noncomputable def ordinalSumLeft :
    AugmentedSimplexCategory × SimplexCategory ⥤ SimplexCategory where
  obj X := ordinalSumLeftObj X.2 X.1
  map {X Y} f := WithInitial.incl.preimage (eqToHom (of_ordinalSumLeftObj X.2 X.1) ≫
    (f.1 ⊗ₘ WithInitial.incl.map f.2) ≫ eqToHom (of_ordinalSumLeftObj Y.2 Y.1).symm)
  map_id X := by
    -- Compute the nonempty boundary when applying the inclusion equations.
    apply WithInitial.incl.map_injective
    erw [Functor.map_preimage, MonoidalCategory.id_tensorHom_id]
    simp only [Category.id_comp, eqToHom_trans, eqToHom_refl]
    rfl
  map_comp f g := by
    apply WithInitial.incl.map_injective
    erw [Functor.map_preimage]
    conv_rhs => erw [Functor.map_comp]
    erw [Functor.map_preimage, Functor.map_preimage]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    erw [Functor.map_comp, ← MonoidalCategory.tensorHom_comp_tensorHom]
    simp only [Category.assoc]

@[simp]
lemma ordinalSumLeft_obj (Y : SimplexCategory) (X : AugmentedSimplexCategory) :
    ordinalSumLeft.obj (X, Y) = ordinalSumLeftObj Y X := (rfl)

@[simp]
lemma ordinalSumLeftObj_star (Y : SimplexCategory) : ordinalSumLeftObj Y .star = Y := (rfl)

@[simp]
lemma ordinalSumLeftObj_of (X Y : SimplexCategory) :
    ordinalSumLeftObj Y (.of X) = tensorObjOf X Y := (rfl)

/-- Including ordinal sum on maps gives the augmented tensor map, after the
specified boundary identifications. -/
lemma inclusion_map_ordinalSumLeft {X Y : SimplexCategory}
    {A B : AugmentedSimplexCategory} (g : X ⟶ Y) (f : A ⟶ B) :
    WithInitial.incl.map (ordinalSumLeft.map (f ×ₘ g)) =
      eqToHom (of_ordinalSumLeftObj X A) ≫ (f ⊗ₘ WithInitial.incl.map g) ≫
        eqToHom (of_ordinalSumLeftObj Y B).symm :=
  Functor.map_preimage _ _

@[simp]
lemma ordinalSumLeft_map_star {X Y : SimplexCategory} (f : X ⟶ Y) :
    ordinalSumLeft.map (𝟙 (.star : AugmentedSimplexCategory) ×ₘ f) = f := by
  apply WithInitial.incl.map_injective
  erw [Functor.map_preimage]
  erw [eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

@[simp]
lemma ordinalSumLeft_map_of {X Y A B : SimplexCategory} (f : X ⟶ Y) (g : A ⟶ B) :
    ordinalSumLeft.map (WithInitial.incl.map f ×ₘ g) = tensorHomOf f g := by
  apply WithInitial.incl.map_injective
  erw [Functor.map_preimage]
  rfl

/-- A map from an empty right factor includes the left summand. -/
@[simp]
lemma ordinalSumRight_map_fromStar {X Y : SimplexCategory} (f : X ⟶ Y)
    (B : SimplexCategory) :
    ordinalSumRight.map (f ×ₘ WithInitial.starInitial.to (.of B)) = f ≫ inl' Y B := by
  apply WithInitial.incl.map_injective
  erw [Functor.map_preimage]
  erw [eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

/-- A map from an empty left factor includes the right summand. -/
@[simp]
lemma ordinalSumLeft_map_fromStar {X Y : SimplexCategory} (f : X ⟶ Y)
    (B : SimplexCategory) :
    ordinalSumLeft.map (WithInitial.starInitial.to (.of B) ×ₘ f) = f ≫ inr' B Y := by
  apply WithInitial.incl.map_injective
  erw [Functor.map_preimage]
  erw [eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

/-- Ordinal sum with a right factor of cardinality `n` adds `n` vertices. -/
@[simp]
lemma len_ordinalSumRightObj (X : SimplexCategory) (Y : AugmentedSimplexCategory) :
    (ordinalSumRightObj X Y).len = X.len + Y.card := by
  cases Y <;> simp [ordinalSumRightObj, tensorObjOf, Nat.add_assoc]

/-- Ordinal sum with a left factor of cardinality `n` adds `n` vertices. -/
@[simp]
lemma len_ordinalSumLeftObj (Y : SimplexCategory) (X : AugmentedSimplexCategory) :
    (ordinalSumLeftObj Y X).len = X.card + Y.len := by
  cases X <;> simp [ordinalSumLeftObj, tensorObjOf, Nat.add_right_comm]

end SimplexCategory

namespace AugmentedSimplexCategory

/-- The cardinality of an ordinal sum is the sum of the cardinalities, including
when a factor is empty. -/
@[simp]
lemma card_tensorObj (A B : AugmentedSimplexCategory) : (A ⊗ B).card = A.card + B.card := by
  cases A <;> cases B <;> simp [MonoidalCategoryStruct.tensorObj, tensorObj, tensorObjOf,
    Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

end AugmentedSimplexCategory

namespace SimplexCategory

/-- Reassociation of an ordinal sum with a nonempty first factor. -/
lemma ordinalSumRightObj_assoc (X : SimplexCategory) (A B : AugmentedSimplexCategory) :
    ordinalSumRightObj (ordinalSumRightObj X A) B = ordinalSumRightObj X (A ⊗ B) := by
  ext
  simp [Nat.add_assoc]

/-- Reassociation of an ordinal sum with a nonempty last factor. -/
lemma ordinalSumLeftObj_assoc (X : SimplexCategory) (A B : AugmentedSimplexCategory) :
    ordinalSumLeftObj (ordinalSumLeftObj X B) A = ordinalSumLeftObj X (A ⊗ B) := by
  ext
  simp [Nat.add_assoc]

end SimplexCategory
