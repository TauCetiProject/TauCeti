/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu (jcguu95@gmail.com)
-/
module
/- AI assistance: aided by Muse Spark, Codex, Claude -/
public import Mathlib.CategoryTheory.Monoidal.Bimod
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.Algebra.Module.Submodule.Defs

/-! # Native additive and scalar structures on internal bimodules

Both outer equivariance equations define an additive subgroup and scalar submodule of
ambient carrier morphisms. Only tensoring on the left by A.X and on the right
by B.X is required to preserve addition and scalars. The native Bimod category
and Hom structure are retained.
-/
public section
noncomputable section
open CategoryTheory MonoidalCategory Limits
namespace Bimod
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] {A B : Mon C}
  [(tensorLeft A.X).Additive] [(tensorRight B.X).Additive]

/-- Actual carrier morphisms equivariant for both outer actions form an additive subgroup. -/
@[expose] def homAddSubgroup (M N : Bimod A B) : AddSubgroup (M.X ⟶ N.X) where
  carrier := {f | M.actLeft ≫ f = A.X ◁ f ≫ N.actLeft ∧
    M.actRight ≫ f = f ▷ B.X ≫ N.actRight}
  zero_mem' := by
    constructor
    · change M.actLeft ≫ 0 = (tensorLeft A.X).map 0 ≫ N.actLeft
      simp only [comp_zero, Functor.map_zero, zero_comp]
    · change M.actRight ≫ 0 = (tensorRight B.X).map 0 ≫ N.actRight
      simp only [comp_zero, Functor.map_zero, zero_comp]
  add_mem' {f g} hf hg := by
    change (_ ∧ _) at hf hg ⊢
    constructor
    · simp only [Preadditive.comp_add, show A.X ◁ (f + g) = A.X ◁ f + A.X ◁ g from
          (tensorLeft A.X).map_add,
        Preadditive.add_comp, hf.1, hg.1]
    · simp only [Preadditive.comp_add, show (f + g) ▷ B.X = f ▷ B.X + g ▷ B.X from
          (tensorRight B.X).map_add,
        Preadditive.add_comp, hf.2, hg.2]
  neg_mem' {f} hf := by
    change (_ ∧ _) at hf ⊢
    constructor
    · rw [Preadditive.comp_neg,
        show A.X ◁ (-f) = -(A.X ◁ f) from (MonoidalCategory.tensorLeft A.X).map_neg,
        Preadditive.neg_comp, hf.1]
    · rw [Preadditive.comp_neg,
        show (-f) ▷ B.X = -(f ▷ B.X) from (MonoidalCategory.tensorRight B.X).map_neg,
        Preadditive.neg_comp, hf.2]

/-- Native bimodule morphisms are exactly the doubly equivariant carrier subgroup. -/
@[expose] def homAddSubgroupEquiv (M N : Bimod A B) : (M ⟶ N) ≃ homAddSubgroup M N where
  toFun f := ⟨f.hom, f.left_act_hom, f.right_act_hom⟩
  invFun f := ⟨f.val, f.property.1, f.property.2⟩
  left_inv _f := hom_ext _ _ rfl
  right_inv _f := Subtype.ext rfl

/-- Additive enrichment on the existing native bimodule category. -/
instance preadditive : Preadditive (Bimod A B) where
  homGroup M N := (homAddSubgroupEquiv M N).addCommGroup
  add_comp _ _ _ f g h := by
    apply hom_ext
    exact Preadditive.add_comp _ _ _ f.hom g.hom h.hom
  comp_add _ _ _ f g h := by
    apply hom_ext
    exact Preadditive.comp_add _ _ _ f.hom g.hom h.hom

/-- Native bimodule addition is addition of actual carrier morphisms. -/
@[simp] theorem add_hom {M N : Bimod A B} (f g : M ⟶ N) :
    (f + g).hom = f.hom + g.hom := rfl

/-- Native bimodule zero is the actual carrier zero. -/
@[simp] theorem zero_hom (M N : Bimod A B) : (0 : M ⟶ N).hom = 0 := rfl

/-- The existing bimodule forgetful functor preserves addition. -/
instance forget_additive : (forget (A := A) (B := B)).Additive where
  map_add := by intros; rfl

variable {R : Type*} [Semiring R] [Linear R C]
  [(tensorLeft A.X).Linear R] [(tensorRight B.X).Linear R]

/-- Actual doubly equivariant carrier morphisms form a scalar submodule. -/
@[expose] def homSubmodule (M N : Bimod A B) : Submodule R (M.X ⟶ N.X) where
  toAddSubmonoid := (homAddSubgroup M N).toAddSubmonoid
  smul_mem' r f hf := by
    change (_ ∧ _) at hf ⊢
    constructor
    · rw [Linear.comp_smul, show A.X ◁ (r • f) = r • (A.X ◁ f) from
        (tensorLeft A.X).map_smul r f, Linear.smul_comp, hf.1]
    · rw [Linear.comp_smul, show (r • f) ▷ B.X = r • (f ▷ B.X) from
        (tensorRight B.X).map_smul r f, Linear.smul_comp, hf.2]

/-- The additive native hom bijection into its actual scalar submodule. -/
@[expose] def homSubmoduleAddEquiv (M N : Bimod A B) :
    (M ⟶ N) ≃+ homSubmodule (R := R) M N where
  toEquiv := homAddSubgroupEquiv M N
  map_add' _ _ := rfl

/-- Scalar enrichment on the existing native bimodule category. -/
instance linear : Linear R (Bimod A B) where
  homModule M N := (homSubmoduleAddEquiv (R := R) M N).module R
  smul_comp _ _ _ r f g := by
    apply hom_ext
    exact Linear.smul_comp _ _ _ r f.hom g.hom
  comp_smul _ _ _ f r g := by
    apply hom_ext
    exact Linear.comp_smul _ _ _ f.hom r g.hom

/-- Native bimodule scalars act on the actual carrier morphisms. -/
@[simp] theorem smul_hom {M N : Bimod A B} (r : R) (f : M ⟶ N) :
    (r • f).hom = r • f.hom := rfl

/-- The existing bimodule forgetful functor preserves scalars. -/
instance forget_linear : (forget (A := A) (B := B)).Linear R where
  map_smul := by intros; rfl

end Bimod
