/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu (jcguu95@gmail.com)
-/
module
/- AI assistance: aided by Muse Spark, Codex, Claude -/
public import Mathlib.CategoryTheory.Monoidal.Bimod
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Algebra.Module.Submodule.EqLocus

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
def homAddSubgroup (M N : Bimod A B) : AddSubgroup (M.X ⟶ N.X) :=
  (AddMonoidHom.eqLocus (Preadditive.leftComp N.X M.actLeft)
    ((Preadditive.rightComp (A.X ⊗ M.X) N.actLeft).comp
      (tensorLeft A.X).mapAddHom)) ⊓
  (AddMonoidHom.eqLocus (Preadditive.leftComp N.X M.actRight)
    ((Preadditive.rightComp (M.X ⊗ B.X) N.actRight).comp
      (tensorRight B.X).mapAddHom))

/-- Membership means equivariance for both outer actions. -/
@[simp] theorem mem_homAddSubgroup {M N : Bimod A B} (g : M.X ⟶ N.X) :
    g ∈ homAddSubgroup M N ↔
      M.actLeft ≫ g = (A.X ◁ g) ≫ N.actLeft ∧
        M.actRight ≫ g = (g ▷ B.X) ≫ N.actRight := by rfl

/-- A native bimodule morphism belongs to the equivariant carrier subgroup. -/
theorem Hom.hom_mem_homAddSubgroup {M N : Bimod A B} (f : M ⟶ N) :
    f.hom ∈ homAddSubgroup M N := (mem_homAddSubgroup f.hom).mpr
  ⟨f.left_act_hom, f.right_act_hom⟩

/-- Native bimodule morphisms are exactly the doubly equivariant carrier subgroup. -/
def homAddSubgroupEquiv (M N : Bimod A B) : (M ⟶ N) ≃ homAddSubgroup M N where
  toFun f := ⟨f.hom, f.left_act_hom, f.right_act_hom⟩
  invFun f := ⟨f.val, f.property.1, f.property.2⟩
  left_inv _f := hom_ext _ _ rfl
  right_inv _f := Subtype.ext rfl

/-- The hom bijection retains the actual carrier morphism. -/
@[simp] theorem homAddSubgroupEquiv_apply {M N : Bimod A B} (f : M ⟶ N) :
    (homAddSubgroupEquiv M N f).val = f.hom := by rfl

/-- The inverse hom bijection retains the equivariant carrier morphism. -/
@[simp] theorem homAddSubgroupEquiv_symm_apply_hom {M N : Bimod A B}
    (f : homAddSubgroup M N) : ((homAddSubgroupEquiv M N).symm f).hom = f.val := by rfl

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
    (f + g).hom = f.hom + g.hom := by rfl

/-- Native bimodule zero is the actual carrier zero. -/
@[simp] theorem zero_hom (M N : Bimod A B) : (0 : M ⟶ N).hom = 0 := by rfl

/-- Native bimodule negation is negation of the actual carrier morphism. -/
@[simp] theorem neg_hom {M N : Bimod A B} (f : M ⟶ N) :
    (-f).hom = -f.hom := by rfl

/-- Native bimodule subtraction is subtraction of actual carrier morphisms. -/
@[simp] theorem sub_hom {M N : Bimod A B} (f g : M ⟶ N) :
    (f - g).hom = f.hom - g.hom := by rfl

/-- Natural multiples of native bimodule morphisms act on their carriers. -/
@[simp] theorem nsmul_hom {M N : Bimod A B} (n : ℕ) (f : M ⟶ N) :
    (n • f).hom = n • f.hom := by rfl

/-- Integer multiples of native bimodule morphisms act on their carriers. -/
@[simp] theorem zsmul_hom {M N : Bimod A B} (n : ℤ) (f : M ⟶ N) :
    (n • f).hom = n • f.hom := by rfl

/-- The existing bimodule forgetful functor preserves addition. -/
instance forget_additive : (forget (A := A) (B := B)).Additive where
  map_add := by intros; rfl

variable (R : Type*) [Semiring R] [Linear R C]
  [(tensorLeft A.X).Linear R] [(tensorRight B.X).Linear R]

/-- Actual doubly equivariant carrier morphisms form a scalar submodule. -/
def homSubmodule (M N : Bimod A B) : Submodule R (M.X ⟶ N.X) :=
  (LinearMap.eqLocus (Linear.leftComp R N.X M.actLeft)
    ((Linear.rightComp R (A.X ⊗ M.X) N.actLeft).comp
      ((tensorLeft A.X).mapLinearMap R))) ⊓
  (LinearMap.eqLocus (Linear.leftComp R N.X M.actRight)
    ((Linear.rightComp R (M.X ⊗ B.X) N.actRight).comp
      ((tensorRight B.X).mapLinearMap R)))

/-- Membership in the scalar submodule means equivariance for both outer actions. -/
@[simp] theorem mem_homSubmodule {M N : Bimod A B} (g : M.X ⟶ N.X) :
    g ∈ homSubmodule R M N ↔
      M.actLeft ≫ g = (A.X ◁ g) ≫ N.actLeft ∧
        M.actRight ≫ g = (g ▷ B.X) ≫ N.actRight := by rfl

/-- A native bimodule morphism belongs to the equivariant scalar submodule. -/
theorem Hom.hom_mem_homSubmodule {M N : Bimod A B} (f : M ⟶ N) :
    f.hom ∈ homSubmodule R M N := (mem_homSubmodule R f.hom).mpr
  ⟨f.left_act_hom, f.right_act_hom⟩

/-- The additive native hom bijection into its actual scalar submodule. -/
def homSubmoduleAddEquiv (M N : Bimod A B) :
    (M ⟶ N) ≃+ homSubmodule R M N where
  toEquiv := homAddSubgroupEquiv M N
  map_add' _ _ := by rfl

/-- The scalar hom bijection retains the actual carrier morphism. -/
@[simp] theorem homSubmoduleAddEquiv_apply {M N : Bimod A B} (f : M ⟶ N) :
    (homSubmoduleAddEquiv R M N f).val = f.hom := by rfl

/-- The inverse scalar hom bijection retains the equivariant carrier morphism. -/
@[simp] theorem homSubmoduleAddEquiv_symm_apply_hom {M N : Bimod A B}
    (f : homSubmodule R M N) : ((homSubmoduleAddEquiv R M N).symm f).hom = f.val := by rfl

variable {R}

/-- Scalar enrichment on the existing native bimodule category. -/
instance linear : Linear R (Bimod A B) where
  homModule M N := (homSubmoduleAddEquiv R M N).module R
  smul_comp _ _ _ r f g := by
    apply hom_ext
    exact Linear.smul_comp _ _ _ r f.hom g.hom
  comp_smul _ _ _ f r g := by
    apply hom_ext
    exact Linear.comp_smul _ _ _ f.hom r g.hom

/-- Native bimodule scalars act on the actual carrier morphisms. -/
@[simp] theorem smul_hom {M N : Bimod A B} (r : R) (f : M ⟶ N) :
    (r • f).hom = r • f.hom := by rfl

/-- The existing bimodule forgetful functor preserves scalars. -/
instance forget_linear : (forget (A := A) (B := B)).Linear R where
  map_smul := by intros; rfl

/-- Over a ring, the scalar submodule has the same additive carrier subgroup. -/
@[simp] theorem homSubmodule_toAddSubgroup (R : Type*) [Ring R] [Linear R C]
    [(tensorLeft A.X).Linear R] [(tensorRight B.X).Linear R] (M N : Bimod A B) :
    (homSubmodule R M N).toAddSubgroup = homAddSubgroup M N := by rfl

end Bimod
