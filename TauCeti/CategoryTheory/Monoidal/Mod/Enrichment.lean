/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu (jcguu95@gmail.com)
-/
module
/- AI assistance: aided by Muse Spark, Codex, Claude -/
public import Mathlib.CategoryTheory.Monoidal.Mod
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.Algebra.Module.Submodule.EqLocus
public import Mathlib.CategoryTheory.Preadditive.EndoFunctor
public import Mathlib.CategoryTheory.Preadditive.Transfer

/-!
# Enrichment of modules in an action category

The existing category `Mod D A` inherits additive and scalar structures from `D`.
Only the action by `A` must preserve addition and scalars. Equivariant carrier maps
form a submodule of the ambient morphism space.
-/
public section
noncomputable section
open CategoryTheory MonoidalCategory MonoidalLeftAction MonObj
namespace CategoryTheory.Mod
variable {C D : Type*} [Category* C] [MonoidalCategory C] [Category* D]
  [MonoidalLeftAction C D] (A : C) [MonObj A]

/-- Forget the unit and multiplication laws, keeping the same action and carrier maps. -/
@[expose] def toEndofunctorAlgebra : Mod D A ⥤ Endofunctor.Algebra (actionLeft D A) where
  obj M := ⟨M.X, γ[A, M.X]⟩
  map f := ⟨f.hom, IsModHom.smul_hom.symm⟩

/-- Native module maps are exactly the maps commuting with the underlying action. -/
@[expose] def toEndofunctorAlgebraFullyFaithful :
    (toEndofunctorAlgebra (D := D) A).FullyFaithful where
  preimage f := Mod.Hom.mk' f.f f.h.symm
  map_preimage _f := Endofunctor.Algebra.Hom.ext rfl
  preimage_map _f := Mod.hom_ext _ _ rfl

variable [Preadditive D] [(actionLeft D A).Additive]

/-- The actual equivariant carrier maps form a scalar submodule. -/
@[expose] def homSubmodule (R : Type*) [Semiring R] [Linear R D]
    [(actionLeft D A).Linear R] (M N : Mod D A) : Submodule R (M.X ⟶ N.X) :=
  LinearMap.eqLocus (Linear.leftComp R N.X γ[A, M.X])
    ((Linear.rightComp R (A ⊙ₗ M.X) γ[A, N.X]).comp
      ((actionLeft D A).mapLinearMap R))

/-- Native module maps are the actual equivariant carrier submodule. -/
@[expose] def homEquiv (R : Type*) [Semiring R] [Linear R D]
    [(actionLeft D A).Linear R] (M N : Mod D A) :
    (M ⟶ N) ≃ homSubmodule A R M N where
  toFun f := ⟨f.hom, IsModHom.smul_hom⟩
  invFun f := Mod.Hom.mk' f.val f.property
  left_inv _f := Mod.hom_ext _ _ rfl
  right_inv _f := Subtype.ext rfl

/-- Modules over A in an additive action category form a preadditive category. -/
instance preadditive : Preadditive (Mod D A) :=
  Preadditive.ofFullyFaithful (toEndofunctorAlgebraFullyFaithful A)

/-- The existing module forgetful functor preserves addition. -/
instance forget_additive : (Mod.forget (D := D) A).Additive where
  map_add := by intros; rfl

variable (R : Type*) [Semiring R] [Linear R D] [(actionLeft D A).Linear R]

/-- The native hom bijection preserves the inherited additive structure. -/
@[expose] def homAddEquiv (M N : Mod D A) : (M ⟶ N) ≃+ homSubmodule A R M N where
  toEquiv := homEquiv A R M N
  map_add' _f _g := Subtype.ext rfl

/-- Modules over A inherit scalar-linear hom spaces from the actual action category. -/
instance linear : Linear R (Mod D A) where
  homModule M N := (homAddEquiv A R M N).module R
  smul_comp _ _ _ r f g := by
    apply Mod.hom_ext
    exact Linear.smul_comp _ _ _ r f.hom g.hom
  comp_smul _ _ _ f r g := by
    apply Mod.hom_ext
    exact Linear.comp_smul _ _ _ f.hom r g.hom

/-- The existing module forgetful functor preserves scalar multiplication. -/
instance forget_linear : (Mod.forget (D := D) A).Linear R where
  map_smul f r := congrArg Subtype.val ((homAddEquiv A R _ _).linearEquiv R |>.map_smul r f)
end CategoryTheory.Mod
