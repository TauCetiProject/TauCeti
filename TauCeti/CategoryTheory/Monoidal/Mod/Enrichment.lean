/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu (jcguu95@gmail.com)
-/
module
/- AI assistance: aided by Muse Spark, Codex, Claude -/

public import TauCeti.CategoryTheory.Monoidal.Mod.EndofunctorAlgebra
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.Algebra.Module.Submodule.EqLocus
public import Mathlib.CategoryTheory.Preadditive.EndoFunctor
public import Mathlib.CategoryTheory.Preadditive.Transfer

/-!
# Enrichment of modules in an action category

The category `Mod D A` inherits additive and scalar structures from `D`.
Only the action by `A` must preserve addition and scalars. The scalar construction
adapts the equivariant submodule and hom equivalences of
`TauCeti.CategoryTheory.Monoidal.Bimod.Enrichment` to a single action.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory MonoidalLeftAction MonObj

namespace CategoryTheory.Mod

variable {C D : Type*} [Category* C] [MonoidalCategory C] [Category* D]
  [MonoidalLeftAction C D] (A : C) [MonObj A]
  [Preadditive D] [(actionLeft D A).Additive]

/-- Modules over A in an additive action category form a preadditive category. -/
instance preadditive : Preadditive (Mod D A) :=
  Preadditive.ofFullyFaithful (toEndofunctorAlgebraFullyFaithful A)

/-- The module forgetful functor preserves addition. -/
instance forget_additive : (Mod.forget (D := D) A).Additive := by
  let _ := (toEndofunctorAlgebraFullyFaithful (D := D) A).additive_ofFullyFaithful
  rw [← toEndofunctorAlgebra_comp_forget]
  infer_instance

/-- The zero module morphism has zero carrier map. -/
@[simp] theorem zero_hom (M N : Mod D A) : (0 : M ⟶ N).hom = 0 :=
  (Mod.forget A).map_zero M N

/-- Addition of module morphisms adds their carrier maps. -/
@[simp] theorem add_hom {M N : Mod D A} (f g : M ⟶ N) :
    (f + g).hom = f.hom + g.hom :=
  (Mod.forget A).map_add

/-- Negation of a module morphism negates its carrier map. -/
@[simp] theorem neg_hom {M N : Mod D A} (f : M ⟶ N) :
    (-f).hom = -f.hom :=
  (Mod.forget A).map_neg

/-- Subtraction of module morphisms subtracts their carrier maps. -/
@[simp] theorem sub_hom {M N : Mod D A} (f g : M ⟶ N) :
    (f - g).hom = f.hom - g.hom :=
  (Mod.forget A).map_sub

/-- Natural multiples of module morphisms act on their carrier maps. -/
@[simp] theorem nsmul_hom {M N : Mod D A} (n : ℕ) (f : M ⟶ N) :
    (n • f).hom = n • f.hom :=
  (Mod.forget A).map_nsmul

/-- Integer multiples of module morphisms act on their carrier maps. -/
@[simp] theorem zsmul_hom {M N : Mod D A} (n : ℤ) (f : M ⟶ N) :
    (n • f).hom = n • f.hom :=
  (Mod.forget A).map_zsmul

/-- The carrier of a finite sum of module morphisms is the sum of the carrier maps. -/
@[simp] theorem sum_hom {ι : Type*} {M N : Mod D A} (f : ι → (M ⟶ N)) (s : Finset ι) :
    (s.sum f).hom = s.sum fun i => (f i).hom :=
  (Mod.forget A).map_sum f s

variable (R : Type*) [Semiring R] [Linear R D] [(actionLeft D A).Linear R]

/-- The equivariant carrier maps form a scalar submodule. -/
def homSubmodule (M N : Mod D A) : Submodule R (M.X ⟶ N.X) :=
  LinearMap.eqLocus (Linear.leftComp R N.X γ[A, M.X])
    ((Linear.rightComp R (A ⊙ₗ M.X) γ[A, N.X]).comp
      ((actionLeft D A).mapLinearMap R))

/-- Membership in the carrier submodule is equivariance for the action. -/
@[simp] theorem mem_homSubmodule {M N : Mod D A} (f : M.X ⟶ N.X) :
    f ∈ homSubmodule A R M N ↔ γ[A, M.X] ≫ f = (A ⊴ₗ f) ≫ γ[A, N.X] := Iff.rfl

/-- The carrier of a module morphism belongs to the equivariant scalar submodule. -/
theorem Hom.hom_mem_homSubmodule {M N : Mod D A} (f : M ⟶ N) :
    f.hom ∈ homSubmodule A R M N :=
  (mem_homSubmodule A R f.hom).mpr IsModHom.smul_hom

/-- Module morphisms are additively equivalent to their equivariant carrier maps. -/
def homSubmoduleAddEquiv (M N : Mod D A) : (M ⟶ N) ≃+ homSubmodule A R M N where
  toFun f := ⟨f.hom, Hom.hom_mem_homSubmodule A R f⟩
  invFun f := Mod.Hom.mk' f.val ((mem_homSubmodule A R f.val).mp f.property)
  left_inv _f := Mod.hom_ext _ _ rfl
  right_inv _f := Subtype.ext rfl
  map_add' f g := Subtype.ext (add_hom A f g)

/-- The additive hom equivalence keeps the carrier map. -/
@[simp] theorem homSubmoduleAddEquiv_apply {M N : Mod D A} (f : M ⟶ N) :
    (homSubmoduleAddEquiv A R M N f).val = f.hom := (rfl)

/-- The inverse additive hom equivalence keeps the carrier map. -/
@[simp] theorem homSubmoduleAddEquiv_symm_apply_hom {M N : Mod D A}
    (f : homSubmodule A R M N) : ((homSubmoduleAddEquiv A R M N).symm f).hom = f.val := (rfl)

private theorem transported_smul_hom {M N : Mod D A} (r : R) (f : M ⟶ N) :
    letI := (homSubmoduleAddEquiv A R M N).module R
    (r • f).hom = r • f.hom := by
  let _ := (homSubmoduleAddEquiv A R M N).module R
  simpa only [AddEquiv.linearEquiv_apply, homSubmoduleAddEquiv_apply, Submodule.coe_smul] using
    congrArg Subtype.val ((homSubmoduleAddEquiv A R M N).linearEquiv R |>.map_smul r f)

/-- Modules over A inherit scalar-linear hom spaces from the action category. -/
instance linear : Linear R (Mod D A) where
  homModule M N := (homSubmoduleAddEquiv A R M N).module R
  smul_comp _ _ _ r f g := by
    apply Mod.hom_ext
    simp only [transported_smul_hom, Mod.comp_hom', Linear.smul_comp]
  comp_smul _ _ _ f r g := by
    apply Mod.hom_ext
    simp only [transported_smul_hom, Mod.comp_hom', Linear.comp_smul]

/-- The module forgetful functor preserves scalar multiplication. -/
instance forget_linear : (Mod.forget (D := D) A).Linear R where
  map_smul f r := transported_smul_hom A R r f

/-- Scalar multiplication of module morphisms acts on their carrier maps. -/
@[simp] theorem smul_hom {M N : Mod D A} (r : R) (f : M ⟶ N) :
    (r • f).hom = r • f.hom :=
  (Mod.forget A).map_smul r f

/-- Module morphisms are linearly equivalent to the submodule of equivariant carrier maps. -/
def homSubmoduleLinearEquiv (M N : Mod D A) : (M ⟶ N) ≃ₗ[R] homSubmodule A R M N where
  toAddEquiv := homSubmoduleAddEquiv A R M N
  map_smul' r f := Subtype.ext (smul_hom A R r f)

/-- The linear hom equivalence keeps the carrier map. -/
@[simp] theorem homSubmoduleLinearEquiv_apply {M N : Mod D A} (f : M ⟶ N) :
    (homSubmoduleLinearEquiv A R M N f).val = f.hom := (rfl)

/-- The inverse linear hom equivalence keeps the carrier map. -/
@[simp] theorem homSubmoduleLinearEquiv_symm_apply_hom {M N : Mod D A}
    (f : homSubmodule A R M N) : ((homSubmoduleLinearEquiv A R M N).symm f).hom = f.val := (rfl)

end CategoryTheory.Mod
