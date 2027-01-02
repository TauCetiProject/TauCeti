/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu (jcguu95@gmail.com)
-/
module
/- AI assistance: aided by Muse Spark and Codex. Earlier work was also aided by Claude. -/

public import Mathlib.Algebra.Module.Submodule.EqLocus
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.CategoryTheory.Preadditive.EndoFunctor

/-!
# Linear enrichment of endofunctor algebras

If an additive endofunctor acts linearly on morphisms, the algebra morphisms are the
scalar submodule of maps that commute with the two structure maps. This submodule gives
the linear structure on algebra hom spaces and makes the forgetful functor linear.
This is the one-action version of the construction in
`TauCeti.CategoryTheory.Monoidal.Bimod.Enrichment`.
-/

public noncomputable section

namespace CategoryTheory.Endofunctor.Algebra

variable {D : Type*} [Category* D] [Preadditive D]
  (R : Type*) [Semiring R] [Linear R D]
  {F : D ⥤ D} [F.Additive] [F.Linear R]

/-- Carrier maps commuting with the algebra structure form a scalar submodule. -/
def homSubmodule (M N : Algebra F) : Submodule R (M.a ⟶ N.a) :=
  LinearMap.eqLocus
    ((Linear.rightComp R (F.obj M.a) N.str).comp (F.mapLinearMap R))
    (Linear.leftComp R N.a M.str)

/-- Membership in the carrier submodule is compatibility with the structure maps. -/
@[simp] theorem mem_homSubmodule {M N : Algebra F} (f : M.a ⟶ N.a) :
    f ∈ homSubmodule R M N ↔ F.map f ≫ N.str = M.str ≫ f := Iff.rfl

/-- The carrier of an algebra morphism belongs to the scalar submodule. -/
theorem Hom.f_mem_homSubmodule {M N : Algebra F} (f : M ⟶ N) :
    f.f ∈ homSubmodule R M N :=
  (mem_homSubmodule R f.f).mpr f.h

/-- Algebra morphisms are additively equivalent to their compatible carrier maps. -/
def homSubmoduleAddEquiv (M N : Algebra F) : (M ⟶ N) ≃+ homSubmodule R M N where
  toFun f := ⟨f.f, f.f_mem_homSubmodule R⟩
  invFun f := ⟨f.val, (mem_homSubmodule R f.val).mp f.property⟩
  left_inv _ := Hom.ext rfl
  right_inv _ := Subtype.ext rfl
  map_add' _ _ := Subtype.ext ((forget F).map_add)

/-- The forward additive hom equivalence keeps the carrier map. -/
@[simp] theorem homSubmoduleAddEquiv_apply {M N : Algebra F} (f : M ⟶ N) :
    (homSubmoduleAddEquiv R M N f).val = f.f := (rfl)

/-- The inverse additive hom equivalence keeps the carrier map. -/
@[simp] theorem homSubmoduleAddEquiv_symm_apply_f {M N : Algebra F}
    (f : homSubmodule R M N) : ((homSubmoduleAddEquiv R M N).symm f).f = f.val := (rfl)

private theorem transported_smul_f {M N : Algebra F} (r : R) (f : M ⟶ N) :
    letI := (homSubmoduleAddEquiv R M N).module R
    (r • f).f = r • f.f := by
  let _ := (homSubmoduleAddEquiv R M N).module R
  exact congrArg Subtype.val ((homSubmoduleAddEquiv R M N).linearEquiv R |>.map_smul r f)

/-- Algebras of a linear endofunctor have scalar-linear hom spaces. -/
instance linear : Linear R (Algebra F) where
  homModule M N := (homSubmoduleAddEquiv R M N).module R
  smul_comp _ _ _ r f g := by
    apply Hom.ext
    simp only [comp_f, transported_smul_f, Linear.smul_comp]
  comp_smul _ _ _ f r g := by
    apply Hom.ext
    simp only [comp_f, transported_smul_f, Linear.comp_smul]

/-- Forgetting the algebra structure preserves scalar multiplication. -/
instance forget_linear : (forget F).Linear R where
  map_smul f r := transported_smul_f R r f

/-- The carrier of a scalar multiple is the scalar multiple of the carrier map. -/
@[simp] theorem smul_f {M N : Algebra F} (r : R) (f : M ⟶ N) :
    (r • f).f = r • f.f :=
  (forget F).map_smul r f

/-- Algebra morphisms are linearly equivalent to their compatible carrier maps. -/
def homSubmoduleLinearEquiv (M N : Algebra F) : (M ⟶ N) ≃ₗ[R] homSubmodule R M N :=
  (homSubmoduleAddEquiv R M N).linearEquiv R

/-- The forward hom equivalence keeps the carrier map. -/
@[simp] theorem homSubmoduleLinearEquiv_apply {M N : Algebra F} (f : M ⟶ N) :
    (homSubmoduleLinearEquiv R M N f).val = f.f := by rfl

/-- The inverse hom equivalence keeps the carrier map. -/
@[simp] theorem homSubmoduleLinearEquiv_symm_apply_f {M N : Algebra F}
    (f : homSubmodule R M N) : ((homSubmoduleLinearEquiv R M N).symm f).f = f.val := by rfl

end CategoryTheory.Endofunctor.Algebra
