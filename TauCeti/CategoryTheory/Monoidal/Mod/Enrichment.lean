/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu (jcguu95@gmail.com)
-/
module
/- AI assistance: aided by Muse Spark, Codex, Claude -/

public import TauCeti.CategoryTheory.Endofunctor.Algebra.Linear
public import TauCeti.CategoryTheory.Monoidal.Mod.EndofunctorAlgebra
public import Mathlib.CategoryTheory.Preadditive.Transfer

/-!
# Enrichment of modules in an action category

The category `Mod D A` inherits additive and scalar structures from `D`.
Only the action by `A` must preserve addition and scalars. Both structures are transported
along the fully faithful inclusion into algebras of that action endofunctor.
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

/-- The inclusion is an additive equivalence on each hom space. -/
def toEndofunctorAlgebraHomAddEquiv (M N : Mod D A) :
    (M ⟶ N) ≃+ ((toEndofunctorAlgebra A).obj M ⟶ (toEndofunctorAlgebra A).obj N) where
  toEquiv := (toEndofunctorAlgebraFullyFaithful A).homEquiv
  map_add' f g := by
    let _ := (toEndofunctorAlgebraFullyFaithful (D := D) A).additive_ofFullyFaithful
    exact (toEndofunctorAlgebra A).map_add

private theorem transported_map_smul {M N : Mod D A} (r : R) (f : M ⟶ N) :
    letI := (toEndofunctorAlgebraHomAddEquiv A M N).module R
    (toEndofunctorAlgebra A).map (r • f) = r • (toEndofunctorAlgebra A).map f := by
  let _ := (toEndofunctorAlgebraHomAddEquiv A M N).module R
  exact (toEndofunctorAlgebraHomAddEquiv A M N).linearEquiv R |>.map_smul r f

/-- Modules inherit scalar-linear hom spaces from algebras over the action endofunctor. -/
instance linear : Linear R (Mod D A) where
  homModule M N := (toEndofunctorAlgebraHomAddEquiv A M N).module R
  smul_comp _ _ _ r f g := by
    apply (toEndofunctorAlgebraFullyFaithful A).map_injective
    simp only [Functor.map_comp, transported_map_smul, Linear.smul_comp]
  comp_smul _ _ _ f r g := by
    apply (toEndofunctorAlgebraFullyFaithful A).map_injective
    simp only [Functor.map_comp, transported_map_smul, Linear.comp_smul]

/-- The fully faithful functor to algebras over the action endofunctor is linear. -/
instance toEndofunctorAlgebra_linear : (toEndofunctorAlgebra (D := D) A).Linear R where
  map_smul f r := by exact transported_map_smul A R r f

/-- The module forgetful functor preserves scalar multiplication. -/
instance forget_linear : (Mod.forget (D := D) A).Linear R := by
  rw [← toEndofunctorAlgebra_comp_forget]
  infer_instance

/-- Scalar multiplication of module morphisms acts on their carrier maps. -/
@[simp] theorem smul_hom {M N : Mod D A} (r : R) (f : M ⟶ N) :
    (r • f).hom = r • f.hom :=
  (Mod.forget A).map_smul r f

end CategoryTheory.Mod
