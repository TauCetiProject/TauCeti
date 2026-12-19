/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Flat.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.ScalarExtension

/-!
# Scalar extension of finite comodules

Scalar extension sends each finite comodule to its base change. The base change
is a finite comodule over the extended coalgebra `A ⊗[R] C`.

Let `R` be a field, `C` a coalgebra over `R`, and `A` a commutative `R`-algebra.
The functor `FGComoduleCat R C ⥤ FGComoduleCat A (A ⊗[R] C)` sends `M` to `A ⊗[R] M`
and a morphism `f` to `id ⊗ f`.

If `A` is nontrivial, this functor is faithful. The proof evaluates two equal base
changes at `1 ⊗ m`. The map `v ↦ 1 ⊗ v` is injective, so the underlying linear maps agree.

## Main definitions

* `TauCeti.FGComoduleCat.baseChange`: the scalar extension of finite comodules as a functor.

## Main results

* `TauCeti.FGComoduleCat.baseChange_map_toLinearMap`: the underlying linear map of the base
  change of a finite comodule morphism is the base change of its underlying linear map.
* `TauCeti.FGComoduleCat.baseChange_faithful`: the scalar extension functor is faithful
  when the value ring is nontrivial.

## References

* J. S. Milne, *Algebraic Groups: The Theory of Group Schemes of Finite Type over a Field*
  (Cambridge University Press, 2017), Chapter 4 §i, Corollary 4.34 and Exercise 4-4.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti

universe u v w x

namespace FGComoduleCat

variable (R : Type u) [Field R]
variable (C : Type v) [AddCommMonoid C] [Module R C] [Coalgebra R C]
variable (A : Type x) [CommRing A] [Algebra R A]

/-- Scalar extension of finite comodules. It sends `M` to `A ⊗[R] M`, a finite comodule over
the coalgebra `A ⊗[R] C`, and a morphism `f` to `id ⊗ f`. -/
@[expose]
noncomputable def baseChange :
    FGComoduleCat.{u, v, w} R C ⥤ FGComoduleCat.{x, max x v, max x w} A (A ⊗[R] C) :=
  (ComoduleCat.isFG (R := A) (C := A ⊗[R] C)).lift
    (incl (R := R) (C := C) ⋙ ComoduleCat.baseChange R C A)
    (fun M => by
      -- Finite generation of `M` gives finite generation of its base change.
      have : Module.Finite R M.obj := M.property
      -- `change` unfolds the carrier `A ⊗[R] M` of the base-changed comodule. This holds by
      -- definition, so a rewrite is not needed.
      change Module.Finite A (A ⊗[R] M.obj)
      infer_instance)

/-- The underlying linear map of the base change of a finite comodule morphism is the base change
of the underlying linear map of the morphism. -/
theorem baseChange_map_toLinearMap {M N : FGComoduleCat.{u, v, w} R C} (f : M ⟶ N) :
    ((baseChange R C A).map f).hom.toLinearMap = LinearMap.baseChange A f.hom.toLinearMap :=
  -- The lifted functor acts through `incl`, so this holds by definitional unfolding.
  ComoduleCat.baseChange_map_toLinearMap R C A f.hom

/-- The scalar extension of finite comodules is faithful when the value ring is nontrivial. -/
instance baseChange_faithful [Nontrivial A] : (baseChange R C A).Faithful where
  map_injective {M N} f g h := by
    -- `key` restates the lemma `baseChange_map_toLinearMap` in the direction used below.
    have key : ∀ (φ : M ⟶ N),
        LinearMap.baseChange A φ.hom.toLinearMap =
          ((baseChange R C A).map φ).hom.toLinearMap :=
      fun φ => (baseChange_map_toLinearMap R C A φ).symm
    have h1 : f.hom.toLinearMap.baseChange A = g.hom.toLinearMap.baseChange A := by
      rw [key f, key g, h]
    have h3 : ∀ m : M.obj, (1 : A) ⊗ₜ[R] f.hom.toLinearMap m =
        (1 : A) ⊗ₜ[R] g.hom.toLinearMap m := fun m => by
      have h4 := LinearMap.congr_fun h1 ((1 : A) ⊗ₜ[R] m)
      simpa only [LinearMap.baseChange_tmul] using h4
    -- `R` is a field, so every module over `R` is flat. The algebra map is injective
    -- because `A` is nontrivial.
    have hinj : Function.Injective (fun v : N.obj => (1 : A) ⊗ₜ[R] v) := by
      have h5 : Function.Injective ((Algebra.linearMap R A).rTensor N.obj) :=
        Module.Flat.rTensor_preserves_injective_linearMap _ (algebraMap R A).injective
      intro x y hxy
      have h6 : (TensorProduct.lid R N.obj).symm x = (TensorProduct.lid R N.obj).symm y := by
        apply h5
        simpa [TensorProduct.lid_symm_apply] using hxy
      exact (TensorProduct.lid R N.obj).symm.injective h6
    have hlin : f.hom.toLinearMap = g.hom.toLinearMap :=
      LinearMap.ext fun m => hinj (h3 m)
    exact FGComoduleCat.hom_ext_toLinearMap hlin

end FGComoduleCat

end TauCeti

end
