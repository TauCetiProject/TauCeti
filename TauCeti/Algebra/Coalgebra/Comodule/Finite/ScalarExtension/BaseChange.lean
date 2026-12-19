/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Preadditive
public import TauCeti.Algebra.Coalgebra.Comodule.ScalarExtension

/-!
# Scalar extension of finite comodules

Let `C` be a coalgebra over a commutative semiring `R`, and let `A` be a commutative `R`-algebra.
Scalar extension sends a finite `C`-comodule `M` to the finite comodule `A ⊗[R] M` over the
coalgebra `A ⊗[R] C`, and a morphism `f` to `id ⊗ f`. This is the restriction of
`TauCeti.ComoduleCat.baseChange` to finite comodules. For rings `R` and `A`, with `A` faithfully
flat over `R`, the functor is faithful. This applies to every nonzero algebra over a field.

## Main definitions

* `TauCeti.FGComoduleCat.baseChange`: the scalar extension of finite comodules as a functor.

## Main results

* `TauCeti.FGComoduleCat.baseChange_comp_incl`: compatibility with the inclusion into all comodules.
* `TauCeti.FGComoduleCat.baseChange_map_toLinearMap`, `TauCeti.FGComoduleCat.baseChange_map_tmul`:
  the values on morphisms.
* `TauCeti.FGComoduleCat.additive_baseChange`: additivity for rings.
* `TauCeti.FGComoduleCat.faithful_baseChange`: faithfulness for a faithfully flat algebra.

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

section CommSemiring

variable (R : Type u) [CommSemiring R]
variable (C : Type v) [AddCommMonoid C] [Module R C] [Coalgebra R C]
variable (A : Type x) [CommSemiring A] [Algebra R A]

/-- Scalar extension of finite comodules. It sends `M` to `A ⊗[R] M`, a finite comodule over
the coalgebra `A ⊗[R] C`, and a morphism `f` to `id ⊗ f`. -/
-- The body is exposed for the same reason as that of `ComoduleCat.baseChange`: the statements about
-- pure tensors use that the carrier of the extended comodule is `A ⊗[R] M`.
@[expose, implicit_reducible]
noncomputable def baseChange :
    FGComoduleCat.{u, v, w} R C ⥤ FGComoduleCat.{x, max x v, max x w} A (A ⊗[R] C) :=
  (ComoduleCat.isFG (R := A) (C := A ⊗[R] C)).lift
    (incl (R := R) (C := C) ⋙ ComoduleCat.baseChange R C A) fun M ↦ by
      have : Module.Finite R M.obj := M.property
      -- The carrier of the base-changed comodule is `A ⊗[R] M` by definition.
      change Module.Finite A (A ⊗[R] M.obj)
      infer_instance

/-- Scalar extension of finite comodules is the restriction of scalar extension of comodules. -/
theorem baseChange_comp_incl :
    baseChange.{u, v, w, x} R C A ⋙ incl = incl ⋙ ComoduleCat.baseChange R C A :=
  (rfl)

/-- The comodule underlying the scalar extension of a finite comodule. -/
@[simp]
theorem baseChange_obj_obj (M : FGComoduleCat.{u, v, w} R C) :
    ((baseChange R C A).obj M).obj = (ComoduleCat.baseChange R C A).obj M.obj :=
  (rfl)

/-- The comodule morphism underlying the scalar extension of a morphism of finite comodules. -/
@[simp]
theorem baseChange_map_hom {M N : FGComoduleCat.{u, v, w} R C} (f : M ⟶ N) :
    ((baseChange R C A).map f).hom = (ComoduleCat.baseChange R C A).map f.hom :=
  (rfl)

/-- The underlying linear map of the base change of a finite comodule morphism is the base change
of the underlying linear map of the morphism. Not `@[simp]`: `simp` proves it through
`baseChange_map_hom`. -/
theorem baseChange_map_toLinearMap {M N : FGComoduleCat.{u, v, w} R C} (f : M ⟶ N) :
    ((baseChange R C A).map f).hom.toLinearMap = f.hom.toLinearMap.baseChange A := by
  rw [baseChange_map_hom, ComoduleCat.baseChange_map_toLinearMap]

/-- On pure tensors, scalar extension applies the original morphism to the module factor. -/
theorem baseChange_map_tmul {M N : FGComoduleCat.{u, v, w} R C} (f : M ⟶ N) (a : A) (m : M.obj) :
    ((baseChange R C A).map f).hom.toLinearMap (a ⊗ₜ[R] m) = a ⊗ₜ[R] f.hom.toLinearMap m :=
  (LinearMap.congr_fun (baseChange_map_toLinearMap R C A f) _).trans <|
    LinearMap.baseChange_tmul ..

end CommSemiring

/-- Scalar extension of finite comodules is an additive functor. -/
instance additive_baseChange (R : Type u) [CommRing R] (C : Type v) [AddCommMonoid C] [Module R C]
    [Coalgebra R C] (A : Type x) [CommRing A] [Algebra R A] :
    (baseChange.{u, v, w, x} R C A).Additive where
  map_add {_ _ _ _} := ObjectProperty.hom_ext _ (ComoduleCat.baseChange R C A).map_add

/-- Scalar extension of finite comodules along a faithfully flat algebra is a faithful functor. -/
instance faithful_baseChange (R : Type u) [CommRing R] (C : Type v) [AddCommMonoid C] [Module R C]
    [Coalgebra R C] (A : Type x) [CommRing A] [Algebra R A] [Module.FaithfullyFlat R A] :
    (baseChange.{u, v, w, x} R C A).Faithful :=
  have : (baseChange.{u, v, w, x} R C A ⋙ incl).Faithful := by
    rw [baseChange_comp_incl]
    infer_instance
  Functor.Faithful.of_comp (baseChange.{u, v, w, x} R C A) incl

end FGComoduleCat

end TauCeti
