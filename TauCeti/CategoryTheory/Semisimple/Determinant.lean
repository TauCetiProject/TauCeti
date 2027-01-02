/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.LinearAlgebra.Determinant
public import TauCeti.CategoryTheory.Semisimple.CatCenter
public import TauCeti.CategoryTheory.Semisimple.Multiplicity
import Mathlib.CategoryTheory.Linear.Yoneda
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import TauCeti.Algebra.Category.ModuleCat.Biproducts
import TauCeti.CategoryTheory.Semisimple.Finrank
import TauCeti.LinearAlgebra.Pi

/-!
# Determinants of central endomorphisms on modules attached to a semisimple category

Let `R` be a commutative ring, `C` a finite semisimple category and `F : C ⥤ ModuleCat R` an
additive functor whose values on the simple objects are finite free, for example `S ⟶ -` for an
object `S` of a category linear over a field, with finite-dimensional morphism spaces. The rank of
`F.obj X` is computed in `TauCeti.CategoryTheory.Semisimple.Finrank`.

If `C` and `F` are `R`-linear, a natural endomorphism of the identity functor which acts on each
simple object `S` as the scalar `c [S]` acts on `F.obj X` with a determinant which is a monomial in
these scalars: the exponent of `c [S]` is the multiplicity of `S` in `X` times the rank of
`F.obj S`.

For an additive functor `F : C ⥤ D` to an `R`-linear category and an object `S` of `D` this applies
to the modules `S ⟶ F.obj X`, if they are finite free for simple `X`. On these modules an
endomorphism of `F.obj X` acts by composition, `CategoryTheory.Linear.rightComp`.

## Main results

* `CategoryTheory.Functor.det_map_simpleScalarsToCatCenter_app`: the determinant of the
  endomorphism of `F.obj X` given by scalars on the simple classes, for `C` and `F` linear;
* `CategoryTheory.Functor.det_rightComp_map_simpleScalarsToCatCenter_app`: the determinant for the
  modules `S ⟶ F.obj X`, under the same conditions.
-/

public section

noncomputable section

namespace CategoryTheory.Functor

open Limits TauCeti

universe w v u v'

variable {R : Type w} [CommRing R] {C : Type u} [Category.{v} C] [Abelian C]
  [IsFiniteSemisimpleCategory C] (F : C ⥤ ModuleCat.{v'} R) [F.Additive]

attribute [local instance] Abelian.hasFiniteBiproducts

variable [∀ S : SimpleClasses C, Module.Free R (F.obj S.repr)]
  [∀ S : SimpleClasses C, Module.Finite R (F.obj S.repr)]

/-- Let `C` be a finite semisimple `R`-linear category and `F` an `R`-linear functor to modules
whose values at the simple objects are finite free. The endomorphism of `F.obj X` induced by the
central endomorphism with scalars `c` on the simple classes has determinant
`∏ S, c S ^ (m S * r S)`, where `m S` is the multiplicity of `S` in `X` and `r S` the rank of
`F.obj S`. -/
theorem det_map_simpleScalarsToCatCenter_app [CategoryTheory.Linear R C] [F.Linear R]
    (c : SimpleClasses C → R) (X : C) :
    LinearMap.det (F.map ((simpleScalarsToCatCenter R C c).app X)).hom =
      (simpleMultiplicities X).prod fun S n ↦ c S ^ (n * Module.finrank R (F.obj S.repr)) := by
  obtain ⟨ι, _, f, _, _, ⟨e⟩⟩ := IsSemisimpleObject.iff_exists_biproduct_simples.mp
    (IsFiniteSemisimpleCategory.isSemisimpleObject X)
  have (i : ι) := F.free_obj_of_simple (f i)
  have (i : ι) := F.finite_obj_of_simple (f i)
  -- The coordinates on `F.obj X` are given by the projections of the biproduct.
  let E : F.obj X ≃ₗ[R] ∀ i, F.obj (f i) :=
    (F.mapIso e).toLinearEquiv.trans (F.mapBiproductLinearEquiv f)
  have hE (x : F.obj X) (i : ι) : E x i = (F.map (e.hom ≫ biproduct.π f i)).hom x := by
    rw [F.map_comp]
    -- By definition `Iso.toLinearEquiv` applies the linear map of `Iso.hom`.
    exact F.mapBiproductLinearEquiv_apply f _ i
  -- In the coordinates the endomorphism multiplies the `i`-th factor by `c [f i]`.
  have h : (E : _ →ₗ[R] _) ∘ₗ
      (F.map ((simpleScalarsToCatCenter R C c).app X)).hom ∘ₗ
        E.symm.toLinearMap =
        LinearMap.piMap fun i ↦ c (SimpleClasses.classOf (f i)) • LinearMap.id := by
    refine LinearMap.ext fun x ↦ funext fun i ↦ ?_
    obtain ⟨y, rfl⟩ := E.surjective x
    have hi : (simpleScalarsToCatCenter R C c).app X ≫ e.hom ≫ biproduct.π f i =
        c (SimpleClasses.classOf (f i)) • (e.hom ≫ biproduct.π f i) := by
      rw [← CatCenter.naturality, simpleScalarsToCatCenter_app_of_simple, Linear.comp_smul,
        Category.comp_id]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
      hE]
    rw [← ModuleCat.comp_apply, ← F.map_comp, hi, F.map_smul]
    simp [hE]
  rw [← LinearMap.det_conj _ E, h, LinearMap.det_piMap,
    simpleMultiplicities_eq_of_iso_biproduct f e,
    ← Finsupp.prod_finsetSum_index (by simp) (by simp [add_mul, pow_add])]
  exact Finset.prod_congr rfl fun i _ ↦ by
    simp [LinearMap.det_smul, F.finrank_obj_classOf_repr]

end CategoryTheory.Functor

namespace CategoryTheory.Functor

open TauCeti

universe w v u v' u'

variable (R : Type w) [CommRing R] {C : Type u} [Category.{v} C] [Abelian C]
  [IsFiniteSemisimpleCategory C] {D : Type u'} [Category.{v'} D] [Preadditive D]
  [CategoryTheory.Linear R D] (F : C ⥤ D) [F.Additive] (S : D)
  [∀ T : SimpleClasses C, Module.Free R (S ⟶ F.obj T.repr)]
  [∀ T : SimpleClasses C, Module.Finite R (S ⟶ F.obj T.repr)]

/-- Let `F` be an `R`-linear functor from a finite semisimple `R`-linear category to an `R`-linear
category, such that `S ⟶ F.obj T` is finite free for each simple `T`. The image under `F` of the
central endomorphism with scalars `c` on the simple classes acts on `S ⟶ F.obj X` with determinant
`∏ T, c T ^ (m T * r T)`, where `m T` is the multiplicity of `T` in `X` and `r T` the rank of
`S ⟶ F.obj T`. -/
theorem det_rightComp_map_simpleScalarsToCatCenter_app [CategoryTheory.Linear R C] [F.Linear R]
    (c : SimpleClasses C → R) (X : C) :
    LinearMap.det (Linear.rightComp R S (F.map ((simpleScalarsToCatCenter R C c).app X))) =
      (simpleMultiplicities X).prod fun T n ↦
        c T ^ (n * Module.finrank R (S ⟶ F.obj T.repr)) := by
  -- The value of `F ⋙ (linearCoyoneda R D).obj (.op S)` at `X` is by definition `S ⟶ F.obj X`.
  have (T : SimpleClasses C) :
      Module.Free R ((F ⋙ (linearCoyoneda R D).obj (.op S)).obj T.repr) :=
    inferInstanceAs (Module.Free R (S ⟶ F.obj T.repr))
  have (T : SimpleClasses C) :
      Module.Finite R ((F ⋙ (linearCoyoneda R D).obj (.op S)).obj T.repr) :=
    inferInstanceAs (Module.Finite R (S ⟶ F.obj T.repr))
  simpa using (F ⋙ (linearCoyoneda R D).obj (.op S)).det_map_simpleScalarsToCatCenter_app c X

end CategoryTheory.Functor
