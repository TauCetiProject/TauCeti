/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IntersectionNumber.NumericallyTrivial
import TauCeti.AlgebraicGeometry.Curves.Image.Basic
import TauCeti.AlgebraicGeometry.IntersectionNumber.CurveImage

/-!
# Numerically trivial classes pull back to numerically trivial classes

Let `f : Y ⟶ X` be a morphism of schemes over a field `k`, with `Y` proper and `X` separated and
locally of finite type over `k`. If a line-bundle class `a` on `X` has degree zero on every integral
closed curve of `X`, then `f^* a` has degree zero on every integral closed curve `C` of `Y`: either
`f` contracts `C` to a point, and then `f^* a` is trivial on `C`, or the image `D` of `C` is an
integral closed curve and the degree of `f^* a` on `C` is `[K(C) : K(D)]` times the degree of `a`
on `D`.

The source may also be proper over a finite extension `K` of `k`. In particular numerical
triviality is preserved by base change along finite extensions of the ground field.

## Main results

* `TauCeti.AlgebraicGeometry.LineBundleClass.NumericallyTrivial.pullback`: pullback along a morphism
  over `k`;
* `TauCeti.AlgebraicGeometry.LineBundleClass.NumericallyTrivial.pullback_of_finiteDimensional`:
  pullback along a morphism over a finite extension `K / k`.

## References

* W. Fulton, *Intersection Theory*, Proposition 2.5 (c), the projection formula.
-/

public section

open AlgebraicGeometry CategoryTheory

namespace TauCeti.AlgebraicGeometry.LineBundleClass.NumericallyTrivial

universe u

variable {k : Type u} [Field k] {X Y : Scheme.{u}} {x : X ⟶ Spec (.of k)} {a : LineBundleClass X}

/-- **Numerical triviality is preserved by pullback.** For a morphism `f : Y ⟶ X` over `k` with `Y`
proper and `X` separated and locally of finite type over `k`, the pullback of a numerically trivial
class is numerically trivial. -/
protected theorem pullback [IsSeparated x] [LocallyOfFiniteType x] (ha : NumericallyTrivial k x a)
    (f : Y ⟶ X) [IsProper (f ≫ x)] : NumericallyTrivial k (f ≫ x) (pullback f a) := by
  refine (numericallyTrivial_iff _ _ _).2 fun C _ _ i _ hi hC ↦ ?_
  let : X.Over (Spec (.of k)) := ⟨x⟩
  have : IsSeparated (X ↘ Spec (.of k)) := ‹IsSeparated x›
  have : LocallyOfFiniteType (X ↘ Spec (.of k)) := ‹LocallyOfFiniteType x›
  have : (i ≫ f).IsOver (Spec (.of k)) := ⟨(Category.assoc _ _ _).trans hi.symm⟩
  have : IsProper (C ↘ Spec (.of k)) := hi ▸ inferInstance
  have : C.IsCurveOver k := Scheme.isCurveOver_iff.mpr ⟨inferInstance, inferInstance, hC⟩
  rw [intersectionNumber_pullback]
  by_cases h : Subsingleton (i ≫ f).image
  · exact intersectionNumber_eq_zero_of_subsingleton_image k _ h a
  · -- The image of `C` is an integral closed curve of `X`, on which `a` has degree zero.
    have := (i ≫ f).isCurveOver_image_of_not_subsingleton (k := k) h
    rw [intersectionNumber_eq_finrank_mul_of_not_subsingleton_image k _ h,
      ha.intersectionNumber_eq_zero (i ≫ f).imageι rfl
        (Scheme.IsCurveOver.topologicalKrullDim_eq_one k), mul_zero]

/-- **Numerical triviality is preserved by finite extension of the ground field.** Let `K / k` be a
finite field extension, `Y` a proper scheme over `K` and `f : Y ⟶ X` a morphism over
`Spec K ⟶ Spec k`, for instance the projection from the base change of `X`. Then the pullback along
`f` of a class numerically trivial over `k` is numerically trivial over `K`. -/
theorem pullback_of_finiteDimensional [IsSeparated x] [LocallyOfFiniteType x]
    (ha : NumericallyTrivial k x a) {K : Type u} [Field K] [Algebra k K] [FiniteDimensional k K]
    {y : Y ⟶ Spec (.of K)} [IsProper y] {f : Y ⟶ X}
    (w : f ≫ x = y ≫ Spec.map (CommRingCat.ofHom (algebraMap k K))) :
    NumericallyTrivial K y (pullback f a) := by
  have : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap k K))) :=
    (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  have : IsProper (f ≫ x) := w ▸ inferInstance
  rw [← numericallyTrivial_iff_of_finiteDimensional (k := k), ← w]
  exact ha.pullback f

end TauCeti.AlgebraicGeometry.LineBundleClass.NumericallyTrivial
