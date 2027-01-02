/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.Polynomial.GeneralLinear
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic

/-!
# Polynomial representatives of special linear Grassmannian cosets

Over any coefficient algebra the inclusion of `SLₙ` in `GLₙ` detects whether a formal
loop has a polynomial representative modulo positive loops. In particular, the comparison
on actual cosets is bijective over a field by the general linear factorization.
-/

public section

open CategoryTheory
open scoped LaurentPolynomial LaurentSeries PowerSeries

universe u w w'

-- Use the coefficientwise algebra of the loop group functor.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.SpecialLinear

open TauCeti.HopfAlgebra
open TauCeti.CategoryTheory (cosetPresheaf)

variable {k : Type u} [CommRing k] (n : ℕ)

/-- A special linear loop coset has a polynomial representative if and only if the
underlying general linear loop coset does, even over a nonreduced algebra. -/
theorem mk_mem_range_polynomialLoopCosetToLoopCoset_app_iff_toGL (R : CommAlgCat.{w} k)
    (g : (loopGroup k (coordinateHopfAlgebra k n)).obj R) :
    cosetPresheaf.mk _ R g ∈ Set.range ((polynomialLoopCosetToLoopCoset.{u, u, w, w'} k
      (coordinateHopfAlgebra k n)).app R) ↔
    cosetPresheaf.mk _ R (CommHopfAlgCat.quotientPointsHom
      (GeneralLinear.coordinateHopfAlgebra k n) (definingHopfIdeal k n)
      (CommAlgCat.of k R⸨X⸩) g) ∈ Set.range ((polynomialLoopCosetToLoopCoset.{u, u, w, w'} k
        (GeneralLinear.coordinateHopfAlgebra k n)).app R) := by
  refine (mk_mem_range_polynomialLoopCosetToLoopCoset_app_iff _ _ R g).trans
    (Iff.trans ?_ (mk_mem_range_polynomialLoopCosetToLoopCoset_app_iff k
      (GeneralLinear.coordinateHopfAlgebra k n) R _).symm)
  let f := LaurentPolynomial.toLaurentSeriesAlgHom (R := R) k
  let h := HahnSeries.ofPowerSeriesAlg (A := R) ℤ k
  let e := pointsMulEquiv (R := k) (A := R⸨X⸩) n
  refine Iff.trans ?_ ((Matrix.SpecialLinearGroup.exists_map_mul_map_iff_toGL
    f.toRingHom h.toRingHom (e g)).trans ?_)
  · refine (pointsMulEquiv (R := k) (A := R[T;T⁻¹]) n).toEquiv.exists_congr fun p ↦ ?_
    refine (pointsMulEquiv (R := k) (A := R⟦X⟧) n).toEquiv.exists_congr fun q ↦ ?_
    refine e.injective.eq_iff.symm.trans ?_
    simp only [polynomialLoopToLoop_app_hom, positiveLoopToLoop_app_hom]
    -- Bundled loop multiplication is convolution on the underlying Hopf points.
    erw [map_mul, pointsMulEquiv_mapValue, pointsMulEquiv_mapValue]
    -- Unfold f and h. Passing to .toEquiv leaves the matrices of p and q unchanged.
    rfl
  · symm
    refine (GeneralLinear.pointsMulEquiv (R := k) (A := R[T;T⁻¹]) n).toEquiv.exists_congr
      fun p ↦ ?_
    refine (GeneralLinear.pointsMulEquiv (R := k) (A := R⟦X⟧) n).toEquiv.exists_congr
      fun q ↦ ?_
    refine (GeneralLinear.pointsMulEquiv (R := k) (A := R⸨X⸩) n).injective.eq_iff.symm.trans ?_
    simp only [polynomialLoopToLoop_app_hom, positiveLoopToLoop_app_hom]
    -- Loop multiplication is again convolution. The quotient point gives the matrix toGL (e g).
    erw [map_mul, GeneralLinear.pointsMulEquiv_mapValue, GeneralLinear.pointsMulEquiv_mapValue,
      pointsMulEquiv_toGL]
    -- Unfold e, f and h. The ring hom coercions are .toRingHom, and .toEquiv acts as above.
    rfl

variable {K : Type w} [Field K] [Algebra k K]

/-- Over a field the polynomial and formal Grassmannian cosets of `SLₙ` correspond
bijectively. -/
theorem polynomialLoopCosetToLoopCoset_app_bijective_specialLinear :
    Function.Bijective ((polynomialLoopCosetToLoopCoset.{u, u, w, w'} k
      (coordinateHopfAlgebra k n)).app (CommAlgCat.of k K)) := by
  refine ⟨polynomialLoopCosetToLoopCoset_app_injective _ _ _, ?_⟩
  intro x
  induction x using cosetPresheaf.induction_on with | h g =>
  exact (mk_mem_range_polynomialLoopCosetToLoopCoset_app_iff_toGL n _ g).2
    ((GeneralLinear.polynomialLoopCosetToLoopCoset_app_bijective_generalLinear (K := K) n).2 _)

end TauCeti.SpecialLinear
