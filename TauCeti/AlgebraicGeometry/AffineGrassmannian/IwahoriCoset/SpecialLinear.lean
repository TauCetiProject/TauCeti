/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.Polynomial.SpecialLinear
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.IwahoriCoset.Polynomial

/-!
# Polynomial representatives of special linear affine flags

For any level at zero in `SLₙ`, polynomial representability of a flag can be tested
after both forgetting the flag and passing to `GLₙ`. Over a field every flag passes
this test, giving a comparison on cosets before sheafification.
-/

public section

open CategoryTheory
open scoped LaurentSeries

universe u

-- Use the coefficientwise algebra of the loop group functor.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.AffineGrassmannian

open TauCeti.HopfAlgebra TauCeti.SpecialLinear
open TauCeti.CategoryTheory (cosetPresheaf)

variable {k : Type u} [CommRing k] (n : ℕ) (J : HopfIdeal k (coordinateHopfAlgebra k n))

/-- An `SLₙ` flag has a polynomial representative precisely when its underlying `GLₙ`
Grassmannian coset does. The level at zero may be any closed subgroup. -/
theorem mk_mem_range_polynomialIwahoriCosetToIwahoriCoset_app_iff_toGL
    (R : CommAlgCat.{u} k) (g : (loopGroup k (coordinateHopfAlgebra k n)).obj R) :
    QuotientGroup.mk g ∈ Set.range ((polynomialIwahoriCosetToIwahoriCoset _ J).app R) ↔
      cosetPresheaf.mk _ R (CommHopfAlgCat.quotientPointsHom
        (GeneralLinear.coordinateHopfAlgebra k n) (definingHopfIdeal k n)
        (CommAlgCat.of k R⸨X⸩) g) ∈ Set.range ((polynomialLoopCosetToLoopCoset.{u, u, u, 0} k
          (GeneralLinear.coordinateHopfAlgebra k n)).app R) := by
  rw [mem_range_polynomialIwahoriCosetToIwahoriCoset_app_iff, iwahoriCosetProjection_mk,
    ← cosetPresheaf.objEquiv_mk, Equiv.symm_apply_apply]
  exact mk_mem_range_polynomialLoopCosetToLoopCoset_app_iff_toGL n R g

/-- Polynomial expansion is bijective on actual `SLₙ` Iwahori cosets over a field. -/
theorem polynomialIwahoriCosetToIwahoriCoset_app_bijective_specialLinear
    {K : Type u} [Field K] [Algebra k K] :
    Function.Bijective ((polynomialIwahoriCosetToIwahoriCoset _ J).app (CommAlgCat.of k K)) := by
  refine ⟨polynomialIwahoriCosetToIwahoriCoset_app_injective _ _ _, fun q ↦ ?_⟩
  induction q using Quotient.inductionOn with | _ g =>
  exact (mk_mem_range_polynomialIwahoriCosetToIwahoriCoset_app_iff_toGL n J _ g).2
    ((GeneralLinear.polynomialLoopCosetToLoopCoset_app_bijective_generalLinear (K := K) n).2 _)

end TauCeti.AffineGrassmannian
