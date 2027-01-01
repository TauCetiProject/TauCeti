/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.FunctorOfPoints
public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.Polynomial.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.LoopFactorization

/-!
# Polynomial representatives of general linear Grassmannian cosets

Over a coefficient field, a formal `GLₙ` loop factors as a polynomial loop times a
positive formal loop. This gives bijectivity of the polynomial-to-formal comparison
on actual Grassmannian cosets.
-/

public section

open CategoryTheory
open scoped LaurentPolynomial LaurentSeries PowerSeries

universe u w w'

-- Use the coefficientwise algebra from the loop group functors.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.GeneralLinear

open TauCeti.HopfAlgebra
open TauCeti.CategoryTheory (cosetPresheaf)

variable {k : Type u} {K : Type w} [CommRing k] [Field K] [Algebra k K] (n : ℕ)

/-- Every formal loop of `GLₙ` over a coefficient field factors as a polynomial loop
times a positive formal loop, in the Hopf-point presentation. -/
theorem exists_polynomialLoop_mul_positiveLoop_generalLinear
    (g : (loopGroup k (coordinateHopfAlgebra k n)).obj (CommAlgCat.of k K)) :
    ∃ (p : (polynomialLoopGroup k (coordinateHopfAlgebra k n)).obj (CommAlgCat.of k K))
      (q : (positiveLoopGroup k (coordinateHopfAlgebra k n)).obj (CommAlgCat.of k K)),
      (polynomialLoopToLoop k (coordinateHopfAlgebra k n)).app (CommAlgCat.of k K) p *
        (positiveLoopToLoop k (coordinateHopfAlgebra k n)).app (CommAlgCat.of k K) q = g := by
  let eP := pointsMulEquiv (R := k) (A := K[T;T⁻¹]) n
  let eQ := pointsMulEquiv (R := k) (A := K⟦X⟧) n
  let eF := pointsMulEquiv (R := k) (A := K⸨X⸩) n
  let gF : WithConv (coordinateHopfAlgebra k n →ₐ[k] K⸨X⸩) := g
  obtain ⟨p, q, hpq⟩ :=
    Matrix.GeneralLinearGroup.exists_map_toLaurentSeries_mul_map_ofPowerSeries (eF gF)
  refine ⟨eP.symm p, eQ.symm q, eF.injective ?_⟩
  simp only [polynomialLoopToLoop_app_hom, positiveLoopToLoop_app_hom]
  -- The bundled loop group uses the convolution multiplication on these Hopf points.
  change eF (AlgHom.mapValue (LaurentPolynomial.toLaurentSeriesAlgHom k) (eP.symm p) *
    AlgHom.mapValue (HahnSeries.ofPowerSeriesAlg ℤ k) (eQ.symm q)) = eF gF
  rw [eF.map_mul]
  simp only [eF, eP, eQ, pointsMulEquiv_mapValue, MulEquiv.apply_symm_apply]
  have hP : (LaurentPolynomial.toLaurentSeriesAlgHom (R := K) k : K[T;T⁻¹] →+* K⸨X⸩) =
      LaurentPolynomial.toLaurentSeries :=
    RingHom.ext (congrFun (LaurentPolynomial.coe_toLaurentSeriesAlgHom (R := K) k))
  have hQ : ((HahnSeries.ofPowerSeriesAlg ℤ k : K⟦X⟧ →ₐ[k] K⸨X⸩) : K⟦X⟧ →+* K⸨X⸩) =
      HahnSeries.ofPowerSeries ℤ K :=
    RingHom.ext fun p ↦ congrFun (HahnSeries.coe_ofPowerSeriesAlg ℤ k) p
  rw [hP, hQ]
  exact hpq

/-- The polynomial-to-formal comparison is bijective on actual Grassmannian cosets of
`GLₙ` over a coefficient field. -/
theorem polynomialLoopCosetToLoopCoset_app_bijective_generalLinear :
    Function.Bijective ((polynomialLoopCosetToLoopCoset.{u, u, w, w'} k
      (coordinateHopfAlgebra k n)).app (CommAlgCat.of k K)) := by
  refine ⟨polynomialLoopCosetToLoopCoset_app_injective _ _ _, ?_⟩
  intro x
  induction x using cosetPresheaf.induction_on with | h g =>
  obtain ⟨p, q, rfl⟩ := exists_polynomialLoop_mul_positiveLoop_generalLinear n g
  refine ⟨cosetPresheaf.mk _ _ p, ?_⟩
  rw [polynomialLoopCosetToLoopCoset_app_mk, cosetPresheaf.mk_mul_of_mem]
  exact ⟨q, rfl⟩

end TauCeti.GeneralLinear
