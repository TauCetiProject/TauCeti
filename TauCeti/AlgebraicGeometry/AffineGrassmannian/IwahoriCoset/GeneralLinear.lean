/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.FunctorOfPoints
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.IwahoriCoset.Polynomial
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.LoopFactorization

/-!
# Polynomial representatives of general linear affine flags

Over a coefficient field, expansion of Laurent polynomials gives bijections
on the actual Grassmannian and Iwahori cosets of `GLₙ`. The Grassmannian
comparison uses the general linear loop factorization. The existing pullback square
`existsUnique_polynomialIwahoriCoset` for forgetting Iwahori level then supplies the flag
comparison for any closed subgroup used as the level at zero, in particular the upper
triangular Borel.
-/

public section

open CategoryTheory
open scoped LaurentPolynomial LaurentSeries PowerSeries

universe u

-- Use the coefficientwise algebra from the loop group functors.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.AffineGrassmannian

open TauCeti.HopfAlgebra TauCeti.GeneralLinear
open TauCeti.CategoryTheory (cosetPresheaf)

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] (n : ℕ)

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
  rw [hP]
  exact hpq

/-- The polynomial-to-formal comparison is bijective on actual Grassmannian cosets of
`GLₙ` over a coefficient field. -/
theorem polynomialLoopCosetToLoopCoset_app_bijective_generalLinear :
    Function.Bijective ((polynomialLoopCosetToLoopCoset.{u, u, u, 0} k
      (coordinateHopfAlgebra k n)).app (CommAlgCat.of k K)) := by
  refine ⟨polynomialLoopCosetToLoopCoset_app_injective _ _ _, ?_⟩
  intro x
  induction x using cosetPresheaf.induction_on with | h g =>
  obtain ⟨p, q, rfl⟩ := exists_polynomialLoop_mul_positiveLoop_generalLinear n g
  refine ⟨cosetPresheaf.mk _ _ p, ?_⟩
  rw [polynomialLoopCosetToLoopCoset_app_mk, cosetPresheaf.mk_mul_of_mem]
  exact ⟨q, rfl⟩

/-- The polynomial-to-formal comparison is bijective on actual Iwahori cosets of
`GLₙ` over a coefficient field. The level may be any closed subgroup of `GLₙ`. -/
theorem polynomialIwahoriCosetToIwahoriCoset_app_bijective_generalLinear
    (J : HopfIdeal k (coordinateHopfAlgebra k n)) :
    Function.Bijective ((polynomialIwahoriCosetToIwahoriCoset _ J).app (CommAlgCat.of k K)) := by
  refine ⟨polynomialIwahoriCosetToIwahoriCoset_app_injective _ _ _, fun q ↦ ?_⟩
  exact (mem_range_polynomialIwahoriCosetToIwahoriCoset_app_iff _ _ _ q).mpr
    ((polynomialLoopCosetToLoopCoset_app_bijective_generalLinear (K := K) n).2 _)

end TauCeti.AffineGrassmannian
