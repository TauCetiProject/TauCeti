/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.RatFunc.Basic
public import TauCeti.LinearAlgebra.QuadraticForm.ExtendScalars
public import TauCeti.RingTheory.MvPolynomial.Homogeneous.PurelyTranscendental

/-!
# Anisotropic quadratic forms over purely transcendental extensions

An anisotropic quadratic form stays anisotropic over a purely transcendental extension
(Elman--Karpenko--Merkurjev, Lemma 7.15). Scalar extension is the coordinate extension
`QuadraticForm.extendScalars`, which keeps the mixed terms of the form in characteristic two, so
this holds in every characteristic. It also holds for degenerate forms and over finite fields:
over `𝔽₂`, the norm form `x² + x y + y²` of `𝔽₄` stays anisotropic over `𝔽₂(t)`, although it
becomes isotropic over the algebraic extension `𝔽₄`.

These are the quadratic cases of the corresponding results for forms of any degree in
`TauCeti.RingTheory.MvPolynomial.Homogeneous.PurelyTranscendental`, through the coordinate
polynomial `QuadraticMap.toMvPolynomial`.

## Main results

* `QuadraticForm.anisotropic_extendScalars_mvPolynomial_iff`,
  `QuadraticForm.anisotropic_extendScalars_polynomial_iff`: `Q` is anisotropic over the
  polynomial rings `K[T]`, in any set of variables, and `K[t]` exactly when it is anisotropic.
* `QuadraticForm.anisotropic_extendScalars_isFractionRing_mvPolynomial_iff`,
  `QuadraticForm.anisotropic_extendScalars_isFractionRing_polynomial_iff`: the same over the total
  rings of fractions `K(T)` of `K[T]` and `K(t)` of `K[t]` (the rational function fields when `K`
  is a domain), in any model.
* `QuadraticForm.anisotropic_extendScalars_fractionRing_mvPolynomial_iff`,
  `QuadraticForm.anisotropic_extendScalars_ratFunc_iff`: the simp forms for the models
  `FractionRing (MvPolynomial σ K)` and, for a domain `K`, the field `RatFunc K`.

* `Matrix.natDegree_toBilin'_map_le`: a bilinear form with constant coefficients, evaluated at
  polynomial vectors of degrees at most `D₁` and `D₂`, has degree at most `D₁ + D₂`.

## References

* R. Elman, N. Karpenko, A. Merkurjev, *The Algebraic and Geometric Theory of Quadratic Forms*,
  Lemma 7.15.
-/

public section

open QuadraticMap

open scoped Polynomial

namespace QuadraticForm

variable {K : Type*} [CommRing K] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {Q : QuadraticForm K (ι → K)}

/-- **Anisotropy over polynomial rings**: a quadratic form `Q` over a commutative ring `K` is
anisotropic over the polynomial ring `K[T]`, in any set `σ` of variables, exactly when it is
anisotropic over `K` (Elman--Karpenko--Merkurjev, Lemma 7.15). -/
@[simp]
theorem anisotropic_extendScalars_mvPolynomial_iff {σ : Type*} :
    (extendScalars (MvPolynomial σ K) Q).Anisotropic ↔ Q.Anisotropic := by
  rw [anisotropic_extendScalars_iff_map_toMvPolynomial,
    Q.toMvPolynomial_isHomogeneous.anisotropic_map_algebraMap_mvPolynomial_iff,
    anisotropic_toMvPolynomial_iff]

/-- **Anisotropy over a polynomial ring in one variable**: a quadratic form `Q` is anisotropic over
`K[t]` exactly when it is anisotropic over `K`. -/
@[simp]
theorem anisotropic_extendScalars_polynomial_iff :
    (extendScalars K[X] Q).Anisotropic ↔ Q.Anisotropic := by
  rw [anisotropic_extendScalars_iff_map_toMvPolynomial,
    Q.toMvPolynomial_isHomogeneous.anisotropic_map_algebraMap_polynomial_iff,
    anisotropic_toMvPolynomial_iff]

/-- **Anisotropic forms stay anisotropic over purely transcendental extensions**
(Elman--Karpenko--Merkurjev, Lemma 7.15): a quadratic form `Q` over a commutative ring `K` is
anisotropic over the total ring of fractions `L = K(T)` of `K[T]` (the rational function field when
`K` is a domain), in any set `σ` of variables, exactly when it is anisotropic over `K`. -/
theorem anisotropic_extendScalars_isFractionRing_mvPolynomial_iff (σ L : Type*) [CommRing L]
    [Algebra K L] [Algebra (MvPolynomial σ K) L] [IsScalarTower K (MvPolynomial σ K) L]
    [IsFractionRing (MvPolynomial σ K) L] :
    (extendScalars L Q).Anisotropic ↔ Q.Anisotropic := by
  rw [anisotropic_extendScalars_iff_map_toMvPolynomial,
    Q.toMvPolynomial_isHomogeneous.anisotropic_map_algebraMap_isFractionRing_mvPolynomial_iff σ L,
    anisotropic_toMvPolynomial_iff]

/-- **Anisotropic forms stay anisotropic over a rational function field in one variable**
(Elman--Karpenko--Merkurjev, Lemma 7.15): a quadratic form `Q` is anisotropic over the total ring
of fractions `L = K(t)` of `K[t]` (the rational function field when `K` is a domain) exactly when
it is anisotropic over `K`. -/
theorem anisotropic_extendScalars_isFractionRing_polynomial_iff (L : Type*) [CommRing L]
    [Algebra K L] [Algebra K[X] L] [IsScalarTower K K[X] L] [IsFractionRing K[X] L] :
    (extendScalars L Q).Anisotropic ↔ Q.Anisotropic := by
  rw [anisotropic_extendScalars_iff_map_toMvPolynomial,
    Q.toMvPolynomial_isHomogeneous.anisotropic_map_algebraMap_isFractionRing_polynomial_iff L,
    anisotropic_toMvPolynomial_iff]

/-- The simp form of `anisotropic_extendScalars_isFractionRing_mvPolynomial_iff` for the model
`FractionRing (MvPolynomial σ K)` of `K(T)`. -/
@[simp]
theorem anisotropic_extendScalars_fractionRing_mvPolynomial_iff {σ : Type*} :
    (extendScalars (FractionRing (MvPolynomial σ K)) Q).Anisotropic ↔ Q.Anisotropic :=
  anisotropic_extendScalars_isFractionRing_mvPolynomial_iff σ _

/-- The simp form of `anisotropic_extendScalars_isFractionRing_polynomial_iff` for the field
`RatFunc K` of rational functions over a domain `K`. -/
@[simp]
theorem anisotropic_extendScalars_ratFunc_iff [IsDomain K] :
    (extendScalars (RatFunc K) Q).Anisotropic ↔ Q.Anisotropic :=
  anisotropic_extendScalars_isFractionRing_polynomial_iff _

open Polynomial in
/-- A bilinear form with constant coefficients, evaluated at polynomial vectors of degrees at most
`D₁` and `D₂`, has degree at most `D₁ + D₂`. -/
theorem _root_.Matrix.natDegree_toBilin'_map_le {K : Type*} [CommRing K] (M : Matrix ι ι K)
    {x y : ι → K[X]} {D₁ D₂ : ℕ}
    (hx : ∀ i, (x i).natDegree ≤ D₁) (hy : ∀ i, (y i).natDegree ≤ D₂) :
    (Matrix.toBilin' (M.map (algebraMap K K[X])) x y).natDegree ≤ D₁ + D₂ := by
  rw [Matrix.toBilin'_apply]
  refine natDegree_sum_le_of_forall_le _ _ fun i _ ↦ natDegree_sum_le_of_forall_le _ _ fun j _ ↦ ?_
  refine (natDegree_mul_le).trans (add_le_add ((natDegree_mul_le).trans ?_) (hy j))
  rw [Matrix.map_apply, algebraMap_eq, natDegree_C, add_zero]
  exact hx i

end QuadraticForm
