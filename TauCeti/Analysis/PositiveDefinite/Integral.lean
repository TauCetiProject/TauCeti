/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.PositiveDefinite.AddGroup

/-!
# Mixtures of positive-definite functions

A mixture `z ↦ ∫ F x z dμ(x)` of positive-definite functions `F x` against any measure `μ` is
positive definite, provided each `x ↦ F x z` is integrable. The Hermitian form of the mixture is
the integral of the Hermitian forms of the `F x`, and the integral of a function with values in
the closed cone `{w : ℂ | 0 ≤ w}` lies in that cone.

This is how covariance functions are built by averaging: scale mixtures of Gaussian covariances,
the Gamma mixtures behind the Matérn family, and averages of plane waves over a spectral measure,
as in the easy direction of Bochner's theorem. It complements the closure of positive-definite
functions under finite nonnegative combinations, products and pointwise limits.

## Main results

* `TauCeti.isPositiveDefinite_integral`: mixtures of positive-definite functions on an involutive
  additive monoid are positive definite.
* `TauCeti.isPositiveDefiniteSub_integral`: the same for the subtraction-form predicate on an
  additive commutative group.

## References

* C. Gaetan, X. Guyon, *Spatial Statistics and Modeling*, Springer, 2010, Proposition 1.1(5b),
  p. 4.
* E. Spodarev (ed.), *Stochastic Geometry, Spatial Statistics and Random Fields*, Lecture Notes in
  Mathematics 2068, Springer, 2013, Theorem 9.14, pp. 312–313.
-/

public section

open MeasureTheory
open scoped ComplexOrder

namespace TauCeti

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- **Mixtures of positive-definite functions.** If every `F x` is positive definite on an
involutive additive monoid and every `x ↦ F x z` is `μ`-integrable, then the mixture
`z ↦ ∫ F x z dμ(x)` is positive definite. -/
theorem isPositiveDefinite_integral {M : Type*} [AddMonoid M] [StarAddMonoid M] {F : X → M → ℂ}
    (hp : ∀ x, IsPositiveDefinite (F x)) (hi : ∀ z, Integrable (fun x ↦ F x z) μ) :
    IsPositiveDefinite fun z ↦ ∫ x, F x z ∂μ := by
  intro n c v
  -- The Hermitian form of the mixture is the integral of the Hermitian forms of the `F x`.
  have hform : ∑ i, ∑ j, c i * (starRingEnd ℂ) (c j) * ∫ x, F x (v i + star (v j)) ∂μ =
      ∫ x, ∑ i, ∑ j, c i * (starRingEnd ℂ) (c j) * F x (v i + star (v j)) ∂μ := by
    rw [integral_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ (hi _).const_mul _]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ (hi _).const_mul _]
    simp_rw [integral_const_mul]
  exact hform ▸ integral_nonneg fun x ↦ hp x n c v

/-- **Mixtures of positive-definite functions on an additive group.** If every `F x` is positive
definite and every `x ↦ F x z` is `μ`-integrable, then the mixture `z ↦ ∫ F x z dμ(x)` is
positive definite. -/
theorem isPositiveDefiniteSub_integral {G : Type*} [AddCommGroup G] {F : X → G → ℂ}
    (hp : ∀ x, IsPositiveDefiniteSub (F x)) (hi : ∀ z, Integrable (fun x ↦ F x z) μ) :
    IsPositiveDefiniteSub fun z ↦ ∫ x, F x z ∂μ :=
  isPositiveDefiniteSub_iff_isPositiveDefinite.2 <|
    isPositiveDefinite_integral (fun x ↦ (hp x).isPositiveDefinite) fun _ ↦ hi _

end TauCeti
