/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Measure.Moments
public import TauCeti.RingTheory.PowerSeries.SmoothingSeries

/-!
# The moments of the smoothed Bernoulli measure on `ℤ_p`

Let `a` be a natural number prime to `p`. The smoothed Bernoulli measure `μ_a` on `ℤ_p` is the
measure whose Amice transform `∫ (1 + T) ^ x dμ_a` is the smoothing series `F_a`, the power series
with `T f_a F_a = f_a - a` for the cyclotomic series `f_a = ∑_{i < a} (1 + T) ^ i`. Formally
`F_a = 1 / T - a / ((1 + T) ^ a - 1)`, the generating function of the Bernoulli numbers smoothed by
`a`. This file computes its ordinary moments:

`∫ x ^ k dμ_a = (1 - a ^ (k + 1)) B_(k+1) / (k + 1)`  for `k ≥ 0`, with `B₁ = -1/2`.

These are the values `(1 - a ^ (k + 1)) ζ(-k)` up to the sign `(-1) ^ k`; they are the numbers that
the Kubota–Leopoldt zeta function interpolates, after removing the smoothing factor and the Euler
factor at `p`.

Since the Amice transform is injective on integral measures, a measure is characterized by the
equation `T f_a A_μ = f_a - a` for its Amice transform; the moment formulas are stated for every
measure satisfying it. Such a measure exists: Mathlib's inverse Amice transform of `F_a`
(`AbstractMeasure.ordinaryMoment_invTransform_smoothingSeries`).

The proof reads the moments off from `F_a (exp T - 1)`, through
`AbstractMeasure.ordinaryMoment_smul_one_eq_factorial_coeff`, and
`PowerSeries.factorial_mul_coeff_subst_exp_sub_one_smoothingSeries`.

## Main results

* `AbstractMeasure.ordinaryMoment_smul_one_eq_smoothingMoment`: the moments of a measure with
  values in a `ℚ`-algebra whose Amice transform is `F_a`.
* `AbstractMeasure.ordinaryMoment_eq_smoothingMoment`: the moments of an integral measure whose
  Amice transform is `F_a`, compared in `ℚ_p`.
* `AbstractMeasure.ordinaryMoment_invTransform_smoothingSeries`: the moments of the inverse Amice
  transform of `F_a`.

## References

* J. Rodrigues Jacinto and C. Williams, *An introduction to p-adic L-functions*, Essential Number
  Theory 4 (2025), Definition 4.5 and Proposition 4.6.
-/

public noncomputable section

open scoped AbstractMeasure PowerSeries

open PowerSeries TauCeti

variable {p : ℕ} [Fact p.Prime]

namespace AbstractMeasure

variable {R : Type*} [CommRing R] [TopologicalSpace R]
  [Algebra ℤ_[p] R] [ContinuousSMul ℤ_[p] R] [IsTopologicalRing R] [Algebra ℚ R]

/-- **Moments of the smoothed Bernoulli measure**: if the Amice transform `A` of a measure `μ` on
`ℤ_p` with values in a `ℚ`-algebra satisfies `T f_a A = f_a - a`, so that it is the smoothing
series `F_a`, then `μ (x ^ k) = (1 - a ^ (k + 1)) B_(k+1) / (k + 1)`. -/
theorem ordinaryMoment_smul_one_eq_smoothingMoment (μ : D(ℤ_[p], R)) {a : ℕ}
    (ha : IsUnit (a : R))
    (hμ : X * cyclotomicSeries a * μ.amiceTransform = cyclotomicSeries a - C (a : R)) (k : ℕ) :
    μ ((ContinuousMap.id ℤ_[p] • 1 : C(ℤ_[p], R)) ^ k) = algebraMap ℚ R (smoothingMoment a k) := by
  rw [ordinaryMoment_smul_one_eq_factorial_coeff, (eq_smoothingSeries_iff ha).2 hμ,
    factorial_mul_coeff_subst_exp_sub_one_smoothingSeries]

/-- **Moments of the integral smoothed Bernoulli measure**: if the Amice transform `A` of a
`ℤ_p`-valued measure `μ` on `ℤ_p` satisfies `T f_a A = f_a - a`, then, in `ℚ_p`,
`μ (x ^ k) = (1 - a ^ (k + 1)) B_(k+1) / (k + 1)`. -/
theorem ordinaryMoment_eq_smoothingMoment (μ : D(ℤ_[p], ℤ_[p])) {a : ℕ}
    (ha : IsUnit (a : ℤ_[p]))
    (hμ : X * cyclotomicSeries a * μ.amiceTransform = cyclotomicSeries a - C (a : ℤ_[p]))
    (k : ℕ) :
    (μ (ContinuousMap.id ℤ_[p] ^ k) : ℚ_[p]) = smoothingMoment a k := by
  rw [ordinaryMoment_eq_factorial_coeff, (eq_smoothingSeries_iff ha).2 hμ, map_smoothingSeries,
    factorial_mul_coeff_subst_exp_sub_one_smoothingSeries, eq_ratCast]

/-- The inverse Amice transform of the smoothing series `F_a` is a `ℤ_p`-valued measure with
moments `(1 - a ^ (k + 1)) B_(k+1) / (k + 1)`. -/
theorem ordinaryMoment_invTransform_smoothingSeries {a : ℕ} (ha : IsUnit (a : ℤ_[p])) (k : ℕ) :
    (invTransform (smoothingSeries a ha) (ContinuousMap.id ℤ_[p] ^ k) : ℚ_[p]) =
      smoothingMoment a k :=
  ordinaryMoment_eq_smoothingMoment _ ha
    (by rw [amiceTransform_invTransform, smoothingSeries_spec]) k

end AbstractMeasure
