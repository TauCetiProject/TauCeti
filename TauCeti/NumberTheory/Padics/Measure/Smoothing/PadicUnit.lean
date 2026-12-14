/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Bernoulli
public import TauCeti.NumberTheory.Padics.Measure.Dilation
public import TauCeti.NumberTheory.Padics.Measure.Moments
public import TauCeti.RingTheory.PowerSeries.CyclotomicSeries
import TauCeti.RingTheory.PowerSeries.SmoothingSeries

/-!
# The smoothed Bernoulli measure of a `p`-adic unit

For a natural number `a` prime to `p`, the smoothed Bernoulli measure `μ_a` on `ℤ_p` is the
integral measure whose Amice transform `∫ (1 + T) ^ x dμ_a` is the smoothing series `F_a`, the
solution of `T f_a F_a = f_a - a` for `f_a = ((1 + T) ^ a - 1) / T`. Both series make sense for an
arbitrary unit `u` of `ℤ_p`: the binomial series `(1 + T) ^ u` has integral coefficients
`choose u n`, so `q_u = ((1 + T) ^ u - 1) / T` is a power series over `ℤ_p` with constant
coefficient `u`, and the binomial smoothing series `F_u` with `T q_u F_u = q_u - u` is integral.
This file defines the smoothed Bernoulli measure of a `p`-adic unit,

`μ_u = padicSmoothedMeasure u`, the integral measure with Amice transform `F_u`,

and proves:

* agreement with `μ_a` at natural units: the Amice transform of `μ_u` satisfies
  `T f_a A = f_a - a` when `u = a`, which is the hypothesis of the moment, unit-restriction and
  residue theorems for `μ_a`;
* its mass: `2 μ_u(1) = u - 1`;
* its moments: `μ_u(x ^ k) = (1 - u ^ (k + 1)) B_(k+1) / (k + 1)` in `ℚ_p`, with `B₁ = -1/2`;
* the cocycle `μ_(u v) = μ_u + u σ_u μ_v`, where `σ_u` is pushforward by multiplication by `u`;
* the values `μ_1 = 0` and `μ_(-1) = -δ_0`.

The cocycle comes from the formal identity `F_(u v) = F_u + u F_v((1 + T) ^ u - 1)`
(`PowerSeries.binomialSmoothingSeries_mul`) and the action of `σ_u` on Amice transforms by the
substitution `T ↦ (1 + T) ^ u - 1` (`AbstractMeasure.amiceTransform_map_mulLeft`). The scalar `u`
is essential: on moments, `σ_u` multiplies `μ_v(x ^ k)` by `u ^ k`, and the cocycle reads
`(1 - (u v) ^ (k + 1)) = (1 - u ^ (k + 1)) + u ^ (k + 1) (1 - v ^ (k + 1))` after removing the
common Bernoulli factor.

## Main definitions

* `TauCeti.padicSmoothedMeasure u`: the smoothed Bernoulli measure of `u ∈ ℤ_pˣ`.

## Main results

* `TauCeti.eq_padicSmoothedMeasure_iff`: `μ_u` is the unique integral measure whose Amice
  transform `A` satisfies `T q_u A = q_u - u`.
* `TauCeti.X_mul_cyclotomicSeries_mul_amiceTransform_padicSmoothedMeasure`: agreement with
  the natural-parameter smoothing equation.
* `TauCeti.two_mul_padicSmoothedMeasure_apply_one`: the mass `(u - 1) / 2`.
* `TauCeti.ordinaryMoment_padicSmoothedMeasure`: the moments.
* `TauCeti.padicSmoothedMeasure_mul`: the cocycle `μ_(u v) = μ_u + u σ_u μ_v`.

## References

* J. Rodrigues Jacinto and C. Williams, *An introduction to p-adic L-functions*, Essential Number
  Theory 4 (2025), Proposition 4.4, Definition 4.5, Proposition 4.6 and §4.3.
-/

public noncomputable section

open PowerSeries
open scoped AbstractMeasure

variable {p : ℕ} [Fact p.Prime]

namespace TauCeti

open AbstractMeasure

/-- The **smoothed Bernoulli measure of a `p`-adic unit** `u`: the integral measure `μ_u` on `ℤ_p`
whose Amice transform is the binomial smoothing series `F_u`, the solution of `T q_u F_u = q_u - u`
for `q_u = ((1 + T) ^ u - 1) / T` (`TauCeti.eq_padicSmoothedMeasure_iff`). At a natural
unit `a` it is the smoothed Bernoulli measure `μ_a` with Amice transform `F_a`
(`TauCeti.X_mul_cyclotomicSeries_mul_amiceTransform_padicSmoothedMeasure`). -/
def padicSmoothedMeasure (u : ℤ_[p]ˣ) : D(ℤ_[p], ℤ_[p]) :=
  invTransform (binomialSmoothingSeries (u : ℤ_[p]) (by simp))

/-- The Amice transform of `μ_u` is the binomial smoothing series `F_u`. -/
@[simp]
theorem amiceTransform_padicSmoothedMeasure (u : ℤ_[p]ˣ) :
    (padicSmoothedMeasure u).amiceTransform =
      binomialSmoothingSeries (u : ℤ_[p]) (by simp) :=
  amiceTransform_invTransform _

/-- **Characterization of `μ_u`**: an integral measure on `ℤ_p` is the smoothed Bernoulli measure
of `u` if and only if its Amice transform `A` satisfies `T q_u A = q_u - u`. -/
theorem eq_padicSmoothedMeasure_iff {u : ℤ_[p]ˣ} {μ : D(ℤ_[p], ℤ_[p])} :
    μ = padicSmoothedMeasure u ↔
      X * binomialCyclotomicSeries ℤ_[p] (u : ℤ_[p]) * μ.amiceTransform =
        binomialCyclotomicSeries ℤ_[p] (u : ℤ_[p]) - C (u : ℤ_[p]) := by
  rw [← injective_amiceTransform.eq_iff, amiceTransform_padicSmoothedMeasure,
    eq_binomialSmoothingSeries_iff, Algebra.algebraMap_self, RingHom.id_apply]

/-- **Agreement at natural units**: if `u` is the natural number `a`, the Amice transform `A` of
`μ_u` satisfies `T f_a A = f_a - a`, so `μ_u` is the smoothed Bernoulli measure `μ_a`. -/
theorem X_mul_cyclotomicSeries_mul_amiceTransform_padicSmoothedMeasure {u : ℤ_[p]ˣ} {a : ℕ}
    (hu : (u : ℤ_[p]) = a) :
    X * cyclotomicSeries a * (padicSmoothedMeasure u).amiceTransform =
      cyclotomicSeries a - C (a : ℤ_[p]) := by
  have h := eq_padicSmoothedMeasure_iff.1 (rfl : padicSmoothedMeasure u = _)
  rwa [hu, binomialCyclotomicSeries_natCast] at h

/-- The mass of the smoothed Bernoulli measure of `u` is `(u - 1) / 2`: `2 μ_u(1) = u - 1`, with
no division by `2`. -/
theorem two_mul_padicSmoothedMeasure_apply_one (u : ℤ_[p]ˣ) :
    2 * padicSmoothedMeasure u 1 = u - 1 := by
  rw [← constantCoeff_amiceTransform, amiceTransform_padicSmoothedMeasure,
    two_mul_constantCoeff_binomialSmoothingSeries, Algebra.algebraMap_self, RingHom.id_apply]

/-- **Moments of the smoothed Bernoulli measure of a `p`-adic unit**: in `ℚ_p`,
`μ_u(x ^ k) = (1 - u ^ (k + 1)) B_(k+1) / (k + 1)`, with Mathlib's `bernoulli` (so `B₁ = -1/2`). -/
theorem ordinaryMoment_padicSmoothedMeasure (u : ℤ_[p]ˣ) (k : ℕ) :
    (padicSmoothedMeasure u (ContinuousMap.id ℤ_[p] ^ k) : ℚ_[p]) =
      (1 - ((u : ℤ_[p]) : ℚ_[p]) ^ (k + 1)) * ((bernoulli (k + 1) / (k + 1) : ℚ) : ℚ_[p]) := by
  have hmap := map_binomialSmoothingSeries (Algebra.ofId ℤ_[p] ℚ_[p]) (r := (u : ℤ_[p])) (by simp)
  rw [Algebra.toRingHom_ofId] at hmap
  rw [ordinaryMoment_eq_factorial_coeff, amiceTransform_padicSmoothedMeasure, hmap,
    factorial_mul_coeff_subst_exp_sub_one_binomialSmoothingSeries, PadicInt.algebraMap_apply,
    eq_ratCast]

@[simp]
theorem padicSmoothedMeasure_one : padicSmoothedMeasure (1 : ℤ_[p]ˣ) = 0 := by
  rw [eq_comm, eq_padicSmoothedMeasure_iff]
  simp

/-- At the unit `-1` the smoothed Bernoulli measure is `-δ_0`: its Amice transform is the constant
`F_(-1) = -1`. -/
theorem padicSmoothedMeasure_neg_one : padicSmoothedMeasure (-1 : ℤ_[p]ˣ) = -dirac ℤ_[p] 0 := by
  refine injective_amiceTransform ?_
  rw [amiceTransform_padicSmoothedMeasure, map_neg, amiceTransform_dirac, binomialSeries_zero]
  simpa using binomialSmoothingSeries_neg_one (R := ℤ_[p]) (A := ℤ_[p]) (by simp)

/-- **The cocycle of the smoothed Bernoulli measures**: `μ_(u v) = μ_u + u σ_u μ_v`, where `σ_u`
is the pushforward by multiplication by `u`. -/
theorem padicSmoothedMeasure_mul (u v : ℤ_[p]ˣ) :
    padicSmoothedMeasure (u * v) = padicSmoothedMeasure u +
      (u : ℤ_[p]) • map (ContinuousMap.mulLeft (u : ℤ_[p])) (padicSmoothedMeasure v) := by
  refine injective_amiceTransform ?_
  simp only [map_add, map_smul, amiceTransform_map_mulLeft, amiceTransform_padicSmoothedMeasure,
    Units.val_mul]
  rw [binomialSmoothingSeries_mul (by simp) (by simp), Algebra.algebraMap_self, RingHom.id_apply,
    smul_eq_C_mul]

end TauCeti

section Examples

open TauCeti

/-- At `p = 3` the units `2` and `4` give first moments `μ_2(x) = -1/4`, `μ_4(x) = -5/4` and
`μ_8(x) = -21/4`. These match the cocycle `μ_8 = μ_2 + 2 σ_2 μ_4` at the test `x`, where `σ_2`
contributes a second factor `2`: `-21/4 = -1/4 + 2² (-5/4)`. -/
example (u v : ℤ_[3]ˣ) (hu : (u : ℤ_[3]) = (2 : ℕ)) (hv : (v : ℤ_[3]) = (4 : ℕ)) :
    (padicSmoothedMeasure (u * v) (ContinuousMap.id ℤ_[3] ^ 1) : ℚ_[3]) = -21 / 4 ∧
      (padicSmoothedMeasure u (ContinuousMap.id ℤ_[3] ^ 1) : ℚ_[3]) +
        2 ^ 2 * (padicSmoothedMeasure v (ContinuousMap.id ℤ_[3] ^ 1) : ℚ_[3]) = -21 / 4 := by
  simp only [ordinaryMoment_padicSmoothedMeasure, Units.val_mul, hu, hv, PadicInt.coe_mul,
    PadicInt.coe_natCast]
  norm_num

end Examples
