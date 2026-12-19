/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Measure.AmiceOperators
public import TauCeti.NumberTheory.Padics.Measure.Smoothing.Moments
public import TauCeti.NumberTheory.Padics.Measure.Translation
import TauCeti.NumberTheory.Padics.Measure.FrobeniusTrace
import TauCeti.NumberTheory.Padics.PadicInt.Basic
import TauCeti.RingTheory.PowerSeries.Binomial.Basic

/-!
# The smoothed Bernoulli measure on the units and its inverse-weight numerator

Let `a` be a natural number prime to `p`, and let `μ_a` be the smoothed Bernoulli measure on
`ℤ_p`, the integral measure whose Amice transform is the smoothing series `F_a`, characterized by
`T f_a F_a = f_a - a` for the cyclotomic series `f_a = ∑_{i < a} (1 + T) ^ i`. This file shows
that `μ_a` is fixed by the operator `ψ`, and deduces the two measures obtained from it on the
units `ℤ_pˣ`:

* the unit restriction `ρ_a = (1 - φ ψ) μ_a`, which is therefore `μ_a - φ μ_a`, and whose moments
  acquire the Euler factor at `p`:

  `ρ_a (x ^ k) = (1 - p ^ k) (1 - a ^ (k + 1)) B_(k+1) / (k + 1)`;

* the inverse-weight numerator `ν_a = J μ_a`, the unit restriction weighted by `x⁻¹`, with
  `x ν_a = ρ_a`, so that its moments are those of `ρ_a` shifted by one:

  `ν_a (x ^ (k + 1)) = (1 - p ^ k) (1 - a ^ (k + 1)) B_(k+1) / (k + 1)`.

Up to the smoothing factor `1 - a ^ (k + 1)` and the sign `(-1) ^ k`, these are the values
`(1 - p ^ k) ζ(-k)` that the Kubota–Leopoldt zeta function interpolates. The measure `ν_a` is
supported on `ℤ_pˣ`, and it is the numerator of the zeta pseudomeasure `ζ_p`: on `ℤ_pˣ`,
`ν_a = (δ_a - 1) ζ_p`.

The invariance `ψ μ_a = μ_a` is proved on Amice transforms, for the binomial smoothing series
`F_u` of every unit `u` of `ℤ_p`, with `X q_u F_u = q_u - u` and `X q_u = (1 + T) ^ u - 1`; the
natural parameter `a` is the special case `u = a`. Since `ψ` is semilinear,
`ψ ((1 + T) ^ (p u) F) = (1 + T) ^ u ψ F` (`TauCeti.psiSeries_binomialSeries_mul_mul`), the
series `ψ F_u` satisfies `((1 + T) ^ u - 1) ψ F_u = ψ (((1 + T) ^ (p u) - 1) F_u)`. Writing
`(1 + T) ^ (p u) - 1 = S ((1 + T) ^ u - 1)` with `S = ∑_{j < p} (1 + T) ^ (j u)`, the right side is
`ψ (S q_u) - u ψ S = ψ q_(p u) - u = q_u - u`: `ψ` kills `(1 + T) ^ (j u)` for `0 < j < p`, and
`ψ q_(p u) = q_u` follows from `q_(p u) = f_p · q_u((1 + T) ^ p - 1)` and the projection formula
`TauCeti.psiSeries_phi_mul`. By uniqueness of the smoothing series, `ψ F_u = F_u`. No inverse of
`T` is used.

## Main results

* `TauCeti.psiSeries_binomialCyclotomicSeries_mul`: `ψ q_(p u) = q_u` for every `u ∈ ℤ_p`.
* `TauCeti.psiSeries_binomialSmoothingSeries`: `ψ F_u = F_u` for every unit `u` of `ℤ_p`.
* `TauCeti.psiSeries_cyclotomicSeries_mul`: `ψ f_(p a) = f_a`.
* `TauCeti.psiSeries_smoothingSeries`: `ψ F_a = F_a`.
* `AbstractMeasure.psiMeasure_eq_self_of_smoothing`: `ψ μ_a = μ_a`.
* `AbstractMeasure.unitRestriction_eq_sub_phiMeasure_of_smoothing`: `ρ_a = μ_a - φ μ_a`.
* `AbstractMeasure.amiceTransform_unitRestriction_of_smoothing`: the Amice transform of `ρ_a` is
  `F_a - F_a ((1 + T) ^ p - 1)`.
* `AbstractMeasure.ordinaryMoment_unitRestriction_eq_one_sub_pow_mul_smoothingMoment`: the
  moments of `ρ_a`.
* `AbstractMeasure.ordinaryMoment_inverseWeight_eq_one_sub_pow_mul_smoothingMoment`: the positive
  moments of `ν_a`.

## References

* J. Rodrigues Jacinto and C. Williams, *An introduction to p-adic L-functions*, Essential Number
  Theory 4 (2025), Lemma 4.7, Proposition 4.8 and equation (4-3).
-/

public noncomputable section

open Finset PowerSeries
open scoped AbstractMeasure

variable {p : ℕ} [Fact p.Prime]

namespace TauCeti

open AbstractMeasure

/-- `ψ` kills every power `(1 + T) ^ (j u)` with `0 < j < p` when `u` is a unit of `ℤ_p`, so it
sends the sum of these powers over `j < p` to `1`. -/
private theorem psiSeries_sum_binomialSeries_pow {u : ℤ_[p]} (hu : IsUnit u) :
    psiSeries p (∑ j ∈ range p, binomialSeries ℤ_[p] u ^ j) = 1 := by
  have hp := (Fact.out : p.Prime)
  rw [map_sum, sum_eq_single_of_mem 0 (mem_range.2 hp.pos)]
  · simp
  · intro j hj hj0
    rw [← binomialPow_one_add_X, pow_binomialPow (by simp), binomialPow_one_add_X,
      psiSeries_binomialSeries_of_not_dvd]
    -- the side condition `¬ p ∣ j • u`
    rw [nsmul_eq_mul, hu.dvd_mul_right, ← pow_one (p : ℤ_[p]), PadicInt.pow_p_dvd_natCast_iff,
      pow_one]
    exact fun h ↦ hj0 (Nat.eq_zero_of_dvd_of_lt h (mem_range.1 hj))

/-- `ψ` sends the binomial cyclotomic series `q_(p u)` to `q_u`, for every `u ∈ ℤ_p`. -/
theorem psiSeries_binomialCyclotomicSeries_mul (u : ℤ_[p]) :
    psiSeries p (binomialCyclotomicSeries ℤ_[p] ((p : ℤ_[p]) * u)) =
      binomialCyclotomicSeries ℤ_[p] u := by
  -- `q_(p u) = f_p · q_u((1 + T) ^ p - 1)`, and `ψ f_p = 1`
  have hp : psiSeries p (cyclotomicSeries p) = 1 := by
    simpa [cyclotomicSeries_def] using psiSeries_sum_binomialSeries_pow (p := p) isUnit_one
  rw [binomialCyclotomicSeries_mul, binomialSeries_nat, binomialCyclotomicSeries_natCast,
    mul_comm, psiSeries_phi_mul, hp, mul_one]

/-- `ψ` sends the cyclotomic series `f_(p a)` to `f_a`. -/
theorem psiSeries_cyclotomicSeries_mul (a : ℕ) :
    psiSeries p (cyclotomicSeries (p * a)) = cyclotomicSeries a := by
  have h := psiSeries_binomialCyclotomicSeries_mul (p := p) (a : ℤ_[p])
  rwa [← Nat.cast_mul, binomialCyclotomicSeries_natCast, binomialCyclotomicSeries_natCast] at h

/-- **`ψ` fixes the binomial smoothing series**: for a unit `u` of `ℤ_p`, `ψ F_u = F_u`. -/
theorem psiSeries_binomialSmoothingSeries {u : ℤ_[p]} (hu : IsUnit (algebraMap ℤ_[p] ℤ_[p] u)) :
    psiSeries p (binomialSmoothingSeries u hu) = binomialSmoothingSeries u hu := by
  set F := binomialSmoothingSeries u hu
  set S : ℤ_[p]⟦X⟧ := ∑ j ∈ range p, binomialSeries ℤ_[p] u ^ j
  -- `(1 + T) ^ (p u) - 1 = S ((1 + T) ^ u - 1)`, hence `q_(p u) = S q_u`
  have hS : S * (binomialSeries ℤ_[p] u - 1) = binomialSeries ℤ_[p] ((p : ℤ_[p]) * u) - 1 := by
    rw [geom_sum_mul, ← binomialPow_one_add_X, pow_binomialPow (by simp), binomialPow_one_add_X,
      nsmul_eq_mul]
  have hSq : S * binomialCyclotomicSeries ℤ_[p] u =
      binomialCyclotomicSeries ℤ_[p] ((p : ℤ_[p]) * u) := X_mul_cancel <| by
    rw [mul_left_comm, X_mul_binomialCyclotomicSeries, hS, X_mul_binomialCyclotomicSeries]
  -- multiplying the defining equation `((1 + T) ^ u - 1) F = q_u - u` of `F` by `S`
  have hF := binomialSmoothingSeries_spec u hu
  rw [Algebra.algebraMap_self, RingHom.id_apply] at hF
  have hSF : (binomialSeries ℤ_[p] ((p : ℤ_[p]) * u) - 1) * F =
      binomialCyclotomicSeries ℤ_[p] ((p : ℤ_[p]) * u) - C u * S := by
    rw [← hS, ← hSq, ← X_mul_binomialCyclotomicSeries]
    linear_combination S * hF
  -- apply `ψ`: it is semilinear for `(1 + T) ^ (p u)`, sends `q_(p u)` to `q_u` and `S` to `1`
  rw [eq_binomialSmoothingSeries_iff, X_mul_binomialCyclotomicSeries, Algebra.algebraMap_self,
    RingHom.id_apply, sub_one_mul, ← psiSeries_binomialSeries_mul_mul, ← map_sub, ← sub_one_mul,
    hSF, map_sub, psiSeries_binomialCyclotomicSeries_mul, ← smul_eq_C_mul, map_smul,
    psiSeries_sum_binomialSeries_pow (by simpa using hu), smul_eq_C_mul, mul_one]

/-- **`ψ` fixes the smoothing series**: for `a` prime to `p`, `ψ F_a = F_a`. -/
theorem psiSeries_smoothingSeries {a : ℕ} (ha : IsUnit (a : ℤ_[p])) :
    psiSeries p (smoothingSeries a ha) = smoothingSeries a ha := by
  have h := psiSeries_binomialSmoothingSeries (p := p) (u := (a : ℤ_[p])) (by simpa using ha)
  rwa [binomialSmoothingSeries_natCast] at h

end TauCeti

namespace AbstractMeasure

open TauCeti

variable (μ : D(ℤ_[p], ℤ_[p])) {a : ℕ} (ha : IsUnit (a : ℤ_[p]))
  (hμ : X * cyclotomicSeries a * μ.amiceTransform = cyclotomicSeries a - C (a : ℤ_[p]))
include ha hμ

/-- **`ψ` fixes the smoothed Bernoulli measure**: if the Amice transform `A` of an integral measure
`μ` on `ℤ_p` satisfies `T f_a A = f_a - a`, then `ψ μ = μ`. -/
theorem psiMeasure_eq_self_of_smoothing : psiMeasure μ = μ := by
  refine injective_amiceTransform ?_
  rw [← psiSeries_amiceTransform, (eq_smoothingSeries_iff ha).2 hμ, psiSeries_smoothingSeries]

/-- The unit restriction of the smoothed Bernoulli measure is `μ - φ μ`. -/
theorem unitRestriction_eq_sub_phiMeasure_of_smoothing : unitRestriction μ = μ - phiMeasure μ := by
  rw [unitRestriction_eq_id_sub_phiMeasure_comp_psiMeasure, LinearMap.sub_apply,
    LinearMap.id_apply, LinearMap.comp_apply, psiMeasure_eq_self_of_smoothing μ ha hμ]

/-- The unit restriction of the smoothed Bernoulli measure integrates `f` to `μ f - (φ μ) f`. -/
theorem unitRestriction_apply_of_smoothing (f : C(ℤ_[p], ℤ_[p])) :
    unitRestriction μ f = μ f - phiMeasure μ f := by
  rw [eq_sub_iff_add_eq, ← add_apply, unitRestriction_eq_sub_phiMeasure_of_smoothing μ ha hμ,
    sub_add_cancel]

/-- The Amice transform of the unit restriction of the smoothed Bernoulli measure is
`F_a - F_a ((1 + T) ^ p - 1)`. -/
theorem amiceTransform_unitRestriction_of_smoothing :
    (unitRestriction μ).amiceTransform =
      smoothingSeries a ha - (smoothingSeries a ha).subst ((1 + X : ℤ_[p]⟦X⟧) ^ p - 1) := by
  rw [unitRestriction_eq_sub_phiMeasure_of_smoothing μ ha hμ, map_sub, amiceTransform_phiMeasure,
    (eq_smoothingSeries_iff ha).2 hμ]

/-- The unit restriction of the smoothed Bernoulli measure has total mass zero. -/
theorem unitRestriction_apply_one_of_smoothing : unitRestriction μ 1 = 0 := by
  rw [unitRestriction_apply_of_smoothing μ ha hμ, phiMeasure_apply_one, sub_self]

/-- **Moments of the smoothed Bernoulli measure on the units**: if the Amice transform `A` of an
integral measure `μ` on `ℤ_p` satisfies `T f_a A = f_a - a`, then its unit restriction has
moments `(1 - p ^ k) (1 - a ^ (k + 1)) B_(k+1) / (k + 1)`, compared in `ℚ_p`. -/
theorem ordinaryMoment_unitRestriction_eq_one_sub_pow_mul_smoothingMoment (k : ℕ) :
    (unitRestriction μ (ContinuousMap.id ℤ_[p] ^ k) : ℚ_[p]) =
      (1 - (p : ℚ_[p]) ^ k) * smoothingMoment a k := by
  rw [unitRestriction_apply_of_smoothing μ ha hμ, phiMeasure_apply_id_pow,
    PadicInt.coe_sub, PadicInt.coe_mul, ordinaryMoment_eq_smoothingMoment μ ha hμ]
  push_cast
  ring

/-- **Moments of the inverse-weight numerator**: if the Amice transform `A` of an integral measure
`μ` on `ℤ_p` satisfies `T f_a A = f_a - a`, then `J μ`, its unit restriction weighted by `x⁻¹`, has
moments `(J μ) (x ^ (k + 1)) = (1 - p ^ k) (1 - a ^ (k + 1)) B_(k+1) / (k + 1)`, compared in
`ℚ_p`. -/
theorem ordinaryMoment_inverseWeight_eq_one_sub_pow_mul_smoothingMoment (k : ℕ) :
    (inverseWeight μ (ContinuousMap.id ℤ_[p] ^ (k + 1)) : ℚ_[p]) =
      (1 - (p : ℚ_[p]) ^ k) * smoothingMoment a k := by
  have hid : (ContinuousMap.id ℤ_[p] • 1 : C(ℤ_[p], ℤ_[p])) = ContinuousMap.id ℤ_[p] := by
    ext x
    simp
  rw [← ordinaryMoment_unitRestriction_eq_one_sub_pow_mul_smoothingMoment μ ha hμ,
    ← weight_id_smul_one_inverseWeight, weight_apply, hid, pow_succ']

end AbstractMeasure

section Examples

open AbstractMeasure TauCeti

/-- At `p = 3` and `a = 2` the unit restriction of the smoothed measure has first moment `1/2`,
although the smoothed measure itself has first moment `-1/4`. -/
example (μ : D(ℤ_[3], ℤ_[3])) (ha : IsUnit ((2 : ℕ) : ℤ_[3]))
    (hμ : X * cyclotomicSeries 2 * μ.amiceTransform = cyclotomicSeries 2 - C ((2 : ℕ) : ℤ_[3])) :
    (unitRestriction μ (ContinuousMap.id ℤ_[3] ^ 1) : ℚ_[3]) = 1 / 2 := by
  rw [ordinaryMoment_unitRestriction_eq_one_sub_pow_mul_smoothingMoment μ ha hμ,
    smoothingMoment_def, bernoulli_two]
  norm_num

/-- At `p = 2` and `a = 3` the inverse-weight numerator has second moment `2/3`; omitting the Euler
factor `1 - 2` would give `-2/3`. -/
example (μ : D(ℤ_[2], ℤ_[2])) (ha : IsUnit ((3 : ℕ) : ℤ_[2]))
    (hμ : X * cyclotomicSeries 3 * μ.amiceTransform = cyclotomicSeries 3 - C ((3 : ℕ) : ℤ_[2])) :
    (inverseWeight μ (ContinuousMap.id ℤ_[2] ^ (1 + 1)) : ℚ_[2]) = 2 / 3 := by
  rw [ordinaryMoment_inverseWeight_eq_one_sub_pow_mul_smoothingMoment μ ha hμ,
    smoothingMoment_def, bernoulli_two]
  norm_num

end Examples
