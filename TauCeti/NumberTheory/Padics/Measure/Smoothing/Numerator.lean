/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Measure.InverseWeight
public import TauCeti.NumberTheory.Padics.Measure.Smoothing.PadicUnit
public import TauCeti.NumberTheory.Padics.Measure.Units.Basic
import TauCeti.NumberTheory.Padics.Measure.CharacterIntegral
import TauCeti.NumberTheory.Padics.Measure.Smoothing.UnitRestriction

/-!
# The numerators of the smoothed Bernoulli measures of `p`-adic units

For a unit `u` of `ℤ_p`, let `μ_u = Units.padicSmoothedMeasure u` be the smoothed Bernoulli
measure, the integral measure on `ℤ_p` whose Amice transform `F_u` solves `T q_u F_u = q_u - u` for
`q_u = ((1 + T) ^ u - 1) / T`. This file shows that `ψ μ_u = μ_u`, and defines the two numerators
obtained from `μ_u` on the units:

* `ν_u = Units.padicSmoothedNumerator u = J μ_u`, the restriction of `μ_u` to `ℤ_pˣ` weighted by
  `x⁻¹`, a measure on `ℤ_p` supported on `ℤ_pˣ`;
* `λ_u = Units.padicIntrinsicNumerator u`, the same measure on the unit group `ℤ_pˣ` itself, whose
  extension by zero is `ν_u`.

Because `ψ μ_u = μ_u`, the unit restriction of `μ_u` is `μ_u - φ μ_u`, so its moments acquire the
Euler factor at `p`, and the positive moments of the numerators are

`λ_u (x ^ (k + 1)) = ν_u (x ^ (k + 1)) = (1 - p ^ k) (1 - u ^ (k + 1)) B_(k+1) / (k + 1)`.

Up to the smoothing factor `1 - u ^ (k + 1)` these are the values `(1 - p ^ k) ζ(-k)` that the
Kubota–Leopoldt zeta function interpolates: `λ_u` is the numerator of the zeta pseudomeasure in its
presentation with denominator `δ_u - 1`.

The numerators satisfy the cocycle relations

`ν_(u v) = ν_u + σ_u ν_v`,  `λ_(u v) = λ_u + δ_u * λ_v`,

where `σ_u` is pushforward by multiplication by `u` and `*` is convolution on `ℤ_pˣ`. They come from
the measure cocycle `μ_(u v) = μ_u + u σ_u μ_v`, since weighting by `x⁻¹` turns `σ_u` into
`u⁻¹ σ_u` and so cancels the scalar `u`. Commutativity of `ℤ_pˣ` then gives the cross-relation
`(δ_v - 1) λ_u = (δ_u - 1) λ_v`, which makes the quotient `λ_u / (δ_u - 1)` independent of `u`.

## Main definitions

* `Units.padicSmoothedNumerator u`: the inverse-weight numerator `ν_u = J μ_u` on `ℤ_p`.
* `Units.padicIntrinsicNumerator u`: the numerator `λ_u` on `ℤ_pˣ`.

## Main results

* `Units.psiMeasure_padicSmoothedMeasure`: `ψ μ_u = μ_u`.
* `Units.unitRestriction_padicSmoothedMeasure`: the unit restriction of `μ_u` is `μ_u - φ μ_u`.
* `Units.ordinaryMoment_unitRestriction_padicSmoothedMeasure`: its moments.
* `Units.weight_id_padicSmoothedNumerator`: `x ν_u` is the unit restriction of `μ_u`.
* `Units.ordinaryMoment_padicSmoothedNumerator`, `Units.ordinaryMoment_padicIntrinsicNumerator`:
  the positive moments of `ν_u` and `λ_u`.
* `Units.map_unitsVal_padicIntrinsicNumerator`: the extension of `λ_u` by zero is `ν_u`.
* `Units.padicSmoothedNumerator_mul`, `Units.padicIntrinsicNumerator_mul`: the cocycles.
* `Units.padicIntrinsicNumerator_cross`: `(δ_v - 1) λ_u = (δ_u - 1) λ_v`.

## References

* J. Rodrigues Jacinto and C. Williams, *An introduction to p-adic L-functions*, Essential Number
  Theory 4 (2025), Lemma 4.7, Proposition 4.8, equation (4-3) and §4.3.
-/

public noncomputable section

open PowerSeries
open scoped AbstractMeasure

variable {p : ℕ} [Fact p.Prime]

namespace Units

open AbstractMeasure TauCeti

/-! ### The smoothed Bernoulli measure on the units -/

/-- **`ψ` fixes the smoothed Bernoulli measure of a `p`-adic unit**: `ψ μ_u = μ_u`. -/
@[simp]
theorem psiMeasure_padicSmoothedMeasure (u : ℤ_[p]ˣ) :
    psiMeasure (padicSmoothedMeasure u) = padicSmoothedMeasure u := by
  refine injective_amiceTransform ?_
  rw [← psiSeries_amiceTransform, amiceTransform_padicSmoothedMeasure,
    psiSeries_binomialSmoothingSeries]

/-- The unit restriction of the smoothed Bernoulli measure of `u` is `μ_u - φ μ_u`. -/
theorem unitRestriction_padicSmoothedMeasure (u : ℤ_[p]ˣ) :
    unitRestriction (padicSmoothedMeasure u) =
      padicSmoothedMeasure u - phiMeasure (padicSmoothedMeasure u) := by
  rw [unitRestriction_eq_id_sub_phiMeasure_comp_psiMeasure, LinearMap.sub_apply,
    LinearMap.id_apply, LinearMap.comp_apply, psiMeasure_padicSmoothedMeasure]

/-- The unit restriction of the smoothed Bernoulli measure of `u` integrates `f` to
`μ_u f - (φ μ_u) f`. -/
theorem unitRestriction_padicSmoothedMeasure_apply (u : ℤ_[p]ˣ) (f : C(ℤ_[p], ℤ_[p])) :
    unitRestriction (padicSmoothedMeasure u) f =
      padicSmoothedMeasure u f - phiMeasure (padicSmoothedMeasure u) f := by
  rw [eq_sub_iff_add_eq, ← add_apply, unitRestriction_padicSmoothedMeasure, sub_add_cancel]

/-- The unit restriction of the smoothed Bernoulli measure of `u` has total mass zero. -/
theorem unitRestriction_padicSmoothedMeasure_apply_one (u : ℤ_[p]ˣ) :
    unitRestriction (padicSmoothedMeasure u) 1 = 0 := by
  rw [unitRestriction_padicSmoothedMeasure_apply, phiMeasure_apply_one, sub_self]

/-- **Moments of the smoothed Bernoulli measure of `u` on the units**: in `ℚ_p`, the unit
restriction of `μ_u` has moments `(1 - p ^ k) (1 - u ^ (k + 1)) B_(k+1) / (k + 1)`, with Mathlib's
`bernoulli` (so `B₁ = -1/2`). -/
theorem ordinaryMoment_unitRestriction_padicSmoothedMeasure (u : ℤ_[p]ˣ) (k : ℕ) :
    (unitRestriction (padicSmoothedMeasure u) (ContinuousMap.id ℤ_[p] ^ k) : ℚ_[p]) =
      (1 - (p : ℚ_[p]) ^ k) * (1 - ((u : ℤ_[p]) : ℚ_[p]) ^ (k + 1)) *
        ((bernoulli (k + 1) / (k + 1) : ℚ) : ℚ_[p]) := by
  rw [unitRestriction_padicSmoothedMeasure_apply, phiMeasure_apply_id_pow, PadicInt.coe_sub,
    PadicInt.coe_mul, ordinaryMoment_padicSmoothedMeasure]
  push_cast
  ring

/-! ### The inverse-weight numerator on `ℤ_p` -/

/-- The **inverse-weight numerator** `ν_u = J μ_u` of the smoothed Bernoulli measure of a `p`-adic
unit `u`: the restriction of `μ_u` to `ℤ_pˣ`, weighted by `x⁻¹`. It is a measure on `ℤ_p`
supported on `ℤ_pˣ` (`Units.restrictMultiples_padicSmoothedNumerator`), with `x ν_u` the unit
restriction of `μ_u` (`Units.weight_id_padicSmoothedNumerator`). -/
def padicSmoothedNumerator (u : ℤ_[p]ˣ) : D(ℤ_[p], ℤ_[p]) :=
  inverseWeight (padicSmoothedMeasure u)

/-- `ν_u` is `J μ_u`. -/
theorem padicSmoothedNumerator_def (u : ℤ_[p]ˣ) :
    padicSmoothedNumerator u = inverseWeight (padicSmoothedMeasure u) :=
  (rfl)

/-- `ν_u` integrates `f` to `μ_u (x⁻¹ f)`, where `x⁻¹` is extended by `0` on `pℤ_p`. -/
theorem padicSmoothedNumerator_apply (u : ℤ_[p]ˣ) (f : C(ℤ_[p], ℤ_[p])) :
    padicSmoothedNumerator u f = padicSmoothedMeasure u (ringInverse p ℤ_[p] * f) := by
  rw [padicSmoothedNumerator_def, inverseWeight_apply]

/-- `ν_u` is supported on `ℤ_pˣ`: its restriction to `pℤ_p` vanishes. -/
@[simp]
theorem restrictMultiples_padicSmoothedNumerator (u : ℤ_[p]ˣ) :
    restrictMultiples (padicSmoothedNumerator u) = 0 :=
  restrictMultiples_inverseWeight _

/-- `ν_u` is its own restriction to `ℤ_pˣ`. -/
@[simp]
theorem unitRestriction_padicSmoothedNumerator (u : ℤ_[p]ˣ) :
    unitRestriction (padicSmoothedNumerator u) = padicSmoothedNumerator u :=
  (unitRestriction_eq_self_iff_restrictMultiples_eq_zero _).2
    (restrictMultiples_padicSmoothedNumerator u)

/-- `ψ` kills `ν_u`, as it kills every measure supported on `ℤ_pˣ`. -/
@[simp]
theorem psiMeasure_padicSmoothedNumerator (u : ℤ_[p]ˣ) :
    psiMeasure (padicSmoothedNumerator u) = 0 :=
  psiMeasure_inverseWeight _

/-- Weighting `ν_u` by the coordinate `x` gives the unit restriction of `μ_u`. -/
theorem weight_id_padicSmoothedNumerator (u : ℤ_[p]ˣ) :
    weight (ContinuousMap.id ℤ_[p]) (padicSmoothedNumerator u) =
      unitRestriction (padicSmoothedMeasure u) := by
  have hid : (ContinuousMap.id ℤ_[p] • 1 : C(ℤ_[p], ℤ_[p])) = ContinuousMap.id ℤ_[p] := by
    ext x
    simp
  rw [← hid, padicSmoothedNumerator_def, weight_id_smul_one_inverseWeight]

/-- **Moments of the inverse-weight numerator**: in `ℚ_p`,
`ν_u (x ^ (k + 1)) = (1 - p ^ k) (1 - u ^ (k + 1)) B_(k+1) / (k + 1)`. -/
theorem ordinaryMoment_padicSmoothedNumerator (u : ℤ_[p]ˣ) (k : ℕ) :
    (padicSmoothedNumerator u (ContinuousMap.id ℤ_[p] ^ (k + 1)) : ℚ_[p]) =
      (1 - (p : ℚ_[p]) ^ k) * (1 - ((u : ℤ_[p]) : ℚ_[p]) ^ (k + 1)) *
        ((bernoulli (k + 1) / (k + 1) : ℚ) : ℚ_[p]) := by
  rw [← ordinaryMoment_unitRestriction_padicSmoothedMeasure, ← weight_id_padicSmoothedNumerator,
    weight_apply, pow_succ']

/-- At the unit `1` the numerator vanishes, since `μ_1 = 0`. -/
@[simp]
theorem padicSmoothedNumerator_one : padicSmoothedNumerator (1 : ℤ_[p]ˣ) = 0 := by
  rw [padicSmoothedNumerator_def, padicSmoothedMeasure_one, map_zero]

/-- At the unit `-1` the numerator vanishes, although `μ_(-1) = -δ_0` does not: `δ_0` is
supported on `pℤ_p`. -/
@[simp]
theorem padicSmoothedNumerator_neg_one : padicSmoothedNumerator (-1 : ℤ_[p]ˣ) = 0 := by
  rw [padicSmoothedNumerator_def, padicSmoothedMeasure_neg_one, map_neg,
    inverseWeight_dirac_of_dvd (dvd_zero _), neg_zero]

/-- **The cocycle of the inverse-weight numerators**: `ν_(u v) = ν_u + σ_u ν_v`, where `σ_u` is
the pushforward by multiplication by `u`. Unlike the measure cocycle
`Units.padicSmoothedMeasure_mul`, there is no scalar factor `u`. -/
theorem padicSmoothedNumerator_mul (u v : ℤ_[p]ˣ) :
    padicSmoothedNumerator (u * v) = padicSmoothedNumerator u +
      AbstractMeasure.map (ContinuousMap.mulLeft (u : ℤ_[p])) (padicSmoothedNumerator v) := by
  rw [padicSmoothedNumerator_def, padicSmoothedMeasure_mul, map_add, map_smul,
    inverseWeight_map_mulLeft_unit, Algebra.algebraMap_self, RingHom.id_apply, smul_smul,
    Units.mul_inv, one_smul, padicSmoothedNumerator_def, padicSmoothedNumerator_def]

/-! ### The intrinsic numerator on `ℤ_pˣ` -/

/-- The **intrinsic numerator** `λ_u` of the smoothed Bernoulli measure of a `p`-adic unit `u`:
the inverse-weight numerator `ν_u` as a measure on the unit group `ℤ_pˣ`. Its extension by zero to
`ℤ_p` is `ν_u` (`Units.map_unitsVal_padicIntrinsicNumerator`). -/
def padicIntrinsicNumerator (u : ℤ_[p]ˣ) : D(ℤ_[p]ˣ, ℤ_[p]) :=
  restrictUnits (padicSmoothedNumerator u)

/-- `λ_u` is the restriction of `ν_u` to the unit group. -/
theorem padicIntrinsicNumerator_def (u : ℤ_[p]ˣ) :
    padicIntrinsicNumerator u = restrictUnits (padicSmoothedNumerator u) :=
  (rfl)

/-- **Extension by zero**: the pushforward of `λ_u` along the inclusion `ℤ_pˣ → ℤ_p` is `ν_u`. -/
@[simp]
theorem map_unitsVal_padicIntrinsicNumerator (u : ℤ_[p]ˣ) :
    AbstractMeasure.map ⟨Units.val, Units.continuous_val⟩ (padicIntrinsicNumerator u) =
      padicSmoothedNumerator u := by
  rw [padicIntrinsicNumerator_def, map_unitsVal_restrictUnits,
    unitRestriction_padicSmoothedNumerator]

/-- **Moments of the intrinsic numerator**: in `ℚ_p`,
`λ_u (x ^ (k + 1)) = (1 - p ^ k) (1 - u ^ (k + 1)) B_(k+1) / (k + 1)`. -/
theorem ordinaryMoment_padicIntrinsicNumerator (u : ℤ_[p]ˣ) (k : ℕ) :
    (padicIntrinsicNumerator u (PadicInt.unitsPowCharacter p (k + 1)).toContinuousMap : ℚ_[p]) =
      (1 - (p : ℚ_[p]) ^ k) * (1 - ((u : ℤ_[p]) : ℚ_[p]) ^ (k + 1)) *
        ((bernoulli (k + 1) / (k + 1) : ℚ) : ℚ_[p]) := by
  have h : (ContinuousMap.id ℤ_[p] ^ (k + 1)).comp ⟨Units.val, Units.continuous_val⟩ =
      (PadicInt.unitsPowCharacter p (k + 1)).toContinuousMap := by
    ext x
    simp
  rw [← ordinaryMoment_padicSmoothedNumerator, ← map_unitsVal_padicIntrinsicNumerator, map_apply,
    h]

/-- At the unit `1` the intrinsic numerator vanishes. -/
@[simp]
theorem padicIntrinsicNumerator_one : padicIntrinsicNumerator (1 : ℤ_[p]ˣ) = 0 := by
  rw [padicIntrinsicNumerator_def, padicSmoothedNumerator_one, map_zero]

/-- At the unit `-1` the intrinsic numerator vanishes. This does not make `δ_(-1) - 1` a
smoothing denominator: it is a zero divisor. -/
@[simp]
theorem padicIntrinsicNumerator_neg_one : padicIntrinsicNumerator (-1 : ℤ_[p]ˣ) = 0 := by
  rw [padicIntrinsicNumerator_def, padicSmoothedNumerator_neg_one, map_zero]

/-- **The cocycle of the intrinsic numerators**: `λ_(u v) = λ_u + δ_u * λ_v`, with `*` the
convolution on `ℤ_pˣ`. -/
theorem padicIntrinsicNumerator_mul (u v : ℤ_[p]ˣ) :
    padicIntrinsicNumerator (u * v) =
      padicIntrinsicNumerator u + dirac ℤ_[p] u * padicIntrinsicNumerator v := by
  rw [padicIntrinsicNumerator_def, padicSmoothedNumerator_mul, map_add, restrictUnits_map_mulLeft,
    dirac_mul, padicIntrinsicNumerator_def, padicIntrinsicNumerator_def]

/-- **The cross-relation of the intrinsic numerators**: `(δ_v - 1) λ_u = (δ_u - 1) λ_v` in the
convolution algebra of `ℤ_pˣ`, where `1 = δ_1`. -/
theorem padicIntrinsicNumerator_cross (u v : ℤ_[p]ˣ) :
    (dirac ℤ_[p] v - 1) * padicIntrinsicNumerator u =
      (dirac ℤ_[p] u - 1) * padicIntrinsicNumerator v := by
  have h := padicIntrinsicNumerator_mul u v
  rw [mul_comm u v, padicIntrinsicNumerator_mul] at h
  linear_combination h

end Units

section Examples

open Units

/-- At `p = 3` and `u = 1/2` the intrinsic numerator has second moment
`(1 - 3) (1 - 1/4) B₂ / 2 = -1/8`. -/
example (u : ℤ_[3]ˣ) (hu : ((u : ℤ_[3]) : ℚ_[3]) = 1 / 2) :
    (padicIntrinsicNumerator u (PadicInt.unitsPowCharacter 3 (1 + 1)).toContinuousMap : ℚ_[3]) =
      -1 / 8 := by
  rw [ordinaryMoment_padicIntrinsicNumerator, hu, bernoulli_two]
  norm_num

/-- At `p = 2` and `u = 3` the intrinsic numerator has second moment `2/3`; omitting the Euler
factor `1 - 2` would give `-2/3`. -/
example (u : ℤ_[2]ˣ) (hu : (u : ℤ_[2]) = (3 : ℕ)) :
    (padicIntrinsicNumerator u (PadicInt.unitsPowCharacter 2 (1 + 1)).toContinuousMap : ℚ_[2]) =
      2 / 3 := by
  rw [ordinaryMoment_padicIntrinsicNumerator, hu, PadicInt.coe_natCast, bernoulli_two]
  norm_num

/-- At `p = 3` and `u = 2` the intrinsic numerator has first moment `0`, because the Euler factor
`1 - 3⁰` vanishes, although `λ_2` itself is not zero: its second moment is `1/2`. -/
example (u : ℤ_[3]ˣ) (hu : (u : ℤ_[3]) = (2 : ℕ)) :
    (padicIntrinsicNumerator u (PadicInt.unitsPowCharacter 3 (0 + 1)).toContinuousMap : ℚ_[3]) =
        0 ∧
      (padicIntrinsicNumerator u (PadicInt.unitsPowCharacter 3 (1 + 1)).toContinuousMap :
        ℚ_[3]) = 1 / 2 := by
  simp only [ordinaryMoment_padicIntrinsicNumerator, hu, PadicInt.coe_natCast]
  norm_num [bernoulli_two]

end Examples
