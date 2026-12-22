/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Discriminant.Different
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Trace
public import TauCeti.RingTheory.FractionalIdeal.Norm

/-!
# Trace lower bounds for fractional ideals

For a nonzero member of a fractional ideal that is nonnegative at every complex embedding,
the arithmetic–geometric mean inequality bounds its trace from below in terms of the ideal norm.
For the inverse of `𝔇_K² J`, this gives a bound in terms of the discriminant and the norm of `J`.
-/

public section

open scoped ComplexOrder nonZeroDivisors NumberField

namespace FractionalIdeal

-- A domain that is module-finite over `ℤ` has finite quotients, as `FractionalIdeal.absNorm`
-- requires; this mirrors the local instance in `Mathlib.RingTheory.FractionalIdeal.Norm`.
local instance {R : Type*} [CommRing R] [IsDomain R] [Module.Finite ℤ R] :
    Ring.HasFiniteQuotients R :=
  .of_module_finite ℤ R

/-- The trace of a nonzero element of a fractional ideal that is nonnegative at every complex
embedding is at least the field degree times the corresponding root of the absolute ideal norm. -/
theorem finrank_mul_absNorm_rpow_le_trace {R K : Type*} [CommRing R] [IsDedekindDomain R]
    [Module.Free ℤ R] [Module.Finite ℤ R] [Field K] [CharZero K] [Algebra R K]
    [IsFractionRing R K] (I : FractionalIdeal R⁰ K) {x : K} (hx : x ∈ I) (hx₀ : x ≠ 0)
    (hreal : ∀ σ : K →+* ℂ, 0 ≤ σ x) :
    (Module.finrank ℚ K : ℝ) * (absNorm I : ℝ) ^ (Module.finrank ℚ K : ℝ)⁻¹ ≤
      (Algebra.trace ℚ K x : ℝ) := by
  have hle : (absNorm I : ℝ) ≤ |(Algebra.norm ℚ x : ℝ)| := by
    exact_mod_cast I.absNorm_le_abs_norm_of_mem hx hx₀
  have hI₀ : (0 : ℝ) ≤ absNorm I := by exact_mod_cast absNorm_nonneg I
  have hroot := Real.rpow_le_rpow hI₀ hle (by positivity : 0 ≤ (Module.finrank ℚ K : ℝ)⁻¹)
  exact (mul_le_mul_of_nonneg_left hroot (Nat.cast_nonneg _)).trans
    (TauCeti.NumberField.finrank_mul_abs_norm_rpow_le_trace hreal)

end FractionalIdeal

namespace Ideal

variable {K : Type*} [Field K] [NumberField K]

/-- If `x` is nonzero, nonnegative at every complex embedding, and belongs to the inverse of
`𝔇_K² J`, its trace is at least `[K : ℚ] · (|disc K|² N(J))^(-1/[K : ℚ])`. -/
theorem finrank_mul_discr_sq_mul_absNorm_rpow_neg_inv_le_trace (J : Ideal (𝓞 K)) {x : K}
    (hx : x ∈ ((differentIdeal ℤ (𝓞 K) ^ 2 * J : Ideal (𝓞 K)) :
      FractionalIdeal (𝓞 K)⁰ K)⁻¹) (hx₀ : x ≠ 0)
    (hreal : ∀ σ : K →+* ℂ, 0 ≤ σ x) :
    (Module.finrank ℚ K : ℝ) *
        (((NumberField.discr K).natAbs : ℝ) ^ 2 * J.absNorm) ^ (-(Module.finrank ℚ K : ℝ)⁻¹) ≤
      (Algebra.trace ℚ K x : ℝ) := by
  have h := FractionalIdeal.finrank_mul_absNorm_rpow_le_trace _ hx hx₀ hreal
  rw [map_inv₀, FractionalIdeal.coeIdeal_absNorm, map_mul, map_pow,
    NumberField.absNorm_differentIdeal K (𝓞 K)] at h
  push_cast at h
  rwa [Real.rpow_neg_eq_inv_rpow]

end Ideal
