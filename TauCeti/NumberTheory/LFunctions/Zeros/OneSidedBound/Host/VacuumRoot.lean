/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# The vacuum scalar in a CM theta period

For a splitting value `υ` at a finite idele of norm `A`, the period factor uses the principal
`f`-th root of `√A / υ`. The argument formula specifies the branch even on the negative real
axis. Unitarity determines the norm at the chosen embedding. If a positive power of the
normalized value `υ / √A` lies in the base field, the same norm holds at all complex embeddings
over that field. No continuity of the embeddings is needed.

The normalization and power and norm arguments follow `New.Parameters.vacuumRoot`,
`New.Parameters.vacuumRoot_pow_numInfPlaces`, `New.Parameters.exists_vacuumRoot_pow_mem` and
`New.Parameters.norm_gal_vacuumRoot` in
`grh/src/New/Derivatives/Field/WeilData.lean` at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`
of [grh-lean](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026 Anthropic, PBC).
The scalar formulation and the calculation for embeddings into normed division rings are adapted
from [Tau Ceti PR #47108](https://github.com/TauCetiProject/TauCeti/pull/47108) by sqrt-of-2.
-/

public section

namespace TauCeti.OneSidedBound

/-- The principal `f`-th root of the reciprocal of the normalized splitting value `υ / √A`. -/
noncomputable def vacuumRoot (υ : ℂ) (A : ℝ) (f : ℕ) : ℂ :=
  ((Real.sqrt A : ℂ) / υ) ^ ((f : ℂ)⁻¹)

/-- The complex power specifying the branch of the vacuum scalar. -/
theorem vacuumRoot_def (υ : ℂ) (A : ℝ) (f : ℕ) :
    vacuumRoot υ A f = ((Real.sqrt A : ℂ) / υ) ^ ((f : ℂ)⁻¹) := by rfl

/-- The zero index gives exponent zero. -/
@[simp] theorem vacuumRoot_zero_right (υ : ℂ) (A : ℝ) : vacuumRoot υ A 0 = 1 := by
  simp [vacuumRoot_def]

/-- The first root is the radicand. -/
@[simp] theorem vacuumRoot_one_right (υ : ℂ) (A : ℝ) :
    vacuumRoot υ A 1 = (Real.sqrt A : ℂ) / υ := by
  simp [vacuumRoot_def]

/-- The scalar vanishes exactly for a nonzero index and a vanishing radicand. -/
theorem vacuumRoot_eq_zero_iff (υ : ℂ) (A : ℝ) (f : ℕ) :
    vacuumRoot υ A f = 0 ↔ f ≠ 0 ∧ (υ = 0 ∨ A ≤ 0) := by
  simp [vacuumRoot_def, Complex.cpow_eq_zero_iff, div_eq_zero_iff, Real.sqrt_eq_zero',
    and_comm, or_comm]

/-- The principal argument is divided by the root index, including when the radicand
is negative real and its argument is `π`. -/
@[simp] theorem arg_vacuumRoot (υ : ℂ) (A : ℝ) (f : ℕ) :
    (vacuumRoot υ A f).arg = ((Real.sqrt A : ℂ) / υ).arg / f := by
  rw [vacuumRoot_def, Complex.arg_cpow_nat_inv]

/-- The norm of the principal root for an arbitrary splitting value and idele norm. -/
theorem norm_vacuumRoot (υ : ℂ) (A : ℝ) (f : ℕ) :
    ‖vacuumRoot υ A f‖ = ‖(Real.sqrt A : ℂ) / υ‖ ^ ((f : ℝ)⁻¹) := by
  rw [vacuumRoot_def, ← Complex.norm_cpow_real, Complex.ofReal_inv, Complex.ofReal_natCast]

/-- The `f`-th power recovers the inverse normalized splitting value. -/
@[simp] theorem vacuumRoot_pow {f : ℕ} (hf : f ≠ 0) (υ : ℂ) (A : ℝ) :
    vacuumRoot υ A f ^ f = (Real.sqrt A : ℂ) / υ := by
  rw [vacuumRoot_def, Complex.cpow_nat_inv_pow _ hf]

/-- If the idele norm is `R ^ f` with `R ≥ 0`, unitarity gives squared norm `R` at the
chosen embedding, independently of reciprocity. -/
theorem norm_vacuumRoot_sq {f : ℕ} (hf : f ≠ 0) {υ : ℂ} (hυ : ‖υ‖ = 1)
    {R : ℝ} (hR : 0 ≤ R) : ‖vacuumRoot υ (R ^ f) f‖ ^ 2 = R := by
  apply (pow_left_inj₀ (sq_nonneg _) hR hf).1
  rw [pow_right_comm, ← norm_pow, vacuumRoot_pow hf]
  rw [norm_div, hυ, div_one, Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sq_sqrt (pow_nonneg hR _)

/-- A base-field value of the `n`-th power of the normalized splitting character gives
the reciprocal base-field value for the `f * n`-th power of the vacuum scalar. -/
theorem vacuumRoot_pow_mul_of_normalized_pow_eq {K : Type*} [Semifield K] [Algebra K ℂ]
    {f n : ℕ} (hf : f ≠ 0) {υ : ℂ} {A : ℝ} {a : K}
    (ha : (υ / (Real.sqrt A : ℂ)) ^ n = algebraMap K ℂ a) :
    vacuumRoot υ A f ^ (f * n) = algebraMap K ℂ a⁻¹ := by
  rw [pow_mul, vacuumRoot_pow hf, ← inv_div, inv_pow, ha, map_inv₀]

/-- The powered norm at an embedding over the base field is the reciprocal norm of the
given reciprocity value. This applies also to nonarchimedean embeddings. -/
theorem norm_map_vacuumRoot_pow_mul {K L : Type*} [CommSemiring K] [Algebra K ℂ]
    [NormedDivisionRing L] [Algebra K L] (σ : ℂ →ₐ[K] L) {f n : ℕ} (hf : f ≠ 0)
    {υ : ℂ} {A : ℝ} {a : K} (ha : (υ / (Real.sqrt A : ℂ)) ^ n = algebraMap K ℂ a) :
    ‖σ (vacuumRoot υ A f)‖ ^ (f * n) = ‖algebraMap K L a‖⁻¹ := by
  have hpow : vacuumRoot υ A f ^ (f * n) = (algebraMap K ℂ a)⁻¹ :=
    vacuumRoot_pow_mul_of_normalized_pow_eq (K := ℂ) (a := algebraMap K ℂ a) hf ha
  rw [← norm_pow, ← map_pow, hpow, map_inv₀, σ.commutes, norm_inv]

/-- If a positive power of the normalized splitting value belongs to the base field,
every complex embedding over that field preserves the norm of the vacuum scalar. -/
theorem norm_map_vacuumRoot_eq {K : Type*} [CommSemiring K] [Algebra K ℂ] (σ : ℂ →ₐ[K] ℂ)
    {f n : ℕ} (hn : n ≠ 0) {υ : ℂ} {A : ℝ} {a : K}
    (ha : (υ / (Real.sqrt A : ℂ)) ^ n = algebraMap K ℂ a) :
    ‖σ (vacuumRoot υ A f)‖ = ‖vacuumRoot υ A f‖ := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  have hpow : (vacuumRoot υ A f)⁻¹ ^ (f * n) = algebraMap K ℂ a := by
    rw [inv_pow, vacuumRoot_pow_mul_of_normalized_pow_eq (K := ℂ)
      (a := algebraMap K ℂ a) hf ha, Algebra.algebraMap_self_apply, inv_inv]
  simpa only [map_inv₀, norm_inv, inv_inj] using
    σ.norm_apply_eq_of_pow_eq_algebraMap (mul_ne_zero hf hn) hpow

/-- For a unitary splitting value with idele norm `R ^ f` and `R ≥ 0`, every complex
conjugate over the base field has squared norm `R` provided a positive power of the
normalized splitting value belongs to that field. -/
theorem norm_map_vacuumRoot_sq {K : Type*} [CommSemiring K] [Algebra K ℂ] (σ : ℂ →ₐ[K] ℂ)
    {f n : ℕ} (hf : f ≠ 0) (hn : n ≠ 0) {υ : ℂ} (hυ : ‖υ‖ = 1) {R : ℝ} (hR : 0 ≤ R)
    {a : K} (ha : (υ / (Real.sqrt (R ^ f) : ℂ)) ^ n = algebraMap K ℂ a) :
    ‖σ (vacuumRoot υ (R ^ f) f)‖ ^ 2 = R := by
  rw [norm_map_vacuumRoot_eq σ hn ha]
  exact norm_vacuumRoot_sq hf hυ hR

end TauCeti.OneSidedBound
