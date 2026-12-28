/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Three
public import TauCeti.RingTheory.Norm.Quadratic
import TauCeti.NumberTheory.Cyclotomic.OddLevel
import TauCeti.NumberTheory.NumberField.Cyclotomic.Finrank
import TauCeti.NumberTheory.NumberField.Cyclotomic.Quadratic
import TauCeti.RingTheory.RootsOfUnity.CyclotomicUnits
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly

/-!
# Basic facts about the Eisenstein integers

Let `K = ℚ(ζ₃)`, so that `𝓞 K = ℤ[ζ]` for a primitive cube root of unity `ζ`. This file records
elementary facts about `ℤ[ζ]` complementing Mathlib's `Cyclotomic.Three`:

* `TauCeti.instIsCyclotomicExtensionSix`: the third cyclotomic field is also the sixth;
* `IsPrimitiveRoot.one_add_two_mul_toInteger_eq` and `IsPrimitiveRoot.one_add_two_mul_toInteger_sq`:
  `λ = 1 + 2ζ = ζ(1 - ζ)` satisfies `λ² = -3`;
* `TauCeti.finrank_ringOfIntegers_three`: `𝓞 K` has rank `2` over `ℤ`;
* `IsPrimitiveRoot.toInteger_sub_one_dvd_three`: `ζ - 1`, the prime above `3`, divides `3`;
* `IsPrimitiveRoot.minpoly_toInteger_eq_X_sq_add_X_add_one`: the minimal polynomial of `ζ` over
  `ℤ` is `X² + X + 1`, in any field of characteristic zero;
* `IsPrimitiveRoot.trace_toInteger_of_three`, `IsPrimitiveRoot.norm_toInteger_of_three`: `ζ` has
  trace `-1` and norm `1`;
* `IsPrimitiveRoot.norm_intCast_add_intCast_mul_toInteger_of_three`: the norm of `a + b ζ` is
  `a² - ab + b²`;
* `IsPrimitiveRoot.exists_coe_unit_eq_neg_toInteger_pow_of_three`: every unit of `ℤ[ζ]` is a
  power of the primitive sixth root of unity `-ζ`;
* `TauCeti.exists_gal_apply_eq_sq_of_three`: complex conjugation, the automorphism of `𝓞 K`
  corresponding to `-1 ∈ (ZMod 3)ˣ`, squares every cube root of unity;
* `TauCeti.intCast_norm_eq_mul_of_three`, `TauCeti.apply_apply_eq_self_of_three`: a ring
  endomorphism `σ` of `𝓞 K` squaring the cube roots of unity satisfies `N(x) = x σ(x)` and is an
  involution.

That `(ζ - 1) ^ 2` divides `3` is the case `p = 3` of
`IsPrimitiveRoot.associated_sub_one_pow_prime`, and that every unit of `ℤ[ζ]` has norm `1` is the
case of the totally complex field `K` of `Units.norm_eq_one_of_isTotallyPositive`.
-/

public section

open NumberField Polynomial

namespace TauCeti

/-- The third cyclotomic field is also the sixth cyclotomic field. -/
instance instIsCyclotomicExtensionSix {K : Type*} [Field K] [CharZero K]
    [IsCyclotomicExtension {3} ℚ K] : IsCyclotomicExtension {6} ℚ K :=
  (IsCyclotomicExtension.singleton_two_mul_iff_of_odd (by decide : Odd 3)).mpr
    ⟨two_ne_zero, inferInstance⟩

/-- The ring of integers of the third cyclotomic field has rank `2` over `ℤ`. -/
theorem finrank_ringOfIntegers_three {K : Type*} [Field K] [CharZero K]
    [IsCyclotomicExtension {3} ℚ K] : Module.finrank ℤ (𝓞 K) = 2 := by
  rw [IsCyclotomicExtension.Rat.finrank_ringOfIntegers 3 K, Nat.totient_prime Nat.prime_three]

end TauCeti

namespace IsPrimitiveRoot

variable {K : Type*} [Field K] {ζ : K} (hζ : IsPrimitiveRoot ζ 3)

/-- The Eisenstein parameter `λ` is the associate `ζ(1 - ζ)` of `1 - ζ`. -/
theorem one_add_two_mul_toInteger_eq :
    1 + 2 * hζ.toInteger = hζ.toInteger * (1 - hζ.toInteger) := by
  have hw := IsCyclotomicExtension.Rat.Three.eta_sq hζ
  rw [IsCyclotomicExtension.Rat.Three.coe_eta] at hw
  linear_combination hw

/-- The Eisenstein parameter `λ = 1 + 2ζ` squares to `-3`. -/
@[simp]
theorem one_add_two_mul_toInteger_sq : (1 + 2 * hζ.toInteger) ^ 2 = -3 := by
  linear_combination 4 * hζ.one_add_two_mul_toInteger_eq

/-- `ζ - 1`, the prime above `3`, divides `3` in `𝓞 K`: its square is associated to `3`
(`IsPrimitiveRoot.associated_sub_one_pow_prime`). -/
theorem toInteger_sub_one_dvd_three : hζ.toInteger - 1 ∣ (3 : 𝓞 K) := by
  have hsq : (hζ.toInteger - 1) ^ 2 ∣ (3 : 𝓞 K) := by
    simpa using hζ.toInteger_isPrimitiveRoot.associated_sub_one_pow_prime.dvd
  exact (dvd_pow_self _ two_ne_zero).trans hsq

/-- The minimal polynomial over `ℤ` of a primitive cube root of unity `ζ ∈ 𝓞 K` is
`X² + X + 1`, for any field `K` of characteristic zero. -/
theorem minpoly_toInteger_eq_X_sq_add_X_add_one [CharZero K] :
    minpoly ℤ hζ.toInteger = X ^ 2 + X + 1 := by
  rw [← RingOfIntegers.minpoly_coe, coe_toInteger, ← cyclotomic_eq_minpoly hζ (by norm_num),
    cyclotomic_three]

/-- The trace of `ζ` over `ℤ` is `-1`, read off from its minimal polynomial `X² + X + 1`. -/
@[simp]
theorem trace_toInteger_of_three [NumberField K] [IsCyclotomicExtension {3} ℚ K] :
    Algebra.trace ℤ (𝓞 K) hζ.toInteger = -1 := by
  have hdeg : (X ^ 2 + X + 1 : ℤ[X]).natDegree = 2 := by compute_degree!
  rw [← hζ.integralPowerBasis_gen, Algebra.trace_eq_matrix_trace hζ.integralPowerBasis.basis,
    Matrix.trace_eq_neg_charpoly_nextCoeff, charpoly_leftMulMatrix, integralPowerBasis_gen,
    minpoly_toInteger_eq_X_sq_add_X_add_one, nextCoeff_of_natDegree_pos (by lia), hdeg]
  simp [coeff_one]

/-- The norm of `ζ` over `ℤ` is `1`, read off from its minimal polynomial `X² + X + 1`. -/
@[simp]
theorem norm_toInteger_of_three [NumberField K] [IsCyclotomicExtension {3} ℚ K] :
    Algebra.norm ℤ hζ.toInteger = 1 := by
  rw [← hζ.integralPowerBasis_gen, Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly,
    integralPowerBasis_gen, integralPowerBasis_dim, minpoly_toInteger_eq_X_sq_add_X_add_one,
    Nat.totient_prime Nat.prime_three]
  simp

/-- The norm of `a + b ζ` in `𝓞 K = ℤ[ζ]` is `a² - ab + b²`. -/
@[simp]
theorem norm_intCast_add_intCast_mul_toInteger_of_three [NumberField K]
    [IsCyclotomicExtension {3} ℚ K] (a b : ℤ) :
    Algebra.norm ℤ ((a : 𝓞 K) + b * hζ.toInteger) = a ^ 2 - a * b + b ^ 2 := by
  have : Algebra.IsQuadraticExtension ℤ (𝓞 K) := ⟨TauCeti.finrank_ringOfIntegers_three⟩
  rw [← eq_intCast (algebraMap ℤ (𝓞 K)) a, ← eq_intCast (algebraMap ℤ (𝓞 K)) b,
    Algebra.IsQuadraticExtension.norm_algebraMap_add_algebraMap_mul, trace_toInteger_of_three,
    norm_toInteger_of_three]
  ring

/-- Every unit of `𝓞 K = ℤ[ζ]`, one of `±1, ±ζ, ±ζ²`, is a power of the primitive sixth root of
unity `-ζ`. -/
theorem exists_coe_unit_eq_neg_toInteger_pow_of_three [NumberField K]
    [IsCyclotomicExtension {3} ℚ K] (u : (𝓞 K)ˣ) : ∃ k : ℕ, (u : 𝓞 K) = (-hζ.toInteger) ^ k := by
  have h := IsCyclotomicExtension.Rat.Three.Units.mem hζ u
  have h3 := hζ.toInteger_cube_eq_one
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Units.val_neg, Units.val_pow_eq_pow_val, Units.val_one, IsUnit.unit_spec]
  · exact ⟨0, by simp⟩
  · exact ⟨3, by linear_combination h3⟩
  · exact ⟨4, by linear_combination -hζ.toInteger * h3⟩
  · exact ⟨1, by ring⟩
  · exact ⟨2, by ring⟩
  · exact ⟨5, by linear_combination hζ.toInteger ^ 2 * h3⟩

end IsPrimitiveRoot

namespace TauCeti

open IsCyclotomicExtension.Rat

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]

/-- Complex conjugation of `𝓞 K = ℤ[ζ]`, the automorphism corresponding to `-1 ∈ (ZMod 3)ˣ`,
squares every cube root of unity. -/
theorem exists_gal_apply_eq_sq_of_three :
    ∃ σ : Gal(K/ℚ), galEquivZMod 3 K σ = -1 ∧
      ∀ x : 𝓞 K, x ^ 3 = 1 →
        MulSemiringAction.toRingEquiv Gal(K/ℚ) (𝓞 K) σ x = x ^ 2 := by
  refine ⟨(galEquivZMod 3 K).symm (-1), MulEquiv.apply_symm_apply _ _, fun x hx ↦ ?_⟩
  -- The representative of `-1` in `ZMod 3` is `2`.
  have h2 : ((-1 : (ZMod 3)ˣ) : ZMod 3).val = 2 := by decide
  rw [MulSemiringAction.toRingEquiv_apply_apply, galEquivZMod_smul_of_pow_eq 3 K _ hx,
    MulEquiv.apply_symm_apply, h2]

variable {F : Type*} [FunLike F (𝓞 K) (𝓞 K)] [RingHomClass F (𝓞 K) (𝓞 K)] {σ : F}

/-- If `σ` squares the cube roots of unity of `𝓞 K = ℤ[ζ]`, then the norm of `x` is `x σ(x)`. -/
theorem intCast_norm_eq_mul_of_three (hσ : ∀ x : 𝓞 K, x ^ 3 = 1 → σ x = x ^ 2) (x : 𝓞 K) :
    (Algebra.norm ℤ x : 𝓞 K) = x * σ x := by
  have hζ := IsCyclotomicExtension.zeta_spec 3 ℚ K
  have hω : hζ.toInteger ^ 2 = -hζ.toInteger - 1 := IsCyclotomicExtension.Rat.Three.eta_sq hζ
  obtain ⟨a, b, rfl⟩ := hζ.exists_intCast_add_intCast_mul_toInteger_eq (by decide) x
  rw [hζ.norm_intCast_add_intCast_mul_toInteger_of_three]
  simp only [map_add, map_mul, map_intCast, hσ _ hζ.toInteger_cube_eq_one]
  push_cast
  linear_combination (-(a : 𝓞 K) * b) * hω - (b : 𝓞 K) ^ 2 * hζ.toInteger_cube_eq_one

/-- Any ring-homomorphism-like map `σ` of `𝓞 K = ℤ[ζ]` that squares the cube roots of unity is an
involution. -/
theorem apply_apply_eq_self_of_three (hσ : ∀ x : 𝓞 K, x ^ 3 = 1 → σ x = x ^ 2) (x : 𝓞 K) :
    σ (σ x) = x := by
  have hζ := IsCyclotomicExtension.zeta_spec 3 ℚ K
  obtain ⟨a, b, rfl⟩ := hζ.exists_intCast_add_intCast_mul_toInteger_eq (by decide) x
  simp only [map_add, map_mul, map_intCast, map_pow, hσ _ hζ.toInteger_cube_eq_one]
  linear_combination (b : 𝓞 K) * hζ.toInteger * hζ.toInteger_cube_eq_one

end TauCeti
