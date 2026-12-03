/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DiscreteValuationRing.FractionRing
public import TauCeti.RingTheory.Localization.Away.LinearMap
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Checks for recovering an isomorphism from its reduction and its localization

A linear map is bijective when it is injective modulo `π` and bijective after inverting `π`, for
`π` regular on its source and target. Each test is satisfied by the identity, and neither can be
dropped:

* multiplication by a nonunit `π` on `R` is bijective after inverting `π`, but is zero, and not
  injective, modulo `π`;
* the inclusion `R → R[1/π]` of flat `R`-modules, for a nonunit nonzerodivisor `π`, is bijective
  after inverting `π` but is not surjective, and it is not injective modulo `π`. For `R = ℤ_ℓ`
  this is the inclusion `ℤ_ℓ → ℚ_ℓ`.
-/

public section

open Function TensorProduct

namespace TauCeti.Examples.LinearMapAway

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {π : R} [IsLocalization.Away π A]

-- The identity passes both tests, over every ring.
example (M : Type*) [AddCommGroup M] [Module R M] :
    Injective ((LinearMap.id : M →ₗ[R] M).lTensor (R ⧸ Ideal.span {π})) ∧
      Bijective ((LinearMap.id : M →ₗ[R] M).lTensor A) := by
  simp only [LinearMap.lTensor_id, LinearMap.id_coe]
  exact ⟨injective_id, bijective_id⟩

/-- For a nonunit `π`, the class of `1 ⊗ 1` in `R ⧸ (π) ⊗ R` is nonzero. -/
private theorem one_tmul_one_ne_zero (hπ : ¬ IsUnit π) :
    (1 : R ⧸ Ideal.span {π}) ⊗ₜ[R] (1 : R) ≠ 0 := fun h ↦ by
  have : Nontrivial (R ⧸ Ideal.span {π}) :=
    Ideal.Quotient.nontrivial_iff.mpr (by rwa [Ne, Ideal.span_singleton_eq_top])
  exact (one_ne_zero : (1 : R ⧸ Ideal.span {π}) ≠ 0) <| by
    simpa using congr(TensorProduct.rid R (R ⧸ Ideal.span {π}) $h)

/-- In `R ⧸ (π) ⊗ M`, the tensor `1 ⊗ π • x` vanishes. -/
private theorem one_tmul_smul_eq_zero {M : Type*} [AddCommGroup M] [Module R M] (x : M) :
    (1 : R ⧸ Ideal.span {π}) ⊗ₜ[R] (π • x) = 0 := by
  rw [tmul_smul, smul_tmul', Algebra.smul_def, mul_one, Ideal.Quotient.algebraMap_eq,
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self π), zero_tmul]

include A in
/-- Multiplication by `π` on `R` becomes bijective after inverting `π`. -/
theorem bijective_lTensor_smul_id : Bijective ((π • LinearMap.id : R →ₗ[R] R).lTensor A) := by
  rw [LinearMap.lTensor_smul, LinearMap.lTensor_id, ← Module.algebraMap_end_eq_smul_id,
    ← Module.End.isUnit_iff]
  exact IsLocalizedModule.map_units (TensorProduct.mk R A R 1) ⟨π, Submonoid.mem_powers π⟩

/-- For a nonunit `π`, multiplication by `π` on `R` is not injective modulo `π`. -/
theorem not_injective_lTensor_quotient_smul_id (hπ : ¬ IsUnit π) :
    ¬ Injective ((π • LinearMap.id : R →ₗ[R] R).lTensor (R ⧸ Ideal.span {π})) := fun h ↦
  one_tmul_one_ne_zero hπ <| h <| by
    rw [LinearMap.lTensor_tmul, LinearMap.smul_apply, LinearMap.id_apply, map_zero,
      one_tmul_smul_eq_zero]

-- Multiplication by a nonunit `π` on `R` is a generic isomorphism that fails the reduction test.
example (hπ : ¬ IsUnit π) :
    Bijective ((π • LinearMap.id : R →ₗ[R] R).lTensor A) ∧
      ¬ Injective ((π • LinearMap.id : R →ₗ[R] R).lTensor (R ⧸ Ideal.span {π})) :=
  ⟨bijective_lTensor_smul_id (A := A), not_injective_lTensor_quotient_smul_id hπ⟩

section Inclusion

variable (K : Type*) [CommRing K] [Algebra R K] [IsLocalization.Away π K]

include A in
/-- For a nonzerodivisor `π`, the inclusion `R → R[1/π]` becomes bijective after inverting `π`. -/
theorem bijective_lTensor_linearMap (hπ : π ∈ nonZeroDivisors R) :
    Bijective ((Algebra.linearMap R K).lTensor A) := by
  have : Module.Flat R A := IsLocalization.flat A (Submonoid.powers π)
  refine ⟨Module.Flat.lTensor_preserves_injective_linearMap _
    (IsLocalization.injective K (Submonoid.powers_le.mpr hπ)), ?_⟩
  rw [← LinearMap.range_eq_top, eq_top_iff, ← TensorProduct.span_tmul_eq_top, Submodule.span_le]
  rintro _ ⟨a, k, rfl⟩
  -- Write `k = x / π ^ n` and move `π ^ n` across the tensor sign.
  obtain ⟨⟨x, _, n, rfl⟩, hk⟩ := IsLocalization.surj (Submonoid.powers π) k
  obtain ⟨b, rfl⟩ : ∃ b : A, a = π ^ n • b :=
    ⟨IsLocalization.Away.invSelf π ^ n * a, by
      rw [Algebra.smul_def, ← mul_assoc, map_pow, ← mul_pow, IsLocalization.Away.mul_invSelf,
        one_pow, one_mul]⟩
  refine ⟨b ⊗ₜ x, ?_⟩
  rw [LinearMap.lTensor_tmul, Algebra.linearMap_apply, ← hk, smul_tmul, Algebra.smul_def,
    mul_comm]

/-- For a nonunit nonzerodivisor `π`, the inclusion `R → R[1/π]` is not surjective. -/
theorem not_surjective_linearMap (hπ : π ∈ nonZeroDivisors R) (hπu : ¬ IsUnit π) :
    ¬ Surjective (Algebra.linearMap R K) := fun h ↦ hπu <| by
  obtain ⟨x, hx⟩ := h (IsLocalization.Away.invSelf π)
  refine IsUnit.of_mul_eq_one x (IsLocalization.injective K (Submonoid.powers_le.mpr hπ) ?_)
  rw [Algebra.linearMap_apply] at hx
  rw [map_mul, hx, IsLocalization.Away.mul_invSelf, map_one]

/-- For a nonunit `π`, the inclusion `R → R[1/π]` is not injective modulo `π`: the class of
`1 ⊗ 1` is nonzero but maps to `1 ⊗ π • π⁻¹ = 0`. -/
theorem not_injective_lTensor_quotient_linearMap (hπ : ¬ IsUnit π) :
    ¬ Injective ((Algebra.linearMap R K).lTensor (R ⧸ Ideal.span {π})) := fun h ↦
  one_tmul_one_ne_zero hπ <| h <| by
    rw [LinearMap.lTensor_tmul, map_zero, Algebra.linearMap_apply, map_one,
      ← IsLocalization.Away.mul_invSelf (S := K) π, ← Algebra.smul_def, one_tmul_smul_eq_zero]

end Inclusion

-- The inclusion `ℤ_p → ℚ_p` of flat `ℤ_p`-modules is bijective after inverting `p`, but neither
-- surjective nor injective modulo `p`: generic equality does not recover the integral model.
example (p : ℕ) [Fact p.Prime] :
    Bijective ((Algebra.linearMap ℤ_[p] ℚ_[p]).lTensor (Localization.Away (p : ℤ_[p]))) ∧
      ¬ Surjective (Algebra.linearMap ℤ_[p] ℚ_[p]) ∧
      ¬ Injective ((Algebra.linearMap ℤ_[p] ℚ_[p]).lTensor (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p])})) :=
  have : IsLocalization.Away (p : ℤ_[p]) ℚ_[p] :=
    PadicInt.irreducible_p.isLocalizationAway_fractionRing
  have hp : (p : ℤ_[p]) ∈ nonZeroDivisors ℤ_[p] :=
    mem_nonZeroDivisors_of_ne_zero PadicInt.prime_p.ne_zero
  ⟨bijective_lTensor_linearMap ℚ_[p] hp, not_surjective_linearMap ℚ_[p] hp
    PadicInt.prime_p.not_isUnit, not_injective_lTensor_quotient_linearMap ℚ_[p]
    PadicInt.prime_p.not_isUnit⟩

end TauCeti.Examples.LinearMapAway
