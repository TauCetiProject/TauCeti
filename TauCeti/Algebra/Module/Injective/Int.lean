/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Injective
public import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.Ring.NonZeroDivisors

/-!
# Projective and injective abelian groups

An abelian group that is both projective and injective as a `ℤ`-module is zero
(`Module.subsingleton_of_projective_of_injective_int`). An injective abelian group is divisible,
while a nonzero projective one has a nonzero linear form to `ℤ`, whose value on a nonzero element
cannot be divisible by every positive integer. So `ℤ` has dominant dimension zero.

## Main results

* `Module.Injective.exists_smul_eq`: an injective module over a commutative ring is divisible by
  every non-zero-divisor.
* `Module.subsingleton_of_projective_of_injective_int`: a projective and injective `ℤ`-module is
  zero.
-/

public section

universe u v

namespace Module

/-- **An injective module is divisible by non-zero-divisors**: over a commutative ring, every
element of an injective module is a multiple of `n` for each non-zero-divisor `n`. -/
theorem Injective.exists_smul_eq {R : Type u} [CommRing R] {I : Type v} [AddCommGroup I]
    [Module R I] [Module.Injective R I] [Small.{v} R] {n : R} (hn : n ∈ nonZeroDivisors R)
    (x : I) :
    ∃ y : I, n • y = x := by
  -- Extend `1 ↦ x` along multiplication by `n` on `R`, and evaluate at `1`.
  have hN : Function.Injective (n • LinearMap.id : R →ₗ[R] R) := fun a b hab ↦
    (mul_cancel_left_mem_nonZeroDivisors hn).1 (by simpa using hab)
  obtain ⟨h, hh⟩ := Module.Injective.extension_property R I R R _ hN
    (LinearMap.toSpanSingleton R I x)
  refine ⟨h 1, ?_⟩
  rw [← LinearMap.map_smul, smul_eq_mul, mul_one]
  simpa using LinearMap.congr_fun hh 1

/-- **A projective and injective `ℤ`-module is zero.** -/
theorem subsingleton_of_projective_of_injective_int (I : Type*) [AddCommGroup I] [Module ℤ I]
    [Module.Projective ℤ I] [Module.Injective ℤ I] : Subsingleton I := by
  refine ⟨fun x y ↦ sub_eq_zero.1 ?_⟩
  generalize x - y = z
  by_contra hz
  obtain ⟨s, hs⟩ := Module.projective_def'.1 ‹Module.Projective ℤ I›
  have hsz : s z ≠ 0 := fun h ↦ hz (by
    have := LinearMap.congr_fun hs z
    rw [LinearMap.comp_apply, h, map_zero, LinearMap.id_apply] at this
    exact this.symm)
  obtain ⟨a, ha⟩ := Finsupp.ne_iff.1 hsz
  let φ : I →ₗ[ℤ] ℤ := Finsupp.lapply a ∘ₗ s
  have hφ : φ z ≠ 0 := ha
  -- `z` is divisible by `N = |φ z| + 1`, since `I` is injective.
  let N : ℕ := (φ z).natAbs + 1
  obtain ⟨y, hy⟩ := Module.Injective.exists_smul_eq
    (mem_nonZeroDivisors_of_ne_zero (by positivity : (N : ℤ) ≠ 0)) z
  have hφz : φ z = (N : ℤ) * φ y := by rw [← hy, LinearMap.map_smul, smul_eq_mul]
  have hdvd : (N : ℤ) ∣ φ z := ⟨_, hφz⟩
  have := Int.natAbs_le_of_dvd_ne_zero hdvd hφ
  simp only [N, Int.natAbs_natCast] at this
  omega

end Module
