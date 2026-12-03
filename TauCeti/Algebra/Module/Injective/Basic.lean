/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Injective
import Mathlib.Algebra.Ring.NonZeroDivisors

/-!
# Retracts and divisibility of injective modules

A retract of an injective module in the same universe is injective, straight from the class
`Module.Injective`. An injective module is divisible by every element `n` whose right
multiplication on the ring is injective: extend `a ↦ a • x` along right multiplication by `n`.

## Main results

* `Module.Injective.of_leftInverse`: a retract of an injective module of the same universe is
  injective.
* `Module.Injective.exists_smul_eq`: an injective module is divisible by every right
  non-zero-divisor.
-/

public section

universe u v

variable {R : Type u} [Ring R] {Q : Type v} [AddCommGroup Q] [Module R Q]
  {M : Type v} [AddCommGroup M] [Module R M]

/-- **Injective modules are closed under retracts.** If `M` admits a split inclusion into an
injective module `Q` of the same universe, then `M` is injective. -/
theorem Module.Injective.of_leftInverse (hQ : Module.Injective R Q) (s : M →ₗ[R] Q)
    (r : Q →ₗ[R] M) (hrs : ∀ m, r (s m) = m) : Module.Injective R M :=
  ⟨fun X Y _ _ _ _ f hf g => by
    obtain ⟨h, hh⟩ := hQ.out f hf (s ∘ₗ g)
    exact ⟨r ∘ₗ h, fun x => by simp only [LinearMap.comp_apply, hh, hrs]⟩⟩

/-- **An injective module is divisible by right non-zero-divisors**: if right multiplication by
`n` on `R` is injective, every element of an injective module is a multiple of `n`. -/
theorem Module.Injective.exists_smul_eq [Module.Injective R Q] [Small.{v} R] {n : R}
    (hn : n ∈ nonZeroDivisorsRight R) (x : Q) : ∃ y : Q, n • y = x := by
  -- Extend `a ↦ a • x` along right multiplication by `n`, and evaluate at `1`.
  have hN : Function.Injective (LinearMap.mulRight R n) := fun a b hab ↦
    (mul_cancel_right_mem_nonZeroDivisorsRight hn).1 hab
  obtain ⟨h, hh⟩ := Module.Injective.extension_property R Q R R _ hN
    (LinearMap.toSpanSingleton R Q x)
  refine ⟨h 1, ?_⟩
  rw [← LinearMap.map_smul, smul_eq_mul, mul_one]
  simpa using LinearMap.congr_fun hh 1
