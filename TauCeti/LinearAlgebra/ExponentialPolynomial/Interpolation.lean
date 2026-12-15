/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.ExponentialPolynomial.Regular
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.LinearAlgebra.End.Binomial

/-!
# Interpolation of powers of a linear automorphism

Every linear coordinate of the powers of a complex automorphism has a regular
extension to all character values and additive parameters. These extensions
give the entries of the family used for real Jordan decomposition.

## References

* D. W. Morris, *Ratner's Theorems on Unipotent Flows*, §4.3, Proposition 4.3.3 and
  Theorem 4.3.4, pp. 131–132, for the real Jordan factors in an algebraic group.
  The interpolation argument here uses exponential polynomials.
-/

public section

open Polynomial Module

namespace TauCeti.ExponentialPolynomial

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

variable {A : End ℂ V} (hA : Function.Injective A) (ℓ : V →ₗ[ℂ] ℂ)

include hA

private theorem exists_regular_of_mem {v : V} {a : ℂ} (hv : v ∈ A.maxGenEigenspace a) :
    ∃ f : Point → ℂ, Regular f ∧ ∀ n : ℕ, f (generator ^ n) = ℓ ((A ^ n) v) := by
  obtain ⟨d, hd⟩ := (End.mem_maxGenEigenspace _ _ _).mp hv
  by_cases ha : a = 0
  · rw [ha, zero_smul, sub_zero, pow_apply_eq_iterate] at hd
    have hv0 : v = 0 := hA.iterate d (hd.trans (by rw [← pow_apply_eq_iterate, map_zero]))
    exact ⟨_, Regular.const 0, fun _ ↦ by simp [hv0]⟩
  let u := a⁻¹ • A
  have hu : u - 1 = a⁻¹ • (A - a • 1) := by
    rw [smul_sub, inv_smul_smul₀ ha]
  have hz : ((u - 1) ^ d) v = 0 := by
    rw [hu, _root_.smul_pow, LinearMap.smul_apply, hd, smul_zero]
  obtain ⟨p, hp⟩ :=
    u.exists_polynomial_pow_apply_of_sub_one_pow_apply_eq_zero v hz ℓ
  refine ⟨_, Regular.atom (Units.mk0 a ha) p, fun n ↦ ?_⟩
  rw [generator_pow_fst, generator_pow_snd, Units.val_mk0, hp]
  dsimp [u]
  rw [_root_.smul_pow, LinearMap.smul_apply, map_smul, smul_eq_mul, ← mul_assoc, ← mul_pow,
    mul_inv_cancel₀ ha, one_pow, one_mul]

/-- A linear coordinate of the powers of a complex automorphism has a
regular extension from the natural samples to all character values. -/
theorem exists_regular_pow_apply [FiniteDimensional ℂ V] (v : V) :
    ∃ f : Point → ℂ, Regular f ∧ ∀ n : ℕ, f (generator ^ n) = ℓ ((A ^ n) v) := by
  have hv : v ∈ ⨆ a, A.maxGenEigenspace a := by
    rw [End.iSup_maxGenEigenspace_eq_top]
    exact Submodule.mem_top
  refine Submodule.iSup_induction _ (motive := fun v ↦ ∃ f : Point → ℂ, Regular f ∧
    ∀ n : ℕ, f (generator ^ n) = ℓ ((A ^ n) v)) hv
      (fun _ _ h ↦ exists_regular_of_mem hA ℓ h) ⟨_, Regular.const 0, fun _ ↦ by simp⟩ ?_
  · intro x y hx hy
    obtain ⟨f, hf, he⟩ := hx
    obtain ⟨g, hg, he'⟩ := hy
    exact ⟨_, hf.add hg, fun n ↦ by rw [he, he', map_add, map_add]⟩

end TauCeti.ExponentialPolynomial
