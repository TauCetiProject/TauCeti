/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExponentialPolynomial.Regular
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Interpolation of powers of a linear automorphism

On a generalized eigenspace, each coordinate of the orbit is an
exponential times a polynomial by the binomial theorem. Addition then
gives regular interpolation on the whole space.
-/

public section

open Polynomial Module

namespace ExponentialPolynomial

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

private theorem binomial (u : End ℂ V) (v : V) {d : ℕ} (hd : ((u - 1) ^ d) v = 0)
    (n : ℕ) : (u ^ n) v = ∑ k ∈ Finset.range d, n.choose k • (((u - 1) ^ k) v) := by
  have he := (Commute.one_right (u - 1)).add_pow n
  simp only [sub_add_cancel, one_pow, mul_one, ← nsmul_eq_mul'] at he
  rw [he, LinearMap.sum_apply]
  simp only [LinearMap.smul_apply]
  rcases le_total (n + 1) d with h | h
  · apply Finset.sum_subset (Finset.range_mono h)
    intro k _ hk
    simp only [Finset.mem_range] at hk
    rw [Nat.choose_eq_zero_of_lt (show n < k by omega), zero_smul]
  · symm
    apply Finset.sum_subset (Finset.range_mono h)
    intro k _ hk
    have hdk : d ≤ k := not_lt.mp (mt Finset.mem_range.mpr hk)
    have hz : ((u - 1) ^ k) v = 0 := by
      rw [← Nat.sub_add_cancel hdk, pow_add, mul_apply_eq_comp, hd, map_zero]
    rw [hz, smul_zero]

private theorem exists_polynomial (u : End ℂ V) (v : V) {d : ℕ} (hd : ((u - 1) ^ d) v = 0)
    (ℓ : V →ₗ[ℂ] ℂ) :
    ∃ p : ℂ[X], ∀ n : ℕ, p.eval (n : ℂ) = ℓ ((u ^ n) v) := by
  refine ⟨∑ k ∈ Finset.range d, C (ℓ (((u - 1) ^ k) v) / k.factorial) * descPochhammer ℂ k,
    fun n ↦ ?_⟩
  rw [eval_finsetSum, binomial u v hd n, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [eval_mul, eval_C, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, map_nsmul, nsmul_eq_mul]
  have hk : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  field_simp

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
    rw [hu, smul_pow, LinearMap.smul_apply, hd, smul_zero]
  obtain ⟨p, hp⟩ := exists_polynomial u v hz ℓ
  refine ⟨_, Regular.atom (Units.mk0 a ha) p, fun n ↦ ?_⟩
  rw [generator_pow_fst, generator_pow_snd, Units.val_mk0, hp]
  dsimp [u]
  rw [smul_pow, LinearMap.smul_apply, map_smul, smul_eq_mul, ← mul_assoc, ← mul_pow,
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

end ExponentialPolynomial
