/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import TauCeti.RingTheory.Ideal.ScalarTorsion
public import TauCeti.RingTheory.RationalSubring

/-!
# Checks for rational elements and the torsion-free quotient

* In `ℤ/p²` the element `p` is rational and nonzero, but the torsion-free quotient
  `ℤ/p² ⧸ scalarTorsionIdeal ℤ (ℤ/p²)` is the zero ring, so the image of `p` there vanishes.
  Whether an element is a nonzero rational element therefore depends on whether it is read in a
  ring `R` or in its torsion-free quotient.
* In the torsion-free ring `ℤ_[p]`, `p ^ k` is a nonzero rational element, hence a
  nonzerodivisor.
* The variable `X` of `ℤ[X]` is not rational, while `1 / 2` is rational in `ℚ`.
-/

public section

namespace TauCeti.Examples.RationalSubring

open Polynomial

variable (p : ℕ) [hp : Fact p.Prime]

/-- In `ℤ/p²`, the element `p` is rational and nonzero. -/
theorem natCast_mem_rationalSubring_zmod_sq :
    (p : ZMod (p ^ 2)) ∈ rationalSubring (ZMod (p ^ 2)) ∧ (p : ZMod (p ^ 2)) ≠ 0 := by
  refine ⟨natCast_mem _ p, ?_⟩
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun h ↦ absurd (Nat.le_of_dvd hp.out.pos h)
    (not_le.mpr (by simpa using Nat.pow_lt_pow_right hp.out.one_lt one_lt_two))

/-- The torsion-free quotient of `ℤ/p²` is the zero ring. -/
theorem subsingleton_quotient_scalarTorsionIdeal_zmod_sq :
    Subsingleton (ZMod (p ^ 2) ⧸ scalarTorsionIdeal ℤ (ZMod (p ^ 2))) :=
  Ideal.Quotient.subsingleton_iff.mpr <| (scalarTorsionIdeal_int_eq_top_iff _).mpr <| by
    simp [ZMod.ringChar_zmod_n, hp.out.ne_zero]

/-- In `ℤ_[p]`, the nonzero rational element `p ^ k` is a nonzerodivisor. -/
theorem pow_mem_nonZeroDivisors_padicInt (k : ℕ) : (p : ℤ_[p]) ^ k ∈ nonZeroDivisors ℤ_[p] :=
  mem_nonZeroDivisors_of_mem_rationalSubring (pow_mem (natCast_mem _ p) k)
    (pow_ne_zero k (Nat.cast_ne_zero.mpr hp.out.ne_zero))

/-- The variable `X` of `ℤ[X]` is not rational: `n * X` is not a constant for `n ≠ 0`, and `0` is
not invertible in `ℤ[X]`. -/
theorem X_notMem_rationalSubring : (X : ℤ[X]) ∉ rationalSubring ℤ[X] := by
  rw [mem_rationalSubring_iff]
  rintro ⟨n, hn, m, hx⟩
  -- Comparing coefficients of `X` in `n * X = m` gives `n = 0`.
  rw [← C_eq_intCast] at hx
  have h1 := congrArg (fun p : ℤ[X] ↦ p.coeff 1) hx
  rw [coeff_C_of_ne_zero one_ne_zero] at h1
  simp at h1
  simp [h1] at hn

/-- `1 / 2` is rational in `ℚ`. -/
theorem half_mem_rationalSubring_rat : (1 / 2 : ℚ) ∈ rationalSubring ℚ := by
  rw [rationalSubring_eq_range_ratCastHom]
  exact ⟨1 / 2, by simp⟩

end TauCeti.Examples.RationalSubring
