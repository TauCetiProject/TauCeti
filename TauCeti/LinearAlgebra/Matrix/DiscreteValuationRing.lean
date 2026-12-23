/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
import TauCeti.RingTheory.Valuation.FinsetDvd

/-!
# Matrices over a discrete valuation ring

Let `R` be a discrete valuation ring with an irreducible element `ϖ`. This file shows that every
nonzero matrix over `R`, square or not, is a power of `ϖ` times a matrix with a unit entry.

An entry of minimal valuation divides every entry
(`TauCeti.PreValuationRing.exists_forall_dvd`), and this entry is a unit times a power of `ϖ`
(`IsDiscreteValuationRing.eq_unit_mul_pow_irreducible`).

## Main results

* `Matrix.exists_eq_pow_smul_and_isUnit_apply`: over a discrete valuation ring with an irreducible
  `ϖ`, every nonzero matrix `A` is `ϖ ^ k • B` for some `k` and a matrix `B` with a unit entry.
-/

public section

namespace Matrix

variable {R : Type*} [CommRing R] {m n : Type*}

/-- **A matrix over a discrete valuation ring is a power of a uniformizer times a matrix with a
unit entry.** If `ϖ` is irreducible in a discrete valuation ring `R`, every nonzero matrix `A`
over `R` is `ϖ ^ k • B` for some `k` and a matrix `B` with a unit entry. -/
theorem exists_eq_pow_smul_and_isUnit_apply [Finite m] [Finite n] [IsDomain R]
    [IsDiscreteValuationRing R] {ϖ : R} (hϖ : Irreducible ϖ) {A : Matrix m n R} (hA : A ≠ 0) :
    ∃ (k : ℕ) (B : Matrix m n R), A = ϖ ^ k • B ∧ ∃ i j, IsUnit (B i j) := by
  obtain ⟨i₀, j₀, h₀⟩ : ∃ i j, A i j ≠ 0 := by
    by_contra! h
    exact hA (Matrix.ext h)
  have : Nonempty (m × n) := ⟨(i₀, j₀)⟩
  -- an entry `A i j` of minimal valuation divides every entry
  obtain ⟨⟨i, j⟩, hij⟩ := TauCeti.PreValuationRing.exists_forall_dvd fun p : m × n ↦ A p.1 p.2
  have hd0 : A i j ≠ 0 := fun h ↦ h₀ (zero_dvd_iff.mp (h ▸ hij (i₀, j₀)))
  obtain ⟨k, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hd0 hϖ
  choose w hw using hij
  have hAw (a : m) (b : n) : A a b = ϖ ^ k * (↑u * w (a, b)) := by
    rw [← mul_assoc, mul_comm (ϖ ^ k), ← hu]
    exact hw (a, b)
  refine ⟨k, of fun a b ↦ ↑u * w (a, b), ?_, i, j, ?_⟩
  · ext a b
    rw [Matrix.smul_apply, of_apply, smul_eq_mul]
    exact hAw a b
  · have hw1 : w (i, j) = 1 := mul_left_cancel₀ hd0 ((hw (i, j)).symm.trans (mul_one _).symm)
    rw [of_apply, hw1, mul_one]
    exact u.isUnit

end Matrix
