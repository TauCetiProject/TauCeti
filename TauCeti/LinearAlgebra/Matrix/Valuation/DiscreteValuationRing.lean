/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
import TauCeti.LinearAlgebra.Quotient.Pi.SpanSingleton

/-!
# Matrices over a discrete valuation ring

Let `R` be a discrete valuation ring with an irreducible element `ϖ`. This file shows that every
nonzero matrix over `R`, square or not and of any size, is a power of `ϖ` times a matrix with a
unit entry.

An entry of minimal additive valuation (`ENat.exists_eq_iInf`) divides every entry
(`IsDiscreteValuationRing.addVal_le_iff_dvd`), so the matrix is this entry times a matrix with
the entry `1` at the same place (`TauCeti.exists_eq_smul_of_forall_dvd`). The entry is a unit
times a power of `ϖ` (`IsDiscreteValuationRing.eq_unit_mul_pow_irreducible`).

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
theorem exists_eq_pow_smul_and_isUnit_apply [IsDomain R] [IsDiscreteValuationRing R]
    (A : Matrix m n R) {ϖ : R} (hϖ : Irreducible ϖ) (hA : A ≠ 0) :
    ∃ (k : ℕ) (B : Matrix m n R), A = ϖ ^ k • B ∧ ∃ i j, IsUnit (B i j) := by
  obtain ⟨i₀, j₀, h₀⟩ : ∃ i j, A i j ≠ 0 := by
    by_contra! h
    exact hA (Matrix.ext h)
  have : Nonempty (m × n) := ⟨(i₀, j₀)⟩
  -- an entry `A i j` of minimal valuation divides every entry
  obtain ⟨⟨i, j⟩, hij⟩ :=
    ENat.exists_eq_iInf fun p : m × n ↦ IsDiscreteValuationRing.addVal R (A p.1 p.2)
  have hdvd (p : m × n) : A i j ∣ A p.1 p.2 :=
    IsDiscreteValuationRing.addVal_le_iff_dvd.mp (hij.trans_le (iInf_le _ p))
  have hd0 : A i j ≠ 0 := fun h ↦ h₀ (zero_dvd_iff.mp (h ▸ hdvd (i₀, j₀)))
  obtain ⟨k, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hd0 hϖ
  obtain ⟨w, hw1, hw⟩ :=
    TauCeti.exists_eq_smul_of_forall_dvd (v := fun p : m × n ↦ A p.1 p.2) (x₀ := (i, j)) hdvd
  refine ⟨k, of fun a b ↦ ↑u * w (a, b), ?_, i, j, ?_⟩
  · ext a b
    simp only [Matrix.smul_apply, of_apply, smul_eq_mul]
    rw [← mul_assoc, mul_comm (ϖ ^ k), ← hu]
    exact congrFun hw (a, b)
  · rw [of_apply, hw1, mul_one]
    exact u.isUnit

end Matrix
