/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
import TauCeti.LinearAlgebra.Quotient.Pi.SpanSingleton
import TauCeti.RingTheory.DiscreteValuationRing.Valuation
import TauCeti.RingTheory.Valuation.ZPow

/-!
# Matrices over a discrete valuation ring

Let `R` be a discrete valuation ring with an irreducible element `ϖ`. This file shows that every
nonzero matrix over `R`, square or not and of any size, is a power of `ϖ` times a matrix with a
unit entry.

An entry of minimal additive valuation (`ENat.exists_eq_iInf`) divides every entry
(`IsDiscreteValuationRing.addVal_le_iff_dvd`), so the matrix is this entry times a matrix with
the entry `1` at the same place (`TauCeti.exists_eq_smul_of_forall_dvd`). The entry is a unit
times a power of `ϖ` (`IsDiscreteValuationRing.eq_unit_mul_pow_irreducible`).

It also computes the valuations of the entries of `ϖ ^ a * M`, for a matrix `M` over the fraction
field and a tuple `a` of integers.

## Main results

* `Matrix.exists_eq_pow_smul_and_isUnit_apply`: over a discrete valuation ring with an irreducible
  `ϖ`, every nonzero matrix `A` is `ϖ ^ k • B` for some `k` and a matrix `B` with a unit entry.
* `Valuation.map_diagonal_zpow_mul_apply`: if `v π = exp (-1)`, multiplying a matrix on the left
  by the diagonal matrix of the powers `π ^ a i` multiplies the valuations in row `i` by
  `exp (-a i)`. The form for invertible matrices over the fraction field of a discrete valuation
  ring is `Matrix.GeneralLinearGroup.valuation_diagGL_zpow_mul_apply`.
-/

public section

open scoped WithZero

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

/-- **Valuations of a matrix scaled by rows.** If `v π = exp (-1)`, multiplying a matrix on the left
by the diagonal matrix with entries `π ^ a i` multiplies the valuation of the entry at `(i, j)` by
`exp (-a i)`. -/
theorem _root_.Valuation.map_diagonal_zpow_mul_apply {K : Type*} [DivisionRing K] [Fintype m]
    [DecidableEq m] (v : Valuation K ℤᵐ⁰) {π : K} (hπ : v π = WithZero.exp (-1)) (a : m → ℤ)
    (M : Matrix m n K) (i : m) (j : n) :
    v ((diagonal (fun i ↦ π ^ a i) * M) i j) = WithZero.exp (-a i) * v (M i j) := by
  rw [diagonal_mul, map_mul, v.map_zpow_of_eq_exp_neg_one hπ]

namespace GeneralLinearGroup

variable [IsDomain R] [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K]
  [IsFractionRing R K] [Fintype m] [DecidableEq m] {ϖ : R} {π : Kˣ}

/-- For an irreducible `ϖ` of a discrete valuation ring, multiplying an invertible matrix over the
fraction field on the left by the diagonal matrix with entries `ϖ ^ a i` multiplies the valuation of
the entry at `(i, j)` by `exp (-a i)`. -/
theorem valuation_diagGL_zpow_mul_apply (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π)
    (a : m → ℤ) (g : GL m K) (i j : m) :
    (IsDiscreteValuationRing.maximalIdeal R).valuation K
        ((GeneralLinearGroup.diagonal (fun i ↦ π ^ a i) * g) i j) =
      WithZero.exp (-a i) * (IsDiscreteValuationRing.maximalIdeal R).valuation K (g i j) := by
  simpa only [Units.val_mul, GeneralLinearGroup.coe_diagonal_apply, Units.val_zpow_eq_zpow_val]
    using Valuation.map_diagonal_zpow_mul_apply _
      (hπ ▸ TauCeti.IsDiscreteValuationRing.valuation_algebraMap_of_irreducible K hϖ) a g.val i j

/-- Let `ϖ` be an irreducible element of a discrete valuation ring. If the diagonal entry of `g` at
`i` is `1`, for instance if `g` is unitriangular, then the diagonal entry of `ϖ ^ a * g` at `i` has
valuation `exp (-a i)`. -/
theorem valuation_diagGL_zpow_mul_apply_self (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π)
    (a : m → ℤ) {g : GL m K} {i : m} (hg : g i i = 1) :
    (IsDiscreteValuationRing.maximalIdeal R).valuation K
        ((GeneralLinearGroup.diagonal (fun i ↦ π ^ a i) * g) i i) = WithZero.exp (-a i) := by
  rw [valuation_diagGL_zpow_mul_apply hϖ hπ, hg, map_one, mul_one]

end GeneralLinearGroup

end Matrix
