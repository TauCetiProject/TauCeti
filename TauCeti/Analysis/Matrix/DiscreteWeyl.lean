/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.LinearAlgebra.Matrix.Trace.Partial

/-!
# Discrete Weyl (clock-and-shift) unitaries and partial-trace averaging

Given a finite index type `n` with `|n| ≠ 0` and an equivalence `e : n ≃ ZMod |n|`, the discrete
Weyl (clock-and-shift) matrix `TauCeti.weylMatrix e a b` multiplies row `i` by the additive
character `ZMod.stdAddChar (a * e i)` and shifts the index by `b`. Each `weylMatrix e a b` is
unitary, and averaging conjugation by `1 ⊗ₖ weylMatrix e a b` over `(a, b) ∈ ZMod |n| × ZMod |n|`
recovers `|n| • (Tr₂ Y ⊗ₖ 1)`.

## Main definitions

* `TauCeti.weylMatrix`: the discrete Weyl (clock-and-shift) matrix indexed by `a, b : ZMod |n|`.

## Main results

* `TauCeti.weylMatrix_apply`: entry formula for `weylMatrix`.
* `TauCeti.weylMatrix_mem_unitary`: each discrete Weyl matrix is unitary.
* `TauCeti.sum_weylMatrix_conj_eq`: averaging conjugation by `1 ⊗ₖ weylMatrix e a b` yields
  `|n| • (Tr₂ Y ⊗ₖ 1)`.
-/

public section

open Matrix
open scoped Kronecker

namespace TauCeti

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The discrete Weyl (clock-and-shift) matrix associated with an identification
`e : n ≃ ZMod (Fintype.card n)` and parameters `a b : ZMod (Fintype.card n)`. -/
noncomputable def weylMatrix [DecidableEq n] [NeZero (Fintype.card n)]
    (e : n ≃ ZMod (Fintype.card n)) (a b : ZMod (Fintype.card n)) : Matrix n n ℂ :=
  (diagonal fun i => ZMod.stdAddChar (a * e i)).submatrix (Equiv.refl n)
    (e.trans ((Equiv.subRight b).trans e.symm))

/-- The `(i, j)` entry of `weylMatrix e a b` is `ZMod.stdAddChar (a * e i)` when `e j = e i + b`
and `0` otherwise. -/
theorem weylMatrix_apply [DecidableEq n] [NeZero (Fintype.card n)]
    (e : n ≃ ZMod (Fintype.card n)) (a b : ZMod (Fintype.card n)) (i j : n) :
    weylMatrix e a b i j = if e j = e i + b then ZMod.stdAddChar (a * e i) else 0 := by
  simp only [weylMatrix, submatrix_apply, Equiv.refl_apply, Equiv.trans_apply,
    Equiv.subRight_apply, diagonal_apply]
  refine if_congr ?_ rfl rfl
  rw [eq_comm, Equiv.symm_apply_eq, sub_eq_iff_eq_add]

/-- Every discrete Weyl matrix `weylMatrix e a b` is unitary. -/
theorem weylMatrix_mem_unitary [DecidableEq n] [NeZero (Fintype.card n)]
    (e : n ≃ ZMod (Fintype.card n)) (a b : ZMod (Fintype.card n)) :
    weylMatrix e a b ∈ unitary (Matrix n n ℂ) := by
  rw [weylMatrix, submatrix_equiv_mem_unitary, diagonal_mem_unitary, Pi.mem_unitary_iff]
  intro i
  rw [Unitary.mem_iff]
  constructor
  · rw [Complex.star_def, ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, neg_add_cancel,
      AddChar.map_zero_eq_one]
  · rw [Complex.star_def, ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, add_neg_cancel,
      AddChar.map_zero_eq_one]

private theorem weylMatrix_conj_apply [DecidableEq m] [DecidableEq n] [NeZero (Fintype.card n)]
    (e : n ≃ ZMod (Fintype.card n)) (Y : Matrix (m × n) (m × n) ℂ)
    (a b : ZMod (Fintype.card n)) (i₁ i₂ : m) (j₁ j₂ : n) :
    (((1 : Matrix m m ℂ) ⊗ₖ weylMatrix e a b) * Y *
      ((1 : Matrix m m ℂ) ⊗ₖ (weylMatrix e a b)ᴴ)) (i₁, j₁) (i₂, j₂) =
    (ZMod.stdAddChar (a * e j₁) * star (ZMod.stdAddChar (a * e j₂))) *
      Y (i₁, e.symm (e j₁ + b)) (i₂, e.symm (e j₂ + b)) := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kronecker_apply, Matrix.one_apply,
    conjTranspose_apply, weylMatrix_apply]
  rw [Finset.sum_eq_single i₂]
  · rw [Finset.sum_eq_single (e.symm (e j₂ + b))]
    · rw [Finset.sum_eq_single i₁]
      · rw [Finset.sum_eq_single (e.symm (e j₁ + b))]
        · simp; ring
        · intro k₁ _ hk₁
          have : e k₁ ≠ e j₁ + b := fun h => hk₁ (e.injective (by rw [h]; simp))
          simp [this]
        · simp
      · intro k₁ _ hk₁; simp [hk₁.symm]
      · simp
    · intro k₂ _ hk₂
      have : e k₂ ≠ e j₂ + b := fun h => hk₂ (e.injective (by rw [h]; simp))
      simp [this]
    · simp
  · intro k₂ _ hk₂; simp [hk₂]
  · simp

/-- **Discrete Weyl averaging identity.** Summing conjugation by `1 ⊗ₖ weylMatrix e a b` over all
`(a, b) ∈ ZMod |n| × ZMod |n|` yields `|n| • (Tr₂ Y ⊗ₖ 1)`. -/
theorem sum_weylMatrix_conj_eq [DecidableEq m] [DecidableEq n] [NeZero (Fintype.card n)]
    (e : n ≃ ZMod (Fintype.card n)) (Y : Matrix (m × n) (m × n) ℂ) :
    ∑ p : ZMod (Fintype.card n) × ZMod (Fintype.card n),
      ((1 : Matrix m m ℂ) ⊗ₖ weylMatrix e p.1 p.2) * Y *
        ((1 : Matrix m m ℂ) ⊗ₖ (weylMatrix e p.1 p.2)ᴴ) =
      (Fintype.card n : ℂ) • (Matrix.partialTraceRight Y ⊗ₖ (1 : Matrix n n ℂ)) := by
  let d := Fintype.card n
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp only [Matrix.sum_apply, Fintype.sum_prod_type]
  trans ∑ b : ZMod d,
      (∑ a : ZMod d, ZMod.stdAddChar (a * e j₁) * star (ZMod.stdAddChar (a * e j₂))) *
        Y (i₁, e.symm (e j₁ + b)) (i₂, e.symm (e j₂ + b))
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => weylMatrix_conj_apply e Y a b i₁ i₂ j₁ j₂
  have horth : ∑ a : ZMod d, ZMod.stdAddChar (a * e j₁) * star (ZMod.stdAddChar (a * e j₂)) =
      if j₁ = j₂ then (d : ℂ) else 0 := by
    simp_rw [Complex.star_def, ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul,
      ← sub_eq_add_neg, ← mul_sub]
    rw [AddChar.sum_mulShift (e j₁ - e j₂) (ZMod.isPrimitive_stdAddChar d)]
    simp [d, ZMod.card, sub_eq_zero, e.injective.eq_iff]
  simp_rw [horth]
  simp only [Matrix.smul_apply, kronecker_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hj : j₁ = j₂
  · subst hj
    simp only [↓reduceIte, mul_one, partialTraceRight_apply, Finset.mul_sum]
    have hbij : ∑ b : ZMod d, Y (i₁, e.symm (e j₁ + b)) (i₂, e.symm (e j₁ + b)) =
        ∑ k : n, Y (i₁, k) (i₂, k) :=
      Equiv.sum_comp ((Equiv.addLeft (e j₁)).trans e.symm) fun k => Y (i₁, k) (i₂, k)
    rw [← Finset.mul_sum, hbij, Finset.mul_sum]
  · simp [hj]

end TauCeti
