/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.LinearAlgebra.Matrix.Trace.Partial
public import TauCeti.RepresentationTheory.Heisenberg.Schroedinger.Basic
import TauCeti.Analysis.Complex.Circle.Basic

/-!
# Discrete Weyl (clock-and-shift) unitaries and partial-trace averaging

For `e : n ≃ ZMod d` (`[NeZero d]`), `TauCeti.weylMatrix e a b` (clock `a`, shift `b`) has `(i, j)`
entry `ZMod.stdAddChar (a * e i)` if `e j = e i + b`, else `0`. Reindexed by `e`, it equals the
`LinearMap.polarizedSchroedinger` operator of `(0, (b, a))` for multiplication on `ZMod d`, giving
its identity, product, and adjoint laws. Averaging conjugation by `1 ⊗ₖ weylMatrix e a b` yields
`d • (Tr₂ Y ⊗ₖ 1)`.

## Main definitions
* `TauCeti.weylMatrix`: the discrete Weyl matrix indexed by `a, b : ZMod d`.

## Main results
* `TauCeti.weylMatrix_apply`: entry formula for `weylMatrix`.
* `TauCeti.weylMatrix_eq_submatrix_toMatrix'_polarizedSchroedinger`: bridge to
  `LinearMap.polarizedSchroedinger` at `(0, (b, a))`.
* `TauCeti.weylMatrix_zero_zero`: `weylMatrix e 0 0 = 1`.
* `TauCeti.weylMatrix_mul`: `W(a₁, b₁) W(a₂, b₂) = χ(a₂ b₁) W(a₁ + a₂, b₁ + b₂)`
  (`χ = ZMod.stdAddChar`).
* `TauCeti.weylMatrix_mem_unitary`: each discrete Weyl matrix is unitary.
* `TauCeti.conjTranspose_weylMatrix`: `W(a, b)ᴴ = χ(a b) W(-a, -b)` (`χ = ZMod.stdAddChar`).
* `TauCeti.sum_weylMatrix_conj_eq`: averaging conjugation yields `d • (Tr₂ Y ⊗ₖ 1)`.
-/

public section

open Matrix Multiplicative
open scoped Kronecker

namespace TauCeti

attribute [local instance] trivialMulDistribMulAction

variable {m n : Type*}

/-- The discrete Weyl (clock-and-shift) matrix associated with an identification
`e : n ≃ ZMod d`, clock parameter `a : ZMod d`, and shift parameter `b : ZMod d`: its `(i, j)`
entry is `ZMod.stdAddChar (a * e i)` if `e j = e i + b` and `0` otherwise. -/
noncomputable def weylMatrix [DecidableEq n] {d : ℕ} [NeZero d]
    (e : n ≃ ZMod d) (a b : ZMod d) : Matrix n n ℂ :=
  (diagonal fun i => ZMod.stdAddChar (a * e i)).submatrix (Equiv.refl n)
    (e.trans ((Equiv.subRight b).trans e.symm))

/-- The `(i, j)` entry of `weylMatrix e a b` is `ZMod.stdAddChar (a * e i)` when `e j = e i + b`
and `0` otherwise. -/
theorem weylMatrix_apply [DecidableEq n] {d : ℕ} [NeZero d]
    (e : n ≃ ZMod d) (a b : ZMod d) (i j : n) :
    weylMatrix e a b i j = if e j = e i + b then ZMod.stdAddChar (a * e i) else 0 := by
  simp only [weylMatrix, submatrix_apply, Equiv.refl_apply, Equiv.trans_apply,
    Equiv.subRight_apply, diagonal_apply]
  refine if_congr ?_ rfl rfl
  rw [eq_comm, Equiv.symm_apply_eq, sub_eq_iff_eq_add]

/-- `weylMatrix e a b` is the `e`-reindexing of `LinearMap.toMatrix'` of the
`LinearMap.polarizedSchroedinger` operator of `(0, (b, a))` for `LinearMap.mul (ZMod d) (ZMod d)`
with character `ZMod.stdAddChar`. -/
theorem weylMatrix_eq_submatrix_toMatrix'_polarizedSchroedinger [DecidableEq n] {d : ℕ}
    [NeZero d] (e : n ≃ ZMod d) (a b : ZMod d) :
    weylMatrix e a b =
      (LinearMap.toMatrix'
        ((LinearMap.mul (ZMod d) (ZMod d)).polarizedSchroedinger ZMod.stdAddChar ℂ
          ⟨ofAdd 0, ofAdd (b, a)⟩)).submatrix e e := by
  ext i j
  simp only [weylMatrix_apply, submatrix_apply, LinearMap.toMatrix'_apply,
    LinearMap.polarizedSchroedinger_apply, toAdd_ofAdd, zero_add, LinearMap.mul_apply',
    Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, mul_comm (e i) a]
  exact if_congr eq_comm rfl rfl

/-- `weylMatrix e 0 0 = 1`. -/
@[simp]
theorem weylMatrix_zero_zero [DecidableEq n] {d : ℕ} [NeZero d] (e : n ≃ ZMod d) :
    weylMatrix e 0 0 = 1 := by
  rw [weylMatrix_eq_submatrix_toMatrix'_polarizedSchroedinger]
  have h1 : (⟨ofAdd 0, ofAdd ((0 : ZMod d), (0 : ZMod d))⟩ :
      (LinearMap.mul (ZMod d) (ZMod d)).polarizedForm.bilinearFactorSet.Extension) = 1 :=
    FactorSet.Extension.ext rfl rfl
  rw [h1, map_one, LinearMap.toMatrix'_one, submatrix_one_equiv]

/-- **Projective multiplication law:**
`weylMatrix e a₁ b₁ * weylMatrix e a₂ b₂ = χ(a₂ * b₁) • weylMatrix e (a₁ + a₂) (b₁ + b₂)`
with `χ = ZMod.stdAddChar`. -/
theorem weylMatrix_mul [Fintype n] [DecidableEq n] {d : ℕ} [NeZero d]
    (e : n ≃ ZMod d) (a₁ b₁ a₂ b₂ : ZMod d) :
    weylMatrix e a₁ b₁ * weylMatrix e a₂ b₂ =
      ZMod.stdAddChar (a₂ * b₁) • weylMatrix e (a₁ + a₂) (b₁ + b₂) := by
  let B := LinearMap.mul (ZMod d) (ZMod d)
  let ρ := B.polarizedSchroedinger ZMod.stdAddChar ℂ
  have hmul : (⟨ofAdd 0, ofAdd (b₁, a₁)⟩ : B.polarizedForm.bilinearFactorSet.Extension) *
      ⟨ofAdd 0, ofAdd (b₂, a₂)⟩ =
      FactorSet.inl _ (ofAdd (a₂ * b₁)) * ⟨ofAdd 0, ofAdd (b₁ + b₂, a₁ + a₂)⟩ := by
    refine FactorSet.Extension.ext (toAdd.injective ?_) (toAdd.injective ?_) <;>
      simp [B, mul_comm]
  rw [weylMatrix_eq_submatrix_toMatrix'_polarizedSchroedinger e a₁ b₁,
    weylMatrix_eq_submatrix_toMatrix'_polarizedSchroedinger e a₂ b₂,
    weylMatrix_eq_submatrix_toMatrix'_polarizedSchroedinger e (a₁ + a₂) (b₁ + b₂),
    submatrix_mul_equiv _ _ _ e e, ← LinearMap.toMatrix'_mul, ← map_mul ρ, hmul, map_mul,
    LinearMap.polarizedSchroedinger_inl, smul_mul_assoc, ← Module.End.one_eq_id, one_mul,
    map_smul, submatrix_smul]
  simp only [Pi.smul_apply, ρ, B]

/-- Every discrete Weyl matrix `weylMatrix e a b` is unitary. -/
theorem weylMatrix_mem_unitary [Fintype n] [DecidableEq n] {d : ℕ} [NeZero d]
    (e : n ≃ ZMod d) (a b : ZMod d) :
    weylMatrix e a b ∈ unitary (Matrix n n ℂ) := by
  rw [weylMatrix, submatrix_equiv_mem_unitary, diagonal_mem_unitary, Pi.mem_unitary_iff]
  exact fun i => by rw [ZMod.stdAddChar_apply]; exact Circle.coe_mem_unitary _

/-- Adjoint: `(weylMatrix e a b)ᴴ = ZMod.stdAddChar (a * b) • weylMatrix e (-a) (-b)`. -/
theorem conjTranspose_weylMatrix [DecidableEq n] {d : ℕ} [NeZero d]
    (e : n ≃ ZMod d) (a b : ZMod d) :
    (weylMatrix e a b)ᴴ = ZMod.stdAddChar (a * b) • weylMatrix e (-a) (-b) := by
  let := Fintype.ofEquiv (ZMod d) e.symm
  refine left_inv_eq_right_inv (a := weylMatrix e a b) ?_ ?_
  · simpa only [star_eq_conjTranspose] using
      Unitary.star_mul_self_of_mem (weylMatrix_mem_unitary e a b)
  · rw [Matrix.mul_smul, weylMatrix_mul, smul_smul, ← AddChar.map_add_eq_mul]; simp

private theorem weylMatrix_conj_apply [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {d : ℕ} [NeZero d] (e : n ≃ ZMod d) (Y : Matrix (m × n) (m × n) ℂ)
    (a b : ZMod d) (i₁ i₂ : m) (j₁ j₂ : n) :
    (((1 : Matrix m m ℂ) ⊗ₖ weylMatrix e a b) * Y *
      ((1 : Matrix m m ℂ) ⊗ₖ (weylMatrix e a b)ᴴ)) (i₁, j₁) (i₂, j₂) =
    (ZMod.stdAddChar (a * e j₁) * star (ZMod.stdAddChar (a * e j₂))) *
      Y (i₁, e.symm (e j₁ + b)) (i₂, e.symm (e j₂ + b)) := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kronecker_apply, Matrix.one_apply,
    conjTranspose_apply, weylMatrix_apply, ← Equiv.eq_symm_apply, star_ite, star_zero,
    ite_mul, zero_mul, mul_ite, mul_zero, one_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  ring

/-- **Discrete Weyl averaging identity.** Summing conjugation by `1 ⊗ₖ weylMatrix e a b` over all
`(a, b) ∈ ZMod d × ZMod d` yields `d • (Tr₂ Y ⊗ₖ 1)`. -/
theorem sum_weylMatrix_conj_eq [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {d : ℕ} [NeZero d] (e : n ≃ ZMod d) (Y : Matrix (m × n) (m × n) ℂ) :
    ∑ p : ZMod d × ZMod d,
      ((1 : Matrix m m ℂ) ⊗ₖ weylMatrix e p.1 p.2) * Y *
        ((1 : Matrix m m ℂ) ⊗ₖ (weylMatrix e p.1 p.2)ᴴ) =
      (d : ℂ) • (Matrix.partialTraceRight Y ⊗ₖ (1 : Matrix n n ℂ)) := by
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
    simp [ZMod.card, sub_eq_zero, e.injective.eq_iff]
  simp_rw [horth]
  simp only [Matrix.smul_apply, kronecker_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hj : j₁ = j₂
  · subst hj
    simp only [↓reduceIte, mul_one, partialTraceRight_apply, ← Finset.mul_sum]
    exact congrArg ((d : ℂ) * ·)
      (Equiv.sum_comp ((Equiv.addLeft (e j₁)).trans e.symm) fun k => Y (i₁, k) (i₂, k))
  · simp [hj]

end TauCeti
