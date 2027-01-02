/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Complex.Module
public import TauCeti.RingTheory.Polynomial.ThreeTermRecurrence
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.RCLike.Lemmas

/-!
# The Jacobi difference expression and the polynomials of both kinds

For real sequences `a b : ℕ → ℝ`, the *Jacobi expression* `τ` acts on complex sequences by
`(τ u)₀ = a₀ u₁ + b₀ u₀` and `(τ u)ₙ₊₁ = aₙ₊₁ uₙ₊₂ + bₙ₊₁ uₙ₊₁ + aₙ uₙ`. The polynomials of the
first kind `pₙ` and of the second kind `qₙ` satisfy
`pₙ₊₂ = ((X - bₙ₊₁) pₙ₊₁ - aₙ pₙ) / aₙ₊₁`, with `p₀ = 1`, `p₁ = (X - b₀) / a₀` and `q₀ = 0`,
`q₁ = 1 / a₀`. This file proves the algebraic identities that relate them.

## Main definitions

* `TauCeti.JacobiMatrix.jacobiSeq`, `TauCeti.JacobiMatrix.jacobiExpr`: the Jacobi expression,
  as a function of sequences and as a `ℂ`-linear map.
* `TauCeti.JacobiMatrix.firstKind`, `TauCeti.JacobiMatrix.secondKind`: the polynomials
  `pₙ` and `qₙ`.
* `TauCeti.JacobiMatrix.firstKindSeq`, `TauCeti.JacobiMatrix.secondKindSeq`: the sequences
  `p_z = (pₙ(z))ₙ` and `q_z = (qₙ(z))ₙ` for `z : ℂ`.
* `TauCeti.JacobiMatrix.wronskian`: the Wronskian `W(γ, β)ₙ = aₙ (γₙ₊₁ βₙ - γₙ βₙ₊₁)`.

## Main statements

* `TauCeti.JacobiMatrix.firstKind_eq_C_mul_monicThreeTerm`,
  `TauCeti.JacobiMatrix.secondKind_eq_C_mul_corecursive`, and their conjunction
  `TauCeti.JacobiMatrix.firstKind_eq_monicThreeTerm`: `pₙ = (a₀ ⋯ aₙ₋₁)⁻¹ Pₙ` and
  `qₙ = (a₀ ⋯ aₙ₋₁)⁻¹ Qₙ`, where `Pₙ = Polynomial.monicThreeTerm b β n`,
  `Qₙ = Polynomial.corecursive b β n` and `βₖ = aₖ₋₁²`, for every real sequence `a`.
* `TauCeti.JacobiMatrix.natDegree_firstKind_le`: `pₙ` has degree at most `n`.
* `TauCeti.JacobiMatrix.X_mul_firstKind_zero`, `TauCeti.JacobiMatrix.X_mul_firstKind_succ`: the
  three-term relation `X pₙ = aₙ pₙ₊₁ + bₙ pₙ + aₙ₋₁ pₙ₋₁` (with `a₋₁ p₋₁ = 0`) when `aₙ ≠ 0`.
  `TauCeti.JacobiMatrix.X_pow_succ_mul_firstKind_zero` and
  `TauCeti.JacobiMatrix.X_pow_succ_mul_firstKind_succ` multiply it by `Xᵏ`.
* `TauCeti.JacobiMatrix.jacobiExpr_firstKindSeq`: `τ p_z = z p_z` and `τ q_z = e₀ + z q_z`
  when no `aₙ` vanishes; `TauCeti.JacobiMatrix.jacobiExpr_firstKindSeq_apply` and
  `TauCeti.JacobiMatrix.jacobiExpr_secondKindSeq_apply` give them at an index `k` with `aₖ ≠ 0`.
* `TauCeti.JacobiMatrix.jacobiExpr_eq_smul_iff`: when no `aₙ` vanishes, the solutions of
  `τ u = z u` are the multiples `u₀ p_z`.
* `TauCeti.JacobiMatrix.firstKindSeq_conj`, `TauCeti.JacobiMatrix.secondKindSeq_conj`:
  `pₙ(conj z) = conj pₙ(z)` and `qₙ(conj z) = conj qₙ(z)`.
* `TauCeti.JacobiMatrix.sum_jacobiExpr_mul_sub`: the Green sum
  `∑_{k ≤ n} ((τ γ)ₖ βₖ - γₖ (τ β)ₖ) = W(γ, β)ₙ`.
* `TauCeti.JacobiMatrix.wronskian_secondKindSeq_firstKindSeq`: the Wronskian of the two kinds,
  `aₙ (qₙ₊₁(z) pₙ(z) - qₙ(z) pₙ₊₁(z)) = 1` when `a₀, ..., aₙ` do not vanish.

## References

* K. Schmüdgen, *The Moment Problem*, Graduate Texts in Mathematics 277, Springer, Cham, 2017.
-/

public section

noncomputable section

open Finset Polynomial

namespace TauCeti.JacobiMatrix

/-- The Jacobi difference expression on complex sequences:
`(τ u)₀ = a₀ u₁ + b₀ u₀`, `(τ u)ₙ₊₁ = aₙ₊₁ uₙ₊₂ + bₙ₊₁ uₙ₊₁ + aₙ uₙ`. -/
def jacobiSeq (a b : ℕ → ℝ) (u : ℕ → ℂ) : ℕ → ℂ
  | 0 => a 0 * u 1 + b 0 * u 0
  | n + 1 => a (n + 1) * u (n + 2) + b (n + 1) * u (n + 1) + a n * u n

/-- The Jacobi expression as a linear map of the space of all complex sequences. -/
def jacobiExpr (a b : ℕ → ℝ) : (ℕ → ℂ) →ₗ[ℂ] (ℕ → ℂ) where
  toFun := jacobiSeq a b
  map_add' u v := by
    funext n
    cases n <;> simp only [jacobiSeq, Pi.add_apply] <;> ring
  map_smul' c u := by
    funext n
    cases n <;> simp only [jacobiSeq, Pi.smul_apply, smul_eq_mul, RingHom.id_apply] <;> ring

/-- The polynomials of the first kind, `p₀ = 1`, `p₁ = (X - b₀)/a₀`,
`p_{n+2} = ((X - b_{n+1}) p_{n+1} - aₙ pₙ)/a_{n+1}` (Schmüdgen 2017, Proposition 5.6). -/
def firstKind (a b : ℕ → ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | 1 => C (a 0)⁻¹ * (X - C (b 0))
  | n + 2 => C (a (n + 1))⁻¹ *
      ((X - C (b (n + 1))) * firstKind a b (n + 1) - C (a n) * firstKind a b n)

/-- The polynomials of the second kind, `q₀ = 0`, `q₁ = 1/a₀`, with the recurrence of the
first kind (Schmüdgen 2017, §5.4, with `s₀ = 1`). -/
def secondKind (a b : ℕ → ℝ) : ℕ → ℝ[X]
  | 0 => 0
  | 1 => C (a 0)⁻¹
  | n + 2 => C (a (n + 1))⁻¹ *
      ((X - C (b (n + 1))) * secondKind a b (n + 1) - C (a n) * secondKind a b n)

/-- The sequence `p_z = (pₙ(z))ₙ`. -/
def firstKindSeq (a b : ℕ → ℝ) (z : ℂ) : ℕ → ℂ := fun n ↦ aeval z (firstKind a b n)

/-- The sequence `q_z = (qₙ(z))ₙ`. -/
def secondKindSeq (a b : ℕ → ℝ) (z : ℂ) : ℕ → ℂ := fun n ↦ aeval z (secondKind a b n)

/-- The Wronskian `W(γ, β)ₙ = aₙ (γₙ₊₁ βₙ - γₙ βₙ₊₁)` (Schmüdgen 2017, §5.5). -/
def wronskian (a : ℕ → ℝ) (γ β : ℕ → ℂ) (n : ℕ) : ℂ :=
  a n * (γ (n + 1) * β n - γ n * β (n + 1))

section Equations

variable (a b : ℕ → ℝ)

/-! ### Equation lemmas -/

@[simp]
theorem jacobiSeq_zero (u : ℕ → ℂ) : jacobiSeq a b u 0 = a 0 * u 1 + b 0 * u 0 := by
  rfl

@[simp]
theorem jacobiSeq_succ (u : ℕ → ℂ) (n : ℕ) :
    jacobiSeq a b u (n + 1) = a (n + 1) * u (n + 2) + b (n + 1) * u (n + 1) + a n * u n := by
  rfl

@[simp]
theorem jacobiExpr_apply (u : ℕ → ℂ) : jacobiExpr a b u = jacobiSeq a b u := by
  rfl

@[simp]
theorem firstKind_zero : firstKind a b 0 = 1 := by
  simp [firstKind]

@[simp]
theorem firstKind_one : firstKind a b 1 = C (a 0)⁻¹ * (X - C (b 0)) := by
  simp [firstKind]

@[simp]
theorem firstKind_add_two (n : ℕ) :
    firstKind a b (n + 2) = C (a (n + 1))⁻¹ *
      ((X - C (b (n + 1))) * firstKind a b (n + 1) - C (a n) * firstKind a b n) := by
  simp [firstKind]

@[simp]
theorem secondKind_zero : secondKind a b 0 = 0 := by
  simp [secondKind]

@[simp]
theorem secondKind_one : secondKind a b 1 = C (a 0)⁻¹ := by
  simp [secondKind]

@[simp]
theorem secondKind_add_two (n : ℕ) :
    secondKind a b (n + 2) = C (a (n + 1))⁻¹ *
      ((X - C (b (n + 1))) * secondKind a b (n + 1) - C (a n) * secondKind a b n) := by
  simp [secondKind]

theorem firstKindSeq_apply (z : ℂ) (n : ℕ) : firstKindSeq a b z n = aeval z (firstKind a b n) := by
  rfl

theorem secondKindSeq_apply (z : ℂ) (n : ℕ) :
    secondKindSeq a b z n = aeval z (secondKind a b n) := by
  rfl

@[simp]
theorem firstKindSeq_zero (z : ℂ) : firstKindSeq a b z 0 = 1 := by
  rw [firstKindSeq_apply, firstKind_zero, map_one]

@[simp]
theorem firstKindSeq_one (z : ℂ) : firstKindSeq a b z 1 = (a 0 : ℂ)⁻¹ * (z - b 0) := by
  simp only [firstKindSeq_apply, firstKind_one, map_mul, map_sub, aeval_C, aeval_X,
    Complex.coe_algebraMap, Complex.ofReal_inv]

@[simp]
theorem firstKindSeq_add_two (z : ℂ) (n : ℕ) :
    firstKindSeq a b z (n + 2) = (a (n + 1) : ℂ)⁻¹ *
      ((z - b (n + 1)) * firstKindSeq a b z (n + 1) - a n * firstKindSeq a b z n) := by
  simp only [firstKindSeq_apply, firstKind_add_two, map_mul, map_sub, aeval_C, aeval_X,
    Complex.coe_algebraMap, Complex.ofReal_inv]

@[simp]
theorem secondKindSeq_zero (z : ℂ) : secondKindSeq a b z 0 = 0 := by
  rw [secondKindSeq_apply, secondKind_zero, map_zero]

@[simp]
theorem secondKindSeq_one (z : ℂ) : secondKindSeq a b z 1 = (a 0 : ℂ)⁻¹ := by
  simp only [secondKindSeq_apply, secondKind_one, aeval_C, Complex.coe_algebraMap,
    Complex.ofReal_inv]

@[simp]
theorem secondKindSeq_add_two (z : ℂ) (n : ℕ) :
    secondKindSeq a b z (n + 2) = (a (n + 1) : ℂ)⁻¹ *
      ((z - b (n + 1)) * secondKindSeq a b z (n + 1) - a n * secondKindSeq a b z n) := by
  simp only [secondKindSeq_apply, secondKind_add_two, map_mul, map_sub, aeval_C, aeval_X,
    Complex.coe_algebraMap, Complex.ofReal_inv]

theorem wronskian_def (γ β : ℕ → ℂ) (n : ℕ) :
    wronskian a γ β n = a n * (γ (n + 1) * β n - γ n * β (n + 1)) := by
  rfl

end Equations

/-! ### The monic form -/

/-- The step of the monic form: for all `P₀ P₁`, with `c = a₀ ⋯ aₙ₋₁`,
`aₙ₊₁⁻¹ ((X - bₙ₊₁) (c aₙ)⁻¹ P₁ - aₙ c⁻¹ P₀) = (c aₙ aₙ₊₁)⁻¹ ((X - bₙ₊₁) P₁ - aₙ² P₀)`. -/
private theorem C_inv_prod_mul_add_two (a b : ℕ → ℝ) (n : ℕ) (P₀ P₁ : ℝ[X]) :
    C (a (n + 1))⁻¹ * ((X - C (b (n + 1))) *
        (C (∏ k ∈ range (n + 1), a k)⁻¹ * P₁) - C (a n) * (C (∏ k ∈ range n, a k)⁻¹ * P₀)) =
      C (∏ k ∈ range (n + 1 + 1), a k)⁻¹ * ((X - C (b (n + 1))) * P₁ - C (a n ^ 2) * P₀) := by
  simp only [prod_range_succ]
  generalize ∏ k ∈ range n, a k = c
  have h₂ : (c * a n * a (n + 1))⁻¹ * a n ^ 2 = (a (n + 1))⁻¹ * a n * c⁻¹ := by
    rw [mul_inv, mul_inv]
    linear_combination (c⁻¹ * (a (n + 1))⁻¹) * inv_mul_mul_self (a n)
  have e₁ : C (c * a n * a (n + 1))⁻¹ = C (a (n + 1))⁻¹ * C (c * a n)⁻¹ := by
    rw [← C_mul, mul_inv_rev]
  have e₂ : C (c * a n * a (n + 1))⁻¹ * C (a n ^ 2) =
      C (a (n + 1))⁻¹ * C (a n) * C c⁻¹ := by
    rw [← C_mul, ← C_mul, ← C_mul, h₂]
  linear_combination (-(X - C (b (n + 1))) * P₁) * e₁ + P₀ * e₂

/-- The monic form of the first kind: `pₙ = (a₀ ⋯ aₙ₋₁)⁻¹ Pₙ`, where
`Pₙ = Polynomial.monicThreeTerm b β n` and `βₖ = aₖ₋₁²`, for every real sequence `a`. -/
theorem firstKind_eq_C_mul_monicThreeTerm (a b : ℕ → ℝ) (n : ℕ) :
    firstKind a b n = C (∏ k ∈ range n, a k)⁻¹ * monicThreeTerm b (fun k ↦ a (k - 1) ^ 2) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih₀ ih₁ =>
    rw [firstKind_add_two, ih₁, ih₀, monicThreeTerm_add_two, C_inv_prod_mul_add_two]
    simp only [Nat.add_sub_cancel]

/-- The monic form of the second kind: `qₙ = (a₀ ⋯ aₙ₋₁)⁻¹ Qₙ`, where
`Qₙ = Polynomial.corecursive b β n` and `βₖ = aₖ₋₁²`, for every real sequence `a`. -/
theorem secondKind_eq_C_mul_corecursive (a b : ℕ → ℝ) (n : ℕ) :
    secondKind a b n = C (∏ k ∈ range n, a k)⁻¹ * corecursive b (fun k ↦ a (k - 1) ^ 2) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih₀ ih₁ =>
    rw [secondKind_add_two, ih₁, ih₀, corecursive_add_two, C_inv_prod_mul_add_two]
    simp only [Nat.add_sub_cancel]

/-- The monic form of both kinds: `pₙ = (a₀ ⋯ aₙ₋₁)⁻¹ Pₙ` and `qₙ = (a₀ ⋯ aₙ₋₁)⁻¹ Qₙ`, where
`Pₙ = Polynomial.monicThreeTerm b β n`, `Qₙ = Polynomial.corecursive b β n` and `βₖ = aₖ₋₁²`,
for every real sequence `a` (Schmüdgen 2017, Corollary 5.7, for the leading coefficient). -/
theorem firstKind_eq_monicThreeTerm (a b : ℕ → ℝ) (n : ℕ) :
    firstKind a b n =
        C (∏ k ∈ range n, a k)⁻¹ * monicThreeTerm b (fun k ↦ a (k - 1) ^ 2) n ∧
      secondKind a b n =
        C (∏ k ∈ range n, a k)⁻¹ * corecursive b (fun k ↦ a (k - 1) ^ 2) n :=
  ⟨firstKind_eq_C_mul_monicThreeTerm a b n, secondKind_eq_C_mul_corecursive a b n⟩

/-- The polynomial of the first kind `pₙ` has degree at most `n`, for every real sequence `a`. -/
theorem natDegree_firstKind_le (a b : ℕ → ℝ) (n : ℕ) : (firstKind a b n).natDegree ≤ n := by
  rw [firstKind_eq_C_mul_monicThreeTerm]
  exact (natDegree_C_mul_le _ _).trans (natDegree_monicThreeTerm _ _ n).le

/-- The coefficient of `xⁿ` in `pₙ` is `(a₀ ⋯ aₙ₋₁)⁻¹`. -/
@[simp]
theorem coeff_firstKind_self (a b : ℕ → ℝ) (n : ℕ) :
    (firstKind a b n).coeff n = (∏ k ∈ range n, a k)⁻¹ := by
  have h := (monic_monicThreeTerm b (fun k ↦ a (k - 1) ^ 2) n).coeff_natDegree
  rw [natDegree_monicThreeTerm] at h
  rw [firstKind_eq_C_mul_monicThreeTerm, coeff_C_mul, h, mul_one]

/-- The three-term relation of the first kind at the index `0`: `X p₀ = a₀ p₁ + b₀ p₀` when
`a₀ ≠ 0` (Schmüdgen 2017, Proposition 5.6). -/
theorem X_mul_firstKind_zero {a : ℕ → ℝ} (h : a 0 ≠ 0) (b : ℕ → ℝ) :
    X * firstKind a b 0 = C (a 0) * firstKind a b 1 + C (b 0) * firstKind a b 0 := by
  rw [firstKind_zero, firstKind_one, ← mul_assoc, ← C_mul, mul_inv_cancel₀ h, C_1]
  ring

/-- The three-term relation of the first kind, `X pₙ₊₁ = aₙ₊₁ pₙ₊₂ + bₙ₊₁ pₙ₊₁ + aₙ pₙ` when
`aₙ₊₁ ≠ 0` (Schmüdgen 2017, Proposition 5.6). -/
theorem X_mul_firstKind_succ {a : ℕ → ℝ} {n : ℕ} (h : a (n + 1) ≠ 0) (b : ℕ → ℝ) :
    X * firstKind a b (n + 1) =
      C (a (n + 1)) * firstKind a b (n + 2) + C (b (n + 1)) * firstKind a b (n + 1) +
        C (a n) * firstKind a b n := by
  rw [firstKind_add_two, ← mul_assoc, ← C_mul, mul_inv_cancel₀ h, C_1]
  ring

/-- The three-term relation of the first kind at the index `0`, multiplied by `Xᵏ`:
`Xᵏ⁺¹ p₀ = a₀ Xᵏ p₁ + b₀ Xᵏ p₀` when `a₀ ≠ 0`. -/
theorem X_pow_succ_mul_firstKind_zero {a : ℕ → ℝ} (h : a 0 ≠ 0) (b : ℕ → ℝ) (k : ℕ) :
    X ^ (k + 1) * firstKind a b 0 =
      C (a 0) * (X ^ k * firstKind a b 1) + C (b 0) * (X ^ k * firstKind a b 0) := by
  rw [pow_succ, mul_assoc, X_mul_firstKind_zero h]
  ring

/-- The three-term relation of the first kind, multiplied by `Xᵏ`:
`Xᵏ⁺¹ pₙ₊₁ = aₙ₊₁ Xᵏ pₙ₊₂ + bₙ₊₁ Xᵏ pₙ₊₁ + aₙ Xᵏ pₙ` when `aₙ₊₁ ≠ 0`. -/
theorem X_pow_succ_mul_firstKind_succ {a : ℕ → ℝ} {n : ℕ} (h : a (n + 1) ≠ 0) (b : ℕ → ℝ)
    (k : ℕ) :
    X ^ (k + 1) * firstKind a b (n + 1) =
      C (a (n + 1)) * (X ^ k * firstKind a b (n + 2)) +
        C (b (n + 1)) * (X ^ k * firstKind a b (n + 1)) + C (a n) * (X ^ k * firstKind a b n) := by
  rw [pow_succ, mul_assoc, X_mul_firstKind_succ h]
  ring

/-- If the off-diagonal entry at index `m` vanishes, both kinds vanish at every index
`n + 1` with `m ≤ n`. -/
theorem kindSeq_succ_eq_zero {a : ℕ → ℝ} {m n : ℕ} (hm : a m = 0) (hmn : m ≤ n)
    (b : ℕ → ℝ) (z : ℂ) :
    firstKindSeq a b z (n + 1) = 0 ∧ secondKindSeq a b z (n + 1) = 0 := by
  have hp : ∏ k ∈ range (n + 1), a k = 0 :=
    prod_eq_zero (mem_range.mpr (Nat.lt_succ_of_le hmn)) hm
  simp only [firstKindSeq_apply, secondKindSeq_apply, firstKind_eq_C_mul_monicThreeTerm,
    secondKind_eq_C_mul_corecursive, hp, inv_zero, map_zero, zero_mul, and_self]

/-! ### The eigen-relations -/

/-- The eigen-relation of the first kind at one index: `(τ p_z)ₖ = z pₖ(z)` when `aₖ ≠ 0`. -/
theorem jacobiExpr_firstKindSeq_apply {a : ℕ → ℝ} {k : ℕ} (hk : a k ≠ 0) (b : ℕ → ℝ) (z : ℂ) :
    jacobiExpr a b (firstKindSeq a b z) k = z * firstKindSeq a b z k := by
  have hk' : (a k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  rcases k with _ | k
  · rw [jacobiExpr_apply, jacobiSeq_zero, firstKindSeq_one, firstKindSeq_zero,
      mul_inv_cancel_left₀ hk']
    ring
  · rw [jacobiExpr_apply, jacobiSeq_succ, firstKindSeq_add_two, mul_inv_cancel_left₀ hk']
    ring

/-- The eigen-relation of the second kind at one index: `(τ q_z)ₖ = (e₀)ₖ + z qₖ(z)` when
`aₖ ≠ 0`. -/
theorem jacobiExpr_secondKindSeq_apply {a : ℕ → ℝ} {k : ℕ} (hk : a k ≠ 0) (b : ℕ → ℝ)
    (z : ℂ) :
    jacobiExpr a b (secondKindSeq a b z) k =
      (Pi.single 0 1 : ℕ → ℂ) k + z * secondKindSeq a b z k := by
  have hk' : (a k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  rcases k with _ | k
  · rw [jacobiExpr_apply, jacobiSeq_zero, secondKindSeq_one, secondKindSeq_zero,
      Pi.single_eq_same, mul_inv_cancel₀ hk']
    ring
  · rw [jacobiExpr_apply, jacobiSeq_succ, secondKindSeq_add_two, mul_inv_cancel_left₀ hk',
      Pi.single_eq_of_ne k.succ_ne_zero]
    ring

/-- `p_z` and `q_z` solve the recurrence: `τ p_z = z p_z` and `τ q_z = e₀ + z q_z` for every
complex `z`, when no `aₙ` vanishes (Schmüdgen 2017, Lemma 5.16). -/
theorem jacobiExpr_firstKindSeq {a : ℕ → ℝ} (ha : ∀ n, a n ≠ 0) (b : ℕ → ℝ) (z : ℂ) :
    jacobiExpr a b (firstKindSeq a b z) = z • firstKindSeq a b z ∧
      jacobiExpr a b (secondKindSeq a b z) = Pi.single 0 1 + z • secondKindSeq a b z :=
  ⟨funext fun k ↦ jacobiExpr_firstKindSeq_apply (ha k) b z,
    funext fun k ↦ jacobiExpr_secondKindSeq_apply (ha k) b z⟩

/-- The solutions of `τ u = z u` are the multiples of `p_z` when no `aₙ` vanishes: then
`τ u = z u` exactly when `u = u₀ p_z`, as the recurrence determines `uₙ₊₁` from `uₙ` and `uₙ₋₁`
(Schmüdgen 2017, Proposition 6.6). -/
theorem jacobiExpr_eq_smul_iff {a : ℕ → ℝ} (ha : ∀ n, a n ≠ 0) (b : ℕ → ℝ) (z : ℂ)
    (u : ℕ → ℂ) : jacobiExpr a b u = z • u ↔ u = u 0 • firstKindSeq a b z := by
  refine ⟨fun hu ↦ ?_, fun hu ↦ ?_⟩
  · -- Two consecutive entries determine the next one, so induct on pairs of entries.
    have key (n : ℕ) : u n = u 0 * firstKindSeq a b z n ∧
        u (n + 1) = u 0 * firstKindSeq a b z (n + 1) := by
      induction n with
      | zero =>
        have h := congrFun hu 0
        rw [jacobiExpr_apply, jacobiSeq_zero, Pi.smul_apply, smul_eq_mul] at h
        have ha₀ : (a 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ha 0)
        refine ⟨by rw [firstKindSeq_zero, mul_one], ?_⟩
        rw [firstKindSeq_one]
        field_simp
        linear_combination h
      | succ n ih =>
        have h := congrFun hu (n + 1)
        rw [jacobiExpr_apply, jacobiSeq_succ, Pi.smul_apply, smul_eq_mul, ih.1, ih.2] at h
        have ha₁ : (a (n + 1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ha (n + 1))
        refine ⟨ih.2, ?_⟩
        rw [firstKindSeq_add_two]
        field_simp
        linear_combination h
    exact funext fun n ↦ (key n).1
  · rw [hu, map_smul, (jacobiExpr_firstKindSeq ha b z).1, smul_comm]

/-- The polynomials of the first kind have real coefficients: `pₙ(conj z) = conj pₙ(z)`. -/
@[simp]
theorem firstKindSeq_conj (a b : ℕ → ℝ) (z : ℂ) (n : ℕ) :
    firstKindSeq a b (starRingEnd ℂ z) n = starRingEnd ℂ (firstKindSeq a b z n) := by
  rw [firstKindSeq_apply, firstKindSeq_apply, aeval_conj]

/-- The polynomials of the second kind have real coefficients: `qₙ(conj z) = conj qₙ(z)`. -/
@[simp]
theorem secondKindSeq_conj (a b : ℕ → ℝ) (z : ℂ) (n : ℕ) :
    secondKindSeq a b (starRingEnd ℂ z) n = starRingEnd ℂ (secondKindSeq a b z n) := by
  rw [secondKindSeq_apply, secondKindSeq_apply, aeval_conj]

/-- The polynomials of the first kind are real at the origin. -/
@[simp] theorem conj_firstKindSeq_zero (a b : ℕ → ℝ) (n : ℕ) :
    starRingEnd ℂ (firstKindSeq a b 0 n) = firstKindSeq a b 0 n := by
  rw [← firstKindSeq_conj, map_zero]

/-- The polynomials of the second kind are real at the origin. -/
@[simp] theorem conj_secondKindSeq_zero (a b : ℕ → ℝ) (n : ℕ) :
    starRingEnd ℂ (secondKindSeq a b 0 n) = secondKindSeq a b 0 n := by
  rw [← secondKindSeq_conj, map_zero]

/-! ### The Green sum and the Wronskian -/

/-- The Green sum `∑_{k ≤ n} ((τγ)ₖ βₖ - γₖ (τβ)ₖ) = W(γ, β)ₙ` (Schmüdgen 2017, Lemma 5.23). -/
theorem sum_jacobiExpr_mul_sub (a b : ℕ → ℝ) (γ β : ℕ → ℂ) (n : ℕ) :
    ∑ k ∈ range (n + 1), (jacobiExpr a b γ k * β k - γ k * jacobiExpr a b β k) =
      wronskian a γ β n := by
  induction n with
  | zero =>
    rw [sum_range_one, jacobiExpr_apply, jacobiExpr_apply, jacobiSeq_zero, jacobiSeq_zero,
      wronskian_def]
    ring
  | succ n ih =>
    rw [sum_range_succ, ih, jacobiExpr_apply, jacobiExpr_apply, jacobiSeq_succ, jacobiSeq_succ,
      wronskian_def, wronskian_def]
    ring

/-- The Jacobi expression has real coefficients, so it commutes with complex conjugation:
`(τ ū)ₙ = conj (τ u)ₙ`. -/
theorem jacobiExpr_conj_apply (a b : ℕ → ℝ) (u : ℕ → ℂ) (n : ℕ) :
    jacobiExpr a b (fun k ↦ starRingEnd ℂ (u k)) n = starRingEnd ℂ (jacobiExpr a b u n) := by
  cases n <;> simp

/-- If `uₖ = 0` for `k > N`, then `(τ u)ₖ = 0` for `k > N + 1`. -/
theorem jacobiExpr_apply_eq_zero (a b : ℕ → ℝ) {u : ℕ → ℂ} {N : ℕ}
    (hu : ∀ k, N < k → u k = 0) {k : ℕ} (hk : N + 1 < k) : jacobiExpr a b u k = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [jacobiExpr_apply, jacobiSeq_succ, hu m (by omega), hu (m + 1) (by omega),
    hu (m + 2) (by omega)]
  simp

/-- Formal symmetry of `τ` against a finitely supported sequence: if `γₖ = 0` for `k > N`, then
`∑_{k ≤ N + 1} (τ γ)ₖ βₖ = ∑_{k ≤ N + 1} γₖ (τ β)ₖ` for every sequence `β`. -/
theorem sum_jacobiExpr_mul_eq_sum_mul_jacobiExpr (a b : ℕ → ℝ) {γ : ℕ → ℂ} {N : ℕ}
    (hγ : ∀ k, N < k → γ k = 0) (β : ℕ → ℂ) :
    ∑ k ∈ range (N + 2), jacobiExpr a b γ k * β k =
      ∑ k ∈ range (N + 2), γ k * jacobiExpr a b β k := by
  rw [← sub_eq_zero, ← sum_sub_distrib, sum_jacobiExpr_mul_sub a b γ β (N + 1), wronskian_def,
    hγ (N + 1 + 1) (by omega), hγ (N + 1) (by omega)]
  simp

/-- Green's identity for two solutions with respective source terms `c e₀` and `d e₀`.
The boundary contribution at zero accounts for the constants in the mixed kernels. -/
theorem wronskian_eq_of_jacobiExpr {a : ℕ → ℝ} {n : ℕ} {b : ℕ → ℝ} {u v : ℕ → ℂ}
    {z w c d : ℂ}
    (hu : ∀ k ≤ n, jacobiExpr a b u k = c * (Pi.single 0 1 : ℕ → ℂ) k + z * u k)
    (hv : ∀ k ≤ n, jacobiExpr a b v k = d * (Pi.single 0 1 : ℕ → ℂ) k + w * v k) :
    wronskian a u v n =
      c * v 0 - u 0 * d + (z - w) * ∑ k ∈ range (n + 1), u k * v k := by
  rw [← sum_jacobiExpr_mul_sub a b, ← sub_eq_iff_eq_add, mul_sum, ← sum_sub_distrib,
    sum_eq_single_of_mem 0 (mem_range.mpr n.succ_pos)]
  · rw [hu 0 n.zero_le, hv 0 n.zero_le, Pi.single_eq_same]
    ring
  · intro k hk hk₀
    have hkn := Nat.le_of_lt_succ (mem_range.mp hk)
    rw [hu k hkn, hv k hkn, Pi.single_eq_of_ne hk₀]
    ring

/-- The Wronskian of the two kinds: `aₙ (qₙ₊₁(z) pₙ(z) - qₙ(z) pₙ₊₁(z)) = 1` when
`a₀, ..., aₙ` do not vanish (Schmüdgen 2017, Corollary 5.25). -/
theorem wronskian_secondKindSeq_firstKindSeq {a : ℕ → ℝ} {n : ℕ} (ha : ∀ k ≤ n, a k ≠ 0)
    (b : ℕ → ℝ) (z : ℂ) :
    wronskian a (secondKindSeq a b z) (firstKindSeq a b z) n = 1 := by
  rw [← sum_jacobiExpr_mul_sub a b, sum_eq_single_of_mem 0 (mem_range.2 n.succ_pos)]
  · rw [jacobiExpr_secondKindSeq_apply (ha 0 n.zero_le) b,
      jacobiExpr_firstKindSeq_apply (ha 0 n.zero_le) b]
    simp
  · intro k hk hk₀
    have hak := ha k (Nat.lt_succ_iff.1 (mem_range.1 hk))
    rw [jacobiExpr_secondKindSeq_apply hak b, jacobiExpr_firstKindSeq_apply hak b,
      Pi.single_eq_of_ne hk₀]
    ring

/-! ### Checks -/

section Checks

variable (a b : ℕ → ℝ)

-- Check: `τe₀ = (b₀, a₀, 0, ...)`, at the indices 0 and 1.
example : jacobiExpr a b (Pi.single 0 1) 0 = b 0 ∧ jacobiExpr a b (Pi.single 0 1) 1 = a 0 := by
  simp

-- Check: `W(γ, γ)ₙ = 0` for every sequence `γ`.
example (γ : ℕ → ℂ) (n : ℕ) : wronskian a γ γ n = 0 := by
  rw [wronskian_def]
  ring

-- Check: `q₂ = (X - b₁)/(a₀a₁)`.
example : secondKind a b 2 = C (a 0 * a 1)⁻¹ * (X - C (b 1)) := by
  rw [secondKind_add_two a b 0, secondKind_one, secondKind_zero, mul_inv_rev, C_mul]
  ring

end Checks

end TauCeti.JacobiMatrix
