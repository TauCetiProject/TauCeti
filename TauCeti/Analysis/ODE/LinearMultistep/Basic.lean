/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Derivative
public import TauCeti.Analysis.ODE.OneStep.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-!
# Linear multistep methods

A `LinearMultistepMethod k` records two real coefficient vectors indexed from `0` to `k`.
Its characteristic polynomials `LinearMultistepMethod.rho` and `LinearMultistepMethod.sigma`
use Mathlib's `Polynomial.ofFn`. The residual `LinearMultistepMethod.residual` uses
`meshNode` with constant steps, and `LinearMultistepMethod.IsExplicit` tests whether the last
field coefficient vanishes.

The coefficient and degree formulas include `LinearMultistepMethod.coeff_rho` and
`LinearMultistepMethod.natDegree_rho_of_ne_zero`. The evaluation formulas
`LinearMultistepMethod.aeval_rho` and `LinearMultistepMethod.aeval_derivative_rho`, in any
`ℝ`-algebra, give `LinearMultistepMethod.rho_eval` and `LinearMultistepMethod.derivative_rho_eval`
over `ℝ`, which specialize to
`LinearMultistepMethod.rho_eval_one` and `LinearMultistepMethod.derivative_rho_eval_one`,
which express the value and derivative at `1` as coefficient sums.
`LinearMultistepMethod.aeval_sigma` evaluates `σ` in any `ℝ`-algebra in the same way; over `ℝ`,
`LinearMultistepMethod.sigma_eval` gives the value of `σ` directly.

For the residual, `LinearMultistepMethod.residual_eq_of_isExplicit` isolates the newest term of an
explicit method, `LinearMultistepMethod.residual_eq_smul_add_smul` is linearity in the
coefficients, and `LinearMultistepMethod.residual_eq_sum_add_residual_zero` is the affine form in
`Y` for a field that does not depend on the state.

## References


* E. Süli, *Numerical Solution of Ordinary Differential Equations*, lecture notes,
  University of Oxford, 2022, Sections 3.1–3.2.
-/

public section

open Polynomial

namespace TauCeti

/-- The state coefficients `α` and field coefficients `β` of a linear `k`-step method.
No normalization or nonvanishing condition is imposed on the coefficients. -/
@[ext] structure LinearMultistepMethod (k : ℕ) where
  /-- The coefficients of the state values, from oldest to newest. -/
  α : Fin (k + 1) → ℝ
  /-- The coefficients of the field values, from oldest to newest. -/
  β : Fin (k + 1) → ℝ

namespace LinearMultistepMethod

variable {k : ℕ} (m : LinearMultistepMethod k)

/-- The first characteristic polynomial `ρ = ∑ j, α j X^j`. -/
noncomputable def rho : ℝ[X] := ofFn (k + 1) m.α

/-- The state coefficients give the monomial expansion of `m.rho`. -/
theorem rho_eq_sum_monomial : m.rho = ∑ j : Fin (k + 1), monomial (j : ℕ) (m.α j) :=
  ofFn_eq_sum_monomial m.α

/-- The second characteristic polynomial `σ = ∑ j, β j X^j`. -/
noncomputable def sigma : ℝ[X] := ofFn (k + 1) m.β

/-- The field coefficients give the monomial expansion of `m.sigma`. -/
theorem sigma_eq_sum_monomial : m.sigma = ∑ j : Fin (k + 1), monomial (j : ℕ) (m.β j) :=
  ofFn_eq_sum_monomial m.β

/-- At each index of the method, `m.rho` has the corresponding state coefficient. -/
@[simp] theorem coeff_rho (j : Fin (k + 1)) : m.rho.coeff (j : ℕ) = m.α j :=
  ofFn_coeff_eq_val_of_lt m.α j.isLt

/-- At each index of the method, `m.sigma` has the corresponding field coefficient. -/
@[simp] theorem coeff_sigma (j : Fin (k + 1)) : m.sigma.coeff (j : ℕ) = m.β j :=
  ofFn_coeff_eq_val_of_lt m.β j.isLt

/-- The coefficients of `m.rho` beyond the last state index vanish. -/
@[simp] theorem coeff_rho_eq_zero_of_lt {j : ℕ} (hj : k < j) : m.rho.coeff j = 0 :=
  ofFn_coeff_eq_zero_of_ge m.α hj

/-- The coefficients of `m.sigma` beyond the last field index vanish. -/
@[simp] theorem coeff_sigma_eq_zero_of_lt {j : ℕ} (hj : k < j) : m.sigma.coeff j = 0 :=
  ofFn_coeff_eq_zero_of_ge m.β hj

/-- The natural degree of `m.rho` is at most the step count. -/
theorem natDegree_rho_le : m.rho.natDegree ≤ k :=
  Nat.le_of_lt_succ (ofFn_natDegree_lt (Nat.succ_pos k) m.α)

/-- The natural degree of `m.sigma` is at most the step count. -/
theorem natDegree_sigma_le : m.sigma.natDegree ≤ k :=
  Nat.le_of_lt_succ (ofFn_natDegree_lt (Nat.succ_pos k) m.β)

/-- If the newest state coefficient is nonzero, the natural degree of `m.rho` is `k`. -/
theorem natDegree_rho_of_ne_zero (h : m.α (Fin.last k) ≠ 0) : m.rho.natDegree = k := by
  have hc : m.rho.coeff k ≠ 0 := (m.coeff_rho (Fin.last k)).trans_ne h
  exact le_antisymm m.natDegree_rho_le (le_natDegree_of_ne_zero hc)

/-- A method is explicit if the coefficient `β (Fin.last k)` of the newest field value is zero. -/
def IsExplicit : Prop := m.β (Fin.last k) = 0

/-- Explicitness is equivalent to vanishing of the newest field coefficient. -/
@[simp] theorem isExplicit_iff : m.IsExplicit ↔ m.β (Fin.last k) = 0 := Iff.rfl

/-- The residual of `Y` at index `n` on the uniform mesh with initial time `t₀` and step `h`.
It is the state sum minus `h` times the field sum for `f`, without division by `h`. -/
noncomputable def residual {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : ℝ → E → E) (t₀ h : ℝ) (Y : ℕ → E) (n : ℕ) : E :=
  (∑ j : Fin (k + 1), m.α j • Y (n + j)) -
    h • ∑ j : Fin (k + 1), m.β j • f (meshNode t₀ (fun _ ↦ h) (n + j)) (Y (n + j))

/-- The uniform-mesh residual computed at the times `t₀ + (n + j) * h`. -/
@[simp] theorem residual_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : ℝ → E → E) (t₀ h : ℝ) (Y : ℕ → E) (n : ℕ) :
    m.residual f t₀ h Y n =
      (∑ j : Fin (k + 1), m.α j • Y (n + j)) -
        h • ∑ j : Fin (k + 1), m.β j • f (t₀ + ((n + j : ℕ) : ℝ) * h) (Y (n + j)) := by
  rw [residual]
  simp only [meshNode_const]

/-- For an explicit method, the residual at `n` is `α_k • Y (n + k)` minus a term that uses
only the values `Y (n + j)` with `j < k`. -/
theorem residual_eq_of_isExplicit {E : Type*} [AddCommGroup E] [Module ℝ E] (hm : m.IsExplicit)
    (f : ℝ → E → E) (t₀ h : ℝ) (Y : ℕ → E) (n : ℕ) :
    m.residual f t₀ h Y n =
      m.α (Fin.last k) • Y (n + k) -
        (h • ∑ j : Fin k, m.β j.castSucc • f (t₀ + ((n + j : ℕ) : ℝ) * h) (Y (n + j)) -
          ∑ j : Fin k, m.α j.castSucc • Y (n + j)) := by
  rw [residual_apply, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, m.isExplicit_iff.1 hm,
    zero_smul, add_zero]
  simp only [Fin.val_castSucc, Fin.val_last]
  abel

/-- The residual is linear in the coefficients: if `m.α = a • m₁.α + b • m₂.α` and
`m.β = a • m₁.β + b • m₂.β`, then the residual of `m` is `a` times the residual of `m₁` plus
`b` times the residual of `m₂`. -/
theorem residual_eq_smul_add_smul {E : Type*} [AddCommGroup E] [Module ℝ E]
    {m₁ m₂ : LinearMultistepMethod k} {a b : ℝ}
    (hα : m.α = a • m₁.α + b • m₂.α) (hβ : m.β = a • m₁.β + b • m₂.β) (f : ℝ → E → E)
    (t₀ h : ℝ) (Y : ℕ → E) (n : ℕ) :
    m.residual f t₀ h Y n = a • m₁.residual f t₀ h Y n + b • m₂.residual f t₀ h Y n := by
  simp only [residual_apply, hα, hβ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul,
    mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
  module

/-- For a field `g` that does not depend on the state, the residual of `Y` is the linear
term `∑ j, α_j • Y (n + j)` plus the residual of the zero sequence. -/
theorem residual_eq_sum_add_residual_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g : ℝ → E) (t₀ h : ℝ) (Y : ℕ → E) (n : ℕ) :
    m.residual (fun t _ ↦ g t) t₀ h Y n =
      (∑ j : Fin (k + 1), m.α j • Y (n + j)) + m.residual (fun t _ ↦ g t) t₀ h 0 n := by
  rw [residual_apply, residual_apply]
  simp only [Pi.zero_apply, smul_zero, Finset.sum_const_zero, zero_sub]
  abel

/-- Evaluating `m.rho` in an `ℝ`-algebra weights each state coefficient by the corresponding
power of the argument. -/
theorem aeval_rho {A : Type*} [Semiring A] [Algebra ℝ A] (x : A) :
    aeval x m.rho = ∑ j : Fin (k + 1), m.α j • x ^ (j : ℕ) := by
  simp only [rho_eq_sum_monomial, map_sum, aeval_monomial, Algebra.smul_def]

/-- Evaluating `m.sigma` in an `ℝ`-algebra weights each field coefficient by the corresponding
power of the argument. -/
theorem aeval_sigma {A : Type*} [Semiring A] [Algebra ℝ A] (x : A) :
    aeval x m.sigma = ∑ j : Fin (k + 1), m.β j • x ^ (j : ℕ) := by
  simp only [sigma_eq_sum_monomial, map_sum, aeval_monomial, Algebra.smul_def]

/-- Evaluating `m.rho` weights each state coefficient by the corresponding power of `x`. -/
theorem rho_eval (x : ℝ) : m.rho.eval x = ∑ j, m.α j * x ^ (j : ℕ) := by
  simpa using m.aeval_rho x

/-- Evaluating `m.sigma` weights each field coefficient by the corresponding power of `x`. -/
theorem sigma_eval (x : ℝ) : m.sigma.eval x = ∑ j, m.β j * x ^ (j : ℕ) := by
  simp only [sigma_eq_sum_monomial, eval_finsetSum, eval_monomial]

/-- The derivative of `m.rho`, evaluated in an `ℝ`-algebra, is the sum of the differentiated
monomials at the argument. -/
theorem aeval_derivative_rho {A : Type*} [Semiring A] [Algebra ℝ A] (x : A) :
    aeval x (derivative m.rho) =
      ∑ j : Fin (k + 1), (m.α j * ((j : ℕ) : ℝ)) • x ^ ((j : ℕ) - 1) := by
  simp only [rho_eq_sum_monomial, map_sum, derivative_monomial, aeval_monomial, Algebra.smul_def]

/-- The derivative of `m.rho` at `x` is the sum of the differentiated monomials at `x`. -/
theorem derivative_rho_eval (x : ℝ) :
    (derivative m.rho).eval x =
      ∑ j : Fin (k + 1), (m.α j * ((j : ℕ) : ℝ)) * x ^ ((j : ℕ) - 1) := by
  simpa using m.aeval_derivative_rho x

/-- The value of `m.rho` at `1` is the sum of the state coefficients. -/
@[simp] theorem rho_eval_one : m.rho.eval 1 = ∑ j, m.α j := by
  simp only [rho_eval, one_pow, mul_one]

/-- The value of `m.sigma` at `1` is the sum of the field coefficients. -/
@[simp] theorem sigma_eval_one : m.sigma.eval 1 = ∑ j, m.β j := by
  simp only [sigma_eval, one_pow, mul_one]

/-- At `1`, the derivative of `m.rho` is the index-weighted sum of the state coefficients. -/
@[simp] theorem derivative_rho_eval_one :
    (derivative m.rho).eval 1 = ∑ j : Fin (k + 1), ((j : ℕ) : ℝ) * m.α j := by
  simp only [derivative_rho_eval, one_pow, mul_one]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm (m.α j) ((j : ℕ) : ℝ)

/-- If `ρ(1) = 0`, the state sum on an affine sequence of slope `w` is `h ρ'(1) • w`. -/
theorem sum_smul_affine_of_rho_eval_one_eq_zero
    {F : Type*} [AddCommGroup F] [Module ℝ F]
    (hρ : m.rho.eval 1 = 0) (x w : F) (h : ℝ) :
    ∑ j : Fin (k + 1), m.α j • (x + ((j : ℕ) * h : ℝ) • w) =
      (h * (derivative m.rho).eval 1) • w := by
  rw [rho_eval_one] at hρ
  simp only [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hρ, zero_smul, zero_add,
    smul_smul, derivative_rho_eval_one, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by ring

-- Forward Euler uses the old field value, not the new one.
example {E : Type*} [AddCommGroup E] [Module ℝ E] :
    ∃ m : LinearMultistepMethod 1, m.IsExplicit ∧ m.sigma.eval 1 = 1 ∧
      ∀ (f : ℝ → E → E) (t₀ h : ℝ) (Y : ℕ → E) (n : ℕ),
        m.residual f t₀ h Y n = Y (n + 1) - Y n - h • f (t₀ + (n : ℝ) * h) (Y n) := by
  refine ⟨⟨fun j ↦ if j = 0 then -1 else 1, fun j ↦ if j = 0 then 1 else 0⟩, ?_, ?_, ?_⟩
  · have hlast : Fin.last 1 ≠ 0 := by decide
    simp only [isExplicit_iff, ite_eq_right hlast]
  · simp only [sigma_eval_one, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  · intro f t₀ h Y n
    have hone : (1 : Fin 2) ≠ 0 := by decide
    rw [residual_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, ite_true, ite_eq_right hone, neg_one_smul, one_smul,
      zero_smul, add_zero, neg_add_eq_sub]

end LinearMultistepMethod

end TauCeti
