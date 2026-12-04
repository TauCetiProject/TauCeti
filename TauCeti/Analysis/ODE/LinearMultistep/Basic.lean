/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import TauCeti.Analysis.ODE.OneStep.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# Linear multistep methods

A `LinearMultistepMethod k` records two real coefficient vectors indexed from `0` to `k`.
Its characteristic polynomials `LinearMultistepMethod.rho` and `LinearMultistepMethod.sigma`
use Mathlib's `Polynomial.monomial`. The residual `LinearMultistepMethod.residual` uses
`meshNode` with constant steps, and `LinearMultistepMethod.IsExplicit` tests whether the last
field coefficient vanishes.

The identities `LinearMultistepMethod.rho_eval_one` and
`LinearMultistepMethod.derivative_rho_eval_one` express the value and derivative of the first
characteristic polynomial at `1` as coefficient sums.

## References


* E. Süli, *Numerical Solution of Ordinary Differential Equations*, lecture notes,
  University of Oxford, 2022, Sections 3.1–3.2.
-/

public section

open Polynomial

namespace TauCeti

/-- The state coefficients `α` and field coefficients `β` of a linear `k`-step method.
No normalization or nonvanishing condition is imposed on the coefficients. -/
structure LinearMultistepMethod (k : ℕ) where
  /-- The coefficients of the state values, from oldest to newest. -/
  α : Fin (k + 1) → ℝ
  /-- The coefficients of the field values, from oldest to newest. -/
  β : Fin (k + 1) → ℝ

namespace LinearMultistepMethod

variable {k : ℕ} (m : LinearMultistepMethod k)

/-- The first characteristic polynomial `ρ = ∑ j, α j X^j`. -/
noncomputable def rho : ℝ[X] := ∑ j : Fin (k + 1), monomial (j : ℕ) (m.α j)

@[simp] theorem rho_def : m.rho = ∑ j : Fin (k + 1), monomial (j : ℕ) (m.α j) := by rw [rho]

/-- The second characteristic polynomial `σ = ∑ j, β j X^j`. -/
noncomputable def sigma : ℝ[X] := ∑ j : Fin (k + 1), monomial (j : ℕ) (m.β j)

@[simp] theorem sigma_def : m.sigma = ∑ j : Fin (k + 1), monomial (j : ℕ) (m.β j) := by rw [sigma]

/-- A method is explicit if the coefficient `β (Fin.last k)` of the newest field value is zero. -/
def IsExplicit : Prop := m.β (Fin.last k) = 0

/-- Explicitness is equivalent to vanishing of the newest field coefficient. -/
@[simp] theorem IsExplicit_iff : m.IsExplicit ↔ m.β (Fin.last k) = 0 := Iff.rfl

/-- The residual of `Y` at index `n` on the uniform mesh with initial time `t₀` and step `h`.
It is the state sum minus `h` times the field sum for `f`, without division by `h`. -/
noncomputable def residual {E : Type*} [AddCommMonoid E] [Sub E] [SMul ℝ E]
    (f : ℝ → E → E) (t₀ h : ℝ) (Y : ℕ → E) (n : ℕ) : E :=
  (∑ j : Fin (k + 1), m.α j • Y (n + j)) -
    h • ∑ j : Fin (k + 1), m.β j • f (meshNode t₀ (fun _ ↦ h) (n + j)) (Y (n + j))

/-- The uniform-mesh residual computed at the times `t₀ + (n + j) * h`. -/
@[simp] theorem residual_apply {E : Type*} [AddCommMonoid E] [Sub E] [SMul ℝ E]
    (f : ℝ → E → E) (t₀ h : ℝ) (Y : ℕ → E) (n : ℕ) :
    m.residual f t₀ h Y n =
      (∑ j : Fin (k + 1), m.α j • Y (n + j)) -
        h • ∑ j : Fin (k + 1), m.β j • f (t₀ + ((n + j : ℕ) : ℝ) * h) (Y (n + j)) := by
  rw [residual]
  simp only [meshNode_const]

/-- The value of `m.rho` at `1` is the sum of the state coefficients. -/
theorem rho_eval_one : m.rho.eval 1 = ∑ j, m.α j := by
  rw [rho, eval_finsetSum]
  simp only [eval_monomial, one_pow, mul_one]

/-- The value of `m.sigma` at `1` is the sum of the field coefficients. -/
theorem sigma_eval_one : m.sigma.eval 1 = ∑ j, m.β j := by
  rw [sigma, eval_finsetSum]
  simp only [eval_monomial, one_pow, mul_one]

/-- At `1`, the derivative of `m.rho` is the index-weighted sum of the state coefficients. -/
theorem derivative_rho_eval_one :
    (derivative m.rho).eval 1 = ∑ j : Fin (k + 1), ((j : ℕ) : ℝ) * m.α j := by
  rw [rho, derivative_sum, eval_finsetSum]
  simp only [derivative_monomial, eval_monomial, one_pow, mul_one]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm (m.α j) ((j : ℕ) : ℝ)

-- Forward Euler uses the old field value, not the new one.
example {E : Type*} [AddCommGroup E] [Module ℝ E] :
    ∃ m : LinearMultistepMethod 1, m.IsExplicit ∧ m.sigma.eval 1 = 1 ∧
      ∀ (f : ℝ → E → E) (t₀ h : ℝ) (Y : ℕ → E) (n : ℕ),
        m.residual f t₀ h Y n = Y (n + 1) - Y n - h • f (t₀ + (n : ℝ) * h) (Y n) := by
  refine ⟨⟨fun j ↦ if j = 0 then -1 else 1, fun j ↦ if j = 0 then 1 else 0⟩, ?_, ?_, ?_⟩
  · have hlast : Fin.last 1 ≠ 0 := by decide
    simp only [IsExplicit_iff, ite_eq_right hlast]
  · simp only [sigma_eval_one, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  · intro f t₀ h Y n
    have hone : (1 : Fin 2) ≠ 0 := by decide
    rw [residual_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, ite_true, ite_eq_right hone, neg_one_smul, one_smul,
      zero_smul, add_zero, neg_add_eq_sub]

end LinearMultistepMethod

end TauCeti
