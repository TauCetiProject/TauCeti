/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Analysis.ODE.LinearMultistep.Basic

/-!
# Absolute stability and A-stability of linear multistep methods

Applied to the linear test equation `y' = λ y` with a step `h`, a linear `k`-step method `m`
produces the recurrence `∑ j, (α j - μ β j) y (n + j) = 0` with `μ = h λ`. Its characteristic
polynomial is the stability polynomial `ρ - μ σ`
(`TauCeti.LinearMultistepMethod.stabilityPolynomial`), with complex coefficients. Its basic API
gives its values and coefficients, the bound `k` on its natural degree, and, when
`α k - μ β k ≠ 0`, its natural degree `k` and leading coefficient `α k - μ β k`.

* `TauCeti.LinearMultistepMethod.stabilityRegion`, the region of absolute stability: the
  `μ : ℂ` for which the leading coefficient `α k - μ β k` does not vanish and every root of
  `ρ - μ σ` lies in the open unit disc.
* `TauCeti.LinearMultistepMethod.IsAStable`, A-stability: the open left half-plane lies in the
  region of absolute stability.

The characterisation `TauCeti.LinearMultistepMethod.mem_stabilityRegion_iff` restates membership
of the region through the values `ρ(z)` and `σ(z)` of the characteristic polynomials: every `z`
with `ρ(z) = μ σ(z)` lies in the open unit disc. This is the form in which it is proved for
particular methods. `TauCeti.LinearMultistepMethod.isAStable_iff` unfolds A-stability to
membership of the region for each `μ` in the open left half-plane.

## References

* E. Süli, *Numerical Solution of Ordinary Differential Equations*, lecture notes, University of
  Oxford, 2022, Section 5, Definitions 9–11.
-/

public section

open Polynomial

namespace TauCeti

namespace LinearMultistepMethod

variable {k : ℕ} (m : LinearMultistepMethod k)

/-- The stability polynomial `ρ - μ σ` of `m` at `μ : ℂ`, the characteristic polynomial of the
recurrence `∑ j, (α j - μ β j) y (n + j) = 0` that `m` produces for `y' = λ y` with `μ = h λ`. -/
noncomputable def stabilityPolynomial (μ : ℂ) : ℂ[X] :=
  m.rho.map (algebraMap ℝ ℂ) - C μ * m.sigma.map (algebraMap ℝ ℂ)

/-- The stability polynomial at `μ` is `ρ - μ σ`, with `ρ` and `σ` mapped to complex
coefficients. -/
theorem stabilityPolynomial_def (μ : ℂ) :
    m.stabilityPolynomial μ =
      m.rho.map (algebraMap ℝ ℂ) - C μ * m.sigma.map (algebraMap ℝ ℂ) := by
  rw [stabilityPolynomial]

/-- The value of the stability polynomial at `z` is `ρ(z) - μ σ(z)`. -/
@[simp] theorem eval_stabilityPolynomial (μ z : ℂ) :
    (m.stabilityPolynomial μ).eval z = aeval z m.rho - μ * aeval z m.sigma := by
  simp [stabilityPolynomial, eval_map_algebraMap]

/-- At each index of the method, the stability polynomial at `μ` has the coefficient
`α j - μ β j`. -/
@[simp] theorem coeff_stabilityPolynomial (μ : ℂ) (j : Fin (k + 1)) :
    (m.stabilityPolynomial μ).coeff (j : ℕ) = m.α j - μ * m.β j := by
  simp [stabilityPolynomial, coeff_map]

/-- The coefficients of the stability polynomial beyond the last index of the method vanish. -/
@[simp] theorem coeff_stabilityPolynomial_eq_zero_of_lt (μ : ℂ) {j : ℕ} (hj : k < j) :
    (m.stabilityPolynomial μ).coeff j = 0 := by
  simp [stabilityPolynomial, coeff_map, m.coeff_rho_eq_zero_of_lt hj,
    m.coeff_sigma_eq_zero_of_lt hj]

/-- The natural degree of the stability polynomial is at most the step count. -/
theorem natDegree_stabilityPolynomial_le (μ : ℂ) : (m.stabilityPolynomial μ).natDegree ≤ k :=
  natDegree_le_iff_degree_le.2 <| (degree_le_iff_coeff_zero _ _).2 fun _ hj =>
    m.coeff_stabilityPolynomial_eq_zero_of_lt μ (by exact_mod_cast hj)

/-- If `α k - μ β k ≠ 0`, the stability polynomial at `μ` has natural degree `k`. -/
theorem natDegree_stabilityPolynomial_of_ne_zero {μ : ℂ}
    (h : (m.α (Fin.last k) : ℂ) - μ * m.β (Fin.last k) ≠ 0) :
    (m.stabilityPolynomial μ).natDegree = k := by
  have hc : (m.stabilityPolynomial μ).coeff k ≠ 0 :=
    (m.coeff_stabilityPolynomial μ (Fin.last k)).trans_ne h
  exact le_antisymm (m.natDegree_stabilityPolynomial_le μ) (le_natDegree_of_ne_zero hc)

/-- If `α k - μ β k ≠ 0`, it is the leading coefficient of the stability polynomial at `μ`. -/
theorem leadingCoeff_stabilityPolynomial_of_ne_zero {μ : ℂ}
    (h : (m.α (Fin.last k) : ℂ) - μ * m.β (Fin.last k) ≠ 0) :
    (m.stabilityPolynomial μ).leadingCoeff = m.α (Fin.last k) - μ * m.β (Fin.last k) := by
  rw [leadingCoeff, m.natDegree_stabilityPolynomial_of_ne_zero h]
  exact m.coeff_stabilityPolynomial μ (Fin.last k)

/-- The region of absolute stability of `m`: the `μ : ℂ` with `α k - μ β k ≠ 0` such that every
root of the stability polynomial `ρ - μ σ` lies in the open unit disc. -/
def stabilityRegion : Set ℂ :=
  {μ | (m.α (Fin.last k) : ℂ) - μ * m.β (Fin.last k) ≠ 0 ∧
    ∀ z : ℂ, (m.stabilityPolynomial μ).IsRoot z → ‖z‖ < 1}

/-- `μ` lies in the region of absolute stability when `α k - μ β k ≠ 0` and every `z` with
`ρ(z) = μ σ(z)` lies in the open unit disc. -/
@[simp] theorem mem_stabilityRegion_iff {μ : ℂ} :
    μ ∈ m.stabilityRegion ↔ (m.α (Fin.last k) : ℂ) - μ * m.β (Fin.last k) ≠ 0 ∧
      ∀ z : ℂ, aeval z m.rho = μ * aeval z m.sigma → ‖z‖ < 1 := by
  simp only [stabilityRegion, Set.mem_ofPred_eq, IsRoot.def, eval_stabilityPolynomial, sub_eq_zero]

/-- A linear multistep method is A-stable when the open left half-plane `re μ < 0` lies in its
region of absolute stability. -/
def IsAStable : Prop := {μ : ℂ | μ.re < 0} ⊆ m.stabilityRegion

/-- A method is A-stable exactly when every `μ` with `re μ < 0` lies in its region of absolute
stability. -/
theorem isAStable_iff : m.IsAStable ↔ ∀ μ : ℂ, μ.re < 0 → μ ∈ m.stabilityRegion :=
  Iff.rfl

end LinearMultistepMethod

end TauCeti
