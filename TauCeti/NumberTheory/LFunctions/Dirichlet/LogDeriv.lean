/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import TauCeti.NumberTheory.LFunctions.Dirichlet.Basic

import TauCeti.NumberTheory.DirichletCharacter.LFunction.Completed.LogDeriv

/-!
# Logarithmic derivatives of conductor-normalized Dirichlet completions

The conductor power contributes `½ log N` to the logarithmic derivative on top of the
archimedean and ordinary L-function terms.
-/

public section

open Complex TauCeti.LFunctions

namespace DirichletCharacter.IsPrimitive

variable {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive)

/-- Where the completed L-value is nonzero, the conductor normalization adds `½ log N` to
its logarithmic derivative. -/
theorem logDeriv_dirichletData_completed_eq_completed {s : ℂ} (hs : χ.completedLFunction s ≠ 0) :
    logDeriv (dirichletData χ hχ).completed s =
      (Real.log N : ℂ) / 2 + logDeriv χ.completedLFunction s := by
  by_cases hN₁ : N = 1
  · subst N
    simp only [funext (dirichletData_completed χ hχ), Nat.cast_one, one_cpow, one_mul,
      Real.log_one, ofReal_zero, zero_div, zero_add]
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hne : χ ≠ 1 := mt hχ.eq_one_iff.mp hN₁
  have hpow : logDeriv (fun z : ℂ ↦ (N : ℂ) ^ (z / 2)) s = (Real.log N : ℂ) / 2 := by
    rw [logDeriv_fun_comp (f := fun w : ℂ ↦ (N : ℂ) ^ w) (g := fun z : ℂ ↦ z / 2)
      (by fun_prop (disch := exact Or.inl hN)) (by fun_prop)]
    simp only [logDeriv_const_cpow hN, deriv_div_const, deriv_id'']
    rw [natCast_log]
    ring
  rw [funext (dirichletData_completed χ hχ),
    logDeriv_fun_mul (f := fun z : ℂ ↦ (N : ℂ) ^ (z / 2)) s (by simp [hN]) hs
      (by fun_prop (disch := exact Or.inl hN)) (DirichletCharacter.differentiable_completedLFunction
        hne s), hpow]

open scoped Classical in
/-- Away from the poles of the completion and the zeros of the ordinary L-function, the
logarithmic derivative of the conductor-normalized completion splits into `½ log N`, the
digamma term `½ ψ((s + a) / 2) - ½ log π` at parity `a`, and `L′/L`. -/
theorem logDeriv_dirichletData_completed_eq_digamma {s : ℂ} (hs₀ : s ≠ 0 ∨ N ≠ 1)
    (hs₁ : s ≠ 1 ∨ χ ≠ 1) (hL : χ.LFunction s ≠ 0) :
    logDeriv (dirichletData χ hχ).completed s =
      (Real.log N : ℂ) / 2 + (digamma ((s + if χ.Even then 0 else 1) / 2) / 2 -
        (Real.log Real.pi : ℂ) / 2) + logDeriv χ.LFunction s := by
  obtain ⟨hΛ, hΓ⟩ := χ.completedLFunction_ne_zero_and_gammaFactor_ne_zero hs₀ hL
  rw [hχ.logDeriv_dirichletData_completed_eq_completed hΛ,
    χ.logDeriv_completedLFunction hs₀ hs₁ hL, χ.logDeriv_gammaFactor_eq_digamma hΓ, add_assoc]

end DirichletCharacter.IsPrimitive
