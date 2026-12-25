/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Analysis.ODE.RungeKutta.ExplicitEuler
public import TauCeti.Analysis.ODE.RungeKutta.Invariants
public import TauCeti.Examples.Analysis.ODE.RungeKutta.AlgebraicStability

/-!
# Checks for linear and quadratic invariants of Runge–Kutta steps

These examples test Cooper's theorem `TauCeti.ButcherTableau.bilin_add_smul_sum_eq_of_isStage`
and its norm form `TauCeti.ButcherTableau.norm_add_smul_sum_eq_of_isStage` on the rotation field
`f t u = I u` of `ℂ`, the harmonic oscillator `q' = p`, `p' = -q` written in the variable
`u = p + i q`. Its quadratic invariant is `|u|² = q² + p²`, and `⟪I u, u⟫ = 0`.

* The implicit midpoint tableau satisfies Cooper's condition, so every step of the method on
  the rotation field preserves `|u|`.
* The explicit Euler tableau does not, and its step of size `1` from `1` is `1 + I`, of
  modulus `√2`: the condition on the tableau cannot be dropped.
* An explicit tableau satisfies Cooper's condition only when all its weights vanish, in which
  case every step is the identity: no explicit Runge–Kutta method of positive order preserves
  every quadratic invariant.
-/

public section

namespace TauCeti.Examples.ButcherTableau

open TauCeti TauCeti.ButcherTableau
open scoped InnerProductSpace

/-- **The implicit midpoint method conserves energy on the rotation field.** Every step
`y + h • ∑ i, b i • k i` of the implicit midpoint method for `f t u = I u` has modulus `|y|`. -/
theorem implicitMidpoint_norm_step_I_mul {t h : ℝ} {y : ℂ} {k : Fin 1 → ℂ}
    (hk : implicitMidpoint.IsStage (fun _ u ↦ Complex.I * u) t y h k) :
    ‖y + h • ∑ i, implicitMidpoint.b i • k i‖ = ‖y‖ :=
  norm_add_smul_sum_eq_of_isStage implicitMidpoint_algStabMatrix (fun _ u ↦ by
    -- `⟪I u, u⟫ = Re (u conj (I u)) = Re (-I |u|²) = 0`
    simp only [Complex.inner, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.I_re, Complex.I_im]
    ring) hk

/-- **Cooper's condition cannot be dropped.** The explicit Euler step of size `1` from `1` on
the rotation field `f t u = I u` is `1 + I`, of modulus `√2 ≠ 1`. -/
theorem explicitEuler_norm_step_I_mul :
    ‖(1 : ℂ) + (1 : ℝ) • ∑ i, explicitEuler.b i • explicitEuler.stages
      (fun _ u ↦ Complex.I * u) 0 1 1 i‖ = Real.sqrt 2 := by
  have hstep : (1 : ℂ) + (1 : ℝ) • ∑ i, explicitEuler.b i • explicitEuler.stages
      (fun _ u ↦ Complex.I * u) 0 1 1 i = 1 + Complex.I := by
    simp [explicitEuler_stages_apply]
  rw [hstep, Complex.norm_eq_sqrt_sq_add_sq]
  norm_num

/-- An explicit tableau satisfies Cooper's condition only when all its weights vanish: the
diagonal entries of its algebraic stability matrix are `-(b i)²`. -/
theorem b_eq_zero_of_isExplicit_of_algStabMatrix_eq_zero {s : ℕ}
    {T : TauCeti.ButcherTableau s} (hT : T.IsExplicit) (hM : T.algStabMatrix = 0) : T.b = 0 := by
  funext i
  have hi := (algStabMatrix_eq_zero_iff T).mp hM i i
  rw [isExplicit_iff.mp hT i i le_rfl, mul_zero, add_zero, eq_comm, mul_self_eq_zero] at hi
  exact hi

end TauCeti.Examples.ButcherTableau
