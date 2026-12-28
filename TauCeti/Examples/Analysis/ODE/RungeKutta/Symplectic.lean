/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.RungeKutta.ExplicitEuler
public import TauCeti.Analysis.ODE.RungeKutta.Implicit.Midpoint
public import TauCeti.Analysis.ODE.RungeKutta.Symplectic
public import TauCeti.Geometry.Symplectic.Hamiltonian.Oscillator.Basic
import TauCeti.Analysis.ODE.RungeKutta.Invariants
import TauCeti.Examples.Analysis.ODE.RungeKutta.AlgebraicStability

/-!
# Examples: symplectic and non-symplectic Runge–Kutta methods

* The implicit midpoint tableau `TauCeti.implicitMidpoint`, `A = (1/2)`, `b = (1)`, satisfies
  `b i * A i j + b j * A j i = b i * b j`. Its step map is symplectic for `C²` Hamiltonians,
  which may depend on time, with `L`-Lipschitz vector fields and every step with `|h| L < 2`.
* The explicit Euler tableau `TauCeti.explicitEuler`, `A = (0)`, `b = (1)`, does not satisfy the
  condition, and its step map for the harmonic oscillator `H (q, p) = (q ^ 2 + p ^ 2) / 2`
  multiplies the symplectic form by `1 + h ^ 2`.
-/

public section

open scoped NNReal

namespace TauCeti.Examples.ButcherTableau

open TauCeti.ButcherTableau

/-- The implicit midpoint rule is symplectic. -/
theorem symplecticForm_fderiv_implicitMidpoint_step {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (ω₀ : SymplecticForm V) {H : ℝ → V → ℝ} {L : ℝ≥0}
    {h : ℝ} (hH : ∀ t, ContDiff ℝ 2 (H t))
    (hX : ∀ t, LipschitzWith L (ω₀.hamiltonianVectorField (H t)))
    (hsmall : |h| * L < 2) (t : ℝ) (y u v : V) :
    ω₀ (fderiv ℝ (fun x ↦ x + h • implicitMidpoint.increment
          (fun τ ↦ ω₀.hamiltonianVectorField (H τ)) t x h) y u)
        (fderiv ℝ (fun x ↦ x + h • implicitMidpoint.increment
          (fun τ ↦ ω₀.hamiltonianVectorField (H τ)) t x h) y v) = ω₀ u v := by
  exact symplecticForm_fderiv_step_eq ω₀
    ((algStabMatrix_eq_zero_iff _).1 implicitMidpoint_algStabMatrix)
    implicitMidpoint_sum_abs_A_le hH hX (by linarith) t y u v

/-- The step of the explicit Euler method for the harmonic oscillator multiplies the area form by
`1 + h ^ 2`: the condition on the coefficients cannot be dropped. -/
theorem stdSymplecticForm_fderiv_explicitEuler_step (h t : ℝ) (y u v : ℝ × ℝ) :
    stdSymplecticForm
        (fderiv ℝ (fun x ↦ x + h • explicitEuler.increment (fun _ ↦
          (stdSymplecticForm (V := ℝ)).hamiltonianVectorField
            fun z ↦ (z.1 ^ 2 + z.2 ^ 2) / 2) t x h) y u)
        (fderiv ℝ (fun x ↦ x + h • explicitEuler.increment (fun _ ↦
          (stdSymplecticForm (V := ℝ)).hamiltonianVectorField
            fun z ↦ (z.1 ^ 2 + z.2 ^ 2) / 2) t x h) y v) =
      (1 + h ^ 2) * stdSymplecticForm u v := by
  let D : ℝ × ℝ →L[ℝ] ℝ × ℝ := .id ℝ (ℝ × ℝ) + h • (ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (-ContinuousLinearMap.fst ℝ ℝ ℝ)
  have hstep : (fun x ↦ x + h • explicitEuler.increment (fun _ ↦
      (stdSymplecticForm (V := ℝ)).hamiltonianVectorField
        fun z ↦ (z.1 ^ 2 + z.2 ^ 2) / 2) t x h) = D := by
    funext x
    rw [explicitEuler_increment, stdSymplecticForm_hamiltonianVectorField_oscillator]
    simp [D]
  rw [hstep, D.fderiv]
  simp only [stdSymplecticForm_real_apply]
  simp [D]
  ring

end TauCeti.Examples.ButcherTableau
