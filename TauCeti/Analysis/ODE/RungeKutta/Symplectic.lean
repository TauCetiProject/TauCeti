/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.RungeKutta.Differentiability
public import TauCeti.Geometry.Symplectic.Hamiltonian.Basic
import TauCeti.Analysis.ODE.RungeKutta.Invariants

/-!
# Symplectic Runge–Kutta methods

A Runge–Kutta method whose coefficients satisfy `b i * A i j + b j * A j i = b i * b j` for all `i`
and `j` is symplectic: applied to a `C²` Hamiltonian system with a globally Lipschitz vector field
`X t`, which may depend on time, with a step `h` so small that the stage equations are uniquely
solvable, the derivative of the step map `x ↦ x + h • T.increment X t x h` preserves the symplectic
form.

The derivatives of the stages in two directions `u` and `v` solve the stage equations of the
variational equation `δ' = DX(t, Y) δ` (`TauCeti.ButcherTableau.fderiv_stages_apply`), and `DX` is
infinitesimally symplectic. The condition on the coefficients turns this into conservation of `ω`,
by `TauCeti.ButcherTableau.bilin_add_smul_sum_add_smul_sum_eq`.

## Main results

* `TauCeti.ButcherTableau.symplecticForm_fderiv_step_eq`: the derivative of the step map preserves
  the symplectic form.

## References

* J. M. Sanz-Serna, *Symplectic Runge–Kutta schemes for adjoint equations, automatic
  differentiation, optimal control and more*, arXiv:1503.04021, 2015, Theorem 2.2, attributed
  there to Lasagni, to Suris and to the author; its proof is not given.
-/

public section

open scoped NNReal

namespace TauCeti

namespace ButcherTableau

variable {s : ℕ} {T : ButcherTableau s}

/-- **Symplectic Runge–Kutta methods** (Lasagni, Sanz-Serna, Suris). Let the coefficients satisfy
`b i * A i j + b j * A j i = b i * b j`, let the absolute row sums of `A` be at most `α`, and let
`H t` be `C²` Hamiltonians whose vector fields `X t` are `L`-Lipschitz. For every step `h` with
`|h| L α < 1`, the derivative of the step map `x ↦ x + h • T.increment X t x h` preserves the
symplectic form at every point. An autonomous system is the case of a constant `H`. The step map is
differentiable by `TauCeti.ButcherTableau.hasFDerivAt_add_smul_increment`. -/
theorem symplecticForm_fderiv_step_eq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (ω₀ : SymplecticForm V) {H : ℝ → V → ℝ} {L : ℝ≥0} {α h : ℝ}
    (hT : ∀ i j, T.b i * T.A i j + T.b j * T.A j i = T.b i * T.b j)
    (hα : ∀ i, ∑ j, |T.A i j| ≤ α) (hH : ∀ t, ContDiff ℝ 2 (H t))
    (hX : ∀ t, LipschitzWith L (ω₀.hamiltonianVectorField (H t))) (hsmall : |h| * L * α < 1)
    (t : ℝ) (y u v : V) :
    ω₀ (fderiv ℝ (fun x ↦ x + h • T.increment
          (fun τ ↦ ω₀.hamiltonianVectorField (H τ)) t x h) y u)
        (fderiv ℝ (fun x ↦ x + h • T.increment
          (fun τ ↦ ω₀.hamiltonianVectorField (H τ)) t x h) y v) = ω₀ u v := by
  have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  have hd (τ : ℝ) : Differentiable ℝ (ω₀.hamiltonianVectorField (H τ)) :=
    (ω₀.contDiff_hamiltonianVectorField (n := 1)
      (by simpa only [one_add_one_eq_two] using hH τ)).differentiable one_ne_zero
  -- The derivative of the step map is a step of the method for the variational equation.
  rw [(hasFDerivAt_add_smul_increment (T := T) (f := fun τ ↦ ω₀.hamiltonianVectorField (H τ))
    hα hX hsmall t y fun i ↦ hd _ _).fderiv]
  have hK := fderiv_stages_apply (T := T) (f := fun τ ↦ ω₀.hamiltonianVectorField (H τ))
    hα hX hsmall t y fun i ↦ hd _ _
  set K := fderiv ℝ (fun x ↦ T.stages (fun τ ↦ ω₀.hamiltonianVectorField (H τ)) t x h) y
  simpa using bilin_add_smul_sum_add_smul_sum_eq (T.algStabMatrix_eq_zero_iff.2 hT)
    ω₀.toBilinForm (h := h) (y := u) (z := v) (k := K u) (l := K v) fun i ↦ by
      rw [hK u i, hK v i]
      exact ω₀.apply_fderiv_hamiltonianVectorField_add (hH _).contDiffAt _ _

end ButcherTableau

end TauCeti
