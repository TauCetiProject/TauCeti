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
`X`, with a step `h` so small that the stage equations are uniquely solvable, the derivative of the
step map `x ↦ x + h • T.increment (fun _ ↦ X) t x h` preserves the symplectic form.

The derivatives of the stages in two directions `u` and `v` solve the stage equations of the
variational equation `δ' = DX(Y) δ` (`TauCeti.ButcherTableau.fderiv_stages_apply`), and `DX` is
infinitesimally symplectic. The condition on the coefficients turns this into conservation of `ω`,
by the change of a bilinear form in one step, `TauCeti.ButcherTableau.bilin_add_smul_sum_eq`: its
quadratic term has the coefficients `b i * A i j + b j * A j i - b i * b j`. The conservation law is
stated for a bilinear form in two different variables, so that it also applies to pairs of
solutions of two systems, such as a variational equation and its adjoint.

## Main results

* `TauCeti.ButcherTableau.bilin_add_smul_sum_add_smul_sum_eq`: a sufficient condition for a step to
  preserve a bilinear form.
* `TauCeti.ButcherTableau.symplecticForm_fderiv_step_eq`: the derivative of the step map preserves
  the symplectic form.

## References

* J. M. Sanz-Serna, *Symplectic Runge–Kutta schemes for adjoint equations, automatic
  differentiation, optimal control and more*, arXiv:1503.04021, 2015, Theorem 2.2 and Lemma 2.5.
  Theorem 2.2 is attributed there to Lasagni, to Suris and to the author; its proof is not given.
-/

public section

open Finset
open scoped NNReal

namespace TauCeti

namespace ButcherTableau

variable {s : ℕ} (T : ButcherTableau s)

/-- **Conservation of a bilinear form by a Runge–Kutta step.** Suppose that the coefficients satisfy
`b i * A i j + b j * A j i = b i * b j`, and that the slopes `k` and `l` satisfy
`B (k i) (Z i) + B (Y i) (l i) = 0` at the stage points `Y i = y + h • ∑ j, A i j • k j` and
`Z i = z + h • ∑ j, A i j • l j`. Then one step from `(y, z)` preserves the value of `B`
(Sanz-Serna, 2015, Lemma 2.5, for a partitioned method with equal weights and coefficients). -/
theorem bilin_add_smul_sum_add_smul_sum_eq {E F G : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] [AddCommGroup G] [Module ℝ G]
    (hT : ∀ i j, T.b i * T.A i j + T.b j * T.A j i = T.b i * T.b j)
    (B : E →ₗ[ℝ] F →ₗ[ℝ] G) {h : ℝ} {y : E} {z : F} {k : Fin s → E} {l : Fin s → F}
    (hB : ∀ i, B (k i) (z + h • ∑ j, T.A i j • l j) + B (y + h • ∑ j, T.A i j • k j) (l i) = 0) :
    B (y + h • ∑ i, T.b i • k i) (z + h • ∑ i, T.b i • l i) = B y z := by
  simp only [bilin_add_smul_sum_eq, T.algStabMatrix_eq_zero_iff.2 hT, hB, Matrix.zero_apply,
    smul_zero, zero_smul, sum_const_zero, add_zero, sub_zero]

variable {T}

/-- **Symplectic Runge–Kutta methods** (Lasagni, Sanz-Serna, Suris). Let the coefficients satisfy
`b i * A i j + b j * A j i = b i * b j`, let the absolute row sums of `A` be at most `α`, and let
`H` be a `C²` Hamiltonian whose vector field `X` is `L`-Lipschitz. For every step `h` with
`|h| L α < 1`, the derivative of the step map `x ↦ x + h • T.increment (fun _ ↦ X) t x h` preserves
the symplectic form at every point. The step map is differentiable by
`TauCeti.ButcherTableau.hasFDerivAt_add_smul_increment`. -/
theorem symplecticForm_fderiv_step_eq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (ω₀ : SymplecticForm V) {H : V → ℝ} {L : ℝ≥0} {α h : ℝ}
    (hT : ∀ i j, T.b i * T.A i j + T.b j * T.A j i = T.b i * T.b j)
    (hα : ∀ i, ∑ j, |T.A i j| ≤ α) (hH : ContDiff ℝ 2 H)
    (hX : LipschitzWith L (ω₀.hamiltonianVectorField H)) (hsmall : |h| * L * α < 1)
    (t : ℝ) (y u v : V) :
    ω₀ (fderiv ℝ (fun x ↦ x + h • T.increment (fun _ ↦ ω₀.hamiltonianVectorField H) t x h) y u)
        (fderiv ℝ (fun x ↦ x + h • T.increment (fun _ ↦ ω₀.hamiltonianVectorField H) t x h) y v) =
      ω₀ u v := by
  have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  have hd : Differentiable ℝ (ω₀.hamiltonianVectorField H) :=
    (ω₀.contDiff_hamiltonianVectorField (n := 1)
      (by simpa only [one_add_one_eq_two] using hH)).differentiable one_ne_zero
  have hf (_ : ℝ) := hX
  -- The derivative of the step map is a step of the method for the variational equation.
  rw [(hasFDerivAt_add_smul_increment (T := T) (f := fun _ ↦ ω₀.hamiltonianVectorField H)
    hα hf hsmall t y fun i ↦ hd _).fderiv]
  have hK := fderiv_stages_apply (T := T) (f := fun _ ↦ ω₀.hamiltonianVectorField H)
    hα hf hsmall t y fun i ↦ hd _
  set K := fderiv ℝ (fun x ↦ T.stages (fun _ ↦ ω₀.hamiltonianVectorField H) t x h) y
  simpa using T.bilin_add_smul_sum_add_smul_sum_eq hT ω₀.toBilinForm (h := h) (y := u) (z := v)
    (k := K u) (l := K v) fun i ↦ by
      rw [hK u i, hK v i]
      exact ω₀.apply_fderiv_hamiltonianVectorField_add hH.contDiffAt _ _

end ButcherTableau

end TauCeti
