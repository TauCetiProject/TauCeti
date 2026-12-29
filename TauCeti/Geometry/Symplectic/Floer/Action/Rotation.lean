/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Action
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Calculus.PeriodicDeriv

/-!
# Rotating the time origin preserves the action

Let `(V, ω)` be a symplectic vector space, `H` a Hamiltonian of period one in time and `x` a
one-periodic loop. Moving the time origin by `a` gives the Hamiltonian `H_a(t) = H(t + a)` and the
loop `x_a(t) = x(t + a)`. The area and the action of a loop are integrals over one period, so the
rotation does not change them:

* `TauCeti.SymplecticForm.loopArea_comp_add_right`: the loop area of `x_a` is that of `x`.
* `TauCeti.SymplecticForm.hamiltonianAction_comp_add_right`: the action of `x_a` for `H_a` is that
  of `x` for `H`.

No Hamiltonian equation is assumed, so this applies along the loops `u(s, ·)` of a Floer solution as
well as to its limit orbits.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 1, on the symplectic action.
-/

public section

open Function

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Rotating a loop preserves its area.** If `x` is `1`-periodic, the loop `t ↦ x(t + a)` has the
loop area of `x`. -/
theorem loopArea_comp_add_right (ω : SymplecticForm V) {x : ℝ → V} (hx : Periodic x 1) (a : ℝ) :
    ω.loopArea (fun t ↦ x (t + a)) = ω.loopArea x := by
  have hper : Periodic (fun t ↦ ω (x t) (deriv x t)) 1 := fun t ↦ by
    simp only [hx t, hx.deriv t]
  have h := hper.intervalIntegral_add_eq a 0
  rw [zero_add, add_comm a] at h
  simp only [loopArea_def, deriv_comp_add_const,
    intervalIntegral.integral_comp_add_right (fun t ↦ ω (x t) (deriv x t)), zero_add, h]

/-- **Rotating a loop and its Hamiltonian preserves the action.** If the loop `x` and the
Hamiltonian `H` are `1`-periodic, the loop `t ↦ x(t + a)` has, for the Hamiltonian
`t ↦ H(t + a)`, the action of `x` for `H`. -/
theorem hamiltonianAction_comp_add_right (ω : SymplecticForm V) {H : ℝ → V → ℝ} {x : ℝ → V}
    (hH : Periodic H 1) (hx : Periodic x 1) (a : ℝ) :
    ω.hamiltonianAction (fun t ↦ H (t + a)) (fun t ↦ x (t + a)) = ω.hamiltonianAction H x := by
  have hper : Periodic (fun t ↦ H t (x t)) 1 := fun t ↦ by simp only [hH t, hx t]
  have h := hper.intervalIntegral_add_eq a 0
  rw [zero_add, add_comm a] at h
  simp only [hamiltonianAction_def, ω.loopArea_comp_add_right hx,
    intervalIntegral.integral_comp_add_right (fun t ↦ H t (x t)), zero_add, h]

end TauCeti.SymplecticForm
