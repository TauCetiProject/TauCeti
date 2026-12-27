/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Newton
public import TauCeti.Analysis.Calculus.Newton
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# The Newton map of a real polynomial

Mathlib's `Polynomial.newtonMap` is the algebraic Newton map `x ↦ x - P'(x)⁻¹ P(x)` of a
polynomial, with `Ring.inverse` sending non-units to `0`; Tau Ceti's `TauCeti.newtonMap` is the
analytic Newton map `x ↦ x - f'(x)⁻¹ f(x)` of a differentiable map between real normed spaces,
with `ContinuousLinearMap.inverse` sending non-invertible maps to `0`. For a real polynomial the
two agree at every point (`Polynomial.newtonMap_eq_newtonMap_eval`), including the critical
points of `P`, which both fix; so do the Newton sequences
(`Polynomial.iterate_newtonMap_eq_newtonSeq_eval`).
-/

public section

namespace Polynomial

/-- Mathlib's algebraic Newton map of a real polynomial `P` is Tau Ceti's Newton map of the
function `x ↦ P(x)`, at every point, including the zeros of `P'`. -/
theorem newtonMap_eq_newtonMap_eval (P : ℝ[X]) :
    P.newtonMap = TauCeti.newtonMap (fun x ↦ P.eval x) := by
  funext x
  have hsmul : ContinuousLinearMap.toSpanSingleton ℝ (P.derivative.eval x) =
      P.derivative.eval x • ContinuousLinearMap.id ℝ ℝ := by
    ext; simp
  rw [(P.hasDerivAt x).hasFDerivAt.newtonMap_eq, hsmul, ContinuousLinearMap.inverse_smul,
    ContinuousLinearMap.inverse_id, newtonMap_apply, Ring.inverse_eq_inv']
  simp

/-- The iterates of Mathlib's algebraic Newton map of a real polynomial `P` form Tau Ceti's Newton
sequence of `x ↦ P(x)`. -/
theorem iterate_newtonMap_eq_newtonSeq_eval (P : ℝ[X]) (x₀ : ℝ) (n : ℕ) :
    P.newtonMap^[n] x₀ = TauCeti.newtonSeq (fun x ↦ P.eval x) x₀ n := by
  rw [TauCeti.newtonSeq_def, newtonMap_eq_newtonMap_eval]

end Polynomial
