/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.LinearAlgebra.Trace
public import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Arrival time equation for a shrinking ball

The quadratic profile of a shrinking round ball satisfies the classical arrival time
equation away from the centre. We express divergence as the trace of the Fréchet derivative.
-/

public section

namespace TauCeti

open scoped Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Off the centre, the shrinking ball profile solves
`‖∇u‖ div (∇u / ‖∇u‖) = -1` in ambient dimension `n + 1`. -/
theorem ball_arrival_time_equation {n : ℕ} (hn : n ≠ 0) (hd : Module.finrank ℝ E = n + 1)
    (R : ℝ) {x : E} (hx : x ≠ 0) :
    let u : E → ℝ := fun y => (R ^ 2 - ‖y‖ ^ 2) / (2 * n)
    ‖∇ u x‖ * LinearMap.trace ℝ E (fderiv ℝ (fun y => NormedSpace.normalize (∇ u y)) x) = -1 := by
  intro u
  have : FiniteDimensional ℝ E := .of_finrank_pos (by rw [hd]; exact n.succ_pos)
  have htrace :
      LinearMap.trace ℝ E (fderiv ℝ (fun y : E => -NormedSpace.normalize y) x) =
        -((Module.finrank ℝ E : ℝ) - 1) / ‖x‖ := by
    have h := (hasFDerivAt_norm_rpow_smul_self_of_ne (-1) hx).neg
    simp only [Real.rpow_neg_one] at h
    change LinearMap.trace ℝ E (fderiv ℝ (-(fun y : E => ‖y‖⁻¹ • y)) x) = _
    rw [h.fderiv, ContinuousLinearMap.toLinearMap_neg, map_neg]
    simpa only [Real.rpow_neg_one, sub_eq_add_neg, div_eq_mul_inv, neg_mul] using
      congrArg Neg.neg (trace_rpow_smul_id_add_smulRight (-1) x)
  have hu : u = fun y : E => (-(n : ℝ)⁻¹) / 2 * ‖y‖ ^ 2 + R ^ 2 / (2 * n) := by
    funext y
    dsimp [u]
    ring
  have hneg : -(n : ℝ)⁻¹ < 0 := neg_neg_of_pos (by positivity)
  simp only [hu, gradient_mul_norm_sq_add, NormedSpace.normalize_smul_of_neg hneg,
    htrace, hd, Nat.cast_add, Nat.cast_one, add_sub_cancel_right,
    norm_smul, Real.norm_eq_abs, abs_of_neg hneg, neg_neg]
  have hnorm := norm_ne_zero_iff.mpr hx
  field_simp

end TauCeti
