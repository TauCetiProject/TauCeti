/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Normalize
public import TauCeti.Analysis.InnerProductSpace.Calculus
public import TauCeti.Analysis.InnerProductSpace.Projection.Trace
import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.Analysis.Calculus.FDeriv.Smul
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Arrival time equation for shrinking cylinders

The cross-section lies in a linear subspace `K`, so the axis is its orthogonal complement.
The divergence of the outward unit normal only sees the dimension of the cross-section.
-/

public section

namespace TauCeti

open scoped Gradient
open NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The differentiability and divergence of the outward unit normal to the tubes about the orthogonal
complement of `K`, evaluated off the axis. -/
theorem trace_fderiv_normalize_starProjection [FiniteDimensional ℝ E]
    (K : Submodule ℝ E) {x : E} (hx : K.starProjection x ≠ 0) :
    DifferentiableAt ℝ (fun y => normalize (K.starProjection y)) x ∧
    LinearMap.trace ℝ E (fderiv ℝ (fun y => normalize (K.starProjection y)) x) =
      (Module.finrank ℝ K - 1) / ‖K.starProjection x‖ := by
  have hn := norm_ne_zero_iff.mpr hx
  have hp := K.starProjection.hasFDerivAt (x := x)
  have hi := (hasDerivAt_inv hn).comp_hasFDerivAt x (hp.norm hx)
  simp only [Function.comp_def] at hi
  unfold NormedSpace.normalize
  refine ⟨hi.differentiableAt.smul hp.differentiableAt, ?_⟩
  rw [trace_fderiv_smul hi.differentiableAt hp.differentiableAt, hi.fderiv, hp.fderiv,
    K.trace_starProjection]
  simp [K.starProjection_starProjection_apply]
  field_simp
  ring

/-- The gradient of the quadratic cylinder profile points towards the axis. -/
theorem gradient_cylinder_arrival [CompleteSpace E] (K : Submodule ℝ E)
    [K.HasOrthogonalProjection] (a R : ℝ) (x : E) :
    ∇ (fun y => (R ^ 2 - ‖K.starProjection y‖ ^ 2) / (2 * a)) x =
      -a⁻¹ • K.starProjection x := by
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  simp only [div_eq_mul_inv]
  refine (((K.hasFDerivAt_norm_sq_starProjection x).const_sub (R ^ 2)).mul_const
    (2 * a)⁻¹).congr_fderiv ?_
  ext v
  simp
  ring

/-- Off the axis, the arrival profile of a shrinking cylinder with spherical factor
of dimension `j` satisfies the classical arrival time equation. -/
theorem cylinder_arrival_time_equation [FiniteDimensional ℝ E] (K : Submodule ℝ E)
    {j : ℕ} (hj : j ≠ 0) (hd : Module.finrank ℝ K = j + 1)
    (R : ℝ) {x : E} (hx : K.starProjection x ≠ 0) :
    let u : E → ℝ := fun y => (R ^ 2 - ‖K.starProjection y‖ ^ 2) / (2 * j)
    ‖∇ u x‖ * LinearMap.trace ℝ E (fderiv ℝ (fun y => normalize (∇ u y)) x) = -1 := by
  intro u
  have hneg : -(j : ℝ)⁻¹ < 0 := neg_neg_of_pos (by positivity)
  simp only [u, gradient_cylinder_arrival, normalize_smul_of_neg hneg, fderiv_fun_neg,
    ContinuousLinearMap.toLinearMap_neg, map_neg, (trace_fderiv_normalize_starProjection K hx).2,
    hd, Nat.cast_add, Nat.cast_one, add_sub_cancel_right,
    norm_smul, Real.norm_eq_abs, abs_of_neg hneg, neg_neg]
  have hn := norm_ne_zero_iff.mpr hx
  field_simp

end TauCeti
