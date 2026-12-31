/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Normalize
public import TauCeti.Analysis.InnerProductSpace.Projection.Trace
import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.Analysis.Calculus.FDeriv.Smul
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Divergence of the normalized orthogonal projection

Off the kernel, the divergence is the dimension of the range minus one, divided
by the distance to the kernel.
-/

public section

namespace Submodule

open NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The differentiability and divergence of the outward unit normal to tubes around
the orthogonal complement of `K`, evaluated off the axis. -/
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
  rw [TauCeti.trace_fderiv_smul hi.differentiableAt hp.differentiableAt, hi.fderiv, hp.fderiv,
    K.trace_starProjection]
  simp [K.starProjection_starProjection_apply]
  field_simp
  ring

end Submodule
