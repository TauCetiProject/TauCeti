/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import TauCeti.Geometry.Manifold.RegularValue
import TauCeti.Analysis.InnerProductSpace.Calculus
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Basic

/-!
# Regular values of linear functionals

On a real inner product space, every value of the linear functional `x ↦ ⟪e, x⟫` for a vector
`e ≠ 0` is regular (`TauCeti.isRegularValue_inner_const_left`). Its levels are the hyperplanes
orthogonal to `e`.
-/

public section

open scoped Manifold RealInnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For `e ≠ 0`, every value is a regular value of the linear functional `x ↦ ⟪e, x⟫`: its
derivative at every point is itself, which takes the value `‖e‖² ≠ 0` at `e`. -/
theorem isRegularValue_inner_const_left {e : E} (he : e ≠ 0) (a : ℝ) :
    IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (fun x : E ↦ ⟪e, x⟫) a := by
  refine isRegularValue_iff.2 fun x _ ↦ ?_
  rw [isRegularPoint_iff_surjective_fderiv, fderiv_inner_const_left,
    ContinuousLinearMap.surjective_iff_ne_zero]
  exact ne_of_apply_ne (· e) (by simpa [innerSL_apply_apply] using he)

end TauCeti
