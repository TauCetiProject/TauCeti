/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import TauCeti.Analysis.Holder.Coefficient
import TauCeti.Analysis.PDE.Ellipticity.BilinearForm

/-!
# Ellipticity of constant Hölder coefficients

The constant scalar coefficients `θ I`, viewed as elements of a Hölder space, have quadratic form
`θ ‖ξ‖²` at every point. So for `θ > 0` they are uniformly elliptic with both bounds `θ`.

## Main results

* `TauCeti.HolderSpace.toQuadraticForm'_const_smul_one`: the quadratic form of the constant
  coefficient matrix `θ I` is `θ ‖ξ‖²`.
-/

public section

namespace TauCeti.HolderSpace

open scoped NNReal

variable {α : ℝ≥0} {X : Type*} [MetricSpace X] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The scalar coefficient matrix `θ I` has quadratic form `θ ‖ξ‖²` at every point. So for `θ > 0`
it is uniformly elliptic, and both ellipticity bounds hold with constant `θ`. -/
@[simp↓]
theorem toQuadraticForm'_const_smul_one (θ : ℝ) (p : X) (ξ : EuclideanSpace ℝ ι) :
    (Matrix.of fun i j ↦
      const (α := α) ((θ • (1 : Matrix ι ι ℝ)) i j) p).toQuadraticForm' ξ = θ * ‖ξ‖ ^ 2 := by
  rw [Matrix.of_holderSpaceConst_apply, PDE.toQuadraticForm'_smul_one]

end TauCeti.HolderSpace
