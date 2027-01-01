/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.IsotropicConstant.Basic
import TauCeti.Analysis.Convex.Body.IsotropicPosition.Cube

/-!
# The isotropic constant of the cube

The cube `[-1/2, 1/2]ⁿ` of `EuclideanSpace ℝ ι` is in isotropic position with constant `1 / √12`
(`TauCeti.isInIsotropicPosition_cube`). So its isotropic constant is `1 / √12` in every positive
dimension (`TauCeti.isotropicConstant_cond_cube`).
-/

public section

open MeasureTheory ProbabilityTheory

namespace TauCeti

variable (ι : Type*) [Fintype ι]

/-- The isotropic constant of the cube is `1 / √12` in every positive dimension. -/
theorem isotropicConstant_cond_cube [Nonempty ι] :
    (volume[|{x : EuclideanSpace ℝ ι |
      ∀ i, x i ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2)}]).isotropicConstant = (√12)⁻¹ :=
  (isInIsotropicPosition_cube ι).isotropicConstant_eq

end TauCeti
