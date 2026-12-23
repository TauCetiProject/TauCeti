/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.NoCompactFactors
public import TauCeti.Geometry.Lie.SpecialLinear.Basic
import TauCeti.Algebra.Lie.SpecialLinear.RestrictedRoot.NoCompactFactors

/-!
# The real special linear group has no compact factors

The Lie algebra of `SL_n(ℝ)` is `𝔰𝔩_n(ℝ)` (`Matrix.SpecialLinearGroup.realLieAlgebraLieEquiv`),
which has no compact factors (`TauCeti.hasNoCompactFactors_sl`).

## Main results

* `TauCeti.Lie.hasNoCompactFactors_specialLinearGroup`: `SL_{r+1}(ℝ)` has no compact factors.
-/

public section

open LieAlgebra Matrix
open Matrix.SpecialLinearGroup (Model realLieAlgebraLieEquiv)
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace TauCeti.Lie

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] Matrix.linftyOpTopologicalSpace

/-- **`SL_{r+1}(ℝ)` has no compact factors.** -/
theorem hasNoCompactFactors_specialLinearGroup (r : ℕ) :
    HasNoCompactFactors 𝓘(ℝ, Model (Fin (r + 1)) ℝ) (SpecialLinearGroup (Fin (r + 1)) ℝ) :=
  hasNoCompactFactors_iff.mpr <|
    (realLieAlgebraLieEquiv _).hasNoCompactFactors_iff.mpr (hasNoCompactFactors_sl r)

end TauCeti.Lie
