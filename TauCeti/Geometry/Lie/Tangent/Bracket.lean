/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Geometry.Manifold.GroupLieAlgebra
import Mathlib.Algebra.Lie.AdjointAction.Derivation
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-!
# The continuous Lie bracket on a finite-dimensional tangent Lie algebra

For a Lie group `G` modelled on a finite-dimensional normed space `E` over a complete nontrivially
normed field `𝕜`, the Lie bracket on `GroupLieAlgebra I G` is a continuous `𝕜`-bilinear map
`GroupLieAlgebra I G →L[𝕜] GroupLieAlgebra I G →L[𝕜] GroupLieAlgebra I G`
(`GroupLieAlgebra.bracketCLM`), built from `LieAlgebra.ad` via Mathlib's
`LinearMap.toContinuousBilinearMap`. Since `GroupLieAlgebra I G` is definitionally the model space
`E`, curvature and form-valued bracket constructions (such as `TauCeti.gaugeCurvature`) can use the
canonical Lie bracket directly.

## Main definitions

* `GroupLieAlgebra.bracketCLM`: the Lie bracket of a finite-dimensional Lie group as a continuous
  bilinear map on `GroupLieAlgebra I G`.

## Main results

* `GroupLieAlgebra.bracketCLM_apply`: `GroupLieAlgebra.bracketCLM I G ξ η = ⁅ξ, η⁆`.
* `GroupLieAlgebra.bracketCLM_skew`:
  `GroupLieAlgebra.bracketCLM I G ξ η = -GroupLieAlgebra.bracketCLM I G η ξ`.

## References

* `Mathlib/Geometry/Manifold/GroupLieAlgebra.lean`, for the Lie algebra structure on
  `GroupLieAlgebra I G`.
-/

public section

noncomputable section

open scoped Manifold

attribute [local instance 100] LieRing.ofAssociativeRing

namespace GroupLieAlgebra

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
  (G : Type*) [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I (minSmoothness 𝕜 3) G]

/-- The Lie bracket of a finite-dimensional Lie group `G` as a continuous bilinear map on
`GroupLieAlgebra I G`. -/
def bracketCLM :
    GroupLieAlgebra I G →L[𝕜] GroupLieAlgebra I G →L[𝕜] GroupLieAlgebra I G :=
  letI : CompleteSpace E := FiniteDimensional.completeSpace 𝕜 E
  (LieAlgebra.ad 𝕜 (GroupLieAlgebra I G)).toLinearMap.toContinuousBilinearMap

/-- `GroupLieAlgebra.bracketCLM` evaluates to the Lie bracket on `GroupLieAlgebra I G`. -/
@[simp]
theorem bracketCLM_apply (ξ η : GroupLieAlgebra I G) :
    bracketCLM I G ξ η = ⁅ξ, η⁆ := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace 𝕜 E
  rw [bracketCLM, LinearMap.toContinuousBilinearMap_apply]
  exact LieAlgebra.ad_apply 𝕜 (GroupLieAlgebra I G) ξ η

/-- `GroupLieAlgebra.bracketCLM` is skew-symmetric. -/
theorem bracketCLM_skew (ξ η : GroupLieAlgebra I G) :
    bracketCLM I G ξ η = -bracketCLM I G η ξ := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace 𝕜 E
  simp [lie_skew]

end GroupLieAlgebra
