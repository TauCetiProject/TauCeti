/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Interior
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Basic

/-!
# Pulling forms back to the interior of a manifold with corners

The interior of a manifold with corners `M` modelled on a finite-dimensional space `E` is a
manifold without boundary, with its charts in `E` (`ModelWithCorners.instChartedSpaceInterior`),
and the inclusion of the interior has the identity of `E` as its differential
(`ModelWithCorners.mfderiv_subtypeVal_interior`). So pulling a form back along this inclusion does
not change its value at any interior point (`TauCeti.mpullback_subtypeVal_interior_apply`): a form
on `M` is determined at the interior points by its restriction to the interior.
-/

public section

open scoped Manifold

namespace TauCeti

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
  [ContinuousAdd F] [ContinuousConstSMul ℝ F] {k : ℕ}

/-- Pulling a form back to the interior of a manifold with corners does not change its value at an
interior point: the inclusion of the interior has the identity as its differential. -/
@[simp]
theorem mpullback_subtypeVal_interior_apply (ω : RoughForm I M F k) (y : I.interior M) :
    mpullback 𝓘(ℝ, E) I (Subtype.val : I.interior M → M) ω y = ω y := by
  ext v
  rw [mpullback_apply, I.mfderiv_subtypeVal_interior]
  -- Both tangent spaces are by definition `E`, on which `ContinuousLinearMap.id ℝ E` is the
  -- identity.
  rfl

end TauCeti
