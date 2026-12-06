/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Geometry.Manifold.ContMDiff.Constructions

/-!
# Tangent coordinates on a disjoint union

Between charts centred in the same summand of `M ⊕ M'`, the tangent coordinate change is
that of the summand. The inverse tangent-bundle trivializations agree there as well, including
at points outside the chart source, where both inverse trivializations vanish.
-/

public section

open Bundle Manifold
open scoped Manifold

namespace TauCeti.Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M']
  [IsManifold I 1 M] [IsManifold I 1 M']

/-- The tangent coordinate changes of a disjoint union `M ⊕ M'` between charts at points of `M`
are those of `M`. -/
theorem tangentCoordChange_sumInl (x y z : M) :
    tangentCoordChange I (Sum.inl x : M ⊕ M') (Sum.inl y) (Sum.inl z) =
      tangentCoordChange I x y z := by
  simp only [tangentCoordChange_def, extChartAt_inl_apply]
  congr 1
  ext w
  simp [ChartedSpace.sum_chartAt_inl, Sum.inl_injective.extend_apply]

/-- The tangent coordinate changes of a disjoint union `M ⊕ M'` between charts at points of `M'`
are those of `M'`. -/
theorem tangentCoordChange_sumInr (x y z : M') :
    tangentCoordChange I (Sum.inr x : M ⊕ M') (Sum.inr y) (Sum.inr z) =
      tangentCoordChange I x y z := by
  simp only [tangentCoordChange_def, extChartAt_inr_apply]
  congr 1
  ext w
  simp [ChartedSpace.sum_chartAt_inr, Sum.inr_injective.extend_apply]

open Classical in
private theorem symmL_trivializationAt_eq_ite {x z : M} :
    (trivializationAt E (TangentSpace I) x).symmL 𝕜 z =
      (if z ∈ (chartAt H x).source then tangentCoordChange I x z z else 0 : E →L[𝕜] E) := by
  split_ifs with hz
  · exact TangentBundle.symmL_trivializationAt_eq_core hz
  · ext u
    exact Trivialization.symmL_apply_of_notMem _ (by simpa using hz) u

/-- The inverse of the canonical tangent-bundle trivialization of `M ⊕ M'` at a point `x` of `M`
is the inverse trivialization of `M` at `x`. Both sides vanish outside the domain of the chart
at `x`. -/
@[simp]
theorem symmL_trivializationAt_sumInl {x z : M} :
    (trivializationAt E (TangentSpace I : M ⊕ M' → Type _) (Sum.inl x)).symmL 𝕜 (Sum.inl z) =
      (trivializationAt E (TangentSpace I : M → Type _) x).symmL 𝕜 z := by
  classical
  simp only [symmL_trivializationAt_eq_ite, tangentCoordChange_sumInl]
  congr 1
  simp [ChartedSpace.sum_chartAt_inl]

/-- The inverse of the canonical tangent-bundle trivialization of `M ⊕ M'` at a point `y` of `M'`
is the inverse trivialization of `M'` at `y`. Both sides vanish outside the domain of the chart
at `y`. -/
@[simp]
theorem symmL_trivializationAt_sumInr {y z : M'} :
    (trivializationAt E (TangentSpace I : M ⊕ M' → Type _) (Sum.inr y)).symmL 𝕜 (Sum.inr z) =
      (trivializationAt E (TangentSpace I : M' → Type _) y).symmL 𝕜 z := by
  classical
  simp only [symmL_trivializationAt_eq_ite, tangentCoordChange_sumInr]
  congr 1
  simp [ChartedSpace.sum_chartAt_inr]

end TauCeti.Manifold
