/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import TauCeti.Geometry.Manifold.ContMDiff.Sigma
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Trivialization

/-!
# Tangent trivializations of disjoint unions

On each component, the tangent trivializations of a disjoint union agree with the
component's own trivializations. This lets us check smoothness of tangent bundle data,
such as Riemannian metrics, componentwise.
-/

public section

open Bundle Filter Function Set Topology
open TangentBundle
open scoped Manifold

namespace TauCeti.Manifold

variable {𝕜 ι E H : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} {M : ι → Type*}
  [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I 1 (M i)]

/-- Tangent coordinate changes on one component of a disjoint union agree with those on the
component itself. -/
@[simp↓]
theorem tangentCoordChange_sigmaMk {i : ι} (x y z : M i) :
    tangentCoordChange I (⟨i, x⟩ : Σ j, M j) ⟨i, y⟩ ⟨i, z⟩ =
      tangentCoordChange I x y z := by
  simp only [tangentCoordChange_def, Function.comp_def, TauCeti.extChartAt_sigmaMk_symm,
    TauCeti.extChartAt_sigmaMk_apply]

/-- The inverse tangent trivializations agree on each component of the disjoint union.
Both sides vanish outside the source of the chart. -/
@[simp]
theorem symmL_trivializationAt_sigmaMk {i : ι} {x y : M i} :
    (trivializationAt E (TangentSpace I : (Σ j, M j) → Type _) ⟨i, x⟩).symmL 𝕜 ⟨i, y⟩ =
      (trivializationAt E (TangentSpace I : M i → Type _) x).symmL 𝕜 y := by
  classical
  simp only [symmL_trivializationAt_eq_ite, tangentCoordChange_sigmaMk]
  congr 1
  simp [ChartedSpace.sigma_chartAt_source]

end TauCeti.Manifold
