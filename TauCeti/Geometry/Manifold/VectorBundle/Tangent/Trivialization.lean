/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
import TauCeti.Topology.VectorBundle.Coordinates

/-!
# Trivializations of the tangent bundle

The trivializations of the tangent bundle are indexed by the charts of the atlas. Mathlib names the
trivialization of the preferred chart at a point, `trivializationAt E (TangentSpace I) x`.
`TauCeti.tangentTrivialization I e` is the trivialization of an arbitrary chart `e` of the atlas,
over the source of `e`, as a member of the trivialization atlas of the tangent bundle. It is the
trivialization `(tangentBundleCore I M).localTriv e` of the core, whose fibres are those of the
core, restated with fibres `TangentSpace I x`, so that linearity and atlas instances are found.

The preferred chart determines the inverse tangent trivialization on each fibre.
Expressing it in the model space gives a single formula valid inside and outside the chart
(`TauCeti.Manifold.symmL_trivializationAt_eq_ite`). On the chart source, the trivialization itself
reads a tangent vector through the derivative of the chart
(`TauCeti.Manifold.trivializationAt_snd_eq_mfderiv_chartAt`).
-/

public section

open Bundle Manifold
open scoped Manifold

namespace TauCeti

section AtlasChart

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- The trivialization of the tangent bundle given by a chart `e` of the atlas. -/
noncomputable def tangentTrivialization (e : atlas H M) :
    Trivialization E (π E (TangentSpace I : M → Type _)) :=
  (tangentBundleCore I M).localTriv e

theorem tangentTrivialization_def (e : atlas H M) :
    tangentTrivialization I e = (tangentBundleCore I M).localTriv e :=
  (rfl)

/-- The trivialization of a chart of the atlas lives over the source of the chart. -/
@[simp]
theorem baseSet_tangentTrivialization (e : atlas H M) :
    (tangentTrivialization I e).baseSet = e.val.source :=
  tangentBundleCore_localTriv_baseSet e

instance instMemTrivializationAtlasTangentTrivialization (e : atlas H M) :
    MemTrivializationAtlas (tangentTrivialization I e) :=
  (tangentBundleCore I M).memTrivializationAtlas_localTriv e

/-- The trivialization of the preferred chart at `x` is the preferred trivialization at `x`. -/
@[simp]
theorem tangentTrivialization_achart (x : M) :
    tangentTrivialization I (achart H x) = trivializationAt E (TangentSpace I) x :=
  (TangentBundle.trivializationAt_eq_localTriv x).symm

end AtlasChart

end TauCeti

namespace TauCeti.Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

open Classical in
/-- The inverse tangent trivialization at `x`, read in the model space over `z`, is the
tangent coordinate change on the chart source and the zero map outside it. -/
theorem symmL_trivializationAt_eq_ite {x z : M} :
    (trivializationAt E (TangentSpace I) x).symmL 𝕜 z =
      (if z ∈ (chartAt H x).source then tangentCoordChange I x z z else 0 : E →L[𝕜] E) := by
  split_ifs with hz
  · exact TangentBundle.symmL_trivializationAt_eq_core hz
  · ext u
    exact Trivialization.symmL_apply_of_notMem _ (by simpa using hz) u

/-- **The tangent trivialization at `x` is the derivative of the chart at `x`.** On the source of
the chart at `x`, the coordinate of a tangent vector `v` at `z` in the trivialization of the
tangent bundle at `x` is the derivative of that chart at `z` applied to `v`. -/
theorem trivializationAt_snd_eq_mfderiv_chartAt {x z : M} (hz : z ∈ (chartAt H x).source)
    (v : TangentSpace I z) :
    (trivializationAt E (TangentSpace I) x ⟨z, v⟩).2 = mfderiv I I (chartAt H x) z v := by
  rw [mfderiv_chartAt_eq_tangentCoordChange hz]
  -- both sides are the derivative of the chart change from `z` to `x`, applied to `v`
  rfl

end TauCeti.Manifold
