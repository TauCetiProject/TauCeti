/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# The tangent-bundle trivialization of a chart of the atlas

The trivializations of the tangent bundle are indexed by the charts of the atlas. Mathlib names the
trivialization of the preferred chart at a point, `trivializationAt E (TangentSpace I) x`. This file
names the trivialization `TauCeti.tangentTrivialization I e` of an arbitrary chart `e` of the atlas,
over the source of `e`, as a member of the trivialization atlas of the tangent bundle.
-/

public section

noncomputable section

open Bundle
open scoped ContDiff Manifold

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- The trivialization of the tangent bundle given by a chart `e` of the atlas. -/
def tangentTrivialization (e : atlas H M) :
    Trivialization E (π E (TangentSpace I : M → Type _)) :=
  (tangentBundleCore I M).localTriv e

theorem tangentTrivialization_def (e : atlas H M) :
    tangentTrivialization I e = (tangentBundleCore I M).localTriv e :=
  (rfl)

/-- The trivialization of a chart of the atlas lives over the source of the chart. -/
@[simp]
theorem baseSet_tangentTrivialization (e : atlas H M) :
    (tangentTrivialization I e).baseSet = e.val.source :=
  (rfl)

instance instMemTrivializationAtlasTangentTrivialization (e : atlas H M) :
    MemTrivializationAtlas (tangentTrivialization I e) :=
  ⟨⟨e, rfl⟩⟩

/-- The trivialization of the preferred chart at `x` is the preferred trivialization at `x`. -/
@[simp]
theorem tangentTrivialization_achart (x : M) :
    tangentTrivialization I (achart H x) = trivializationAt E (TangentSpace I) x :=
  (rfl)

end TauCeti
