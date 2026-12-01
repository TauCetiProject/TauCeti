/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.RestrictScalars
import TauCeti.Topology.VectorBundle.Coordinates

/-!
# Smooth vector-bundle cores after scalar restriction

Smooth coordinate changes over the smaller field make the scalar restriction of a vector-bundle
core (`VectorBundleCore.vectorBundleRestrictScalars`) a smooth vector bundle for that field.
-/

public section

open Bundle
open scoped ContDiff Manifold

namespace VectorBundleCore

variable (𝕜 : Type*) {𝕜' E H M F ι : Type*}
  [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜'] [NormedAlgebra 𝕜 𝕜']
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace 𝕜' F] [NormedSpace 𝕜 F] [IsScalarTower 𝕜 𝕜' F]
  (Z : VectorBundleCore 𝕜' M F ι)

attribute [local instance low] moduleFiberRestrictScalars vectorBundleRestrictScalars
attribute [local instance] scalarTowerFiberRestrictScalars coreMemTrivializationAtlas

/-- If the core transitions are `C^n` over the smaller field, the native bundle with restricted
scalars is a `C^n` vector bundle. -/
theorem contMDiffVectorBundle_restrictScalars_of_contMDiffOn_coordChange {n : ℕ∞ω}
    (hZ : ∀ i j, ContMDiffOn I 𝓘(𝕜, F →L[𝕜'] F) n (Z.coordChange i j)
      (Z.baseSet i ∩ Z.baseSet j)) :
    ContMDiffVectorBundle n F Z.Fiber I := by
  constructor
  rintro - - ⟨i, rfl⟩ ⟨j, rfl⟩
  let L := ContinuousLinearMap.restrictScalarsL 𝕜' F F 𝕜 𝕜
  -- The atlas of `Z.Fiber` consists of the `FiberBundleCore` trivializations
  -- `Z.toFiberBundleCore.localTriv i`, and `VectorBundleCore.localTriv` is defined as exactly
  -- these; unfolding `localTriv` matches the goal with the transition lemma.
  refine (L.contMDiff.comp_contMDiffOn (hZ i j)).congr fun x hx ↦ ?_
  simpa only [L, ContinuousLinearMap.coe_restrict_scalarsL', Function.comp_apply, localTriv] using
    Z.localTriv_coordChangeL_restrictScalars 𝕜 hx

end VectorBundleCore
