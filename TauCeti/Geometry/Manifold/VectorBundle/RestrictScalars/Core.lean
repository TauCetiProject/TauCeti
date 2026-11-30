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

The native scalar restriction of a vector-bundle core has the same fibres and atlas. Smooth
coordinate changes over the smaller field give a smooth bundle structure for that scalar field.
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

/-- The restricted scalar action on a core fibre is the action on the model fibre. -/
abbrev moduleFiberRestrictScalars (x : M) : Module 𝕜 (Z.Fiber x) :=
  inferInstanceAs (Module 𝕜 F)

-- Leave the original core's action and bundle instance preferred over the opt-in restriction.
attribute [local instance low] moduleFiberRestrictScalars

/-- The restricted action on each core fibre is compatible with its original scalar action. -/
theorem scalarTowerFiberRestrictScalars (x : M) : IsScalarTower 𝕜 𝕜' (Z.Fiber x) :=
  inferInstanceAs (IsScalarTower 𝕜 𝕜' F)

attribute [local instance] scalarTowerFiberRestrictScalars

/-- The vector bundle obtained from a core by restricting scalars has its original fibres and
atlas. -/
theorem vectorBundleRestrictScalars : VectorBundle 𝕜 F Z.Fiber :=
  VectorBundle.restrictScalars 𝕜 𝕜' F Z.Fiber

attribute [local instance low] vectorBundleRestrictScalars

local instance coreMemTrivializationAtlas (i : ι) : MemTrivializationAtlas (Z.localTriv i) :=
  ⟨⟨i, rfl⟩⟩

/-- On the overlap, the native atlas transition of the restricted bundle is the scalar
restriction of the original core transition. -/
theorem localTriv_coordChangeL_restrictScalars {i j : ι} {x : M}
    (hx : x ∈ Z.baseSet i ∩ Z.baseSet j) :
    ((Z.localTriv i).coordChangeL 𝕜 (Z.localTriv j) x : F →L[𝕜] F) =
      (Z.coordChange i j x).restrictScalars 𝕜 := by
  rw [← Trivialization.restrictScalars_coordChangeL 𝕜 𝕜'
    (Z.localTriv i) (Z.localTriv j) (b := x), Z.localTriv_coordChangeL hx]

/-- If the core transitions are `C^n` over the smaller field, the native bundle with restricted
scalars is a `C^n` vector bundle. -/
theorem contMDiffVectorBundle_restrictScalars_of_contMDiffOn_coordChange {n : ℕ∞ω}
    (hZ : ∀ i j, ContMDiffOn I 𝓘(𝕜, F →L[𝕜'] F) n (Z.coordChange i j)
      (Z.baseSet i ∩ Z.baseSet j)) :
    ContMDiffVectorBundle n F Z.Fiber I := by
  constructor
  rintro - - ⟨i, rfl⟩ ⟨j, rfl⟩
  let L := ContinuousLinearMap.restrictScalarsL 𝕜' F F 𝕜 𝕜
  refine (L.contMDiff.comp_contMDiffOn (hZ i j)).congr fun x hx ↦ ?_
  simpa only [L, ContinuousLinearMap.coe_restrict_scalarsL', Function.comp_apply, localTriv] using
    Z.localTriv_coordChangeL_restrictScalars 𝕜 hx

end VectorBundleCore
