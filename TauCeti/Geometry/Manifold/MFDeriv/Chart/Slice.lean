/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# Chart slices

For a point `x` of a manifold `M` modelled on `E` and a continuous linear map `L : E' →L[𝕜] E`,
the *chart slice* through `x` in the direction of `L` is the map `v ↦ φ⁻¹(φ x + L v)`, where `φ`
is the preferred extended chart at `x`. Slices are the local curves and surfaces along which
inverse-function-theorem arguments on manifolds are run.

## Main results

* `TauCeti.isOpen_setOf_extChartAt_add_mem_target` and
  `TauCeti.zero_mem_setOf_extChartAt_add_mem_target`: without boundary, the slice parameters
  landing in the chart target form an open neighbourhood of `0`.
* `TauCeti.contMDiffOn_extChartAt_symm_add`: the slice is `C^n` on those parameters.
* `TauCeti.hasMFDerivAt_extChartAt_symm_add`: without boundary, the slice has derivative `L` at
  `0`.
-/

public section

open scoped Manifold

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']

/-- Without boundary, the parameters `v` of the slice `v ↦ φ⁻¹(φ x + L v)` through `x`, in the
preferred extended chart `φ` at `x`, for which `φ x + L v` lies in the chart target form an open
set. -/
theorem isOpen_setOf_extChartAt_add_mem_target [I.Boundaryless] (x : M) (L : E' →L[𝕜] E) :
    IsOpen {v : E' | extChartAt I x x + L v ∈ (extChartAt I x).target} :=
  (isOpen_extChartAt_target x).preimage (continuous_const.add L.continuous)

/-- The parameter `0` of the slice through `x` lands in the preferred extended chart target. -/
theorem zero_mem_setOf_extChartAt_add_mem_target (x : M) (L : E' →L[𝕜] E) :
    (0 : E') ∈ {v : E' | extChartAt I x x + L v ∈ (extChartAt I x).target} := by
  simp

/-- The slice `v ↦ φ⁻¹(φ x + L v)` through `x` in the direction of `L`, in the preferred extended
chart `φ` at `x`, is `C^n` on the parameters for which `φ x + L v` lies in the chart target. -/
theorem contMDiffOn_extChartAt_symm_add {n : WithTop ℕ∞} [IsManifold I n M] (x : M)
    (L : E' →L[𝕜] E) :
    ContMDiffOn 𝓘(𝕜, E') I n (fun v ↦ (extChartAt I x).symm (extChartAt I x x + L v))
      {v : E' | extChartAt I x x + L v ∈ (extChartAt I x).target} :=
  (contMDiffOn_extChartAt_symm x).comp (contDiff_const.add L.contDiff).contMDiff.contMDiffOn
    fun _ hv ↦ hv

/-- Without boundary, the slice `v ↦ φ⁻¹(φ x + L v)` through `x` in the direction of `L`, in the
preferred extended chart `φ` at `x`, has derivative `L` at `0`. -/
theorem hasMFDerivAt_extChartAt_symm_add [I.Boundaryless] (x : M) (L : E' →L[𝕜] E) :
    HasMFDerivAt 𝓘(𝕜, E') I (fun v ↦ (extChartAt I x).symm (extChartAt I x x + L v)) 0 L := by
  have hc := hasMFDerivAt_extChartAt_symm_self (I := I) x
  rw [show extChartAt I x x = extChartAt I x x + L 0 by simp] at hc
  exact (hc.comp 0 (L.hasFDerivAt.const_add _).hasMFDerivAt).congr_mfderiv
    (ContinuousLinearMap.id_comp L)

end TauCeti
