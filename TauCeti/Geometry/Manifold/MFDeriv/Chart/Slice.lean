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
* `TauCeti.hasMFDerivAt_extChartAt_symm_add_of_hasFDerivAt`: without boundary, the curved slice
  `v ↦ φ⁻¹(φ x + f v)`, for `f` vanishing at `0` with derivative `L` there, has derivative `L` at
  `0`; `TauCeti.hasMFDerivAt_extChartAt_symm_add` is the linear case `f = L`.
* `TauCeti.injOn_extChartAt_symm_add_add`: the slice `z ↦ φ⁻¹(φ x + (z + g z))` along a graph
  over the range of a projection `Q`, with `g` valued in the kernel of `Q`, is injective where it
  lands in the chart target.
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

/-- Without boundary, the map `v ↦ φ⁻¹(φ x + f v)` through `x`, in the preferred extended chart `φ`
at `x`, has derivative `L` at `0` when `f` vanishes at `0` with derivative `L` there. -/
theorem hasMFDerivAt_extChartAt_symm_add_of_hasFDerivAt [I.Boundaryless] (x : M) {f : E' → E}
    {L : E' →L[𝕜] E} (hf0 : f 0 = 0) (hf : HasFDerivAt f L 0) :
    HasMFDerivAt 𝓘(𝕜, E') I (fun v ↦ (extChartAt I x).symm (extChartAt I x x + f v)) 0 L := by
  have hc := hasMFDerivAt_extChartAt_symm_self (I := I) x
  rw [show extChartAt I x x = extChartAt I x x + f 0 by rw [hf0, add_zero]] at hc
  exact (hc.comp 0 (hf.const_add _).hasMFDerivAt).congr_mfderiv (ContinuousLinearMap.id_comp L)

/-- Without boundary, the slice `v ↦ φ⁻¹(φ x + L v)` through `x` in the direction of `L`, in the
preferred extended chart `φ` at `x`, has derivative `L` at `0`. -/
theorem hasMFDerivAt_extChartAt_symm_add [I.Boundaryless] (x : M) (L : E' →L[𝕜] E) :
    HasMFDerivAt 𝓘(𝕜, E') I (fun v ↦ (extChartAt I x).symm (extChartAt I x x + L v)) 0 L :=
  hasMFDerivAt_extChartAt_symm_add_of_hasFDerivAt x (map_zero L) L.hasFDerivAt

/-- The slice `z ↦ φ⁻¹(φ x + (z + g z))` through `x`, in the preferred extended chart `φ` at `x`,
along the graph of a map `g` valued in the kernel of a projection `Q`, is injective on a set `D` of
points of the range of `Q` on which `φ x + (z + g z)` lies in the chart target. -/
theorem injOn_extChartAt_symm_add_add {x : M} {Q : E →L[𝕜] E} (hQ : IsIdempotentElem Q)
    {g : E → E} (hQg : ∀ z, Q (g z) = 0) {D : Set E} (hD : D ⊆ Set.range Q)
    (hDt : ∀ z ∈ D, extChartAt I x x + (z + g z) ∈ (extChartAt I x).target) :
    Set.InjOn (fun z ↦ (extChartAt I x).symm (extChartAt I x x + (z + g z))) D := by
  intro z hz w hw hzw
  have h := congrArg Q (add_left_cancel ((extChartAt I x).symm.injOn (hDt z hz) (hDt w hw) hzw))
  obtain ⟨z', rfl⟩ := hD hz
  obtain ⟨w', rfl⟩ := hD hw
  have hQQ (z : E) : Q (Q z) = Q z := by rw [← mul_apply_eq_comp, hQ.eq]
  simpa only [map_add, hQg, add_zero, hQQ] using h

end TauCeti
