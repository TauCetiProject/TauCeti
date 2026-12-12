/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ImmersionDiff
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
  lands in the chart target; `TauCeti.apply_extChartAt_extChartAt_symm_add_add_sub`: there `Q`
  reads the parameter back from the chart; and
  `TauCeti.isDiffImmersionAt_extChartAt_symm_add_add`: as a map on the range of `Q`, it is an
  immersion wherever `g` is differentiable and the slice lands in the chart target.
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
  have hQQ (z : E) : Q (Q z) = Q z :=
    (LinearMap.IsIdempotentElem.mem_range_iff
      (ContinuousLinearMap.IsIdempotentElem.toLinearMap hQ)).1 (LinearMap.mem_range_self _ z)
  simpa only [map_add, hQg, add_zero, hQQ] using h

/-- Where the slice `z ↦ φ⁻¹(φ x + (z + g z))` through `x`, in the preferred extended chart `φ` at
`x`, along the graph of a map `g` valued in the kernel of a projection `Q`, lands in the chart
target, `Q` reads its parameter `z ∈ range Q` back from the chart. -/
theorem apply_extChartAt_extChartAt_symm_add_add_sub {x : M} {Q : E →L[𝕜] E}
    (hQ : IsIdempotentElem Q) {g : E → E} (hQg : ∀ z, Q (g z) = 0) {z : E} (hz : z ∈ Set.range Q)
    (ht : extChartAt I x x + (z + g z) ∈ (extChartAt I x).target) :
    Q (extChartAt I x ((extChartAt I x).symm (extChartAt I x x + (z + g z))) -
      extChartAt I x x) = z := by
  rw [(extChartAt I x).right_inv ht, add_sub_cancel_left, map_add, hQg, add_zero]
  exact (LinearMap.IsIdempotentElem.mem_range_iff
    (ContinuousLinearMap.IsIdempotentElem.toLinearMap hQ)).1 (LinearMap.mem_range.2 hz)

/-- Without boundary, the slice `z ↦ φ⁻¹(φ x + (z + g z))` through `x`, in the preferred extended
chart `φ` at `x`, along the graph of a map `g` valued in the kernel of a projection `Q`, read as a
map on the range of `Q`, is an immersion at every point `z` at which `g` is differentiable and
`φ x + (z + g z)` lies in the chart target. Its differential in the chart is `w ↦ w + dg_z w`,
which is injective because `Q` maps it back to `w`. -/
theorem isDiffImmersionAt_extChartAt_symm_add_add [I.Boundaryless] [IsManifold I 1 M]
    [CompleteSpace 𝕜] [FiniteDimensional 𝕜 E] {x : M} {Q : E →L[𝕜] E} (hQ : IsIdempotentElem Q)
    {g : E → E} (hQg : ∀ z, Q (g z) = 0) {z : Q.range} (hg : DifferentiableAt 𝕜 g z)
    (ht : extChartAt I x x + ((z : E) + g z) ∈ (extChartAt I x).target) :
    IsDiffImmersionAt 𝓘(𝕜, Q.range) I
      (fun w : Q.range ↦ (extChartAt I x).symm (extChartAt I x x + ((w : E) + g w)))
      z := by
  have hh : HasFDerivAt (fun w : Q.range ↦ extChartAt I x x + ((w : E) + g w))
      (Q.range.subtypeL + (fderiv 𝕜 g z).comp Q.range.subtypeL) z :=
    (Q.range.subtypeL.hasFDerivAt.add
      (hg.hasFDerivAt.comp z Q.range.subtypeL.hasFDerivAt)).const_add _
  -- `Q` kills the derivative of `g`, since `Q ∘ g` vanishes identically.
  have hQdg : Q.comp (fderiv 𝕜 g z) = 0 :=
    (Q.hasFDerivAt.comp (z : E) hg.hasFDerivAt).unique <| by
      simpa only [Function.comp_def, hQg] using hasFDerivAt_const (0 : E) (z : E)
  have hD : Function.Injective (Q.range.subtypeL + (fderiv 𝕜 g z).comp Q.range.subtypeL) := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    have hQw : Q (w : E) = w :=
      (LinearMap.IsIdempotentElem.mem_range_iff
        (ContinuousLinearMap.IsIdempotentElem.toLinearMap hQ)).1 w.property
    have hQdgw : Q (fderiv 𝕜 g z w) = 0 := DFunLike.congr_fun hQdg (w : E)
    have h0 := congrArg Q hw
    simp only [add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
      Submodule.subtypeL_apply, map_add, hQw, hQdgw, add_zero, map_zero] at h0
    exact Subtype.ext h0
  have hinj : Function.Injective (mfderiv 𝓘(𝕜, Q.range) 𝓘(𝕜, E)
      (fun w : Q.range ↦ extChartAt I x x + ((w : E) + g w)) z) := by
    rw [mfderiv_eq_fderiv, hh.fderiv, ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_comp]
    exact (ContinuousLinearEquiv.injective _).comp (hD.comp (ContinuousLinearEquiv.injective _))
  have hsymm : MDifferentiableAt 𝓘(𝕜, E) I (extChartAt I x).symm
      (extChartAt I x x + ((z : E) + g z)) :=
    ((contMDiffOn_extChartAt_symm (n := 1) x).contMDiffAt
      ((isOpen_extChartAt_target x).mem_nhds ht)).mdifferentiableAt one_ne_zero
  refine IsDiffImmersionAt.of_comp (g := extChartAt I x)
    (hsymm.comp z hh.differentiableAt.mdifferentiableAt) (mdifferentiableAt_extChartAt ?_)
    ((IsDiffImmersionAt.of_injective_of_finiteDimensional hinj).congr ?_)
  · rw [← extChartAt_source (I := I)]
    exact (extChartAt I x).map_target ht
  · filter_upwards [hh.continuousAt.preimage_mem_nhds ((isOpen_extChartAt_target x).mem_nhds ht)]
      with w hw using (extChartAt I x).right_inv hw

end TauCeti
