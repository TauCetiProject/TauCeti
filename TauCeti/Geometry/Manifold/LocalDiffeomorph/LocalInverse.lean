/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.IsLocalHomeomorph
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred

/-!
# Local inverses of local diffeomorphisms

The chosen local inverse is smooth on its source and is a local diffeomorphism there.

Read in extended charts, the local inverse `IsLocalDiffeomorphAt.localInverse` of a local
diffeomorphism `κ` at `q` sends the chart image of `κ q` to that of `q`, and it is, near `q`, a left
inverse of `κ` read in the charts. On a boundaryless
model of the target it is also, near the chart image of `κ q`, a right inverse, and it is `C^n`
there when `κ` is `C^n`.

A local diffeomorphism at a point maps the neighbourhood filter of the point onto that of its image.

## Main results

* `IsLocalDiffeomorphAt.map_nhds_eq`: a local diffeomorphism at `q` maps the neighbourhoods of `q`
  onto those of the image of `q`.
* `IsLocalHomeomorph.contMDiffOn_localInverseAt`,
  `IsLocalHomeomorph.isLocalDiffeomorphAt_localInverseAt`: a chosen local inverse of a local
  diffeomorphism is smooth on its source and a local diffeomorphism there.
* `IsLocalDiffeomorphAt.extChartAt_comp_localInverse_extChartAt`: read in extended charts, a local
  inverse of a local diffeomorphism sends the chart image of the image of the basepoint to the
  chart image of the basepoint.
* `IsLocalDiffeomorphAt.extChartAt_comp_localInverse_eventuallyEq`: read in extended charts, a
  local inverse of a local diffeomorphism is a left inverse near the basepoint. If the model of the
  source is boundaryless,
  `IsLocalDiffeomorphAt.extChartAt_comp_localInverse_comp_writtenInExtChartAt_eventuallyEq` states
  this near the chart image of the basepoint.
* `IsLocalDiffeomorphAt.extChartAt_comp_comp_localInverse_eventuallyEq`: on a boundaryless model,
  read in extended charts, a local inverse of a local diffeomorphism is a right inverse near the
  chart image of the image of the basepoint.
* `IsLocalDiffeomorphAt.contDiffAt_extChartAt_comp_localInverse`: on a boundaryless model, a local
  inverse of a `C^n` local diffeomorphism read in extended charts is `C^n` at the chart image of the
  image of the basepoint.
-/

public section

open scoped Manifold ContDiff

namespace IsLocalHomeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {EE : Type*} [NormedAddCommGroup EE] [NormedSpace 𝕜 EE] {HE : Type*} [TopologicalSpace HE]
  {IE : ModelWithCorners 𝕜 EE HE}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB}
  {E X : Type*} [TopologicalSpace E] [ChartedSpace HE E] [TopologicalSpace X] [ChartedSpace HB X]
  {n : ℕ∞ω}

/-- If a map is a `C^n` local diffeomorphism, each of its chosen local inverses is `C^n` on
its source. -/
theorem contMDiffOn_localInverseAt {p : E → X}
    (hp : IsLocalHomeomorph p) (hpd : IsLocalDiffeomorph IE IB n p) (e : E) :
    ContMDiffOn IB IE n (hp.localInverseAt e) (hp.localInverseAt e).source :=
  (hpd.comp_contMDiffOn_iff (hp.localInverseAt e).continuousOn).1 <|
    contMDiffOn_id.congr fun _ hx ↦ hp.apply_localInverseAt_of_mem hx

/-- Each chosen local inverse of a `C^n` local diffeomorphism is a local diffeomorphism at
every point of its source. -/
theorem isLocalDiffeomorphAt_localInverseAt {p : E → X}
    (hp : IsLocalHomeomorph p) (hpd : IsLocalDiffeomorph IE IB n p) (e : E) {x : X}
    (hx : x ∈ (hp.localInverseAt e).source) :
    IsLocalDiffeomorphAt IB IE n (hp.localInverseAt e) x :=
  (hp.localInverseAt e).isLocalDiffeomorphAt_of_contMDiffOn
    (hp.contMDiffOn_localInverseAt hpd e)
    (by simpa only [hp.localInverseAt_symm] using hpd.contMDiff.contMDiffOn) hx

end IsLocalHomeomorph

section LocalInverseCharts

open Filter Function
open scoped Topology

variable {𝕜 E H M E' H' M' : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M]
  [ChartedSpace H M] [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [TopologicalSpace H']
  {I' : ModelWithCorners 𝕜 E' H'} [TopologicalSpace M'] [ChartedSpace H' M'] {n : WithTop ℕ∞}
  {κ : M' → M} {q : M'}

namespace IsLocalDiffeomorphAt

/-- A local diffeomorphism at `q` maps the neighbourhood filter of `q` onto that of `κ q`. -/
theorem map_nhds_eq (hκ : IsLocalDiffeomorphAt I' I n κ q) : map κ (𝓝 q) = 𝓝 (κ q) := by
  refine le_antisymm hκ.contMDiffAt.continuousAt ?_
  have h : Tendsto hκ.localInverse (𝓝 (κ q)) (𝓝 q) := by
    simpa only [hκ.localInverse_left_inv hκ.localInverse_mem_target] using
      hκ.continuousAt_localInverse.tendsto
  calc 𝓝 (κ q) = map κ (map hκ.localInverse (𝓝 (κ q))) := by
        rw [map_map, map_congr hκ.localInverse_eventuallyEq_right, map_id]
    _ ≤ map κ (𝓝 q) := map_mono h

/-- A local inverse of `κ` read in the charts sends the chart image of `κ q` to the chart image of
`q`. -/
theorem extChartAt_comp_localInverse_extChartAt (hκ : IsLocalDiffeomorphAt I' I n κ q) :
    (extChartAt I' q ∘ hκ.localInverse ∘ (extChartAt I (κ q)).symm) (extChartAt I (κ q) (κ q)) =
      extChartAt I' q q := by
  simp only [comp_apply, extChartAt_to_inv, hκ.localInverse_left_inv hκ.localInverse_mem_target]

/-- The chart at `q` is, near `q`, the composite of `κ` read in the chart at `κ q` with a local
inverse of `κ` read in the charts. -/
theorem extChartAt_comp_localInverse_eventuallyEq (hκ : IsLocalDiffeomorphAt I' I n κ q) :
    (extChartAt I' q ∘ hκ.localInverse ∘ (extChartAt I (κ q)).symm) ∘ (extChartAt I (κ q) ∘ κ)
      =ᶠ[𝓝 q] extChartAt I' q := by
  filter_upwards [hκ.localInverse_eventuallyEq_left,
    hκ.contMDiffAt.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (I := I) (κ q))]
    with r hr hr'
  exact congrArg (extChartAt I' q)
    ((congrArg hκ.localInverse ((extChartAt I (κ q)).left_inv hr')).trans hr)

/-- If the model of `M'` is boundaryless, a local inverse of `κ` read in the charts is, near the
chart image of `q`, a left inverse of `κ` written in the charts. -/
theorem extChartAt_comp_localInverse_comp_writtenInExtChartAt_eventuallyEq [I'.Boundaryless]
    (hκ : IsLocalDiffeomorphAt I' I n κ q) :
    (extChartAt I' q ∘ hκ.localInverse ∘ (extChartAt I (κ q)).symm) ∘ writtenInExtChartAt I' I q κ
      =ᶠ[𝓝 (extChartAt I' q q)] id := by
  have ht : Tendsto (extChartAt I' q).symm (𝓝 (extChartAt I' q q)) (𝓝 q) := by
    simpa only [ContinuousAt, extChartAt_to_inv] using continuousAt_extChartAt_symm (I := I') q
  filter_upwards [ht.eventually hκ.extChartAt_comp_localInverse_eventuallyEq,
    extChartAt_target_mem_nhds (I := I') q] with z hz hz'
  simp only [comp_apply] at hz
  simp only [writtenInExtChartAt, comp_apply, id_eq, hz, (extChartAt I' q).right_inv hz']

/-- If the model of `M` is boundaryless, a local inverse of `κ` read in the charts is, near the
chart image of `κ q`, a right inverse of `κ` read in the charts. -/
theorem extChartAt_comp_comp_localInverse_eventuallyEq [I.Boundaryless]
    (hκ : IsLocalDiffeomorphAt I' I n κ q) :
    ((extChartAt I (κ q) ∘ κ) ∘ (extChartAt I' q).symm) ∘
      (extChartAt I' q ∘ hκ.localInverse ∘ (extChartAt I (κ q)).symm)
      =ᶠ[𝓝 (extChartAt I (κ q) (κ q))] id := by
  have ht : Tendsto (extChartAt I (κ q)).symm (𝓝 (extChartAt I (κ q) (κ q))) (𝓝 (κ q)) := by
    simpa only [ContinuousAt, extChartAt_to_inv] using continuousAt_extChartAt_symm (I := I) (κ q)
  have hΛ : Tendsto hκ.localInverse (𝓝 (κ q)) (𝓝 q) := by
    have h : Tendsto hκ.localInverse (𝓝 (κ q)) (𝓝 (hκ.localInverse (κ q))) :=
      hκ.continuousAt_localInverse
    rwa [hκ.localInverse_left_inv hκ.localInverse_mem_target] at h
  filter_upwards [ht.eventually hκ.localInverse_eventuallyEq_right,
    (hΛ.comp ht).eventually (extChartAt_source_mem_nhds (I := I') q),
    extChartAt_target_mem_nhds (I := I) (κ q)] with y hy hy' hyt
  exact (congrArg (extChartAt I (κ q) ∘ κ) ((extChartAt I' q).left_inv hy')).trans
    ((congrArg (extChartAt I (κ q)) hy).trans ((extChartAt I (κ q)).right_inv hyt))

/-- On a boundaryless model of `M`, a local inverse of a `C^n` local diffeomorphism `κ` read in
the charts is `C^n` at the chart image of `κ q`. -/
theorem contDiffAt_extChartAt_comp_localInverse [I.Boundaryless]
    (hκ : IsLocalDiffeomorphAt I' I n κ q) :
    ContDiffAt 𝕜 n (extChartAt I' q ∘ hκ.localInverse ∘ (extChartAt I (κ q)).symm)
      (extChartAt I (κ q) (κ q)) := by
  have h := hκ.contMDiffAt_localInverse.contDiffAt_writtenInExtChartAt
  rwa [writtenInExtChartAt, hκ.localInverse_left_inv hκ.localInverse_mem_target] at h

end IsLocalDiffeomorphAt

end LocalInverseCharts
