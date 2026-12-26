/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Harmonic.Basic
import TauCeti.Analysis.InnerProductSpace.Harmonic.RemovableSingularity
import TauCeti.Topology.OpenPartialHomeomorph.Continuity
import TauCeti.Topology.OpenPartialHomeomorph.ClosedBall
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Piecewise

/-!
# Removable isolated singularities of harmonic functions on a Riemann surface

A single point is invisible to the maximum principle on a Riemann surface, as in the plane. This
file transports the planar removable-singularity theorems of
`TauCeti.Analysis.InnerProductSpace.Harmonic.RemovableSingularity` to Riemann surfaces through
charts: a function harmonic on a punctured neighbourhood of `p` that is locally bounded at `p`
has a limit at `p` and extends harmonically across `p`.

## Main declarations

* `TauCeti.RiemannSurface.harmonicOnNhd_update_limUnder_of_isBoundedUnder`: a bounded harmonic
  function on `U \ {p}` extends harmonically to `U` by its limit at `p`; the chart version
  `harmonicOnNhd_update_limUnder_of_isBoundedUnder_of_mem_maximalAtlas` takes the chart as a
  parameter.
* `TauCeti.RiemannSurface.tendsto_limUnder_of_harmonicOnNhd_of_isBoundedUnder`: the same
  hypothesis gives the existence of the limit at `p`.
* `TauCeti.RiemannSurface.harmonicOnNhd_update_of_tendsto`: a harmonic function on `U \ {p}` with
  a limit at `p` extends harmonically by that limit.
* `TauCeti.RiemannSurface.harmonicOnNhd_sdiff_singleton_and_continuousAt_iff`: a function
  harmonic on `U \ {p}` is harmonic on `U` exactly when it is continuous at `p`.
-/

public section

open Filter IsManifold Metric Set Topology

open scoped ContDiff Manifold

namespace TauCeti.RiemannSurface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- If `f` is harmonic on `U \ {p}`, its chart representative is harmonic on the punctured
coordinate ball. -/
private theorem chart_harmonicOnNhd_punctured {e : OpenPartialHomeomorph X ℂ}
    (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) {U : Set X} {p : X}
    {r : ℝ} (hball : Metric.closedBall (e p) r ⊆ e.target)
    (hclU : e.symm '' Metric.closedBall (e p) r ⊆ U) {f : X → ℝ}
    (hf : HarmonicOnNhd f (U \ {p})) :
    InnerProductSpace.HarmonicOnNhd (f ∘ e.symm) (Metric.ball (e p) r \ {e p}) := by
  refine harmonicOnNhd_comp_symm he hf (s := Metric.ball (e p) r \ {e p})
    (fun z hz => hball (Metric.ball_subset_closedBall hz.1)) ?_
  rintro z ⟨hzball, hzne⟩
  have hzT : z ∈ e.target := hball (Metric.ball_subset_closedBall hzball)
  refine ⟨hclU ⟨z, Metric.ball_subset_closedBall hzball, rfl⟩, ?_⟩
  intro hxp
  apply hzne
  rw [Set.mem_singleton_iff, ← e.right_inv hzT, Set.mem_singleton_iff.mp hxp]

/-- **Removable singularity theorem in a chart.** Let `e` be a chart of the holomorphic maximal
atlas, let `p` be a point of its source and let `U` be a neighbourhood of `p`. If `f` is harmonic
on `U \ {p}` and bounded near `p`, then `f` redefined to be `limUnder (𝓝[≠] p) f` at `p` is
harmonic on `U`. -/
theorem harmonicOnNhd_update_limUnder_of_isBoundedUnder_of_mem_maximalAtlas [DecidableEq X]
    {e : OpenPartialHomeomorph X ℂ} (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X)
    {U : Set X} {p : X} (hp_src : p ∈ e.source) (hU : U ∈ 𝓝 p) {f : X → ℝ}
    (hf : HarmonicOnNhd f (U \ {p}))
    (hb : IsBoundedUnder (· ≤ ·) (𝓝[≠] p) fun x => |f x|) :
    HarmonicOnNhd (Function.update f p (limUnder (𝓝[≠] p) f)) U := by
  have : T1Space X := ChartedSpace.t1Space ℂ X
  obtain ⟨r, hr, hball, hclU, -⟩ :=
    e.exists_symm_image_closedBall_subset hp_src hU
  let L : ℝ := limUnder (𝓝[≠] (e p)) (f ∘ e.symm)
  have hL : limUnder (𝓝[≠] p) f = L :=
    OpenPartialHomeomorph.limUnder_comp_symm_nhdsNE e hp_src f
  have hb' : IsBoundedUnder (· ≤ ·) (𝓝[≠] (e p)) fun z => |(f ∘ e.symm) z| :=
    (e.tendsto_symm_nhdsNE hp_src).isBoundedUnder_comp hb
  have hE : 2 ≤ Module.finrank ℝ ℂ := le_of_eq Complex.finrank_real_complex.symm
  have hupd : InnerProductSpace.HarmonicOnNhd (Function.update (f ∘ e.symm) (e p) L)
      (Metric.ball (e p) r) :=
    TauCeti.harmonicOnNhd_update_limUnder_of_isBoundedUnder (E := ℂ) hE
      (Metric.ball_mem_nhds (e p) hr) (chart_harmonicOnNhd_punctured he hball hclU hf)
      hb'
  rw [harmonicOnNhd_def]
  intro x hxU
  by_cases hxp : x = p
  · subst x
    have hAt : InnerProductSpace.HarmonicAt
        (Function.update f p (limUnder (𝓝[≠] p) f) ∘ e.symm) (e p) := by
      have hEq : (Function.update f p (limUnder (𝓝[≠] p) f) ∘ e.symm)
          =ᶠ[𝓝 (e p)] Function.update (f ∘ e.symm) (e p) L := by
        refine eventuallyEq_nhds_of_eventuallyEq_nhdsNE ?_ ?_
        · refine ((Function.update_eventuallyEq_nhdsNE f p p
            (limUnder (𝓝[≠] p) f)).comp_tendsto (e.tendsto_symm_nhdsNE hp_src)).trans ?_
          exact (Function.update_eventuallyEq_nhdsNE (f ∘ e.symm) (e p) (e p) L).symm
        · simp only [Function.comp_apply, Function.update_self, e.left_inv hp_src, hL]
      exact (InnerProductSpace.harmonicAt_congr_nhds hEq).2 (hupd (e p) (Metric.mem_ball_self hr))
    exact (harmonicAt_iff_of_mem_maximalAtlas he hp_src).2 hAt
  · have hAtf : HarmonicAt f x :=
      (harmonicOnNhd_def f (U \ {p})).1 hf x ⟨hxU, hxp⟩
    refine hAtf.congr_of_eventuallyEq ?_
    filter_upwards [eventually_ne_nhds hxp] with y hy
    exact Function.update_of_ne hy (limUnder (𝓝[≠] p) f) f

/-- **Removable singularity theorem for harmonic functions on a Riemann surface.** Let `U` be a
neighbourhood of `p` and let `f` be harmonic on `U \ {p}` and bounded near `p`. Then `f`
redefined to be `limUnder (𝓝[≠] p) f` at `p` is harmonic on `U`. -/
theorem harmonicOnNhd_update_limUnder_of_isBoundedUnder [IsManifold 𝓘(ℂ) 1 X] [DecidableEq X]
    {U : Set X} {p : X} (hU : U ∈ 𝓝 p) {f : X → ℝ}
    (hf : HarmonicOnNhd f (U \ {p}))
    (hb : IsBoundedUnder (· ≤ ·) (𝓝[≠] p) fun x => |f x|) :
    HarmonicOnNhd (Function.update f p (limUnder (𝓝[≠] p) f)) U :=
  harmonicOnNhd_update_limUnder_of_isBoundedUnder_of_mem_maximalAtlas (chart_mem_maximalAtlas p)
    (mem_chart_source ℂ p) hU hf hb

/-- **Existence of the limit** at a removable singularity: let `U` be a neighbourhood of `p`. A
harmonic function on `U \ {p}` that is bounded near `p` tends to `limUnder (𝓝[≠] p) f` at `p` along
`𝓝[≠] p`. -/
theorem tendsto_limUnder_of_harmonicOnNhd_of_isBoundedUnder [IsManifold 𝓘(ℂ) 1 X]
    {U : Set X} {p : X} (hU : U ∈ 𝓝 p) {f : X → ℝ}
    (hf : HarmonicOnNhd f (U \ {p}))
    (hb : IsBoundedUnder (· ≤ ·) (𝓝[≠] p) fun x => |f x|) :
    Tendsto f (𝓝[≠] p) (𝓝 (limUnder (𝓝[≠] p) f)) := by
  classical
  have hH := harmonicOnNhd_update_limUnder_of_isBoundedUnder hU hf hb
  have hcont : ContinuousAt (Function.update f p (limUnder (𝓝[≠] p) f)) p :=
    hH.continuousOn.continuousAt hU
  exact continuousAt_update_same.mp hcont

/-- **Singularities with a limit are removable.** Let `U` be a neighbourhood of `p`. A function
harmonic on `U \ {p}` that tends to `b` at `p` extends harmonically to `U` when its value at `p`
is set to `b`. -/
theorem harmonicOnNhd_update_of_tendsto [IsManifold 𝓘(ℂ) 1 X] [DecidableEq X]
    {U : Set X} {p : X} (hU : U ∈ 𝓝 p) {f : X → ℝ} {b : ℝ}
    (hf : HarmonicOnNhd f (U \ {p})) (hb : Tendsto f (𝓝[≠] p) (𝓝 b)) :
    HarmonicOnNhd (Function.update f p b) U := by
  have hbdd : IsBoundedUnder (· ≤ ·) (𝓝[≠] p) fun x => |f x| := hb.abs.isBoundedUnder_le
  have hne := (chartAt ℂ p).nhdsNE_neBot (mem_chart_source ℂ p)
  have hlim : limUnder (𝓝[≠] p) f = b := hb.limUnder_eq
  simpa only [hlim] using harmonicOnNhd_update_limUnder_of_isBoundedUnder hU hf hbdd

/-- A function harmonic on a punctured neighbourhood `U \ {p}` of `p` is harmonic on `U` exactly
when it is continuous at `p`. -/
theorem harmonicOnNhd_sdiff_singleton_and_continuousAt_iff [IsManifold 𝓘(ℂ) 1 X]
    {U : Set X} {p : X} (hU : U ∈ 𝓝 p) {f : X → ℝ} :
    HarmonicOnNhd f (U \ {p}) ∧ ContinuousAt f p ↔ HarmonicOnNhd f U := by
  classical
  constructor
  · rintro ⟨hf, hc⟩
    have htend : Tendsto f (𝓝[≠] p) (𝓝 (f p)) :=
      hc.tendsto.mono_left nhdsWithin_le_nhds
    have hupd := harmonicOnNhd_update_of_tendsto hU hf htend
    simpa only [Function.update_eq_self p f] using hupd
  · intro hf
    refine ⟨hf.mono (sdiff_subset), ?_⟩
    exact hf.continuousOn.continuousAt hU

end TauCeti.RiemannSurface
