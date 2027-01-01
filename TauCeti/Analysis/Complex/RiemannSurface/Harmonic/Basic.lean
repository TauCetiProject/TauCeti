/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic
import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.Analysis.Complex.Conformal.Laplacian
import TauCeti.Analysis.Complex.Harmonic.Subharmonic
import TauCeti.Geometry.Manifold.Complex.Chart

/-!
# Harmonic and subharmonic functions on Riemann surfaces

Let `X` be a Riemann surface, a complex manifold modelled on `ℂ`. Harmonicity of a function of one
complex variable is preserved by holomorphic changes of variable
(`InnerProductSpace.HarmonicAt.comp_analyticAt`), and so is subharmonicity of a continuous real
function (`TauCeti.SubharmonicOn.comp_openPartialHomeomorph`). So both notions make sense on `X`,
read in its holomorphic charts. This is the local potential theory on which the harmonic
constructions on Riemann surfaces rest: Perron's method
(`TauCeti.RiemannSurface.harmonicOnNhd_sSup_of_forall_exists_harmonicOnNhd`), and through it
Dirichlet problems and Green functions on subsurfaces.

* A function `f : X → F` is *harmonic at `x`* (`TauCeti.RiemannSurface.HarmonicAt`) when its
  representative `f ∘ (chartAt ℂ x).symm` in the preferred chart at `x` is harmonic at
  `chartAt ℂ x x`. Any chart of the maximal atlas at `x` gives the same notion
  (`TauCeti.RiemannSurface.harmonicAt_iff_of_mem_maximalAtlas`).
* A function `u : X → ℝ` is *subharmonic on `s`* (`TauCeti.RiemannSurface.SubharmonicOn`) when
  in every chart `e` of the maximal atlas its representative `u ∘ e.symm` is a continuous
  subharmonic function (`TauCeti.SubharmonicOn`) on the part `e.target ∩ e.symm ⁻¹' s` of the
  chart lying over `s`. For open `s` it suffices to check the preferred charts at the points of
  `s` (`TauCeti.RiemannSurface.subharmonicOn_iff_forall_chartAt`).

On the model space `ℂ` both notions are the planar ones
(`TauCeti.RiemannSurface.harmonicAt_iff_harmonicAt`,
`TauCeti.RiemannSurface.subharmonicOn_iff_subharmonicOn`).

## Main declarations

* `TauCeti.RiemannSurface.HarmonicAt`, `TauCeti.RiemannSurface.HarmonicOnNhd`: harmonic functions
  on a Riemann surface.
* `TauCeti.RiemannSurface.harmonicAt_iff_of_mem_maximalAtlas`: chart independence of
  harmonicity.
* `TauCeti.RiemannSurface.HarmonicOnNhd.comp_symm`: a harmonic function read in a chart is
  harmonic.
* `TauCeti.RiemannSurface.HarmonicAt.eventually`, `TauCeti.RiemannSurface.HarmonicAt.continuousAt`
  and `TauCeti.RiemannSurface.harmonicAt_congr_nhds`: harmonicity is an open condition, implies
  continuity, and depends only on the germ.
* `TauCeti.RiemannSurface.harmonicAt_const`, `TauCeti.RiemannSurface.HarmonicAt.add`, `.neg`,
  `.sub` and `.const_smul`: harmonic functions form a vector space.
* `TauCeti.RiemannSurface.SubharmonicOn`: continuous subharmonic functions on a Riemann surface.
* `TauCeti.RiemannSurface.subharmonicOn_iff_forall_chartAt`: on an open set, subharmonicity may
  be tested in the preferred charts.
* `TauCeti.RiemannSurface.SubharmonicOn.continuousOn`: subharmonic functions are continuous.
* `TauCeti.RiemannSurface.HarmonicOnNhd.subharmonicOn`: harmonic functions are subharmonic.
* `TauCeti.RiemannSurface.SubharmonicOn.sup`: the maximum of two subharmonic functions is
  subharmonic.

## References

* O. Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81, Springer, 1981,
  §22 (harmonic and subharmonic functions on Riemann surfaces, defined in charts).
* L. V. Ahlfors, L. Sario, *Riemann Surfaces*, Princeton University Press, 1960, Chapter II,
  §§1–3.
-/

public section

open Filter IsManifold Set Topology

open scoped ContDiff Manifold

namespace TauCeti.RiemannSurface

variable {X F : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {f g : X → F} {u v : X → ℝ} {x : X} {s t : Set X}
  {e e' : OpenPartialHomeomorph X ℂ}

/-! ### Harmonic functions -/

/-- A function `f : X → F` on a Riemann surface is **harmonic at `x`** if its representative
`f ∘ (chartAt ℂ x).symm` in the preferred chart at `x` is harmonic at `chartAt ℂ x x`. Any chart
of the maximal atlas at `x` gives the same notion
(`TauCeti.RiemannSurface.harmonicAt_iff_of_mem_maximalAtlas`). -/
def HarmonicAt (f : X → F) (x : X) : Prop :=
  InnerProductSpace.HarmonicAt (f ∘ (chartAt ℂ x).symm) (chartAt ℂ x x)

theorem harmonicAt_def :
    HarmonicAt f x ↔ InnerProductSpace.HarmonicAt (f ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) :=
  Iff.rfl

/-- A function on a Riemann surface is **harmonic on a neighbourhood of `s`** if it is harmonic at
every point of `s`. -/
def HarmonicOnNhd (f : X → F) (s : Set X) : Prop :=
  ∀ x ∈ s, HarmonicAt f x

theorem harmonicOnNhd_def : HarmonicOnNhd f s ↔ ∀ x ∈ s, HarmonicAt f x :=
  Iff.rfl

theorem HarmonicOnNhd.mono (hf : HarmonicOnNhd f s) (hts : t ⊆ s) : HarmonicOnNhd f t :=
  fun x hx ↦ hf x (hts hx)

@[simp]
theorem harmonicAt_const (c : F) (x : X) : HarmonicAt (fun _ ↦ c) x :=
  InnerProductSpace.harmonicAt_const c

theorem HarmonicAt.add (hf : HarmonicAt f x) (hg : HarmonicAt g x) : HarmonicAt (f + g) x :=
  InnerProductSpace.HarmonicAt.add hf hg

theorem HarmonicAt.neg (hf : HarmonicAt f x) : HarmonicAt (-f) x :=
  InnerProductSpace.HarmonicAt.neg hf

theorem HarmonicAt.sub (hf : HarmonicAt f x) (hg : HarmonicAt g x) : HarmonicAt (f - g) x :=
  InnerProductSpace.HarmonicAt.sub hf hg

theorem HarmonicAt.const_smul (hf : HarmonicAt f x) (c : ℝ) : HarmonicAt (c • f) x :=
  InnerProductSpace.HarmonicAt.const_smul hf

/-- On the model space `ℂ`, harmonicity is the planar notion. -/
theorem harmonicAt_iff_harmonicAt {f : ℂ → F} {z : ℂ} :
    HarmonicAt f z ↔ InnerProductSpace.HarmonicAt f z :=
  Iff.rfl

/-- Harmonicity of the representative in one chart at `x` passes to any other chart at `x`, since
the transition map is holomorphic. -/
private theorem harmonicAt_comp_symm_of_mem_maximalAtlas (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X)
    (he' : e' ∈ maximalAtlas 𝓘(ℂ) 1 X) (hx : x ∈ e.source) (hx' : x ∈ e'.source)
    (h : InnerProductSpace.HarmonicAt (f ∘ e.symm) (e x)) :
    InnerProductSpace.HarmonicAt (f ∘ e'.symm) (e' x) := by
  have heq : f ∘ e'.symm =ᶠ[𝓝 (e' x)] (f ∘ e.symm) ∘ (e ∘ e'.symm) := by
    filter_upwards [(e'.tendsto_symm hx').eventually (e.open_source.mem_nhds hx)] with z hz
    simp [e.left_inv hz]
  rw [InnerProductSpace.harmonicAt_congr_nhds heq]
  refine InnerProductSpace.HarmonicAt.comp_analyticAt ?_ (analyticAt_symm_trans he' he hx' hx)
  simpa [e'.left_inv hx'] using h

/-- A harmonic function is continuous. -/
theorem HarmonicAt.continuousAt (hf : HarmonicAt f x) : ContinuousAt f x := by
  have hc : ContinuousAt ((f ∘ (chartAt ℂ x).symm) ∘ chartAt ℂ x) x :=
    (harmonicAt_def.1 hf).1.continuousAt.comp ((chartAt ℂ x).continuousAt (mem_chart_source ℂ x))
  refine hc.congr ?_
  filter_upwards [chart_source_mem_nhds ℂ x] with y hy
  simp [(chartAt ℂ x).left_inv hy]

/-- Harmonicity at `x` depends only on the germ at `x`. -/
theorem harmonicAt_congr_nhds (h : f =ᶠ[𝓝 x] g) : HarmonicAt f x ↔ HarmonicAt g x :=
  InnerProductSpace.harmonicAt_congr_nhds
    (h.comp_tendsto ((chartAt ℂ x).tendsto_symm (mem_chart_source ℂ x)))

section IsManifold

variable [IsManifold 𝓘(ℂ) 1 X]

/-- **Chart independence of harmonicity.** A function is harmonic at `x` exactly when its
representative in any chart of the maximal atlas at `x` is harmonic at the image of `x`. -/
theorem harmonicAt_iff_of_mem_maximalAtlas (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) (hx : x ∈ e.source) :
    HarmonicAt f x ↔ InnerProductSpace.HarmonicAt (f ∘ e.symm) (e x) :=
  ⟨harmonicAt_comp_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas x) he (mem_chart_source ℂ x)
    hx,
    harmonicAt_comp_symm_of_mem_maximalAtlas he (chart_mem_maximalAtlas x) hx
      (mem_chart_source ℂ x)⟩

/-- A function harmonic on `s`, read in a chart of the maximal atlas, is harmonic on the part of
the chart's target lying over `s`. -/
theorem HarmonicOnNhd.comp_symm (hf : HarmonicOnNhd f s) (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) :
    InnerProductSpace.HarmonicOnNhd (f ∘ e.symm) (e.target ∩ e.symm ⁻¹' s) := by
  intro z hz
  have h := (harmonicAt_iff_of_mem_maximalAtlas he (e.map_target hz.1)).1 (hf _ hz.2)
  rwa [e.right_inv hz.1] at h

/-- Harmonicity is an open condition. -/
theorem HarmonicAt.eventually (hf : HarmonicAt f x) : ∀ᶠ y in 𝓝 x, HarmonicAt f y := by
  filter_upwards [(chartAt ℂ x).continuousAt (mem_chart_source ℂ x) |>.eventually
    (harmonicAt_def.1 hf).eventually, chart_source_mem_nhds ℂ x] with y hy hyx
  exact (harmonicAt_iff_of_mem_maximalAtlas (chart_mem_maximalAtlas x) hyx).2 hy

end IsManifold

/-! ### Subharmonic functions -/

/-- A function `u : X → ℝ` on a Riemann surface is **subharmonic on `s`** if, for every chart `e`
of the maximal atlas, its representative `u ∘ e.symm` is a continuous subharmonic function
(`TauCeti.SubharmonicOn`) on the part `e.target ∩ e.symm ⁻¹' s` of the chart's target lying over
`s`. For open `s` it suffices to check the preferred charts
(`TauCeti.RiemannSurface.subharmonicOn_iff_forall_chartAt`). -/
def SubharmonicOn (u : X → ℝ) (s : Set X) : Prop :=
  ∀ e ∈ maximalAtlas 𝓘(ℂ) 1 X, TauCeti.SubharmonicOn (u ∘ e.symm) (e.target ∩ e.symm ⁻¹' s)

theorem subharmonicOn_def : SubharmonicOn u s ↔
    ∀ e ∈ maximalAtlas 𝓘(ℂ) 1 X, TauCeti.SubharmonicOn (u ∘ e.symm) (e.target ∩ e.symm ⁻¹' s) :=
  Iff.rfl

/-- A function subharmonic on `s` is subharmonic in each chart of the maximal atlas. -/
theorem SubharmonicOn.comp_symm (hu : SubharmonicOn u s) (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) :
    TauCeti.SubharmonicOn (u ∘ e.symm) (e.target ∩ e.symm ⁻¹' s) :=
  hu e he

theorem SubharmonicOn.mono (hu : SubharmonicOn u s) (hts : t ⊆ s) : SubharmonicOn u t :=
  fun e he ↦ (hu e he).mono (inter_subset_inter_right _ (preimage_mono hts))

/-- The maximum of two subharmonic functions on an open set is subharmonic. -/
theorem SubharmonicOn.sup (hu : SubharmonicOn u s) (hv : SubharmonicOn v s) (hs : IsOpen s) :
    SubharmonicOn (u ⊔ v) s :=
  fun e he ↦ (hu e he).sup (hv e he) (e.isOpen_inter_preimage_symm hs)

/-- Subharmonicity of the representative in one chart passes to any other chart, on the part of
its target lying over the source of the first chart. -/
private theorem subharmonicOn_comp_symm_of_mem_maximalAtlas (hs : IsOpen s)
    (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) (he' : e' ∈ maximalAtlas 𝓘(ℂ) 1 X)
    (hu : TauCeti.SubharmonicOn (u ∘ e.symm) (e.target ∩ e.symm ⁻¹' s)) :
    TauCeti.SubharmonicOn (u ∘ e'.symm) (e'.target ∩ e'.symm ⁻¹' (e.source ∩ s)) := by
  -- The change of coordinates from `e'` to `e`, with holomorphic inverse.
  set T := e'.symm ≫ₕ e
  have hT : AnalyticOnNhd ℂ T.symm T.target := by
    rw [← T.symm_source, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
      OpenPartialHomeomorph.symm_symm, OpenPartialHomeomorph.coe_trans]
    exact (differentiableOn_symm_trans he he').analyticOnNhd (e.symm ≫ₕ e').open_source
  have hT' := hu.comp_openPartialHomeomorph (e.isOpen_inter_preimage_symm hs) T hT
  have hset : T.source ∩ T ⁻¹' (e.target ∩ e.symm ⁻¹' s) =
      e'.target ∩ e'.symm ⁻¹' (e.source ∩ s) := by
    ext z
    simp only [T, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      OpenPartialHomeomorph.coe_trans, mem_inter_iff, mem_preimage, Function.comp_apply]
    constructor
    · rintro ⟨⟨hz, hze⟩, -, hzs⟩
      exact ⟨hz, hze, by rwa [e.left_inv hze] at hzs⟩
    · rintro ⟨hz, hze, hzs⟩
      exact ⟨⟨hz, hze⟩, e.map_source hze, by rwa [e.left_inv hze]⟩
  rw [hset] at hT'
  refine hT'.congr (e'.isOpen_inter_preimage_symm (e.open_source.inter hs)) fun z hz ↦ ?_
  simp [T, e.left_inv hz.2.1]

section IsManifold

variable [IsManifold 𝓘(ℂ) 1 X]

/-- A function harmonic on `s` is subharmonic on `s`. -/
theorem HarmonicOnNhd.subharmonicOn (hu : HarmonicOnNhd u s) : SubharmonicOn u s :=
  fun _ he ↦ (hu.comp_symm he).subharmonicOn

/-- **Subharmonicity in the preferred charts.** On an open set, a function is subharmonic exactly
when its representative in the preferred chart at each point of the set is subharmonic on the part
of the chart's target lying over the set. -/
theorem subharmonicOn_iff_forall_chartAt (hs : IsOpen s) :
    SubharmonicOn u s ↔ ∀ x ∈ s, TauCeti.SubharmonicOn (u ∘ (chartAt ℂ x).symm)
      ((chartAt ℂ x).target ∩ (chartAt ℂ x).symm ⁻¹' s) := by
  refine ⟨fun hu x _ ↦ hu _ (chart_mem_maximalAtlas x), fun h e he ↦ ?_⟩
  refine subharmonicOn_of_locally_subharmonicOn fun z hz ↦ ?_
  set c := chartAt ℂ (e.symm z)
  refine ⟨e.target ∩ e.symm ⁻¹' c.source, e.isOpen_inter_preimage_symm c.open_source,
    ⟨hz.1, mem_chart_source ℂ _⟩, ?_⟩
  refine (subharmonicOn_comp_symm_of_mem_maximalAtlas hs (chart_mem_maximalAtlas _) he
    (h _ hz.2)).mono ?_
  rintro w ⟨⟨hw, hws⟩, -, hwc⟩
  exact ⟨hw, hwc, hws⟩

/-- A subharmonic function is continuous on its set of definition. -/
theorem SubharmonicOn.continuousOn (hu : SubharmonicOn u s) : ContinuousOn u s := by
  intro x hx
  set c := chartAt ℂ x
  have hxc : x ∈ c.source := mem_chart_source ℂ x
  have hcx : c x ∈ c.target ∩ c.symm ⁻¹' s := ⟨c.map_source hxc, by simpa [c.left_inv hxc] using hx⟩
  have hc : ContinuousWithinAt ((u ∘ c.symm) ∘ c) (s ∩ c.source) x :=
    ((hu c (chart_mem_maximalAtlas x)).continuousOn _ hcx).comp
      (c.continuousAt hxc).continuousWithinAt
      fun y hy ↦ ⟨c.map_source hy.2, by simpa [c.left_inv hy.2] using hy.1⟩
  refine (continuousWithinAt_inter (chart_source_mem_nhds ℂ x)).1 (hc.congr (fun y hy ↦ ?_) ?_)
  · simp [c.left_inv hy.2]
  · simp [c.left_inv hxc]

/-- On the model space `ℂ`, subharmonicity on an open set is the planar notion. -/
theorem subharmonicOn_iff_subharmonicOn {u : ℂ → ℝ} {s : Set ℂ} (hs : IsOpen s) :
    SubharmonicOn u s ↔ TauCeti.SubharmonicOn u s := by
  rw [subharmonicOn_iff_forall_chartAt hs]
  simp only [chartAt_self_eq, OpenPartialHomeomorph.refl_symm, mfld_simps]
  exact ⟨fun h ↦ subharmonicOn_of_locally_subharmonicOn fun x hx ↦
    ⟨s, hs, hx, (h x hx).mono inter_subset_left⟩, fun h _ _ ↦ h⟩

end IsManifold

end TauCeti.RiemannSurface
