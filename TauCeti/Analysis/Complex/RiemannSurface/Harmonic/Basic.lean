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
function (`TauCeti.SubharmonicOn.comp_analyticOnNhd`). So both notions make sense on `X`,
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
  `s` (`TauCeti.RiemannSurface.subharmonicOn_iff_forall_chartAt`), or a single chart if `s` lies in
  its source (`TauCeti.RiemannSurface.subharmonicOn_iff_of_mem_maximalAtlas`).

On the model space `ℂ` harmonicity is the planar notion, and so is subharmonicity on open sets
(`TauCeti.RiemannSurface.harmonicAt_iff_harmonicAt`,
`TauCeti.RiemannSurface.harmonicOnNhd_iff_harmonicOnNhd`,
`TauCeti.RiemannSurface.subharmonicOn_iff_subharmonicOn`).

## Main declarations

* `TauCeti.RiemannSurface.HarmonicAt`, `TauCeti.RiemannSurface.HarmonicOnNhd`: harmonic functions
  on a Riemann surface.
* `TauCeti.RiemannSurface.harmonicAt_iff_of_mem_maximalAtlas`: chart independence of
  harmonicity.
* `TauCeti.RiemannSurface.HarmonicOnNhd.comp_symm`: a harmonic function read in a chart is
  harmonic.
* `TauCeti.RiemannSurface.harmonicOnNhd_iff_of_mem_maximalAtlas`: on a subset of the source of a
  chart, harmonicity may be tested in that chart.
* `TauCeti.RiemannSurface.HarmonicAt.eventually`, `TauCeti.RiemannSurface.HarmonicAt.continuousAt`
  and `TauCeti.RiemannSurface.harmonicAt_congr_nhds`: harmonicity is an open condition, implies
  continuity, and depends only on the germ.
* `TauCeti.RiemannSurface.harmonicAt_const`, `TauCeti.RiemannSurface.HarmonicAt.add`, `.neg`,
  `.sub` and `.const_smul`: harmonic functions form a vector space. The same operations are
  provided for `TauCeti.RiemannSurface.HarmonicOnNhd`.
* `TauCeti.RiemannSurface.SubharmonicOn`: continuous subharmonic functions on a Riemann surface.
* `TauCeti.RiemannSurface.subharmonicOn_iff_forall_chartAt`: on an open set, subharmonicity may
  be tested in the preferred charts.
* `TauCeti.RiemannSurface.subharmonicOn_iff_of_mem_maximalAtlas`: on an open subset of the source
  of a chart, subharmonicity may be tested in that chart.
* `TauCeti.RiemannSurface.subharmonicOn_of_locally_subharmonicOn`,
  `TauCeti.RiemannSurface.SubharmonicOn.congr`: subharmonicity is local, and on an open set it
  depends only on the values there.
* `TauCeti.RiemannSurface.SubharmonicOn.continuousOn`: subharmonic functions are continuous.
* `TauCeti.RiemannSurface.HarmonicOnNhd.subharmonicOn`: harmonic functions are subharmonic.
* `TauCeti.RiemannSurface.SubharmonicOn.sup`: the maximum of two subharmonic functions is
  subharmonic.
* `TauCeti.RiemannSurface.SubharmonicOn.const_smul`,
  `TauCeti.RiemannSurface.SubharmonicOn.sub_harmonicOnNhd`: nonnegative multiples of subharmonic
  functions, and differences of a subharmonic and a harmonic function, are subharmonic.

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

@[simp]
theorem harmonicOnNhd_const (c : F) (s : Set X) : HarmonicOnNhd (fun _ ↦ c) s :=
  fun x _ ↦ harmonicAt_const c x

theorem HarmonicOnNhd.add (hf : HarmonicOnNhd f s) (hg : HarmonicOnNhd g s) :
    HarmonicOnNhd (f + g) s :=
  fun x hx ↦ (hf x hx).add (hg x hx)

theorem HarmonicOnNhd.neg (hf : HarmonicOnNhd f s) : HarmonicOnNhd (-f) s :=
  fun x hx ↦ (hf x hx).neg

theorem HarmonicOnNhd.sub (hf : HarmonicOnNhd f s) (hg : HarmonicOnNhd g s) :
    HarmonicOnNhd (f - g) s :=
  fun x hx ↦ (hf x hx).sub (hg x hx)

theorem HarmonicOnNhd.const_smul (hf : HarmonicOnNhd f s) (c : ℝ) : HarmonicOnNhd (c • f) s :=
  fun x hx ↦ (hf x hx).const_smul c

/-- On the model space `ℂ`, harmonicity is the planar notion. -/
theorem harmonicAt_iff_harmonicAt {f : ℂ → F} {z : ℂ} :
    HarmonicAt f z ↔ InnerProductSpace.HarmonicAt f z := by
  simp only [harmonicAt_def, chartAt_self_eq, OpenPartialHomeomorph.refl_symm, mfld_simps]

/-- On the model space `ℂ`, harmonicity on a neighbourhood of a set is the planar notion. -/
theorem harmonicOnNhd_iff_harmonicOnNhd {f : ℂ → F} {s : Set ℂ} :
    HarmonicOnNhd f s ↔ InnerProductSpace.HarmonicOnNhd f s :=
  forall₂_congr fun _ _ ↦ harmonicAt_iff_harmonicAt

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
theorem HarmonicAt.continuousAt (hf : HarmonicAt f x) : ContinuousAt f x :=
  ((chartAt ℂ x).symm.continuousAt_iff_continuousAt_comp_right (mem_chart_source ℂ x)).2
    (harmonicAt_def.1 hf).1.continuousAt

/-- A function harmonic on a neighbourhood of `s` is continuous on `s`. -/
theorem HarmonicOnNhd.continuousOn (hf : HarmonicOnNhd f s) : ContinuousOn f s :=
  fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt

/-- Harmonicity at `x` depends only on the germ at `x`. -/
theorem harmonicAt_congr_nhds (h : f =ᶠ[𝓝 x] g) : HarmonicAt f x ↔ HarmonicAt g x :=
  InnerProductSpace.harmonicAt_congr_nhds
    (h.comp_tendsto ((chartAt ℂ x).tendsto_symm (mem_chart_source ℂ x)))

/-- On an open set, a function equal to a harmonic function is harmonic. -/
theorem HarmonicOnNhd.congr (hf : HarmonicOnNhd f s) (hs : IsOpen s) (h : EqOn g f s) :
    HarmonicOnNhd g s :=
  fun x hx ↦ (harmonicAt_congr_nhds (h.eventuallyEq_of_mem (hs.mem_nhds hx))).2 (hf x hx)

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

/-- **Harmonicity in one chart.** On a subset `s` of the source of a chart `e` of the maximal atlas,
a function is harmonic on a neighbourhood of `s` exactly when its representative in `e` is harmonic
on the part of the chart's target lying over `s`. -/
theorem harmonicOnNhd_iff_of_mem_maximalAtlas (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X)
    (hse : s ⊆ e.source) :
    HarmonicOnNhd f s ↔
      InnerProductSpace.HarmonicOnNhd (f ∘ e.symm) (e.target ∩ e.symm ⁻¹' s) := by
  refine ⟨fun hf ↦ hf.comp_symm he, fun hf x hx ↦ ?_⟩
  refine (harmonicAt_iff_of_mem_maximalAtlas he (hse hx)).2 (hf _ ⟨e.map_source (hse hx), ?_⟩)
  simpa [e.left_inv (hse hx)] using hx

/-- Harmonicity is an open condition. -/
theorem HarmonicAt.eventually (hf : HarmonicAt f x) : ∀ᶠ y in 𝓝 x, HarmonicAt f y := by
  filter_upwards [(chartAt ℂ x).continuousAt (mem_chart_source ℂ x) |>.eventually
    (harmonicAt_def.1 hf).eventually, chart_source_mem_nhds ℂ x] with y hy hyx
  exact (harmonicAt_iff_of_mem_maximalAtlas (chart_mem_maximalAtlas x) hyx).2 hy

/-- The set of points at which a function is harmonic is open. -/
theorem isOpen_setOfPred_harmonicAt (f : X → F) : IsOpen {x | HarmonicAt f x} :=
  isOpen_iff_mem_nhds.2 fun _ hx ↦ hx.eventually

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

/-- On an open set, a function equal to a subharmonic function is subharmonic. -/
theorem SubharmonicOn.congr (hu : SubharmonicOn u s) (hs : IsOpen s) (h : EqOn v u s) :
    SubharmonicOn v s :=
  fun e he ↦ (hu e he).congr (e.isOpen_inter_preimage_symm hs) fun _ hz ↦ h hz.2

/-- Subharmonicity is a local property: a function subharmonic on `s ∩ t` for an open
neighbourhood `t` of each point of `s` is subharmonic on `s`. -/
theorem subharmonicOn_of_locally_subharmonicOn
    (h : ∀ x ∈ s, ∃ t, IsOpen t ∧ x ∈ t ∧ SubharmonicOn u (s ∩ t)) : SubharmonicOn u s := by
  refine fun e he ↦ TauCeti.subharmonicOn_of_locally_subharmonicOn fun z hz ↦ ?_
  obtain ⟨t, ht, hzt, hu⟩ := h _ hz.2
  exact ⟨e.target ∩ e.symm ⁻¹' t, e.isOpen_inter_preimage_symm ht, ⟨hz.1, hzt⟩,
    (hu e he).mono fun w hw ↦ ⟨hw.1.1, hw.1.2, hw.2.2⟩⟩

/-- A nonnegative multiple of a subharmonic function is subharmonic. -/
theorem SubharmonicOn.const_smul (hu : SubharmonicOn u s) {c : ℝ} (hc : 0 ≤ c) :
    SubharmonicOn (c • u) s :=
  fun e he ↦ (hu e he).const_smul hc

/-- Subharmonicity of the representative in one chart passes to any other chart, on the part of
its target lying over the source of the first chart. -/
private theorem subharmonicOn_comp_symm_of_mem_maximalAtlas (hs : IsOpen s)
    (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) (he' : e' ∈ maximalAtlas 𝓘(ℂ) 1 X)
    (hu : TauCeti.SubharmonicOn (u ∘ e.symm) (e.target ∩ e.symm ⁻¹' s)) :
    TauCeti.SubharmonicOn (u ∘ e'.symm) (e'.target ∩ e'.symm ⁻¹' (e.source ∩ s)) := by
  -- Pull back along the change of coordinates `e ∘ e'.symm`, which is holomorphic.
  have h := hu.comp_analyticOnNhd (m := e ∘ e'.symm) (V := e'.target ∩ e'.symm ⁻¹' (e.source ∩ s))
    (e.isOpen_inter_preimage_symm hs)
    (fun z hz ↦ by
      simpa only [e'.right_inv hz.1] using
        analyticAt_symm_trans he' he (e'.map_target hz.1) hz.2.1)
    fun z hz ↦ ⟨e.map_source hz.2.1, by simpa [e.left_inv hz.2.1] using hz.2.2⟩
  refine h.congr (e'.isOpen_inter_preimage_symm (e.open_source.inter hs)) fun z hz ↦ ?_
  simp [e.left_inv hz.2.1]

/-- **Subharmonicity in one chart.** On an open subset `s` of the source of a chart `e` of the
maximal atlas, a function is subharmonic exactly when its representative in `e` is subharmonic on
the part of the chart's target lying over `s`. -/
theorem subharmonicOn_iff_of_mem_maximalAtlas (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) (hs : IsOpen s)
    (hse : s ⊆ e.source) :
    SubharmonicOn u s ↔ TauCeti.SubharmonicOn (u ∘ e.symm) (e.target ∩ e.symm ⁻¹' s) := by
  refine ⟨fun hu ↦ hu e he, fun hu e' he' ↦ ?_⟩
  simpa only [inter_eq_right.2 hse] using
    subharmonicOn_comp_symm_of_mem_maximalAtlas hs he he' hu

section IsManifold

variable [IsManifold 𝓘(ℂ) 1 X]

/-- A function harmonic on `s` is subharmonic on `s`. -/
theorem HarmonicOnNhd.subharmonicOn (hu : HarmonicOnNhd u s) : SubharmonicOn u s :=
  fun _ he ↦ (hu.comp_symm he).subharmonicOn

/-- Subtracting a harmonic function from a subharmonic function on an open set gives a subharmonic
function. -/
theorem SubharmonicOn.sub_harmonicOnNhd (hu : SubharmonicOn u s) (hv : HarmonicOnNhd v s)
    (hs : IsOpen s) : SubharmonicOn (u - v) s :=
  fun e he ↦ (hu e he).sub_harmonicOnNhd (hv.comp_symm he) (e.isOpen_inter_preimage_symm hs)

/-- **Subharmonicity in the preferred charts.** On an open set, a function is subharmonic exactly
when its representative in the preferred chart at each point of the set is subharmonic on the part
of the chart's target lying over the set. -/
theorem subharmonicOn_iff_forall_chartAt (hs : IsOpen s) :
    SubharmonicOn u s ↔ ∀ x ∈ s, TauCeti.SubharmonicOn (u ∘ (chartAt ℂ x).symm)
      ((chartAt ℂ x).target ∩ (chartAt ℂ x).symm ⁻¹' s) := by
  refine ⟨fun hu x _ ↦ hu _ (chart_mem_maximalAtlas x), fun h e he ↦ ?_⟩
  refine TauCeti.subharmonicOn_of_locally_subharmonicOn fun z hz ↦ ?_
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
  rw [c.symm.continuousWithinAt_iff_continuousWithinAt_comp_right hxc, c.symm_symm,
    ← continuousWithinAt_inter (c.open_target.mem_nhds (c.map_source hxc)), inter_comm]
  exact (hu c (chart_mem_maximalAtlas x)).continuousOn _
    ⟨c.map_source hxc, by simpa [c.left_inv hxc] using hx⟩

/-- On the model space `ℂ`, subharmonicity on an open set is the planar notion. -/
theorem subharmonicOn_iff_subharmonicOn {u : ℂ → ℝ} {s : Set ℂ} (hs : IsOpen s) :
    SubharmonicOn u s ↔ TauCeti.SubharmonicOn u s := by
  rw [subharmonicOn_iff_forall_chartAt hs]
  simp only [chartAt_self_eq, OpenPartialHomeomorph.refl_symm, mfld_simps]
  exact ⟨fun h ↦ TauCeti.subharmonicOn_of_locally_subharmonicOn fun x hx ↦
    ⟨s, hs, hx, (h x hx).mono inter_subset_left⟩, fun h _ _ ↦ h⟩

end IsManifold

end TauCeti.RiemannSurface
