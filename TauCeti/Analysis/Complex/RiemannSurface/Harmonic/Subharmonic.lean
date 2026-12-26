/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Harmonic.Basic
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic
import TauCeti.Analysis.InnerProductSpace.Harmonic.MinimumPrinciple
import TauCeti.Analysis.Complex.Harmonic.Subharmonic
import TauCeti.Topology.Connected.Basic
import TauCeti.Topology.OpenPartialHomeomorph.Composition

/-!
# Subharmonic functions on Riemann surfaces

A real function `u : X → ℝ` on a Riemann surface `X` is **subharmonic at `x`** if, in the
preferred chart `c = chartAt ℂ x`, its representative `u ∘ c.symm` is subharmonic (in the sense of
`TauCeti.SubharmonicOn`) on some open coordinate ball `ball (c x) r` inside the chart target.
Being subharmonic on a set `U` means being subharmonic at every point of `U`; this is a
neighbourhood condition, so it is denoted `SubharmonicOnNhd`.

The definition is independent of the chosen holomorphic chart: a chart transition is a
biholomorphism, and `TauCeti.SubharmonicOn.comp_analyticOnNhd_of_injOn` shows that
subharmonicity is invariant under a holomorphic change of variables. Thus a function is
subharmonic at `x` exactly when its representative in any chart of the holomorphic maximal atlas
at `x` is subharmonic on some coordinate ball around the coordinate of `x`.

## Main declarations

* `TauCeti.RiemannSurface.SubharmonicAt`: a real function on a Riemann surface is subharmonic at
  a point.
* `TauCeti.RiemannSurface.SubharmonicOnNhd`: it is subharmonic at every point of a set.
* `TauCeti.RiemannSurface.subharmonicAt_iff_of_mem_maximalAtlas` and
  `TauCeti.RiemannSurface.subharmonicOnNhd_iff_of_mem_maximalAtlas`: chart independence.
* `TauCeti.RiemannSurface.subharmonicOnNhd_iff_subharmonicOn`: on the model space `ℂ`, surface
  subharmonicity on an open set is planar subharmonicity.
* `TauCeti.RiemannSurface.subharmonicAt_iff_exists_subharmonicOn_ball`: on the model space `ℂ`,
  subharmonicity at a point `z` is subharmonicity on some ball about `z`.
* `TauCeti.RiemannSurface.HarmonicOnNhd.subharmonicOnNhd`: harmonic functions are subharmonic.
* `TauCeti.RiemannSurface.SubharmonicOnNhd.continuousOn` and the closure properties
  `SubharmonicAt.sup`, `SubharmonicAt.const_smul`, `SubharmonicAt.sub_harmonicAt`, and their
  set forms: subharmonic functions are continuous, and maxima, nonnegative multiples and
  differences with harmonic functions are subharmonic.
* `TauCeti.RiemannSurface.subharmonicAt_congr_nhds`: subharmonicity at a point depends only on the
  germ of the function.
* `TauCeti.RiemannSurface.SubharmonicAt.eventually_eq_of_isLocalMax` and
  `TauCeti.RiemannSurface.SubharmonicOnNhd.eqOn_const_of_isMaxOn`: local constancy at a maximum
  and the strong maximum principle.
* `TauCeti.RiemannSurface.SubharmonicOnNhd.le_of_le_frontier`: the comparison principle on a
  preconnected Riemann surface.

## References

* L. C. Evans, *Partial Differential Equations*, Section 2.2.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Section 2.8.
-/

public section

noncomputable section

open Filter Function IsManifold MeasureTheory Metric Set Topology

open scoped ContDiff Manifold

namespace TauCeti.RiemannSurface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {u : X → ℝ} {U : Set X} {x : X}

/-! ### Definitions -/

/-- A real function `u` on a Riemann surface is **subharmonic at `x`** if its representative in
the preferred chart at `x` is subharmonic on some open coordinate ball around the coordinate of
`x` inside the chart target. Any chart of the holomorphic maximal atlas at `x` gives the same
notion (`TauCeti.RiemannSurface.subharmonicAt_iff_of_mem_maximalAtlas`). -/
def SubharmonicAt (u : X → ℝ) (x : X) : Prop :=
  ∃ r > 0, Metric.ball (chartAt ℂ x x) r ⊆ (chartAt ℂ x).target ∧
    TauCeti.SubharmonicOn (u ∘ (chartAt ℂ x).symm) (Metric.ball (chartAt ℂ x x) r)

/-- The defining property of `TauCeti.RiemannSurface.SubharmonicAt` in the preferred chart. -/
theorem subharmonicAt_def (u : X → ℝ) (x : X) :
    SubharmonicAt u x ↔ ∃ r > 0, Metric.ball (chartAt ℂ x x) r ⊆ (chartAt ℂ x).target ∧
      TauCeti.SubharmonicOn (u ∘ (chartAt ℂ x).symm) (Metric.ball (chartAt ℂ x x) r) :=
  Iff.rfl

/-- A real function `u` on a Riemann surface is **subharmonic on a set `U`** if it is
subharmonic at every point of `U`. -/
def SubharmonicOnNhd (u : X → ℝ) (U : Set X) : Prop :=
  ∀ x ∈ U, SubharmonicAt u x

/-- The defining property of `TauCeti.RiemannSurface.SubharmonicOnNhd`. -/
theorem subharmonicOnNhd_def (u : X → ℝ) (U : Set X) :
    SubharmonicOnNhd u U ↔ ∀ x ∈ U, SubharmonicAt u x :=
  Iff.rfl

/-! ### Chart independence -/

omit [ChartedSpace ℂ X] in
/-- The transition between two charts of the maximal atlas carries subharmonicity of a coordinate
representative from one chart to the other. -/
private theorem subharmonicOn_ball_of_chart
    {e₁ e₂ : OpenPartialHomeomorph X ℂ}
    (hG : e₂.symm ≫ₕ e₁ ∈ contDiffGroupoid 1 𝓘(ℂ))
    (hx₁ : x ∈ e₁.source) (hx₂ : x ∈ e₂.source) {r : ℝ} (hr : 0 < r)
    (hu : TauCeti.SubharmonicOn (u ∘ e₁.symm) (Metric.ball (e₁ x) r)) :
    ∃ r' > 0, Metric.ball (e₂ x) r' ⊆ e₂.target ∧
      TauCeti.SubharmonicOn (u ∘ e₂.symm) (Metric.ball (e₂ x) r') := by
  -- The chart transition `e₂.symm ≫ₕ e₁` is holomorphic and injective on its source.
  let τ : OpenPartialHomeomorph ℂ ℂ := e₂.symm ≫ₕ e₁
  have hxτ : e₂ x ∈ τ.source := e₂.toPartialEquiv.mem_symm_trans_source hx₂ hx₁
  have hx_mem : e₂ x ∈ τ.source ∩ τ ⁻¹' Metric.ball (e₁ x) r := by
    refine ⟨hxτ, ?_⟩
    have hτx : τ (e₂ x) = e₁ x := by
      simp only [τ, OpenPartialHomeomorph.coe_trans, Function.comp_apply, e₂.left_inv hx₂]
    simpa only [mem_preimage, hτx] using Metric.mem_ball_self (x := e₁ x) hr
  have hopen : IsOpen (τ.source ∩ τ ⁻¹' Metric.ball (e₁ x) r) :=
    τ.isOpen_inter_preimage Metric.isOpen_ball
  obtain ⟨r', hr', hball_sub⟩ := Metric.isOpen_iff.1 hopen (e₂ x) hx_mem
  have hmem : ∀ z ∈ Metric.ball (e₂ x) r', z ∈ e₂.target ∧ e₂.symm z ∈ e₁.source := by
    intro z hz
    have hzτ : z ∈ τ.source := (hball_sub hz).1
    exact OpenPartialHomeomorph.mem_target_and_mem_source_of_mem_symm_trans_source hzτ
  have htarget' : Metric.ball (e₂ x) r' ⊆ e₂.target := fun z hz => (hmem z hz).1
  have hm_ana' : AnalyticOnNhd ℂ (e₁ ∘ e₂.symm) (Metric.ball (e₂ x) r') :=
    (analyticOnNhd_comp_symm_of_mem_contDiffGroupoid hG).mono fun z hz => (hball_sub hz).1
  have hmaps : MapsTo (e₁ ∘ e₂.symm) (Metric.ball (e₂ x) r') (Metric.ball (e₁ x) r) :=
    fun z hz => by
      simpa only [τ, OpenPartialHomeomorph.coe_trans, mem_preimage] using (hball_sub hz).2
  have hinj : InjOn (e₁ ∘ e₂.symm) (Metric.ball (e₂ x) r') := by
    have h := τ.injOn.mono fun z hz => (hball_sub hz).1
    simpa only [τ, OpenPartialHomeomorph.coe_trans] using h
  have hcomp : TauCeti.SubharmonicOn ((u ∘ e₁.symm) ∘ (e₁ ∘ e₂.symm))
      (Metric.ball (e₂ x) r') :=
    TauCeti.SubharmonicOn.comp_analyticOnNhd_of_injOn isOpen_ball hu hm_ana' hinj hmaps
  have hcongr : TauCeti.SubharmonicOn (u ∘ e₂.symm) (Metric.ball (e₂ x) r') := by
    refine hcomp.congr isOpen_ball fun z hz => ?_
    simp only [Function.comp_apply]
    rw [e₁.left_inv (hmem z hz).2]
  exact ⟨r', hr', htarget', hcongr⟩

/-- **Chart independence of subharmonicity at a point.** A function is subharmonic at `x`
exactly when its representative in some (equivalently, any) chart of the holomorphic maximal
atlas at `x` is subharmonic on some coordinate ball around the coordinate of `x`. -/
theorem subharmonicAt_iff_of_mem_maximalAtlas
    {e : OpenPartialHomeomorph X ℂ} (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) (hx : x ∈ e.source) :
    SubharmonicAt u x ↔ ∃ r > 0, Metric.ball (e x) r ⊆ e.target ∧
      TauCeti.SubharmonicOn (u ∘ e.symm) (Metric.ball (e x) r) := by
  have hcx : x ∈ (chartAt ℂ x).source := mem_chart_source ℂ x
  constructor
  · rintro ⟨r, hr, _, hu⟩
    exact subharmonicOn_ball_of_chart (e₁ := chartAt ℂ x) (e₂ := e)
      ((he _ (chart_mem_atlas ℂ x)).1) hcx hx hr hu
  · rintro ⟨r, hr, _, hu⟩
    exact subharmonicOn_ball_of_chart (e₁ := e) (e₂ := chartAt ℂ x)
      ((he _ (chart_mem_atlas ℂ x)).2) hx hcx hr hu

/-- **Chart independence of subharmonicity on a set.** On an open subset of the source of a chart
of the holomorphic maximal atlas, a function is subharmonic at every point of the set exactly when
its representative in that chart is subharmonic on the image set. -/
theorem subharmonicOnNhd_iff_of_mem_maximalAtlas
    {e : OpenPartialHomeomorph X ℂ} (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) (hU : IsOpen U)
    (hUe : U ⊆ e.source) :
    SubharmonicOnNhd u U ↔ TauCeti.SubharmonicOn (u ∘ e.symm) (e '' U) := by
  have hUimage : IsOpen (e '' U) := e.isOpen_image_of_subset_source hU hUe
  constructor
  · intro hu
    refine TauCeti.subharmonicOn_of_locally_subharmonicOn fun y hy => ?_
    obtain ⟨z, hzU, rfl⟩ := hy
    have hz : SubharmonicAt u z := (subharmonicOnNhd_def u U).1 hu z hzU
    obtain ⟨r, hr, _, hsub⟩ := (subharmonicAt_iff_of_mem_maximalAtlas he (hUe hzU)).1 hz
    refine ⟨Metric.ball (e z) r, isOpen_ball, mem_ball_self hr, ?_⟩
    exact hsub.mono inter_subset_right
  · intro hu x hx
    have hxU : x ∈ U := hx
    have hx_image : e x ∈ e '' U := ⟨x, hxU, rfl⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hUimage (e x) hx_image
    refine (subharmonicAt_iff_of_mem_maximalAtlas he (hUe hxU)).2
      ⟨r, hr, hball.trans (e.image_source_eq_target ▸ image_mono hUe), ?_⟩
    exact hu.mono hball

/-- **Chart independence of subharmonicity on a chart domain.** A function is subharmonic at every
point of the source of a chart of the holomorphic maximal atlas exactly when its representative
in that chart is subharmonic on the chart target. -/
theorem subharmonicOnNhd_iff_of_mem_maximalAtlas_source
    {e : OpenPartialHomeomorph X ℂ} (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) :
    SubharmonicOnNhd u e.source ↔ TauCeti.SubharmonicOn (u ∘ e.symm) e.target := by
  have h := subharmonicOnNhd_iff_of_mem_maximalAtlas (u := u) he e.open_source subset_rfl
  rwa [e.image_source_eq_target] at h

/-- On the model space `ℂ`, surface subharmonicity on an open set is planar subharmonicity. -/
@[simp]
theorem subharmonicOnNhd_iff_subharmonicOn {u : ℂ → ℝ} {U : Set ℂ} (hU : IsOpen U) :
    SubharmonicOnNhd u U ↔ TauCeti.SubharmonicOn u U := by
  have he : OpenPartialHomeomorph.refl ℂ ∈ maximalAtlas 𝓘(ℂ) 1 ℂ :=
    StructureGroupoid.id_mem_maximalAtlas (contDiffGroupoid 1 𝓘(ℂ))
  simpa using (subharmonicOnNhd_iff_of_mem_maximalAtlas (u := u)
    (e := OpenPartialHomeomorph.refl ℂ) he hU (by simp))

/-- On the model space `ℂ`, subharmonicity at a point `z` is subharmonicity on some open ball
about `z`. -/
@[simp]
theorem subharmonicAt_iff_exists_subharmonicOn_ball {u : ℂ → ℝ} {z : ℂ} :
    SubharmonicAt u z ↔ ∃ r > 0, TauCeti.SubharmonicOn u (Metric.ball z r) := by
  have he : OpenPartialHomeomorph.refl ℂ ∈ maximalAtlas 𝓘(ℂ) 1 ℂ :=
    StructureGroupoid.id_mem_maximalAtlas (contDiffGroupoid 1 𝓘(ℂ))
  have h := subharmonicAt_iff_of_mem_maximalAtlas (u := u) (e := OpenPartialHomeomorph.refl ℂ)
    he (x := z) (by simp)
  simpa using h

/-! ### Elementary properties -/

/-- Subharmonicity on a set is monotone in the set. -/
@[gcongr]
theorem SubharmonicOnNhd.mono (hu : SubharmonicOnNhd u U) (hVU : V ⊆ U) : SubharmonicOnNhd u V :=
  fun x hx => hu x (hVU hx)

/-! ### Continuity and closure properties -/

/-- A harmonic function is subharmonic at every point where it is harmonic. -/
theorem HarmonicAt.subharmonicAt {u : X → ℝ} (hf : HarmonicAt u x) : SubharmonicAt u x := by
  obtain ⟨r, hr, hball, hharm⟩ := hf.exists_ball_harmonicOnNhd
  exact ⟨r, hr, hball, InnerProductSpace.HarmonicOnNhd.subharmonicOn hharm⟩

/-- Subharmonicity at a point is an open property. -/
theorem SubharmonicAt.eventually [IsManifold 𝓘(ℂ) 1 X] (hu : SubharmonicAt u x) :
    ∀ᶠ y in 𝓝 x, SubharmonicAt u y := by
  obtain ⟨r, hr, hball_target, hsub⟩ := hu
  set c := chartAt ℂ x
  have hcx : x ∈ c.source := mem_chart_source ℂ x
  have hc : c ∈ maximalAtlas 𝓘(ℂ) 1 X := chart_mem_maximalAtlas x
  have hround : ∀ᶠ y in 𝓝 x, c y ∈ Metric.ball (c x) r :=
    (c.continuousAt hcx).eventually (Metric.ball_mem_nhds (c x) hr)
  filter_upwards [c.open_source.mem_nhds hcx, hround] with y hy_src hy_ball
  obtain ⟨ρ, hρ, hρball⟩ := Metric.isOpen_iff.1 isOpen_ball (c y) hy_ball
  exact (subharmonicAt_iff_of_mem_maximalAtlas hc hy_src).2
    ⟨ρ, hρ, hρball.trans hball_target, hsub.mono hρball⟩

/-- The set of points where a function on a Riemann surface is subharmonic is open. -/
theorem isOpen_setOfPred_subharmonicAt [IsManifold 𝓘(ℂ) 1 X] (u : X → ℝ) :
    IsOpen {x : X | SubharmonicAt u x} :=
  isOpen_iff_mem_nhds.2 fun _ hx => hx.eventually

/-- A harmonic function on a Riemann surface is subharmonic. -/
theorem HarmonicOnNhd.subharmonicOnNhd (hf : HarmonicOnNhd u U) : SubharmonicOnNhd u U :=
  fun x hx => ((harmonicOnNhd_def u U).1 hf x hx).subharmonicAt

/-- A function subharmonic at `x` is continuous at `x`. -/
theorem SubharmonicAt.continuousAt (hf : SubharmonicAt u x) : ContinuousAt u x := by
  obtain ⟨r, hr, -, hu⟩ := hf
  have hgc : ContinuousAt (u ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) :=
    hu.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (mem_ball_self hr))
  exact ((chartAt ℂ x).symm.continuousAt_iff_continuousAt_comp_right
    (mem_chart_source ℂ x)).2 hgc

/-- A function subharmonic on a set is continuous on that set. -/
theorem SubharmonicOnNhd.continuousOn (hu : SubharmonicOnNhd u U) : ContinuousOn u U :=
  fun x hx => (hu x hx).continuousAt.continuousWithinAt

/-- A coordinate ball around `x` on which `u` is subharmonic, contained in any prescribed
neighbourhood of the coordinate of `x`. -/
private theorem SubharmonicAt.exists_ball_sub {u : X → ℝ} {x : X} (hu : SubharmonicAt u x)
    {s : Set ℂ} (hs : s ∈ 𝓝 (chartAt ℂ x x)) :
    ∃ r > 0, Metric.ball (chartAt ℂ x x) r ⊆ (chartAt ℂ x).target ∧
      Metric.ball (chartAt ℂ x x) r ⊆ s ∧
      TauCeti.SubharmonicOn (u ∘ (chartAt ℂ x).symm) (Metric.ball (chartAt ℂ x x) r) := by
  obtain ⟨r, hr, hball, hsub⟩ := hu
  obtain ⟨r', hr', hball_s⟩ := Metric.mem_nhds_iff.mp hs
  refine ⟨min r r', lt_min hr hr', ?_, ?_, ?_⟩
  · exact (Metric.ball_subset_ball (min_le_left _ _)).trans hball
  · exact (Metric.ball_subset_ball (min_le_right _ _)).trans hball_s
  · exact hsub.mono (Metric.ball_subset_ball (min_le_left _ _))

/-- The pointwise maximum of two functions subharmonic at `x` is subharmonic at `x`. -/
theorem SubharmonicAt.sup (hu : SubharmonicAt u x) (hv : SubharmonicAt v x) :
    SubharmonicAt (u ⊔ v) x := by
  obtain ⟨r₂, hr₂, _, hsub₂⟩ := hv
  obtain ⟨r, hr, hball, hball_s, hsub₁⟩ := hu.exists_ball_sub (Metric.ball_mem_nhds _ hr₂)
  refine ⟨r, hr, hball, ?_⟩
  refine (hsub₁.sup (hsub₂.mono hball_s) isOpen_ball).congr isOpen_ball fun z _ => ?_
  simp only [Function.comp_apply, Pi.sup_apply]

/-- The difference of a function subharmonic at `x` and a function harmonic at `x` is subharmonic
at `x`. -/
theorem SubharmonicAt.sub_harmonicAt (hu : SubharmonicAt u x) (hh : HarmonicAt h x) :
    SubharmonicAt (u - h) x := by
  obtain ⟨r₂, hr₂, _, hharm₂⟩ := hh.exists_ball_harmonicOnNhd
  obtain ⟨r, hr, hball, hball_s, hsub⟩ := hu.exists_ball_sub (Metric.ball_mem_nhds _ hr₂)
  refine ⟨r, hr, hball, ?_⟩
  refine (hsub.sub_harmonicOnNhd (hharm₂.mono hball_s) isOpen_ball).congr isOpen_ball
    fun z _ => ?_
  simp only [Function.comp_apply, Pi.sub_apply]

/-- The pointwise maximum of two subharmonic functions on a set is subharmonic. -/
theorem SubharmonicOnNhd.sup (hu : SubharmonicOnNhd u U) (hv : SubharmonicOnNhd v U) :
    SubharmonicOnNhd (u ⊔ v) U :=
  fun x hx => (hu x hx).sup (hv x hx)

/-- A nonnegative multiple of a function subharmonic at `x` is subharmonic at `x`. -/
theorem SubharmonicAt.const_smul (hu : SubharmonicAt u x) {c : ℝ} (hc : 0 ≤ c) :
    SubharmonicAt (c • u) x := by
  obtain ⟨r, hr, hball, hsub⟩ := hu
  refine ⟨r, hr, hball, ?_⟩
  refine (hsub.const_smul hc).congr isOpen_ball fun z _ => ?_
  simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul]

/-- A nonnegative multiple of a subharmonic function on a set is subharmonic. -/
theorem SubharmonicOnNhd.const_smul (hu : SubharmonicOnNhd u U) {c : ℝ} (hc : 0 ≤ c) :
    SubharmonicOnNhd (c • u) U :=
  fun x hx => (hu x hx).const_smul hc

/-- Subtracting a harmonic function from a function subharmonic on `U` gives a subharmonic
function on `U`. -/
theorem SubharmonicOnNhd.sub_harmonicOnNhd (hu : SubharmonicOnNhd u U) (hh : HarmonicOnNhd h U) :
    SubharmonicOnNhd (u - h) U :=
  fun x hx => (hu x hx).sub_harmonicAt ((harmonicOnNhd_def h U).1 hh x hx)

/-- Two functions equal near a point have the same subharmonicity at that point. -/
theorem SubharmonicAt.congr_of_eventuallyEq (hu : SubharmonicAt u x)
    (h : v =ᶠ[𝓝 x] u) : SubharmonicAt v x := by
  set c := chartAt ℂ x
  have hcx : x ∈ c.source := mem_chart_source ℂ x
  have hchart : (v ∘ c.symm) =ᶠ[𝓝 (c x)] (u ∘ c.symm) :=
    h.comp_tendsto (c.tendsto_symm hcx)
  obtain ⟨s, hs, heq⟩ := eventually_iff_exists_mem.1 hchart
  obtain ⟨r, hr, hball, hball_s, hsub⟩ := hu.exists_ball_sub hs
  exact ⟨r, hr, hball, hsub.congr isOpen_ball fun y hy => heq y (hball_s hy)⟩

/-- On an open set, a function equal to a subharmonic function is subharmonic. -/
theorem SubharmonicOnNhd.congr (hu : SubharmonicOnNhd u U) (hU : IsOpen U) (h : EqOn v u U) :
    SubharmonicOnNhd v U :=
  fun x hx => (hu x hx).congr_of_eventuallyEq
    (Filter.eventually_of_mem (hU.mem_nhds hx) fun _ hy => h hy)

/-- Two functions equal near a point have the same subharmonicity at that point. -/
theorem subharmonicAt_congr_nhds (h : u =ᶠ[𝓝 x] v) :
    SubharmonicAt u x ↔ SubharmonicAt v x :=
  ⟨fun hu => hu.congr_of_eventuallyEq h.symm, fun hv => hv.congr_of_eventuallyEq h⟩

/-! ### Local constancy at a maximum and the strong maximum principle -/

/-- **Local constancy at a maximum for surface subharmonic functions.** A function subharmonic at
`x` on a Riemann surface that attains a local maximum at `x` is constant on a neighbourhood of
`x`. -/
theorem SubharmonicAt.eventually_eq_of_isLocalMax {u : X → ℝ} {x : X} (hu : SubharmonicAt u x)
    (hmax : IsLocalMax u x) : ∀ᶠ y in 𝓝 x, u y = u x := by
  obtain ⟨r, hr, -, hsub⟩ := hu
  have hcx : x ∈ (chartAt ℂ x).source := mem_chart_source ℂ x
  have hlocal_max : IsLocalMax (u ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) :=
    IsLocalMax.comp_continuous (((chartAt ℂ x).left_inv hcx).symm ▸ hmax)
      ((chartAt ℂ x).continuousAt_symm (mem_chart_target ℂ x))
  obtain ⟨s, hs, -, hconst⟩ :=
    TauCeti.SubharmonicOn.exists_ball_eqOn_const_of_isLocalMax
      (u := u ∘ (chartAt ℂ x).symm) (V := Metric.ball (chartAt ℂ x x) r)
      (Metric.ball_mem_nhds _ hr) hsub hlocal_max
  have hconst' : ∀ᶠ y in 𝓝 (chartAt ℂ x x), u ((chartAt ℂ x).symm y) = u x := by
    filter_upwards [Metric.ball_mem_nhds (chartAt ℂ x x) hs] with y hy
    simpa only [Function.comp_apply, (chartAt ℂ x).left_inv hcx] using hconst y hy
  exact ((chartAt ℂ x).eventually_nhds' (fun y => u y = u x) hcx).1 hconst'

/-- **Strong maximum principle for surface subharmonic functions.** A subharmonic function on a
preconnected open subset of a Riemann surface that attains its maximum at a point of the set is
constant on the set. -/
theorem SubharmonicOnNhd.eqOn_const_of_isMaxOn {U : Set X} {u : X → ℝ} (hU : IsOpen U)
    (hUc : IsPreconnected U) (hu : SubharmonicOnNhd u U) {x₀ : X} (hx₀ : x₀ ∈ U)
    (hmax : IsMaxOn u U x₀) : EqOn u (Function.const X (u x₀)) U := by
  have : T1Space X := ChartedSpace.t1Space ℂ X
  refine hUc.eqOn_const_of_eventually_eq hx₀ (fun x hx => (hu x hx).continuousAt) ?_
  intro y hy hyM
  have hmax_y : IsMaxOn u U y := fun z hz => by rw [hyM]; exact hmax hz
  have hev := (hu y hy).eventually_eq_of_isLocalMax (hmax_y.isLocalMax (hU.mem_nhds hy))
  exact Filter.mem_of_superset hev fun z hz => hz.trans hyM

/-- **Comparison principle for surface subharmonic functions.** Let `U` be a subset of a
preconnected Riemann surface with compact closure and nonempty frontier, let `u` be subharmonic on
`interior U` and `h` harmonic on `interior U`, both continuous on `closure U`. If `u ≤ h` on
`frontier U`, then `u ≤ h` on `closure U`. -/
theorem SubharmonicOnNhd.le_of_le_frontier {U : Set X} {u h : X → ℝ} [PreconnectedSpace X]
    (hK : IsCompact (closure U)) (hne : (frontier U).Nonempty)
    (hu : SubharmonicOnNhd u (interior U)) (huc : ContinuousOn u (closure U))
    (hh : HarmonicOnNhd h (interior U))
    (hhc : ContinuousOn h (closure U))
    (hle : ∀ x ∈ frontier U, u x ≤ h x) :
    ∀ x ∈ closure U, u x ≤ h x := by
  let w : X → ℝ := u - h
  have hw_sub : SubharmonicOnNhd w (interior U) := hu.sub_harmonicOnNhd hh
  have hw_cont : ContinuousOn w (closure U) := huc.sub hhc
  by_contra hnot
  push Not at hnot
  obtain ⟨x, hxcl, hxpos⟩ := hnot
  have hwx : 0 < w x := sub_pos.2 hxpos
  obtain ⟨z, hzcl, hzmax⟩ := hK.exists_isMaxOn ⟨x, hxcl⟩ hw_cont
  have hz_pos : 0 < w z := hwx.trans_le (hzmax hxcl)
  -- The set of points of `closure U` where `w` takes its maximum `w z`.
  let S : Set X := closure U ∩ w ⁻¹' {w z}
  have hSU : S ⊆ interior U := by
    rintro y ⟨hyc, hy⟩
    by_contra hyU
    have hyf : y ∈ frontier U := by
      rw [← closure_sdiff_interior]
      exact ⟨hyc, hyU⟩
    have hy_nonpos : w y ≤ 0 := by
      simp only [w, Pi.sub_apply]
      linarith [hle y hyf]
    have hy_eq : w y = w z := hy
    linarith
  have hS_closed : IsClosed S :=
    hw_cont.preimage_isClosed_of_isClosed isClosed_closure isClosed_singleton
  -- `S` is open by local constancy at the maximum points.
  have hS_open : IsOpen S := by
    refine isOpen_iff_mem_nhds.2 fun y hy => ?_
    have hmax : IsLocalMax w y := by
      filter_upwards [isOpen_interior.mem_nhds (hSU hy)] with x hx
      rw [hy.2]
      exact hzmax (interior_subset_closure hx)
    have hloc : ∀ᶠ x in 𝓝 y, w x = w z := by
      filter_upwards [(hw_sub y (hSU hy)).eventually_eq_of_isLocalMax hmax] with x hx
      rw [hx, hy.2]
    exact Filter.mem_of_superset (Filter.inter_mem (isOpen_interior.mem_nhds (hSU hy)) hloc)
      fun x hx => ⟨interior_subset_closure hx.1, hx.2⟩
  have hS : S = univ := IsClopen.eq_univ ⟨hS_closed, hS_open⟩ ⟨z, hzcl, rfl⟩
  -- A point of `frontier U` still lies in `S`, where `w z > 0`, contradicting `w ≤ 0` there.
  obtain ⟨p, hp⟩ := hne
  have hpS : p ∈ S := hS ▸ mem_univ p
  have hp_nonpos : w p ≤ 0 := by
    simp only [w, Pi.sub_apply]
    linarith [hle p hp]
  have hp_eq : w p = w z := hpS.2
  linarith

end TauCeti.RiemannSurface
