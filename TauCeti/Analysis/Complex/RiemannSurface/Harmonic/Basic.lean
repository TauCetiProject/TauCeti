/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import TauCeti.Geometry.Manifold.Complex.Chart
import TauCeti.Analysis.Complex.Harmonic.Pullback
import TauCeti.Geometry.Manifold.ChartedSpace
import TauCeti.Topology.OpenPartialHomeomorph.Composition

/-!
# Harmonic functions on Riemann surfaces

Let `X` be a Riemann surface, a complex manifold modelled on `ℂ`, and let `f : X → F` be a
function with values in a real normed space `F`. Reading `f` in the preferred chart at `x` gives
the function `f ∘ (chartAt ℂ x).symm` of one complex variable. This file defines `f` to be
*harmonic at `x`* (`TauCeti.RiemannSurface.HarmonicAt`) when this representative is harmonic at
`chartAt ℂ x x` in the sense of Mathlib's `InnerProductSpace.HarmonicAt`, and *harmonic on a
neighbourhood of a set `U`* (`TauCeti.RiemannSurface.HarmonicOnNhd`) when it is harmonic at every
point of `U`.

Since the transition maps between charts of the holomorphic maximal atlas are holomorphic,
harmonicity may be checked in any chart of the maximal atlas at `x`
(`TauCeti.RiemannSurface.harmonicAt_iff_of_mem_maximalAtlas`): the coordinate-change law is the
planar pullback theorem `InnerProductSpace.HarmonicAt.comp_analyticAt`. Consequently, harmonicity
is preserved by pullback along a holomorphic map of Riemann surfaces
(`TauCeti.RiemannSurface.HarmonicAt.comp`), is an open property, depends only on the germ of the
function, and obeys the same elementary closure properties as its planar counterpart.

## Main declarations

* `TauCeti.RiemannSurface.HarmonicAt`: a function on a Riemann surface is harmonic at `x`.
* `TauCeti.RiemannSurface.HarmonicOnNhd`: it is harmonic at every point of a set.
* `TauCeti.RiemannSurface.harmonicAt_iff_of_mem_maximalAtlas` and
  `TauCeti.RiemannSurface.harmonicOnNhd_iff_of_mem_maximalAtlas`: chart independence.
* `TauCeti.RiemannSurface.harmonicOnNhd_comp_symm`: the chart representative of a harmonic
  function is planar harmonic on any set of the chart target mapped into its domain.
* `TauCeti.RiemannSurface.HarmonicAt.comp`: pullback along a holomorphic map of Riemann surfaces.
* `TauCeti.RiemannSurface.HarmonicAt.eventually` and
  `TauCeti.RiemannSurface.isOpen_setOfPred_harmonicAt`: harmonicity is an open property.
* `TauCeti.RiemannSurface.HarmonicAt.continuousAt` and
  `TauCeti.RiemannSurface.HarmonicOnNhd.continuousOn`: harmonic functions are continuous.
* `TauCeti.RiemannSurface.harmonicAt_congr_nhds` and
  `TauCeti.RiemannSurface.HarmonicAt.congr_of_eventuallyEq`: germ invariance.
* `TauCeti.RiemannSurface.HarmonicOnNhd.congr`: on open sets, harmonicity depends only on the
  values of the function.
* `TauCeti.RiemannSurface.harmonicAt_const`, `HarmonicAt.add`, `HarmonicAt.neg`,
  `HarmonicAt.const_smul`, `HarmonicAt.comp_CLM` and their `HarmonicOnNhd` forms: closure
  properties.
* `TauCeti.RiemannSurface.harmonicAt_iff_innerProductSpace_harmonicAt` and
  `TauCeti.RiemannSurface.harmonicOnNhd_iff_innerProductSpace_harmonicOnNhd`: on the model space
  `ℂ`, harmonicity in the sense of Riemann surfaces is Mathlib's
  `InnerProductSpace.HarmonicAt` / `InnerProductSpace.HarmonicOnNhd`.

## References

* Otto Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81, Springer, 1981,
  §1 (charts and local behaviour).
* L. V. Ahlfors, *Complex Analysis*, third edition, Chapter 4, Section 6.1 (conformal invariance
  of harmonicity).
-/

public noncomputable section

open Filter Function IsManifold Set Topology

open scoped ContDiff Manifold

namespace TauCeti.RiemannSurface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f g : X → F} {x : X} {U V : Set X} {c : ℝ}

/-! ### Definitions -/

/-- A function `f : X → F` on a Riemann surface `X` is **harmonic at `x`** if its representative
`f ∘ (chartAt ℂ x).symm` in the preferred chart at `x` is harmonic at `chartAt ℂ x x`. Any chart of
the holomorphic maximal atlas at `x` gives the same notion
(`TauCeti.RiemannSurface.harmonicAt_iff_of_mem_maximalAtlas`). -/
def HarmonicAt (f : X → F) (x : X) : Prop :=
  InnerProductSpace.HarmonicAt (f ∘ (chartAt ℂ x).symm) (chartAt ℂ x x)

/-- The defining property of `TauCeti.RiemannSurface.HarmonicAt` in the preferred chart. -/
theorem harmonicAt_def (f : X → F) (x : X) :
    HarmonicAt f x ↔
      InnerProductSpace.HarmonicAt (f ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) :=
  Iff.rfl

/-- A function `f : X → F` on a Riemann surface is **harmonic on a neighbourhood of a set `U`** if
it is harmonic at every point of `U`. -/
def HarmonicOnNhd (f : X → F) (U : Set X) : Prop :=
  ∀ x ∈ U, HarmonicAt f x

/-- The defining property of `TauCeti.RiemannSurface.HarmonicOnNhd`. -/
theorem harmonicOnNhd_def (f : X → F) (U : Set X) :
    HarmonicOnNhd f U ↔ ∀ x ∈ U, HarmonicAt f x :=
  Iff.rfl

/-- On the model space `ℂ`, harmonicity in the sense of Riemann surfaces is Mathlib's
`InnerProductSpace.HarmonicAt`. -/
@[simp]
theorem harmonicAt_iff_innerProductSpace_harmonicAt {f : ℂ → F} {z : ℂ} :
    HarmonicAt f z ↔ InnerProductSpace.HarmonicAt f z := by
  rw [harmonicAt_def, chartAt_self_eq, OpenPartialHomeomorph.refl_symm,
    OpenPartialHomeomorph.refl_apply, Function.comp_id, id_eq]

/-- On the model space `ℂ`, being harmonic near a set in the sense of Riemann surfaces is Mathlib's
`InnerProductSpace.HarmonicOnNhd`. -/
@[simp]
theorem harmonicOnNhd_iff_innerProductSpace_harmonicOnNhd {f : ℂ → F} {U : Set ℂ} :
    HarmonicOnNhd f U ↔ InnerProductSpace.HarmonicOnNhd f U := by
  rw [harmonicOnNhd_def]
  exact forall₂_congr fun _ _ => harmonicAt_iff_innerProductSpace_harmonicAt

/-! ### Germ invariance -/

/-- Being harmonic at `x` depends only on the germ of the function at `x`. -/
theorem harmonicAt_congr_nhds (h : f =ᶠ[𝓝 x] g) :
    HarmonicAt f x ↔ HarmonicAt g x :=
  InnerProductSpace.harmonicAt_congr_nhds
    (h.comp_tendsto ((chartAt ℂ x).tendsto_symm (mem_chart_source ℂ x)))

/-- Being harmonic at `x` depends only on the germ of the function at `x`. -/
theorem HarmonicAt.congr_of_eventuallyEq (hf : HarmonicAt f x) (h : g =ᶠ[𝓝 x] f) :
    HarmonicAt g x :=
  (harmonicAt_congr_nhds h).2 hf

/-- On an open set, a function equal to a harmonic function is harmonic. -/
theorem HarmonicOnNhd.congr (hf : HarmonicOnNhd f U) (hU : IsOpen U) (h : EqOn g f U) :
    HarmonicOnNhd g U :=
  fun x hx => (hf x hx).congr_of_eventuallyEq
    (Filter.eventually_of_mem (hU.mem_nhds hx) fun _ hy => h hy)

/-- A function harmonic at `x` is harmonic in the preferred chart on some coordinate ball around
the coordinate of `x`. -/
theorem HarmonicAt.exists_ball_harmonicOnNhd (hf : HarmonicAt f x) :
    ∃ r > 0, Metric.ball (chartAt ℂ x x) r ⊆ (chartAt ℂ x).target ∧
      InnerProductSpace.HarmonicOnNhd (f ∘ (chartAt ℂ x).symm)
        (Metric.ball (chartAt ℂ x x) r) := by
  set c := chartAt ℂ x
  have hcx : x ∈ c.source := mem_chart_source ℂ x
  have hharm : InnerProductSpace.HarmonicAt (f ∘ c.symm) (c x) := (harmonicAt_def f x).1 hf
  have htarget : ∀ᶠ z in 𝓝 (c x), z ∈ c.target := c.open_target.mem_nhds (c.map_source hcx)
  obtain ⟨r, hr, hprop⟩ := Metric.eventually_nhds_iff.mp (htarget.and hharm.eventually)
  exact ⟨r, hr, fun z hz => (hprop (Metric.mem_ball.mp hz)).1,
    fun z hz => (hprop (Metric.mem_ball.mp hz)).2⟩

/-- A function harmonic at `x` is continuous at `x`. -/
theorem HarmonicAt.continuousAt (hf : HarmonicAt f x) : ContinuousAt f x := by
  rw [harmonicAt_def] at hf
  exact ((chartAt ℂ x).symm.continuousAt_iff_continuousAt_comp_right
    (mem_chart_source ℂ x)).2 hf.1.continuousAt

/-- A function harmonic on a set is continuous on that set. -/
@[fun_prop]
theorem HarmonicOnNhd.continuousOn (hf : HarmonicOnNhd f U) : ContinuousOn f U :=
  fun x hx => (hf x hx).continuousAt.continuousWithinAt

/-! ### Chart independence -/

section ChartIndependence

variable {e : OpenPartialHomeomorph X ℂ}

omit [ChartedSpace ℂ X] in
/-- A chart transition that is analytic transfers harmonicity between coordinate representatives:
if `e₂.symm ≫ₕ e₁` belongs to the groupoid of complex `C^1` charts and `x` lies in both chart
sources, then `f ∘ e₁.symm` harmonic at `e₁ x` implies `f ∘ e₂.symm` harmonic at `e₂ x`. -/
private theorem harmonicAt_chart_transfer {f : X → F} {e₁ e₂ : OpenPartialHomeomorph X ℂ}
    (hG : e₂.symm ≫ₕ e₁ ∈ contDiffGroupoid 1 𝓘(ℂ))
    {x : X} (hx₁ : x ∈ e₁.source) (hx₂ : x ∈ e₂.source)
    (hf : InnerProductSpace.HarmonicAt (f ∘ e₁.symm) (e₁ x)) :
    InnerProductSpace.HarmonicAt (f ∘ e₂.symm) (e₂ x) := by
  have hxτ : e₂ x ∈ (e₂.symm ≫ₕ e₁).source :=
    e₂.toPartialEquiv.mem_symm_trans_source hx₂ hx₁
  have hana : AnalyticAt ℂ (e₁ ∘ e₂.symm) (e₂ x) :=
    analyticOnNhd_comp_symm_of_mem_contDiffGroupoid hG (e₂ x) hxτ
  have hf' : InnerProductSpace.HarmonicAt (f ∘ e₁.symm) ((e₁ ∘ e₂.symm) (e₂ x)) := by
    simpa only [Function.comp_apply, e₂.left_inv hx₂] using hf
  have hcomp := InnerProductSpace.HarmonicAt.comp_analyticAt hf' hana
  have hcongr : (f ∘ e₂.symm) =ᶠ[𝓝 (e₂ x)] (f ∘ e₁.symm) ∘ (e₁ ∘ e₂.symm) :=
    (e₁.eventuallyEq_comp_symm_comp (f := f) hx₁).comp_tendsto (e₂.tendsto_symm hx₂)
  exact (InnerProductSpace.harmonicAt_congr_nhds hcongr).2 hcomp

/-- **Chart independence of harmonicity.** A function is harmonic at `x` exactly when its
representative in some (equivalently, any) chart of the holomorphic maximal atlas at `x` is
harmonic at the coordinate of `x`. -/
theorem harmonicAt_iff_of_mem_maximalAtlas (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X)
    (hx : x ∈ e.source) :
    HarmonicAt f x ↔ InnerProductSpace.HarmonicAt (f ∘ e.symm) (e x) := by
  have hcx : x ∈ (chartAt ℂ x).source := mem_chart_source ℂ x
  constructor
  · intro hf
    exact harmonicAt_chart_transfer (e₁ := chartAt ℂ x) (e₂ := e)
      ((he _ (chart_mem_atlas ℂ x)).1) hcx hx ((harmonicAt_def f x).1 hf)
  · intro hf
    exact (harmonicAt_def f x).2
      (harmonicAt_chart_transfer (e₁ := e) (e₂ := chartAt ℂ x)
        ((he _ (chart_mem_atlas ℂ x)).2) hx hcx hf)

/-- **Harmonicity in chart coordinates.** A function is harmonic at the point `e.symm z` with
coordinate `z ∈ e.target` exactly when its representative in the chart `e` of the maximal atlas is
harmonic at `z`. -/
theorem harmonicAt_symm_iff_of_mem_maximalAtlas (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X)
    {z : ℂ} (hz : z ∈ e.target) :
    HarmonicAt f (e.symm z) ↔ InnerProductSpace.HarmonicAt (f ∘ e.symm) z := by
  rw [harmonicAt_iff_of_mem_maximalAtlas he (e.map_target hz), e.right_inv hz]

/-- **Chart independence of harmonicity on a set.** On a subset of the source of a chart of the
maximal atlas, a function is harmonic at every point of the set exactly when its representative in
that chart is harmonic at every point of the image set. -/
theorem harmonicOnNhd_iff_of_mem_maximalAtlas (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X)
    (hU : U ⊆ e.source) :
    HarmonicOnNhd f U ↔ InnerProductSpace.HarmonicOnNhd (f ∘ e.symm) (e '' U) := by
  constructor
  · rintro hf y ⟨x, hxU, rfl⟩
    exact (harmonicAt_iff_of_mem_maximalAtlas he (hU hxU)).1 (hf x hxU)
  · intro hf x hxU
    exact (harmonicAt_iff_of_mem_maximalAtlas he (hU hxU)).2 (hf (e x) ⟨x, hxU, rfl⟩)

/-- **Chart representative of a harmonic function.** On any subset `s` of the target of a chart
`e` of the holomorphic maximal atlas that `e.symm` maps into the harmonicity domain `U`, the chart
representative `f ∘ e.symm` is planar harmonic on `s`. -/
theorem harmonicOnNhd_comp_symm (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) (hf : HarmonicOnNhd f U)
    {s : Set ℂ} (hs : s ⊆ e.target) (hmap : MapsTo e.symm s U) :
    InnerProductSpace.HarmonicOnNhd (f ∘ e.symm) s := by
  intro z hz
  exact (harmonicAt_symm_iff_of_mem_maximalAtlas he (hs hz)).1
    ((harmonicOnNhd_def f U).1 hf (e.symm z) (hmap hz))

/-- **Chart independence of harmonicity on a chart domain.** A function is harmonic at every point
of the source of a chart of the maximal atlas exactly when its representative in that chart is
harmonic at every point of the chart target. -/
theorem harmonicOnNhd_iff_of_mem_maximalAtlas_source (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) :
    HarmonicOnNhd f e.source ↔ InnerProductSpace.HarmonicOnNhd (f ∘ e.symm) e.target := by
  simpa only [e.image_source_eq_target] using
    (harmonicOnNhd_iff_of_mem_maximalAtlas (f := f) he subset_rfl)

end ChartIndependence

/-! ### Openness -/

section IsManifold

variable [IsManifold 𝓘(ℂ) 1 X]

/-- Harmonicity is an open property. -/
theorem HarmonicAt.eventually (hf : HarmonicAt f x) : ∀ᶠ y in 𝓝 x, HarmonicAt f y := by
  rw [harmonicAt_def] at hf
  have hcx : x ∈ (chartAt ℂ x).source := mem_chart_source ℂ x
  filter_upwards [((chartAt ℂ x).continuousAt hcx).tendsto.eventually hf.eventually,
    (chartAt ℂ x).open_source.mem_nhds hcx] with y hy hys
  exact (harmonicAt_iff_of_mem_maximalAtlas (chart_mem_maximalAtlas x) hys).2 hy

/-- The set of points where a function on a Riemann surface is harmonic is open. -/
theorem isOpen_setOfPred_harmonicAt (f : X → F) : IsOpen {x : X | HarmonicAt f x} :=
  isOpen_iff_mem_nhds.2 fun _ hx => hx.eventually

end IsManifold

/-! ### Constants and linear operations -/

/-- Constant functions on a Riemann surface are harmonic. -/
@[simp]
theorem harmonicAt_const (c : F) : HarmonicAt (fun _ : X => c) x := by
  rw [harmonicAt_def, Function.const_def (α := X) (y := c), Function.const_comp]
  exact InnerProductSpace.harmonicAt_const (x := chartAt ℂ x x) c

/-- Constant functions on a Riemann surface are harmonic on every set. -/
@[simp]
theorem harmonicOnNhd_const (c : F) : HarmonicOnNhd (fun _ : X => c) U :=
  fun x _ => harmonicAt_const (x := x) c

/-- Harmonicity is monotone in the set. -/
@[gcongr]
theorem HarmonicOnNhd.mono (hf : HarmonicOnNhd f U) (hUV : V ⊆ U) : HarmonicOnNhd f V :=
  fun x hx => hf x (hUV hx)

/-- The sum of two functions harmonic at `x` is harmonic at `x`. -/
theorem HarmonicAt.add (hf : HarmonicAt f x) (hg : HarmonicAt g x) : HarmonicAt (f + g) x := by
  rw [harmonicAt_def] at hf hg ⊢
  rw [Pi.add_comp]
  exact InnerProductSpace.HarmonicAt.add hf hg

/-- The sum of two functions harmonic near `U` is harmonic near `U`. -/
theorem HarmonicOnNhd.add (hf : HarmonicOnNhd f U) (hg : HarmonicOnNhd g U) :
    HarmonicOnNhd (f + g) U :=
  fun x hx => (hf x hx).add (hg x hx)

/-- The negative of a function harmonic at `x` is harmonic at `x`. -/
theorem HarmonicAt.neg (hf : HarmonicAt f x) : HarmonicAt (-f) x := by
  rw [harmonicAt_def] at hf ⊢
  rw [Pi.neg_comp]
  exact InnerProductSpace.HarmonicAt.neg hf

/-- The negative of a function harmonic near `U` is harmonic near `U`. -/
theorem HarmonicOnNhd.neg (hf : HarmonicOnNhd f U) : HarmonicOnNhd (-f) U :=
  fun x hx => (hf x hx).neg

/-- A scalar multiple of a function harmonic at `x` is harmonic at `x`. -/
theorem HarmonicAt.const_smul (hf : HarmonicAt f x) : HarmonicAt (c • f) x := by
  rw [harmonicAt_def] at hf ⊢
  rw [Pi.smul_comp]
  exact InnerProductSpace.HarmonicAt.const_smul (c := c) hf

/-- A scalar multiple of a function harmonic near `U` is harmonic near `U`. -/
theorem HarmonicOnNhd.const_smul (hf : HarmonicOnNhd f U) : HarmonicOnNhd (c • f) U :=
  fun x hx => (hf x hx).const_smul

/-- Postcomposition with a continuous linear map preserves harmonicity at `x`. -/
theorem HarmonicAt.comp_CLM {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (hf : HarmonicAt f x) (L : F →L[ℝ] G) : HarmonicAt (L ∘ f) x := by
  rw [harmonicAt_def] at hf ⊢
  simpa only [Function.comp_assoc] using InnerProductSpace.HarmonicAt.comp_CLM hf L

/-- Postcomposition with a continuous linear map preserves harmonicity near `U`. -/
theorem HarmonicOnNhd.comp_CLM {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (hf : HarmonicOnNhd f U) (L : F →L[ℝ] G) : HarmonicOnNhd (L ∘ f) U :=
  fun x hx => (hf x hx).comp_CLM L

/-- The difference of two functions harmonic at `x` is harmonic at `x`. -/
theorem HarmonicAt.sub (hf : HarmonicAt f x) (hg : HarmonicAt g x) : HarmonicAt (f - g) x := by
  rw [sub_eq_add_neg f g]
  exact hf.add hg.neg

/-- The difference of two functions harmonic near `U` is harmonic near `U`. -/
theorem HarmonicOnNhd.sub (hf : HarmonicOnNhd f U) (hg : HarmonicOnNhd g U) :
    HarmonicOnNhd (f - g) U :=
  fun x hx => (hf x hx).sub (hg x hx)

/-! ### Pullback along a holomorphic map -/

section Comp

variable [IsManifold 𝓘(ℂ) 1 X]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y]
  {u : Y → F} {φ : X → Y} {W : Set Y}

/-- **Pullback of a harmonic function along a holomorphic map.** If `u` is harmonic at `φ x` on a
Riemann surface `Y` and the map `φ : X → Y` is holomorphic near `x`, then `u ∘ φ` is harmonic at
`x`. -/
theorem HarmonicAt.comp (hu : HarmonicAt u (φ x))
    (hφ : ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) φ y) :
    HarmonicAt (u ∘ φ) x := by
  have hcx : x ∈ (chartAt ℂ x).source := mem_chart_source ℂ x
  rw [harmonicAt_def] at hu
  have hu' : InnerProductSpace.HarmonicAt (u ∘ (chartAt ℂ (φ x)).symm)
      ((fun z => chartAt ℂ (φ x) (φ ((chartAt ℂ x).symm z))) (chartAt ℂ x x)) := by
    simpa only [(chartAt ℂ x).left_inv hcx] using hu
  have h := InnerProductSpace.HarmonicAt.comp_analyticAt hu'
    (analyticAt_chartAt_comp_comp_chartAt_symm hφ)
  exact (InnerProductSpace.harmonicAt_congr_nhds
    (comp_comp_chartAt_symm_eventuallyEq (H := ℂ) (H' := ℂ) u
      hφ.self_of_nhds.continuousAt)).2 h

/-- **Pullback of a harmonic function on a set along a holomorphic map.** If `u` is harmonic near
`W`, `φ` is holomorphic near every point of `U`, and `φ` maps `U` into `W`, then `u ∘ φ` is
harmonic near `U`. -/
theorem HarmonicOnNhd.comp (hu : HarmonicOnNhd u W)
    (hφ : ∀ x ∈ U, ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) φ y)
    (hUW : MapsTo φ U W) :
    HarmonicOnNhd (u ∘ φ) U :=
  fun x hx => (hu (φ x) (hUW hx)).comp (hφ x hx)

end Comp

end TauCeti.RiemannSurface
