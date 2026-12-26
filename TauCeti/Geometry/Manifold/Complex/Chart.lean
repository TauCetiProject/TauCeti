/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Conformal.LocalDegree
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import TauCeti.Analysis.Calculus.Deriv.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import Mathlib.Topology.DiscreteSubset
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
public import TauCeti.Analysis.Complex.RealChart
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.ContMDiff.Groupoid
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic

/-!
# Chart transitions of a complex curve are analytic

On a one-dimensional complex manifold, a manifold charted by `ℂ` whose transition maps are
complex differentiable, the transition maps are in fact analytic: a complex differentiable function
of one complex variable on an open set is analytic there, by the Cauchy integral formula. Being
moreover injective on an open set, a transition map has nowhere vanishing derivative. This is
the form in which the holomorphy of the atlas of a Riemann surface enters constructions on it,
such as the elementary symmetric atlas of its symmetric powers or the local multiplicity of a
holomorphic map.

The same argument shows that a map between complex curves that is holomorphic near a point has an
analytic representative in any charts of the maximal atlases at the point and its image. (That such
a map is `C^n` for every `n` holds on complex manifolds of any finite dimension; see
`MDifferentiable.contMDiff` in `TauCeti.Geometry.Manifold.Complex.Analytic`.) The complex inverse
function theorem also shows that the inverse of a holomorphic homeomorphism of complex curves is
holomorphic, and that a homeomorphism from an open subset of a complex curve onto an open subset of
`ℂ` is a chart of the maximal atlas as soon as its inverse is holomorphic.

## Main declarations

* `TauCeti.analyticAt_symm_trans`: on a complex curve, the transition between two charts of the
  maximal atlas is analytic at the coordinates of every point of both chart sources.
* `TauCeti.analyticOnNhd_comp_symm_of_mem_contDiffGroupoid`: a transition between two charts of a
  complex curve that belongs to the groupoid of complex `C^1` charts is analytic on its source.
* `TauCeti.exists_pos_eventually_norm_sub_le_of_mem_maximalAtlas`: near a point in two chart
  sources, the displacement in one chart is bounded by a constant times that in the other.
* `TauCeti.hasDerivAt_symm_trans`: such a transition has a complex derivative on its domain.
* `TauCeti.deriv_symm_trans_ne_zero`: the derivative of such a transition vanishes nowhere.
* `TauCeti.deriv_comp_symm_mul_deriv_comp_symm_eq_one`: the transitions in the two directions have
  inverse derivatives.
* `TauCeti.mfderiv_symm_apply_eq_mfderiv_symm_apply_deriv_mul`: under a change of chart, the real
  differential of the inverse of a chart is that of the inverse of the other chart after
  multiplication by the derivative of the transition.
* `TauCeti.mfderiv_symm_apply_eq_deriv_chartAt_comp_symm_mul`: in the tangent coordinates of the
  preferred chart at a point, the real differential of the inverse of a chart is multiplication by
  the derivative of the transition to the preferred chart.
* `TauCeti.mdifferentiableAt_comp_symm_comp_equivRealProdCLM_symm`: the coordinate expression in
  real coordinates of a map differentiable at `x`, read in a chart at `x`, is differentiable there.
* `TauCeti.comp_symm_comp_equivRealProdCLM_symm_eventuallyEq_comp_realChart`: near the source of a
  transition `τ`, the coordinate expression in real coordinates of a map read in one chart is the
  one read in the other chart after `τ` in real coordinates.
* `TauCeti.analyticAt_chart_comp_comp_symm`: a map holomorphic near `x` has an analytic
  representative in any charts of the maximal atlases at `x` and `f x`;
  `TauCeti.analyticAt_chartAt_comp_comp_chartAt_symm` is the case of the preferred charts.
* `TauCeti.mfderiv_eq_zero_iff_deriv_chartAt_comp_comp_chartAt_symm_eq_zero`: the derivative of
  a map vanishes exactly when the derivative of its representative in the preferred charts does.
* `TauCeti.analyticAt_comp_symm`: a function to a complete complex normed space that is
  holomorphic near `x` has an analytic representative in any chart of the maximal atlas at `x`;
  `TauCeti.analyticAt_comp_chartAt_symm` is the case of the preferred chart.
* `IsHomeomorph.mdifferentiable_symm` and `Homeomorph.mdifferentiable_symm`: the inverse of a
  holomorphic homeomorphism between complex curves is holomorphic.
* `TauCeti.mdifferentiableAt_of_continuousAt_of_eventually_nhdsNE`: Riemann's removable singularity
  theorem on complex curves.
* `TauCeti.mdifferentiableAt_of_comp_of_injOn`: a continuous lift through a locally injective
  holomorphic map of a holomorphic map is holomorphic.
* `OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn_symm`: a homeomorphism from an open subset
  of a complex curve onto an open subset of `ℂ` whose inverse is holomorphic is a holomorphic chart.
-/

public section

open Filter IsManifold Set Topology

open scoped ContDiff Manifold

namespace TauCeti

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [TopologicalSpace Y]
  [ChartedSpace ℂ Y] {f : X → Y} {x : X}

/-! ### Transition maps -/

section Transition

variable {e e' : OpenPartialHomeomorph X ℂ}

/-- The transition map between two charts of the maximal atlas of a complex curve is holomorphic
on its domain. -/
theorem differentiableOn_symm_trans (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X)
    (he' : e' ∈ maximalAtlas 𝓘(ℂ) 1 X) :
    DifferentiableOn ℂ (e' ∘ e.symm) (e.symm ≫ₕ e').source := by
  rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
  exact (((contMDiffOn_of_mem_maximalAtlas he').comp
    ((contMDiffOn_symm_of_mem_maximalAtlas he).mono inter_subset_left)
    inter_subset_right).contDiffOn).differentiableOn one_ne_zero

/-- The transition map between two charts of the maximal atlas of a complex curve has a complex
derivative at every point of its domain. -/
theorem hasDerivAt_symm_trans (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X)
    (he' : e' ∈ maximalAtlas 𝓘(ℂ) 1 X) {ζ : ℂ} (hζ : ζ ∈ (e.symm ≫ₕ e').source) :
    HasDerivAt (e' ∘ e.symm) (deriv (e' ∘ e.symm) ζ) ζ :=
  ((differentiableOn_symm_trans he he').differentiableAt
    ((e.symm ≫ₕ e').open_source.mem_nhds hζ)).hasDerivAt

/-- **The transition between two charts of a complex curve is analytic.** The transition map
between two charts of the maximal atlas is analytic at the image of a point common to both chart
domains. -/
theorem analyticAt_symm_trans (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X)
    (he' : e' ∈ maximalAtlas 𝓘(ℂ) 1 X) (hx : x ∈ e.source) (hx' : x ∈ e'.source) :
    AnalyticAt ℂ (e' ∘ e.symm) (e x) :=
  (differentiableOn_symm_trans he he').analyticAt <|
    (e.symm ≫ₕ e').open_source.mem_nhds (e.toPartialEquiv.mem_symm_trans_source hx hx')

omit [ChartedSpace ℂ X] in
/-- A transition `e' ∘ e⁻¹` between two charts of a complex curve that belongs to the groupoid of
complex `C^1` charts is analytic on its source. -/
theorem analyticOnNhd_comp_symm_of_mem_contDiffGroupoid {e e' : OpenPartialHomeomorph X ℂ}
    (hG : e.symm ≫ₕ e' ∈ contDiffGroupoid 1 𝓘(ℂ)) :
    AnalyticOnNhd ℂ (e' ∘ e.symm) (e.symm ≫ₕ e').source := by
  have hcd : ContDiffOn ℂ 1 (e' ∘ e.symm) (e.symm ≫ₕ e').source := by
    simpa only [OpenPartialHomeomorph.coe_trans] using
      (TauCeti.mem_contDiffGroupoid_iff_contDiffOn.1 hG).1
  exact (hcd.differentiableOn one_ne_zero).analyticOnNhd (e.symm ≫ₕ e').open_source

/-- Near a point `x` in two holomorphic charts, the norm of the displacement from `x` in one
chart is bounded by a positive constant times the norm of the displacement in the other. -/
theorem exists_pos_eventually_norm_sub_le_of_mem_maximalAtlas
    (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) (he' : e' ∈ maximalAtlas 𝓘(ℂ) 1 X)
    (hx : x ∈ e.source) (hx' : x ∈ e'.source) :
    ∃ C > 0, ∀ᶠ y in 𝓝 x, ‖e y - e x‖ ≤ C * ‖e' y - e' x‖ := by
  have hd := (analyticAt_symm_trans he' he hx' hx).differentiableAt.isBigO_sub
  obtain ⟨C, hC, hbound⟩ := Asymptotics.isBigO_iff'.1 hd
  refine ⟨C, hC, ?_⟩
  filter_upwards [(e'.continuousAt hx').tendsto.eventually hbound,
    e'.open_source.mem_nhds hx'] with y hy hy'
  simpa only [Function.comp_apply, e'.left_inv hy', e'.left_inv hx'] using hy

/-- The derivative of a transition map between two charts of the maximal atlas vanishes nowhere:
a transition map is a holomorphic injection of an open set. -/
theorem deriv_symm_trans_ne_zero (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X)
    (he' : e' ∈ maximalAtlas 𝓘(ℂ) 1 X) (hx : x ∈ e.source) (hx' : x ∈ e'.source) :
    deriv (e' ∘ e.symm) (e x) ≠ 0 :=
  deriv_ne_zero_of_injOn (differentiableOn_symm_trans he he') (e.symm ≫ₕ e').open_source
    (by simpa only [OpenPartialHomeomorph.coe_trans] using (e.symm ≫ₕ e').injOn)
    (e.toPartialEquiv.mem_symm_trans_source hx hx')

/-- The transitions between two charts of the maximal atlas of a complex curve, in the two
directions, have inverse derivatives at the coordinates of a point of both chart domains. -/
theorem deriv_comp_symm_mul_deriv_comp_symm_eq_one (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X)
    (he' : e' ∈ maximalAtlas 𝓘(ℂ) 1 X) (hx : x ∈ e.source) (hx' : x ∈ e'.source) :
    deriv (e ∘ e'.symm) (e' x) * deriv (e' ∘ e.symm) (e x) = 1 := by
  have hmem := e.toPartialEquiv.mem_symm_trans_source hx hx'
  have hmem' := e'.toPartialEquiv.mem_symm_trans_source hx' hx
  have hd := hasDerivAt_symm_trans he' he hmem'
  have hd' := hasDerivAt_symm_trans he he' hmem
  have hd₀ : HasDerivAt (e ∘ e'.symm) (deriv (e ∘ e'.symm) (e' x)) ((e' ∘ e.symm) (e x)) := by
    rw [Function.comp_apply, e.left_inv hx]
    exact hd
  -- Near `e x`, the transition back to `e` undoes the transition to `e'`.
  have hid : (e ∘ e'.symm) ∘ (e' ∘ e.symm) =ᶠ[𝓝 (e x)] id := by
    filter_upwards [(e.symm ≫ₕ e').open_source.mem_nhds hmem] with ξ hξ
    have hξ' : ξ ∈ e.target ∧ e.symm ξ ∈ e'.source := by simpa using hξ
    simp [e'.left_inv hξ'.2, e.right_inv hξ'.1]
  exact ((hd₀.comp (e x) hd').congr_of_eventuallyEq hid.symm).unique (hasDerivAt_id (e x))

/-- **The differential of the inverse of a chart under a change of chart.** If `ζ` lies in the
source of the transition `τ = e' ∘ e⁻¹` between two charts of the maximal atlas of a complex curve,
the differential of `e⁻¹` at `ζ`, as a map of the underlying real manifolds, is the differential of
`e'⁻¹` at `τ ζ` after multiplication by `τ'(ζ)`. -/
theorem mfderiv_symm_apply_eq_mfderiv_symm_apply_deriv_mul (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X)
    (he' : e' ∈ maximalAtlas 𝓘(ℂ) 1 X) {ζ : ℂ} (hζ : ζ ∈ (e.symm ≫ₕ e').source) (v : ℂ) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.symm ζ v =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e'.symm (e' (e.symm ζ)) (deriv (e' ∘ e.symm) ζ * v) := by
  have hτ := hasDerivAt_symm_trans he he' hζ
  have hτζ : (e.symm ≫ₕ e') ζ ∈ e'.target := ((e.symm ≫ₕ e').map_source hζ).1
  have hτ' : DifferentiableAt ℝ (e.symm ≫ₕ e') ζ := by
    rw [OpenPartialHomeomorph.coe_trans]
    exact hτ.differentiableAt.restrictScalars ℝ
  have hd : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.symm ζ v =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e'.symm ((e.symm ≫ₕ e') ζ) (fderiv ℝ (e.symm ≫ₕ e') ζ v) :=
    DFunLike.congr_fun (e.mfderiv_symm_eq_mfderiv_symm_comp_fderiv_symm_trans hζ
      (mdifferentiableAt_symm_of_mem_maximalAtlas
        (maximalAtlas_subset_restrictScalars_of_ne_zero 1 one_ne_zero he') hτζ) hτ') v
  -- The real derivative of the transition, applied to `v`, is `v • τ' = τ' * v`.
  have hτv : fderiv ℝ (e.symm ≫ₕ e') ζ v = deriv (e' ∘ e.symm) ζ * v := by
    rw [OpenPartialHomeomorph.coe_trans, (hτ.hasFDerivAt.restrictScalars ℝ).fderiv]
    exact mul_comm v _
  rw [hd, hτv, OpenPartialHomeomorph.coe_trans, Function.comp_apply]

/-- **The differential of the inverse of a chart.** In the tangent coordinates of the preferred
chart at `x`, the differential of the inverse of a chart `e` of the maximal atlas at `e x`, as a
map of the underlying real manifolds, is multiplication by the derivative of the transition from
`e` to the preferred chart. -/
theorem mfderiv_symm_apply_eq_deriv_chartAt_comp_symm_mul [IsManifold 𝓘(ℂ) 1 X]
    (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) (hx : x ∈ e.source) (a : ℂ) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.symm (e x) a = deriv (chartAt ℂ x ∘ e.symm) (e x) * a := by
  have hζ : e x ∈ (e.symm ≫ₕ chartAt ℂ x).source :=
    e.toPartialEquiv.mem_symm_trans_source hx (mem_chart_source ℂ x)
  have hτζ : chartAt ℂ x (e.symm (e x)) = chartAt ℂ x x := by rw [e.left_inv hx]
  have hd : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.symm (e x) a =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ x).symm (chartAt ℂ x (e.symm (e x)))
        (deriv (chartAt ℂ x ∘ e.symm) (e x) * a) :=
    mfderiv_symm_apply_eq_mfderiv_symm_apply_deriv_mul he (chart_mem_maximalAtlas x) hζ a
  -- The differential of the inverse of the preferred chart at its own point is the identity.
  rw [hd, hτζ, mfderiv_chartAt_symm_self (𝕜 := ℝ)]
  exact ContinuousLinearMap.id_apply (R₁ := ℝ) (M₁ := ℂ) _

end Transition

/-! ### Charts in real coordinates -/

section RealCoordinates

variable {e e' : OpenPartialHomeomorph X ℂ}

/-- The coordinate expression, in the real coordinates `ℝ × ℝ` of `ℂ`, of a map `u`
differentiable at `x`, read in a chart `e` of the maximal atlas at `x`, is differentiable at the
real coordinates of `e x`. -/
theorem mdifferentiableAt_comp_symm_comp_equivRealProdCLM_symm {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] {u : X → M} (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X)
    (hx : x ∈ e.source) (hu : MDifferentiableAt 𝓘(ℝ, ℂ) I u x) :
    MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (u ∘ e.symm ∘ Complex.equivRealProdCLM.symm)
      (Complex.equivRealProdCLM (e x)) := by
  have hex : Complex.equivRealProdCLM.symm (Complex.equivRealProdCLM (e x)) = e x :=
    Complex.equivRealProdCLM.symm_apply_apply (e x)
  have hs : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.symm
      (Complex.equivRealProdCLM.symm (Complex.equivRealProdCLM (e x))) := by
    rw [hex]
    exact mdifferentiableAt_symm_of_mem_maximalAtlas
      (maximalAtlas_subset_restrictScalars_of_ne_zero 1 one_ne_zero he) (e.map_source hx)
  have hu' : MDifferentiableAt 𝓘(ℝ, ℂ) I u
      (e.symm (Complex.equivRealProdCLM.symm (Complex.equivRealProdCLM (e x)))) := by
    rwa [hex, e.left_inv hx]
  exact hu'.comp (f := e.symm ∘ Complex.equivRealProdCLM.symm) _ (hs.comp _
    Complex.equivRealProdCLM.symm.differentiableAt.mdifferentiableAt)

omit [ChartedSpace ℂ X] in
/-- Near every point of the source of the transition `τ = e' ∘ e⁻¹`, the coordinate expression in
the real coordinates `ℝ × ℝ` of `ℂ` of a map read in `e` is its coordinate expression read in `e'`
after the transition `τ` in real coordinates. -/
theorem comp_symm_comp_equivRealProdCLM_symm_eventuallyEq_comp_realChart {Z : Type*} (u : X → Z)
    {w : ℝ × ℝ} (hw : Complex.equivRealProdCLM.symm w ∈ (e.symm ≫ₕ e').source) :
    (u ∘ e.symm ∘ Complex.equivRealProdCLM.symm) =ᶠ[𝓝 w]
      (u ∘ e'.symm ∘ Complex.equivRealProdCLM.symm) ∘ Complex.realChart (e' ∘ e.symm) := by
  have hopen : (Complex.equivRealProdCLM.symm ⁻¹' (e.symm ≫ₕ e').source) ∈ 𝓝 w :=
    ((e.symm ≫ₕ e').open_source.preimage Complex.equivRealProdCLM.symm.continuous).mem_nhds hw
  filter_upwards [hopen] with v hv
  have hv' : Complex.equivRealProdCLM.symm v ∈ e.target ∧
      e.symm (Complex.equivRealProdCLM.symm v) ∈ e'.source := by simpa using hv
  simp only [Function.comp_apply, Complex.realChart_apply, ContinuousLinearEquiv.symm_apply_apply]
  rw [e'.left_inv hv'.2]

end RealCoordinates

/-! ### Chart representatives of a holomorphic map -/

/-- A map that is holomorphic near `x` has an analytic representative in any charts of the
maximal atlases at `x` and `f x`. -/
theorem analyticAt_chart_comp_comp_symm {e : OpenPartialHomeomorph X ℂ}
    {e' : OpenPartialHomeomorph Y ℂ} (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X)
    (he' : e' ∈ maximalAtlas 𝓘(ℂ) 1 Y) (hx : x ∈ e.source) (hfx : f x ∈ e'.source)
    (hf : ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f y) :
    AnalyticAt ℂ (fun z ↦ e' (f (e.symm z))) (e x) := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  have hcont : Tendsto (fun z ↦ f (e.symm z)) (𝓝 (e x)) (𝓝 (f x)) :=
    hf.self_of_nhds.continuousAt.tendsto.comp (e.tendsto_symm hx)
  filter_upwards [e.open_target.mem_nhds (e.map_source hx), (e.tendsto_symm hx).eventually hf,
    hcont.eventually (e'.open_source.mem_nhds hfx)] with z hz hfz hfz'
  have := ((mdifferentiableWithinAt_iff_of_mem_maximalAtlas he he' (e.map_target hz) hfz').1
    (mdifferentiableWithinAt_univ.2 hfz)).2
  simpa [mfld_simps, differentiableWithinAt_univ, Function.comp_def, e.right_inv hz] using this

/-- On complex curves, the derivative of a map `f` differentiable at `x` vanishes exactly when the
derivative of its representative in the preferred charts at `x` and `f x` vanishes at the
coordinate of `x`. -/
theorem mfderiv_eq_zero_iff_deriv_chartAt_comp_comp_chartAt_symm_eq_zero
    (hf : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x) :
    mfderiv 𝓘(ℂ) 𝓘(ℂ) f x = 0 ↔
      deriv (fun z ↦ chartAt ℂ (f x) (f ((chartAt ℂ x).symm z))) (chartAt ℂ x x) = 0 := by
  -- In the model `𝓘(ℂ)`, the extended charts are the charts themselves.
  have hw : writtenInExtChartAt 𝓘(ℂ) 𝓘(ℂ) x f =
      fun z ↦ chartAt ℂ (f x) (f ((chartAt ℂ x).symm z)) := by
    simp only [writtenInExtChartAt, extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, Function.comp_def, id_eq]
  rw [hf.mfderiv, hw]
  simp only [mfld_simps, fderivWithin_univ]
  -- The identifications `tangentSpaceCastModel` of the tangent spaces with `ℂ` are linear
  -- equivalences, so they do not affect vanishing.
  refine ((tangentSpaceCastModel 𝓘(ℂ) x).arrowCongr
    (tangentSpaceCastModel 𝓘(ℂ) (f x)).symm).map_eq_zero_iff.trans ?_
  -- Read the zero map on the tangent space at `x` as the zero map on `ℂ`.
  change fderiv ℂ _ _ = (0 : ℂ →L[ℂ] ℂ) ↔ _
  exact fderiv_eq_zero_iff_deriv_eq_zero

section PreferredCharts

variable [IsManifold 𝓘(ℂ) 1 X] [IsManifold 𝓘(ℂ) 1 Y]

/-- A map that is holomorphic near `x` has an analytic representative in the preferred charts at
`x` and `f x`. -/
theorem analyticAt_chartAt_comp_comp_chartAt_symm
    (hf : ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f y) :
    AnalyticAt ℂ (fun z ↦ chartAt ℂ (f x) (f ((chartAt ℂ x).symm z))) (chartAt ℂ x x) :=
  analyticAt_chart_comp_comp_symm (chart_mem_maximalAtlas x) (chart_mem_maximalAtlas (f x))
    (mem_chart_source ℂ x) (mem_chart_source ℂ (f x)) hf

omit [IsManifold 𝓘(ℂ) 1 X] in
/-- A function to a complete complex normed space that is holomorphic near `x` has an analytic
representative in any holomorphic chart about `x`. -/
theorem analyticAt_comp_symm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {e : OpenPartialHomeomorph X ℂ}
    (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) (hx : x ∈ e.source)
    {g : X → E} (hg : ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, E) g y) :
    AnalyticAt ℂ (g ∘ e.symm) (e x) := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  filter_upwards [e.open_target.mem_nhds (e.map_source hx), (e.tendsto_symm hx).eventually hg]
    with z hz hgz
  exact mdifferentiableAt_iff_differentiableAt.1
    (hgz.comp z (mdifferentiableAt_symm_of_mem_maximalAtlas he hz))

/-- A function to a complete complex normed space that is holomorphic near `x` has an analytic
representative in the preferred chart at `x`. -/
theorem analyticAt_comp_chartAt_symm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {g : X → E} (hg : ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, E) g y) :
    AnalyticAt ℂ (g ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) :=
  analyticAt_comp_symm (chart_mem_maximalAtlas x) (mem_chart_source ℂ x) hg

end PreferredCharts

/-! ### Regularity consequences -/

/-- The inverse of a holomorphic homeomorphism between complex curves is holomorphic. -/
theorem _root_.IsHomeomorph.mdifferentiable_symm [IsManifold 𝓘(ℂ) 1 X]
    [IsManifold 𝓘(ℂ) 1 Y] (hhomeo : IsHomeomorph f)
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (hhomeo.homeomorph f).symm := by
  let e := (hhomeo.homeomorph f).toEquiv
  intro y
  let x := e.symm y
  let c := chartAt ℂ x
  let c' := chartAt ℂ (f x)
  let F : ℂ → ℂ := fun z ↦ c' (f (c.symm z))
  let G : ℂ → ℂ := fun z ↦ c (e.symm (c'.symm z))
  have hcx : x ∈ c.source := mem_chart_source ℂ x
  have hc'fx : f x ∈ c'.source := mem_chart_source ℂ (f x)
  have hfx : f x = y := e.apply_symm_apply y
  have hFa : AnalyticAt ℂ F (c x) := by
    simpa only [F, c, c'] using
      analyticAt_chartAt_comp_comp_chartAt_symm (f := f) (x := x)
        (.of_forall fun z ↦ hf z)
  have hnhds : c.target ∩ (fun z ↦ f (c.symm z)) ⁻¹' c'.source ∈ 𝓝 (c x) :=
    inter_mem (c.open_target.mem_nhds (c.map_source hcx))
      ((hf.continuous.continuousAt.tendsto.comp (c.tendsto_symm hcx)).eventually
        (c'.open_source.mem_nhds hc'fx))
  have hinjF : ∃ U ∈ 𝓝 (c x), InjOn F U := by
    refine ⟨c.target ∩ (fun z ↦ f (c.symm z)) ⁻¹' c'.source, hnhds,
      fun z₁ hz₁ z₂ hz₂ hz ↦ ?_⟩
    exact c.symm.injOn hz₁.1 hz₂.1 (hhomeo.injective <|
      c'.injOn hz₁.2 hz₂.2 hz)
  have hFderiv : deriv F (c x) ≠ 0 :=
    (exists_injOn_nhds_iff_deriv_ne_zero hFa).1 hinjF
  have hGleft : (G ∘ F) =ᶠ[𝓝 (c x)] id := by
    filter_upwards [hnhds] with z hz
    simp only [G, F, Function.comp_apply, c'.left_inv hz.2, id_eq]
    calc
      c (e.symm (f (c.symm z))) = c (c.symm z) := congrArg c (e.symm_apply_apply _)
      _ = z := c.right_inv hz.1
  have hGdiff : DifferentiableAt ℂ G (c' y) := by
    have hFcx : F (c x) = c' y := by simp only [F, c.left_inv hcx, hfx]
    rw [← hFcx]
    exact ((analyticAt_comp_iff_of_deriv_ne_zero hFa hFderiv).mp
      (analyticAt_id.congr hGleft.symm)).differentiableAt
  have hinner : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (G ∘ c') y :=
    hGdiff.mdifferentiableAt.comp y (mdifferentiableAt_of_mem_maximalAtlas
      (chart_mem_maximalAtlas (f x)) (hfx ▸ hc'fx))
  have hGcy : G (c' y) = c x := by simp only [G, c'.left_inv (hfx ▸ hc'fx), x]
  have hcomp : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (c.symm ∘ G ∘ c') y :=
    (by simpa only [hGcy] using
      mdifferentiableAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas x) (c.map_source hcx) :
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) c.symm (G (c' y))).comp y hinner
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [c'.open_source.mem_nhds (hfx ▸ hc'fx),
    (hhomeo.homeomorph f).symm.continuous.continuousAt.eventually
      (c.open_source.mem_nhds hcx)] with y' hy' hgy'
  simp only [Function.comp_apply, G, c'.left_inv hy']
  exact (c.left_inv hgy').symm

/-- The inverse of a holomorphic homeomorphism between complex curves is holomorphic. -/
theorem _root_.Homeomorph.mdifferentiable_symm [IsManifold 𝓘(ℂ) 1 X] [IsManifold 𝓘(ℂ) 1 Y]
    (e : X ≃ₜ Y) (he : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e) : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e.symm := by
  have h := e.isHomeomorph.mdifferentiable_symm he
  rwa [show e.isHomeomorph.homeomorph e = e from Homeomorph.ext fun _ ↦ rfl] at h

/-! ### Local criteria for holomorphy -/

section LocalCriteria

/-- A map continuous at `x` whose representative in the preferred charts at `x` and `f x` is
complex differentiable at the coordinate of `x` is holomorphic at `x`. -/
private theorem mdifferentiableAt_of_differentiableAt_chartAt (hc : ContinuousAt f x)
    (hF : DifferentiableAt ℂ (fun z ↦ chartAt ℂ (f x) (f ((chartAt ℂ x).symm z)))
      (chartAt ℂ x x)) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x := by
  rw [mdifferentiableAt_iff]
  refine ⟨hc, ?_⟩
  simpa [writtenInExtChartAt, Function.comp_def, mfld_simps] using hF.differentiableWithinAt

variable [IsManifold 𝓘(ℂ) 1 X] [IsManifold 𝓘(ℂ) 1 Y]

/-- **Riemann's removable singularity theorem on complex curves.** A map between complex curves
that is continuous at `x` and holomorphic at every point of a punctured neighbourhood of `x` is
holomorphic at `x`. This is Mathlib's
`Complex.differentiableOn_compl_singleton_and_continuousAt_iff` read in charts. -/
theorem mdifferentiableAt_of_continuousAt_of_eventually_nhdsNE (hc : ContinuousAt f x)
    (hf : ∀ᶠ y in 𝓝[≠] x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f y) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x := by
  set c := chartAt ℂ x
  set c' := chartAt ℂ (f x)
  have hcx : x ∈ c.source := mem_chart_source ℂ x
  have hc'fx : f x ∈ c'.source := mem_chart_source ℂ (f x)
  have hcont : Tendsto (fun z ↦ f (c.symm z)) (𝓝 (c x)) (𝓝 (f x)) :=
    hc.tendsto.comp (c.tendsto_symm hcx)
  obtain ⟨V, hV, hfV⟩ := (eventually_nhdsWithin_iff.1 hf).exists_mem
  -- The coordinates near `c x` at which the representative is defined, and at which `f` is
  -- holomorphic unless they are `c x` itself.
  set s := c.target ∩ c.symm ⁻¹' V ∩ (fun z ↦ f (c.symm z)) ⁻¹' c'.source
  have hs : s ∈ 𝓝 (c x) :=
    inter_mem (inter_mem (c.open_target.mem_nhds (c.map_source hcx))
      ((c.tendsto_symm hcx).eventually hV)) (hcont.eventually (c'.open_source.mem_nhds hc'fx))
  refine mdifferentiableAt_of_differentiableAt_chartAt hc
    (?_ : DifferentiableAt ℂ (fun z ↦ c' (f (c.symm z))) (c x))
  refine ((Complex.differentiableOn_compl_singleton_and_continuousAt_iff hs).mp
    ⟨fun z hz ↦ ?_, ?_⟩).differentiableAt hs
  · obtain ⟨⟨⟨hzt, hzV⟩, hzs⟩, hzx⟩ := hz
    have hne : c.symm z ≠ x := fun h ↦ hzx (by rw [← h, c.right_inv hzt, mem_singleton_iff])
    have hd := ((mdifferentiableWithinAt_iff_of_mem_maximalAtlas (chart_mem_maximalAtlas x)
      (chart_mem_maximalAtlas (f x)) (c.map_target hzt) hzs).1
        (mdifferentiableWithinAt_univ.2 (hfV _ hzV hne))).2
    simp only [mfld_simps, Function.comp_def] at hd
    have hu : DifferentiableWithinAt ℂ (fun z ↦ c' (f (c.symm z))) univ z := by
      convert hd using 1
      exact (c.right_inv hzt).symm
    exact hu.mono (subset_univ _)
  · exact (c'.continuousAt hc'fx).comp_of_eq
      (hc.comp_of_eq (c.continuousAt_symm (c.map_source hcx)) (c.left_inv hcx))
      (by rw [c.left_inv hcx])

/-- A continuous map between complex curves that is holomorphic off a closed discrete set is
holomorphic everywhere. -/
theorem mdifferentiable_of_continuous_of_mdifferentiableOn_compl {s : Set X}
    (hc : Continuous f) (hs : sᶜ ∈ codiscrete X)
    (hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f sᶜ) : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f := by
  intro x
  refine mdifferentiableAt_of_continuousAt_of_eventually_nhdsNE hc.continuousAt ?_
  filter_upwards [mem_codiscrete_iff_forall_mem_nhdsNE.mp hs x] with y hy
  exact (hf y hy).mdifferentiableAt ((mem_codiscrete'.mp hs).1.mem_nhds hy)

/-- A continuous map between complex curves that is holomorphic off a finite set is
holomorphic everywhere. -/
theorem _root_.Set.Finite.mdifferentiable_of_continuous_of_compl {s : Set X}
    (hs : s.Finite) (hc : Continuous f) (hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f sᶜ) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f :=
  have := ChartedSpace.t1Space ℂ X
  mdifferentiable_of_continuous_of_mdifferentiableOn_compl hc hs.compl_mem_codiscrete hf

/-- **A continuous lift of a holomorphic map through a local biholomorphism is holomorphic.** If
`g` is holomorphic near `f x` and injective on a neighbourhood of `f x`, `g ∘ f` is holomorphic near
`x`, and `f` is continuous at `x`, then `f` is holomorphic at `x`.

Compared with `IsLocalDiffeomorphAt.comp_contMDiffWithinAt_iff`, the hypothesis on `g` is
local injectivity rather than a local diffeomorphism: on complex curves the analytic inverse
function theorem, Mathlib's `AnalyticAt.analyticAt_localInverse`, supplies the local inverse. -/
theorem mdifferentiableAt_of_comp_of_injOn {Z : Type*} [TopologicalSpace Z] [ChartedSpace ℂ Z]
    [IsManifold 𝓘(ℂ) 1 Z] {g : Y → Z} (hc : ContinuousAt f x)
    (hg : ∀ᶠ y in 𝓝 (f x), MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g y) (hinj : ∃ U ∈ 𝓝 (f x), InjOn g U)
    (hgf : ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (g ∘ f) y) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x := by
  set c := chartAt ℂ x
  set c' := chartAt ℂ (f x)
  set c'' := chartAt ℂ (g (f x))
  have hcx : x ∈ c.source := mem_chart_source ℂ x
  have hc'fx : f x ∈ c'.source := mem_chart_source ℂ (f x)
  have hcont : Tendsto (fun z ↦ f (c.symm z)) (𝓝 (c x)) (𝓝 (f x)) :=
    hc.tendsto.comp (c.tendsto_symm hcx)
  -- The representative `G` of `g` is analytic and injective near `c' (f x)`, so it has an analytic
  -- local inverse `r` there.
  set G : ℂ → ℂ := fun w ↦ c'' (g (c'.symm w))
  have hG : AnalyticAt ℂ G (c' (f x)) := analyticAt_chartAt_comp_comp_chartAt_symm hg
  have hG' : deriv G (c' (f x)) ≠ 0 := by
    obtain ⟨U, hU, hinj⟩ := hinj
    refine (exists_injOn_nhds_iff_deriv_ne_zero hG).1 ⟨c'.target ∩ c'.symm ⁻¹' U ∩
      (fun w ↦ g (c'.symm w)) ⁻¹' c''.source, inter_mem (inter_mem
        (c'.open_target.mem_nhds (c'.map_source hc'fx)) ((c'.tendsto_symm hc'fx).eventually hU))
        ((hg.self_of_nhds.continuousAt.tendsto.comp (c'.tendsto_symm hc'fx)).eventually
          (c''.open_source.mem_nhds (mem_chart_source ℂ (g (f x))))),
      fun w₁ hw₁ w₂ hw₂ h ↦ ?_⟩
    exact c'.symm.injOn hw₁.1.1 hw₂.1.1 (hinj hw₁.1.2 hw₂.1.2 (c''.injOn hw₁.2 hw₂.2 h))
  set r := hG.hasStrictDerivAt.localInverse _ _ _ hG'
  have hr : AnalyticAt ℂ r (G (c' (f x))) := hG.analyticAt_localInverse hG'
  -- The representative of `g ∘ f` is analytic, and the representative of `f` is `r` after it.
  have hK : AnalyticAt ℂ (fun z ↦ c'' ((g ∘ f) (c.symm z))) (c x) :=
    analyticAt_chart_comp_comp_symm (chart_mem_maximalAtlas x)
      (chart_mem_maximalAtlas (g (f x))) hcx (mem_chart_source ℂ (g (f x))) hgf
  have hKx : c'' ((g ∘ f) (c.symm (c x))) = G (c' (f x)) := by
    simp only [Function.comp_apply, G, c.left_inv hcx, c'.left_inv hc'fx]
  refine mdifferentiableAt_of_differentiableAt_chartAt hc
    (?_ : AnalyticAt ℂ (fun z ↦ c' (f (c.symm z))) (c x)).differentiableAt
  refine (hr.comp_of_eq hK hKx).congr ?_
  have hF : Tendsto (fun z ↦ c' (f (c.symm z))) (𝓝 (c x)) (𝓝 (c' (f x))) :=
    (c'.continuousAt hc'fx).tendsto.comp hcont
  filter_upwards [hF.eventually (hG.hasStrictDerivAt.eventually_left_inverse hG'),
    hcont.eventually (c'.open_source.mem_nhds hc'fx)] with z hz hz'
  simpa only [Function.comp_apply, G, c'.left_inv hz'] using hz

end LocalCriteria

/-! ### Charts with holomorphic inverse -/

/-- **A homeomorphism onto an open subset of `ℂ` with holomorphic inverse is a holomorphic chart.**
On a complex curve, an open partial homeomorphism `e : X → ℂ` whose inverse is `C^n` on the target
belongs to the maximal `C^n` atlas. -/
theorem _root_.OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn_symm {n : ℕ∞ω}
    [IsManifold 𝓘(ℂ) n X] (e : OpenPartialHomeomorph X ℂ)
    (he : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) n e.symm e.target) : e ∈ maximalAtlas 𝓘(ℂ) n X := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact e.mem_maximalAtlas_of_contMDiffOn (contMDiffOn_zero_iff.2 e.continuousOn) he
  refine e.mem_maximalAtlas_of_contMDiffOn (fun x hx ↦ ?_) he
  let c := chartAt ℂ x
  have hc : c ∈ maximalAtlas 𝓘(ℂ) n X := chart_mem_maximalAtlas x
  have hxc : x ∈ c.source := mem_chart_source ℂ x
  -- The transition `f = c ∘ e.symm` is a holomorphic open partial homeomorphism of `ℂ`, so its
  -- inverse `e ∘ c.symm` is holomorphic, hence `C^n`.
  let f := e.symm ≫ₕ c
  have hf : ContDiffOn ℂ n f f.source := by
    rw [← contMDiffOn_iff_contDiffOn]
    exact (contMDiffOn_of_mem_maximalAtlas hc).comp (he.mono inter_subset_left)
      inter_subset_right
  have hex : e x ∈ f.source := e.toPartialEquiv.mem_symm_trans_source hx hxc
  have hcx : c x ∈ f.target := by
    simpa [f, e.left_inv hx] using f.map_source hex
  have hsymm : ContDiffAt ℂ n f.symm (c x) :=
    ((OpenPartialHomeomorph.differentiableOn_symm (hf.differentiableOn hn)).contDiffOn
      f.open_target).contDiffAt (f.open_target.mem_nhds hcx)
  refine ((hsymm.contMDiffAt.comp x (contMDiffAt_of_mem_maximalAtlas hc hxc)).congr_of_eventuallyEq
    ?_).contMDiffWithinAt
  filter_upwards [c.open_source.mem_nhds hxc] with y hy
  simp [f, c.left_inv hy]

end TauCeti

end
