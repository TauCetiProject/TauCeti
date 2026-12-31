/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.MapChart.Exponential
public import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann.SobolevFiber
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.ContinuousW1p
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.MapChart.Convergence
import TauCeti.Geometry.Symplectic.JHolomorphic.ParameterDependence

/-!
# Smooth families of pseudoholomorphic curves

Let `u : S → N` be a smooth map from a closed Riemann surface to a manifold with an almost complex
structure `J`, and let `2 < p < ∞`. In the exponential chart at `u`, the maps near `u` are the maps
`exp_u ξ` for small sections `ξ` in the Banach space `W^{1,p}(u^* TN)`
(`TauCeti.SobolevSection.expChart`), and a family of maps near `u` is a family `ξ t` in this Banach
space. A family of pseudoholomorphic curves need not depend smoothly on `t`; the one given by the
implicit function theorem
(`TauCeti.SobolevSection.exists_parametrization_expChart_isPseudoholomorphic`) is smooth as a map to
the Banach space. This file proves that a family of pseudoholomorphic curves which is smooth in this
sense is smooth in the parameter and the point of the surface together: if `ξ` is `C^n` at `t₀` and
the maps `exp_u (ξ t)` are pseudoholomorphic for `t` near `t₀`, then `(t, y) ↦ exp_u (ξ t) (y)` is
`C^n` at `(t₀, x)` for every `x ∈ S`
(`TauCeti.SobolevSection.contMDiffAt_expChart_of_isPseudoholomorphic`).

In a bundle chart of `u^* TN` and a chart of `N`, the curves `exp_u (ξ t)` are obtained from the
coordinates of `ξ t` by superposition with a smooth function. So they are a `C^n` family in
`W^{1,p} ∩ C⁰` of a small disc, of solutions of `∂ₛv + J(v) ∂ₜv = 0`, and the theorem for families
of solutions on a plane domain applies
(`TauCeti.ContinuousW1p.contDiffAt_uncurry_extendZero_of_cauchyRiemannSection_eq_zero`).

The same readings compare the topologies on the set of curves: on the `ξ` for which `exp_u ξ` is
pseudoholomorphic, the topology of `W^{1,p}` controls the derivatives of all orders of `exp_u ξ` in
charts (`TauCeti.SobolevSection.continuousOn_iteratedFDeriv_expChart_of_isPseudoholomorphic`). In
particular, `W^{1,p}` convergence of pseudoholomorphic curves is `C^∞` convergence.

## Main results

* `TauCeti.SobolevSection.continuousOn_iteratedFDeriv_expChart_of_isPseudoholomorphic`: the
  derivatives of `exp_u ξ` in charts are continuous in `ξ` and the point, among the `ξ` for which
  `exp_u ξ` is pseudoholomorphic.
* `TauCeti.SobolevSection.contMDiffAt_expChart_of_isPseudoholomorphic`: families of
  pseudoholomorphic curves are smooth jointly in the parameter and the point.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition, AMS
  Colloquium Publications 52 (2012), Section 3.1 (the space of curves near a curve) and Appendix B.4
  (elliptic regularity).
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Metric Module Set TopologicalSpace
open ContinuousMap (extendZero_of_mem)
open scoped Manifold ContDiff ENNReal Topology TauCeti.ComplexManifold

namespace TauCeti

namespace SobolevSection

section Reading

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] [T2Space N]
  [RiemannianBundle (fun y : N ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' ∞ E' (fun y : N ↦ TangentSpace I' y)]
  {u : C(S, N)} (hu : ContMDiff 𝓘(ℝ, ℂ) I' ∞ u)
  {A : FiniteBundleAtlas ℂ S E' ((u : S → N) *ᵖ (TangentSpace I' : N → Type _))}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {U : Set N} {r : ℝ} (hU : IsOpen U)
  (hr : ∀ q ∈ U, Manifold.IsNormalDomain I' N q (Metric.ball 0 r))

/-- The exponential reading in the bundle chart `i`, in the chart of `N` at `a`: the map `Θ` such
that `exp_u ξ` is `z ↦ Θ (z, ξ z)` in the coordinates of the chart `i` and of the chart at `a`. -/
private def chartReading (a : N) (i : Fin A.n) : ℂ × E' → E' :=
  extChartAt I' a ∘ expReading hu hU hr i

/-- The coordinates near which `chartReading` is `C¹` with values in the chart at `a`. -/
private def goodSet (a : N) (i : Fin A.n) : Set (ℂ × E') :=
  interior {q | ContDiffAt ℝ 1 (chartReading hu hU hr a i) q ∧
    expReading hu hU hr i q ∈ (extChartAt I' a).source}

private theorem contDiffAt_chartReading_and_mem_goodSet
    (h : HasContinuousRepresentatives A volume p 1) {a : N} {i : Fin A.n}
    {ξ : SobolevSection A volume p 1} (hξ : ξ ∈ (expChart hu h hU hr).source) {z : ℂ}
    (hz : z ∈ A.image i)
    (hza : expChart hu h hU hr ξ ((A.chart i).symm z) ∈ (extChartAt I' a).source) :
    ContDiffAt ℝ ∞ (chartReading hu hU hr a i) (z, A.coord i (toSection ξ) z) ∧
      (z, A.coord i (toSection ξ) z) ∈ goodSet hu hU hr a i := by
  have hzt := A.image_subset_target_inter_preimage_baseSet i hz
  have hs := contMDiffAt_expReading_coord hu hU hr h i hξ hzt.1 hzt.2
  rw [← expReading_coord hu hU hr h i ξ hz] at hza
  have hΘ : ContDiffAt ℝ ∞ (chartReading hu hU hr a i) (z, A.coord i (toSection ξ) z) :=
    contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_extChartAt' (by
      rwa [← extChartAt_source I'])).comp _ hs)
  exact ⟨hΘ, mem_interior_iff_mem_nhds.2 (((hΘ.of_le (by simp)).eventually (by simp)).and
    (hs.continuousAt.eventually_mem ((isOpen_extChartAt_source a).mem_nhds hza)))⟩

/-- If `exp_u ξ` sends the point with coordinate `z₀` to the chart of `N` at `a`, then it does so on
a ball about `z₀`. -/
private theorem exists_ball_mem_extChartAt_source (h : HasContinuousRepresentatives A volume p 1)
    {a : N} {i : Fin A.n} {ξ : SobolevSection A volume p 1} (hξ : ξ ∈ (expChart hu h hU hr).source)
    {z₀ : ℂ} (hz₀ : z₀ ∈ A.image i)
    (ha : expChart hu h hU hr ξ ((A.chart i).symm z₀) ∈ (extChartAt I' a).source) :
    ∃ ρ > 0, ∀ z ∈ closedBall z₀ ρ, z ∈ A.image i ∧
      expChart hu h hU hr ξ ((A.chart i).symm z) ∈ (extChartAt I' a).source := by
  have hzt := A.image_subset_target_inter_preimage_baseSet i hz₀
  have hc : ContinuousAt (fun z ↦ expReading hu hU hr i (z, A.coord i (toSection ξ) z)) z₀ :=
    (contMDiffAt_expReading_coord hu hU hr h i hξ hzt.1 hzt.2).continuousAt.comp
      (f := fun z ↦ (z, A.coord i (toSection ξ) z)) (continuousAt_id.prodMk
        ((A.continuousOn_coord (continuous_toSection h ξ) i).continuousAt
          ((A.image i).isOpen.mem_nhds hz₀)))
  have hev : ∀ᶠ z in 𝓝 z₀, z ∈ A.image i ∧ expReading hu hU hr i
      (z, A.coord i (toSection ξ) z) ∈ (extChartAt I' a).source :=
    ((A.image i).isOpen.eventually_mem hz₀).and (hc.eventually_mem (by
      rw [expReading_coord hu hU hr h i ξ hz₀]
      exact (isOpen_extChartAt_source a).mem_nhds ha))
  obtain ⟨ρ, hρ, hball⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 hev
  refine ⟨ρ, hρ, fun z hz ↦ ⟨(hball hz).1, ?_⟩⟩
  rw [← expReading_coord hu hU hr h i ξ (hball hz).1]
  exact (hball hz).2

variable {O : Opens ℂ} [CompactSpace (closure (O : Set ℂ))]

/-- The reading of `exp_u ξ` on the open subset `O` of the image of the bundle chart `i` and in the
chart of `N` at `a`, as an element of `W^{1,p} ∩ C⁰`. -/
private def curveReading (h : HasContinuousRepresentatives A volume p 1) (a : N) {i : Fin A.n}
    (hO : O ≤ A.image i) (ξ : SobolevSection A volume p 1) : ContinuousW1p volume O p E' :=
  ContinuousW1p.superposition (chartReading hu hU hr a i)
    (ContinuousW1p.idProd (ContinuousW1p.restrictL hO (coordContinuousW1pL h i ξ)))

variable {h : HasContinuousRepresentatives A volume p 1} {a : N} {i : Fin A.n}

omit [I'.Boundaryless] [T2Space N] [RiemannianBundle (fun y : N ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' ∞ E' (fun y : N ↦ TangentSpace I' y)] in
private theorem prev_idProd_restrictL_coordContinuousW1pL (hO : O ≤ A.image i)
    (ξ : SobolevSection A volume p 1) (z : closure (O : Set ℂ)) :
    WeakDerivStep.prev _ (ContinuousW1p.idProd
      (ContinuousW1p.restrictL hO (coordContinuousW1pL h i ξ))) z =
        (z.val, A.coord i (toSection ξ) z) := by
  rw [ContinuousW1p.prev_idProd_apply, ContinuousW1p.prev_restrictL_apply,
    prev_coordContinuousW1pL_apply]

/-- The elements whose coordinates over the closure of `O` stay in `goodSet`. -/
private def goodSections (h : HasContinuousRepresentatives A volume p 1) (a : N) {i : Fin A.n}
    (hO : O ≤ A.image i) : Set (SobolevSection A volume p 1) :=
  {ξ | ContinuousW1p.idProd (ContinuousW1p.restrictL hO (coordContinuousW1pL h i ξ)) ∈
    ContinuousW1p.mapsToSet (goodSet hu hU hr a i)}

private theorem isOpen_goodSections (hO : O ≤ A.image i) :
    IsOpen (goodSections hu hU hr h a hO) :=
  (ContinuousW1p.isOpen_mapsToSet isOpen_interior).preimage
    ((ContinuousW1p.contDiff_idProd (μ := volume) (Ω := O) (p := p) (F := E') (n := 0)
      ).continuous.comp ((ContinuousW1p.restrictL hO).continuous.comp
        (coordContinuousW1pL h i).continuous))

private theorem mem_goodSections {hO : O ≤ A.image i} {ξ : SobolevSection A volume p 1} :
    ξ ∈ goodSections hu hU hr h a hO ↔
      ∀ z ∈ closure (O : Set ℂ), (z, A.coord i (toSection ξ) z) ∈ goodSet hu hU hr a i := by
  simp only [goodSections, mem_ofPred_eq, ContinuousW1p.mem_mapsToSet,
    prev_idProd_restrictL_coordContinuousW1pL, Subtype.forall]

/-- The values of `curveReading` are the values of `exp_u ξ` in the charts. -/
private theorem prev_curveReading (hO : O ≤ A.image i) (hOi : closure (O : Set ℂ) ⊆ A.image i)
    {ξ : SobolevSection A volume p 1} (hξ : ξ ∈ goodSections hu hU hr h a hO)
    (z : closure (O : Set ℂ)) :
    WeakDerivStep.prev _ (curveReading hu hU hr h a hO ξ) z =
        extChartAt I' a (expChart hu h hU hr ξ ((A.chart i).symm z)) ∧
      expChart hu h hU hr ξ ((A.chart i).symm z) ∈ (extChartAt I' a).source := by
  have hg := fun z hz ↦ interior_subset ((mem_goodSections hu hU hr).1 hξ z hz)
  have hv := expReading_coord hu hU hr h i ξ (hOi z.property)
  constructor
  · rw [curveReading, ContinuousW1p.prev_superposition_apply fun z ↦ by
      rw [prev_idProd_restrictL_coordContinuousW1pL]
      exact (hg z z.property).1, prev_idProd_restrictL_coordContinuousW1pL, chartReading,
      Function.comp_apply, hv]
  · rw [← hv]
    exact (hg z z.property).2

/-- The values of `curveReading` are in the target of the chart of `N` at `a`. -/
private theorem curveReading_mem_mapsToSet (hO : O ≤ A.image i)
    (hOi : closure (O : Set ℂ) ⊆ A.image i) {ξ : SobolevSection A volume p 1}
    (hξ : ξ ∈ goodSections hu hU hr h a hO) :
    curveReading hu hU hr h a hO ξ ∈ ContinuousW1p.mapsToSet (extChartAt I' a).target :=
  ContinuousW1p.mem_mapsToSet.2 fun z ↦ by
    have hv := prev_curveReading hu hU hr hO hOi hξ z
    rw [hv.1]
    exact (extChartAt I' a).map_source hv.2

/-- On `O`, the function `curveReading` is `exp_u ξ` read in the charts. -/
private theorem extendZero_curveReading_eventuallyEq (hO : O ≤ A.image i)
    (hOi : closure (O : Set ℂ) ⊆ A.image i) {ξ : SobolevSection A volume p 1}
    (hξ : ξ ∈ goodSections hu hU hr h a hO) {z : ℂ} (hz : z ∈ O) :
    (WeakDerivStep.prev _ (curveReading hu hU hr h a hO ξ)).extendZero =ᶠ[𝓝 z]
      extChartAt I' a ∘ expChart hu h hU hr ξ ∘ (extChartAt 𝓘(ℝ, ℂ) (A.center i)).symm := by
  filter_upwards [O.isOpen.mem_nhds hz] with w hw
  rw [extendZero_of_mem _ (subset_closure hw),
    (prev_curveReading hu hU hr hO hOi hξ ⟨w, subset_closure hw⟩).1,
    extChartAt_model_symm_eq_chartAt_symm]
  rfl

/-- The reading depends smoothly on the section. -/
private theorem contDiffAt_curveReading (hO : O ≤ A.image i) {ξ : SobolevSection A volume p 1}
    (hξ : ∀ z ∈ closure (O : Set ℂ),
      ContDiffAt ℝ ∞ (chartReading hu hU hr a i) (z, A.coord i (toSection ξ) z)) :
    ContDiffAt ℝ ∞ (curveReading hu hU hr h a hO) ξ := by
  have hL := ((ContinuousW1p.restrictL hO).comp (coordContinuousW1pL h i)).contDiff.contDiffAt
    (n := ∞) (x := ξ)
  refine (ContinuousW1p.contDiffAt_superposition_idProd (n := ⊤) fun z ↦ ?_).comp ξ hL
  have hz := prev_idProd_restrictL_coordContinuousW1pL (h := h) hO ξ z
  rw [ContinuousW1p.prev_idProd_apply] at hz
  rw [hz]
  exact hξ z z.property

/-- The readings of pseudoholomorphic curves are zeros of the Cauchy–Riemann section. -/
private theorem cauchyRiemannSection_curveReading_eq_zero (J : SmoothAlmostComplexStructure I' N)
    (hO : O ≤ A.image i) (hOi : closure (O : Set ℂ) ⊆ A.image i)
    {ξ : SobolevSection A volume p 1} (hξ : ξ ∈ goodSections hu hU hr h a hO)
    (hJξ : IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J
      (expChart hu h hU hr ξ)) :
    ContinuousW1p.cauchyRiemannSection (ContinuousLinearMap.lsmul ℝ ℂ Complex.I) (J.inChart a)
      (curveReading hu hU hr h a hO ξ) = 0 := by
  have hv := prev_curveReading hu hU hr hO hOi hξ
  have hc : Continuous fun z ↦
      J.inChart a (WeakDerivStep.prev _ (curveReading hu hU hr h a hO ξ) z) :=
    (J.contDiffOn_inChart a).continuousOn.comp_continuous (map_continuous _)
      (ContinuousW1p.mem_mapsToSet.1 (curveReading_mem_mapsToSet hu hU hr hO hOi hξ))
  refine (Lp.eq_zero_iff_ae_eq_zero).2 ?_
  filter_upwards [ContinuousW1p.cauchyRiemannSection_ae_eq_cauchyRiemannOperator_of_differentiableAt
    (ContinuousLinearMap.lsmul ℝ ℂ Complex.I) hc, ae_restrict_mem O.isOpen.measurableSet]
    with z hz hzO
  have hzt : z ∈ (extChartAt 𝓘(ℝ, ℂ) (A.center i)).target :=
    A.image_subset_extChartAt_target i (hO hzO)
  have hza : expChart hu h hU hr ξ ((extChartAt 𝓘(ℝ, ℂ) (A.center i)).symm z) ∈
      (extChartAt I' a).source := by
    rw [extChartAt_model_symm_eq_chartAt_symm]
    exact (hv ⟨z, subset_closure hzO⟩).2
  have heq := extendZero_curveReading_eventuallyEq hu hU hr hO hOi hξ hzO
  have hd : DifferentiableAt ℝ
      (extChartAt I' a ∘ expChart hu h hU hr ξ ∘ (extChartAt 𝓘(ℝ, ℂ) (A.center i)).symm) z :=
    mdifferentiableAt_iff_differentiableAt.1 <|
      ((contMDiffAt_extChartAt' (n := 1) (by rwa [← extChartAt_source I'])).mdifferentiableAt
        one_ne_zero).comp z ((hJξ.isPseudoholomorphicAt _).mdifferentiableAt.comp z
          ((mdifferentiableWithinAt_extChartAt_symm hzt).mdifferentiableAt (by simp)))
  have h0 := (hJξ.isPseudoholomorphicAt
    _).cauchyRiemannOperator_extChartAt_comp_eq_zero_of_mem a hzt hza
  rw [hz (hd.congr_of_eventuallyEq heq), Pi.zero_apply]
  ext v
  have h1 := DFunLike.congr_fun h0 v
  simp only [cauchyRiemannOperator_apply,
    SmoothAlmostComplexStructure.inChart_ofComplexManifold hzt] at h1 ⊢
  rw [heq.fderiv_eq, heq.eq_of_nhds]
  simpa using h1

/-- If `exp_u ξ` sends the point with coordinate `z₀` to the chart of `N` at `a`, then the maps near
`exp_u ξ` can be read in the charts on an open set around `z₀`, and the reading is smooth in the
section. -/
private theorem exists_opens_goodSections_mem_nhds (h : HasContinuousRepresentatives A volume p 1)
    {a : N} {i : Fin A.n} {ξ : SobolevSection A volume p 1} (hξ : ξ ∈ (expChart hu h hU hr).source)
    {z₀ : ℂ} (hz₀ : z₀ ∈ A.image i)
    (ha : expChart hu h hU hr ξ ((A.chart i).symm z₀) ∈ (extChartAt I' a).source) :
    ∃ (O : Opens ℂ) (_ : CompactSpace (closure (O : Set ℂ))) (hO : O ≤ A.image i),
      z₀ ∈ O ∧ closure (O : Set ℂ) ⊆ A.image i ∧ goodSections hu hU hr h a hO ∈ 𝓝 ξ ∧
        ContDiffAt ℝ ∞ (curveReading hu hU hr h a hO) ξ := by
  obtain ⟨ρ, hρ, hball⟩ := exists_ball_mem_extChartAt_source hu hU hr h hξ hz₀ ha
  let O : Opens ℂ := ⟨ball z₀ ρ, isOpen_ball⟩
  have hcl : closure (O : Set ℂ) ⊆ closedBall z₀ ρ := closure_ball_subset_closedBall
  have : CompactSpace (closure (O : Set ℂ)) := isCompact_iff_compactSpace.1
    ((isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hcl)
  have hOi : closure (O : Set ℂ) ⊆ A.image i := fun z hz ↦ (hball z (hcl hz)).1
  have hO : O ≤ A.image i := fun z hz ↦ hOi (subset_closure hz)
  have hread := fun z hz ↦ contDiffAt_chartReading_and_mem_goodSet hu hU hr h hξ
    (hball z (hcl hz)).1 (hball z (hcl hz)).2
  exact ⟨O, this, hO, mem_ball_self hρ, hOi, (isOpen_goodSections hu hU hr hO).mem_nhds
    ((mem_goodSections hu hU hr).2 fun z hz ↦ (hread z hz).2),
    contDiffAt_curveReading hu hU hr hO fun z hz ↦ (hread z hz).1⟩

/-- **The `W^{1,p}` topology controls all derivatives of pseudoholomorphic curves.** Let
`2 < p < ∞`. Consider the pairs `(ξ, z)` of an element `ξ` of the source of the exponential chart at
`u` for which `exp_u ξ` is pseudoholomorphic, and a coordinate `z` in the image of the bundle chart
`i` of a point which `exp_u ξ` sends to the chart of `N` at `a`. On these pairs, the derivative of
order `k` at `z` of `exp_u ξ`, read in the charts, is continuous in `(ξ, z)`. In particular, let `u`
be pseudoholomorphic and let `0` be in the source of the exponential chart. If `ξ → 0` in `W^{1,p}`
through elements of the source for which `exp_u ξ` is pseudoholomorphic, then the maps `exp_u ξ`
converge to `u` in `C^∞`. -/
theorem continuousOn_iteratedFDeriv_expChart_of_isPseudoholomorphic
    (hp : (finrank ℝ ℂ : ℝ≥0∞) < p) (hp_top : p ≠ ⊤) (J : SmoothAlmostComplexStructure I' N)
    (a : N) (i : Fin A.n) (k : ℕ) :
    letI e := expChart (A := A) (p := p) hu (.of_finrank_lt hp) hU hr
    ContinuousOn (fun q : SobolevSection A volume p 1 × ℂ ↦ iteratedFDeriv ℝ k
        (extChartAt I' a ∘ e q.1 ∘ (extChartAt 𝓘(ℝ, ℂ) (A.center i)).symm) q.2)
      {q | (q.1 ∈ e.source ∧
          IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J (e q.1)) ∧
        q.2 ∈ A.image i ∧ e q.1 ((A.chart i).symm q.2) ∈ (extChartAt I' a).source} := by
  rintro ⟨ξ, z₀⟩ ⟨⟨hsrc, hJξ⟩, hz₀, ha⟩
  obtain ⟨O, _, hO, hz₀O, hOi, hgood, hread⟩ :=
    exists_opens_goodSections_mem_nhds hu hU hr (.of_finrank_lt hp) hsrc hz₀ ha
  have key := ContinuousW1p.continuousOn_iteratedFDeriv_extendZero (p := p) (Ω := O) (i := k)
    (by simpa [Complex.finrank_real_complex] using hp) hp_top (isOpen_extChartAt_target a)
    ((J.contDiffOn_inChart a).of_le (by exact_mod_cast le_top))
    (fun w hw ↦ J.inChart_comp_inChart a hw)
  -- Near `(ξ, z₀)`, the derivatives are those of the readings, which are zeros of the section.
  refine (continuousWithinAt_inter (prod_mem_nhds hgood (O.isOpen.mem_nhds hz₀O))).1 ?_
  have hzero {ζ : SobolevSection A volume p 1}
      (hζ : ζ ∈ goodSections hu hU hr (.of_finrank_lt hp) a hO)
      (hJζ : IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J
        (expChart hu (.of_finrank_lt hp) hU hr ζ)) :=
    And.intro (curveReading_mem_mapsToSet hu hU hr hO hOi hζ)
      (cauchyRiemannSection_curveReading_eq_zero hu hU hr J hO hOi hζ hJζ)
  have hξ := mem_of_mem_nhds hgood
  refine ContinuousWithinAt.congr (f := fun q : SobolevSection A volume p 1 × ℂ ↦
      iteratedFDeriv ℝ k (WeakDerivStep.prev _
        (curveReading hu hU hr (.of_finrank_lt hp) a hO q.1)).extendZero q.2) ?_
    (fun q hq ↦ ((extendZero_curveReading_eventuallyEq hu hU hr hO hOi hq.2.1 hq.2.2).iteratedFDeriv
      ℝ k).eq_of_nhds.symm)
    ((extendZero_curveReading_eventuallyEq hu hU hr hO hOi hξ hz₀O).iteratedFDeriv
      ℝ k).eq_of_nhds.symm
  exact (key _ ⟨hzero hξ hJξ, hz₀O⟩).comp (f := fun q : SobolevSection A volume p 1 × ℂ ↦
      (curveReading hu hU hr (.of_finrank_lt hp) a hO q.1, q.2)) (x := (ξ, z₀))
    ((hread.continuousAt.comp continuousAt_fst).prodMk continuousAt_snd).continuousWithinAt
    fun q hq ↦ ⟨hzero hq.2.1 hq.1.1.2, hq.2.2⟩

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- In the coordinates of the bundle chart `i` and of the chart of `N` at `exp_u (ξ t₀) (x)`, a
family of pseudoholomorphic curves is given near `(t₀, x)` by a function of class `C^n`. -/
private theorem exists_contDiffAt_reading (hp : (finrank ℝ ℂ : ℝ≥0∞) < p) (hp_top : p ≠ ⊤)
    (J : SmoothAlmostComplexStructure I' N) {ξ : P → SobolevSection A volume p 1} {t₀ : P} {n : ℕ∞}
    (hξ : ContDiffAt ℝ n ξ t₀) (hsrc : ξ t₀ ∈ (expChart hu h hU hr).source)
    (hJ : ∀ᶠ t in 𝓝 t₀, IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J
      (expChart hu h hU hr (ξ t))) {x : S} (hx : x ∈ A.dom i) :
    letI a := expChart hu h hU hr (ξ t₀) x
    ∃ f : P × ℂ → E', ContDiffAt ℝ n f (t₀, A.chart i x) ∧
      f (t₀, A.chart i x) ∈ (extChartAt I' a).target ∧ ∀ᶠ q : P × S in 𝓝 (t₀, x),
        (extChartAt I' a).symm (f (q.1, A.chart i q.2)) = expChart hu h hU hr (ξ q.1) q.2 := by
  set a := expChart hu h hU hr (ξ t₀) x
  have hxi : A.chart i x ∈ A.image i := A.mem_image.2 (mem_image_of_mem _ hx)
  -- Read the curves on a small open set `O` and in the chart of `N` at `a`.
  obtain ⟨O, _, hO, hxO, hOi, hgood₀, hread⟩ := exists_opens_goodSections_mem_nhds hu hU hr h
    (a := a) hsrc hxi (by
      rw [(A.chart i).left_inv (A.dom_subset_chart_source i hx)]
      exact mem_extChartAt_source a)
  have hgood : ∀ᶠ t in 𝓝 t₀, ξ t ∈ goodSections hu hU hr h a hO :=
    hξ.continuousAt.eventually_mem hgood₀
  refine ⟨fun q ↦ (WeakDerivStep.prev _ (curveReading hu hU hr h a hO (ξ q.1))).extendZero q.2,
    ?_, ?_, ?_⟩
  · -- The readings form a family of zeros of the Cauchy–Riemann section on `O`.
    exact ContinuousW1p.contDiffAt_uncurry_extendZero_of_cauchyRiemannSection_eq_zero
      (J := J.inChart a) (by simpa [Complex.finrank_real_complex] using hp) hp_top
      (isOpen_extChartAt_target a)
      ((J.contDiffOn_inChart a).of_le (by exact_mod_cast le_top))
      (fun w hw ↦ J.inChart_comp_inChart a hw)
      ((hread.of_le (by exact_mod_cast le_top)).comp t₀ hξ)
      (hgood.mono fun t ht ↦ curveReading_mem_mapsToSet hu hU hr hO hOi ht)
      ((hgood.and hJ).mono fun t ht ↦
        cauchyRiemannSection_curveReading_eq_zero hu hU hr J hO hOi ht.1 ht.2) hxO
  · beta_reduce
    rw [extendZero_of_mem _ (subset_closure hxO)]
    exact ContinuousW1p.mem_mapsToSet.1
      (curveReading_mem_mapsToSet hu hU hr hO hOi hgood.self_of_nhds) _
  · have hy : ∀ᶠ y in 𝓝 x, y ∈ A.dom i ∧ A.chart i y ∈ O :=
      ((A.isOpen_dom i).eventually_mem hx).and (((A.chart i).continuousAt
        (A.dom_subset_chart_source i hx)).eventually_mem (O.isOpen.mem_nhds hxO))
    filter_upwards [hgood.prod_nhds hy] with q hq
    have hvq := prev_curveReading hu hU hr hO hOi hq.1 ⟨_, subset_closure hq.2.2⟩
    rw [extendZero_of_mem _ (subset_closure hq.2.2), hvq.1, (extChartAt I' a).left_inv hvq.2,
      (A.chart i).left_inv (A.dom_subset_chart_source i hq.2.1)]

/-- **Families of pseudoholomorphic curves are smooth jointly in the parameter and the point.** Let
`2 < p < ∞`, and let `ξ t` be a family of elements of `W^{1,p}(u^* TN)` which is `C^n`, `n ≤ ∞`, at
`t₀`, as a map from a finite-dimensional space to `W^{1,p}(u^* TN)`. If `ξ t₀` is in the source of
the exponential chart at `u` and the maps `exp_u (ξ t)` are pseudoholomorphic for `t` near `t₀`,
then `(t, y) ↦ exp_u (ξ t) (y)` is `C^n` at `(t₀, x)` for every point `x` of the surface. -/
theorem contMDiffAt_expChart_of_isPseudoholomorphic (hp : (finrank ℝ ℂ : ℝ≥0∞) < p)
    (hp_top : p ≠ ⊤) (J : SmoothAlmostComplexStructure I' N) {ξ : P → SobolevSection A volume p 1}
    {t₀ : P} {n : ℕ∞} (hξ : ContDiffAt ℝ n ξ t₀)
    (hsrc : ξ t₀ ∈ (expChart hu (.of_finrank_lt hp) hU hr).source)
    (hJ : ∀ᶠ t in 𝓝 t₀, IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J
      (expChart hu (.of_finrank_lt hp) hU hr (ξ t))) (x : S) :
    ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, ℂ)) I' n
      (fun q : P × S ↦ expChart hu (.of_finrank_lt hp) hU hr (ξ q.1) q.2) (t₀, x) := by
  obtain ⟨i, hx⟩ := A.exists_mem_dom x
  obtain ⟨f, hf, hft, hev⟩ := exists_contDiffAt_reading hu hU hr hp hp_top J hξ hsrc hJ hx
  have hn : (n : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) := by exact_mod_cast le_top
  have hchart : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) n (A.chart i) x :=
    ((contMDiffOn_chart (I := 𝓘(ℝ, ℂ)) (n := ((⊤ : ℕ∞) : ℕ∞ω)) (x := A.center i)).contMDiffAt
      ((A.chart i).open_source.mem_nhds (A.dom_subset_chart_source i hx))).of_le hn
  have hin : ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, P × ℂ) n
      (fun q : P × S ↦ (q.1, A.chart i q.2)) (t₀, x) :=
    contMDiffAt_fst.prodMk_space (hchart.comp (t₀, x) contMDiffAt_snd)
  have hsymm := ((contMDiffOn_extChartAt_symm (I := I') (n := ((⊤ : ℕ∞) : ℕ∞ω))
    (expChart hu (.of_finrank_lt hp) hU hr (ξ t₀) x)).contMDiffAt
      ((isOpen_extChartAt_target _).mem_nhds hft)).of_le hn
  exact (hsymm.comp (t₀, x) (hf.contMDiffAt.comp (t₀, x) hin)).congr_of_eventuallyEq
    (hev.mono fun q hq ↦ hq.symm)

end Reading

end SobolevSection

end TauCeti
