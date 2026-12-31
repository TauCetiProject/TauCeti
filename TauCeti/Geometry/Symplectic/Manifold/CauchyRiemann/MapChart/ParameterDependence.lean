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
(`TauCeti.SobolevSection.expChart`), and families of pseudoholomorphic curves, such as the one given
by the implicit function theorem
(`TauCeti.SobolevSection.exists_parametrization_expChart_isPseudoholomorphic`), are smooth families
`ξ t` in this Banach space. This file proves that such a family is smooth in the parameter and the
point of the surface together: if `ξ` is `C^n` at `t₀` and the maps `exp_u (ξ t)` are
pseudoholomorphic for `t` near `t₀`, then `(t, y) ↦ exp_u (ξ t) (y)` is `C^n` at `(t₀, x)` for every
`x ∈ S` (`TauCeti.SobolevSection.contMDiffAt_expChart_of_isPseudoholomorphic`).

In a bundle chart of `u^* TN` and a chart of `N`, the curves `exp_u (ξ t)` are obtained from the
coordinates of `ξ t` by superposition with a smooth function. So they are a `C^n` family in
`W^{1,p} ∩ C⁰` of a small disc, of solutions of `∂ₛv + J(v) ∂ₜv = 0`, and the theorem for families
of solutions on a plane domain applies
(`TauCeti.ContinuousW1p.contDiffAt_uncurry_extendZero_of_cauchyRiemannSection_eq_zero`).

## Main results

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

/-- Around the coordinate of `x` there is a ball on which `exp_u ξ` has values in the chart of `N`
at `exp_u ξ (x)`. -/
private theorem exists_ball_mem_extChartAt_source (h : HasContinuousRepresentatives A volume p 1)
    {i : Fin A.n} {ξ : SobolevSection A volume p 1} (hξ : ξ ∈ (expChart hu h hU hr).source) {x : S}
    (hx : x ∈ A.dom i) :
    ∃ ρ > 0, ∀ z ∈ closedBall (A.chart i x) ρ, z ∈ A.image i ∧
      expChart hu h hU hr ξ ((A.chart i).symm z) ∈
        (extChartAt I' (expChart hu h hU hr ξ x)).source := by
  have hxi : A.chart i x ∈ A.image i := A.mem_image.2 (mem_image_of_mem _ hx)
  have hxt := A.image_subset_target_inter_preimage_baseSet i hxi
  have hc : ContinuousAt (fun z ↦ expReading hu hU hr i (z, A.coord i (toSection ξ) z))
      (A.chart i x) :=
    (contMDiffAt_expReading_coord hu hU hr h i hξ hxt.1 hxt.2).continuousAt.comp
      (f := fun z ↦ (z, A.coord i (toSection ξ) z)) (continuousAt_id.prodMk
        ((A.continuousOn_coord (continuous_toSection h ξ) i).continuousAt
          ((A.image i).isOpen.mem_nhds hxi)))
  have hv : expReading hu hU hr i (A.chart i x, A.coord i (toSection ξ) (A.chart i x)) =
      expChart hu h hU hr ξ x := by
    rw [expReading_coord hu hU hr h i ξ hxi, (A.chart i).left_inv (A.dom_subset_chart_source i hx)]
  have hev : ∀ᶠ z in 𝓝 (A.chart i x), z ∈ A.image i ∧ expReading hu hU hr i
      (z, A.coord i (toSection ξ) z) ∈ (extChartAt I' (expChart hu h hU hr ξ x)).source :=
    ((A.image i).isOpen.eventually_mem hxi).and
      (hc.eventually_mem (by rw [hv]; exact extChartAt_source_mem_nhds _))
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
    (J.contDiffOn_inChart a).continuousOn.comp_continuous (map_continuous _) fun z ↦ by
      rw [(hv z).1]
      exact (extChartAt I' a).map_source (hv z).2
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
  have heq : (WeakDerivStep.prev _ (curveReading hu hU hr h a hO ξ)).extendZero =ᶠ[𝓝 z]
      extChartAt I' a ∘ expChart hu h hU hr ξ ∘ (extChartAt 𝓘(ℝ, ℂ) (A.center i)).symm := by
    filter_upwards [O.isOpen.mem_nhds hzO] with w hw
    rw [extendZero_of_mem _ (subset_closure hw), (hv ⟨w, subset_closure hw⟩).1,
      extChartAt_model_symm_eq_chartAt_symm]
    rfl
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
  -- Read the curves on a small ball `O` and in the chart of `N` at `a`.
  obtain ⟨ρ, hρ, hball⟩ := exists_ball_mem_extChartAt_source hu hU hr h hsrc hx
  let O : Opens ℂ := ⟨ball (A.chart i x) ρ, isOpen_ball⟩
  have hcl : closure (O : Set ℂ) ⊆ closedBall (A.chart i x) ρ := closure_ball_subset_closedBall
  have : CompactSpace (closure (O : Set ℂ)) := isCompact_iff_compactSpace.1
    ((isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hcl)
  have hOi : closure (O : Set ℂ) ⊆ A.image i := fun z hz ↦ (hball z (hcl hz)).1
  have hO : O ≤ A.image i := fun z hz ↦ hOi (subset_closure hz)
  have hread := fun z hz ↦ contDiffAt_chartReading_and_mem_goodSet hu hU hr h hsrc
    (hball z (hcl hz)).1 (hball z (hcl hz)).2
  have hgood : ∀ᶠ t in 𝓝 t₀, ξ t ∈ goodSections hu hU hr h a hO :=
    hξ.continuousAt.eventually_mem ((isOpen_goodSections hu hU hr hO).mem_nhds
      ((mem_goodSections hu hU hr).2 fun z hz ↦ (hread z hz).2))
  have hxO : A.chart i x ∈ O := mem_ball_self hρ
  have hv {t : P} (ht : ξ t ∈ goodSections hu hU hr h a hO) := prev_curveReading hu hU hr hO hOi ht
  have hW {t : P} (ht : ξ t ∈ goodSections hu hU hr h a hO) (z : closure (O : Set ℂ)) :
      WeakDerivStep.prev _ (curveReading hu hU hr h a hO (ξ t)) z ∈ (extChartAt I' a).target := by
    rw [(hv ht z).1]
    exact (extChartAt I' a).map_source (hv ht z).2
  refine ⟨fun q ↦ (WeakDerivStep.prev _ (curveReading hu hU hr h a hO (ξ q.1))).extendZero q.2,
    ?_, ?_, ?_⟩
  · -- The readings form a family of zeros of the Cauchy–Riemann section on `O`.
    exact ContinuousW1p.contDiffAt_uncurry_extendZero_of_cauchyRiemannSection_eq_zero
      (J := J.inChart a) (by simpa [Complex.finrank_real_complex] using hp) hp_top
      (isOpen_extChartAt_target a)
      ((J.contDiffOn_inChart a).of_le (by exact_mod_cast le_top))
      (fun w hw ↦ J.inChart_comp_inChart a hw)
      (((contDiffAt_curveReading hu hU hr (h := h) hO fun z hz ↦ (hread z hz).1).of_le
        (by exact_mod_cast le_top)).comp t₀ hξ)
      (hgood.mono fun t ht ↦ ContinuousW1p.mem_mapsToSet.2 (hW ht))
      ((hgood.and hJ).mono fun t ht ↦
        cauchyRiemannSection_curveReading_eq_zero hu hU hr J hO hOi ht.1 ht.2) hxO
  · beta_reduce
    rw [extendZero_of_mem _ (subset_closure hxO)]
    exact hW hgood.self_of_nhds _
  · have hy : ∀ᶠ y in 𝓝 x, y ∈ A.dom i ∧ A.chart i y ∈ O :=
      ((A.isOpen_dom i).eventually_mem hx).and (((A.chart i).continuousAt
        (A.dom_subset_chart_source i hx)).eventually_mem (O.isOpen.mem_nhds hxO))
    filter_upwards [hgood.prod_nhds hy] with q hq
    have hvq := hv hq.1 ⟨_, subset_closure hq.2.2⟩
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
