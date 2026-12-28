/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.InvariantGraph.Section
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Incidence
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Incidence.Rigidity

/-!
# Small invariant normal graphs over a curve with nonzero incidence sign

Let `f : S → X` be an embedding of a compact Riemann surface in an almost complex manifold `(X, J)`
which is pseudoholomorphic, with complex normal bundle `N`, and let `Θ` be a smooth map from the
total space of `N` to `X` which parametrizes a neighbourhood of `f`. We show that if the incidence
sign of `f` at finitely many points `x i` of `S` is nonzero, then the only section `s` of `N` with
small first derivatives which vanishes at the points and whose graph `y ↦ Θ (s y)` has `J`-invariant
tangent planes is `s = 0`
(`TauCeti.SmoothEmbedding.exists_pos_forall_eq_zero_of_mapsTo_range_mfderiv`).

The projection `R` of `f^*TX` to `N` vanishes on the tangent planes of `f` and turns the linearized
Cauchy–Riemann operator of `f` into the normal operator. So the section `t = R (dΘ s)` of `N`, which
determines `s`, almost solves the equation of the normal operator
(`TauCeti.eventually_norm_inCoordinates_comp_linearization_le`), and `t` vanishes at the points.
Because the normal operator together with the evaluation at the points is injective, `t = 0`
(`TauCeti.IsRealCauchyRiemannOperator.exists_pos_forall_eq_zero_of_norm_coord_le`).

## Main results

* `TauCeti.SmoothEmbedding.exists_pos_forall_eq_zero_of_mapsTo_range_mfderiv`: small normal graphs
  through the points with invariant tangent planes are trivial.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition, AMS
  Colloquium Publications 52 (2012), Sections 3.1 and 3.4.
* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  44 (1996), 818–893.
-/

public section

noncomputable section

open Bundle Set Module MeasureTheory Filter TauCeti.SmoothAlmostComplexStructure
open scoped Manifold ContDiff ENNReal Topology TauCeti.ComplexManifold

namespace TauCeti.SmoothEmbedding

variable {V P H' S X : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ V H'} [I'.Boundaryless]
  [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S]
  [TopologicalSpace X] [ChartedSpace H' X] [IsManifold I' ∞ X]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ P = 2 * finrank ℂ G)]
  (f : SmoothEmbedding 𝓘(ℝ, ℂ) I' ∞ S X) (J : SmoothAlmostComplexStructure I' X)
  (hn : (∞ : ℕ∞ω) ≠ 0) (hdim : finrank ℝ P = finrank ℝ V - finrank ℝ ℂ)
  (hJ : ∀ x, MapsTo (J (f x)) (f.isImmersion.tangentRange x hn) (f.isImmersion.tangentRange x hn))

/-- The complex structure `J_N` on the normal bundle of `f`. -/
local notation "JN" => (f.normalComplexStructure hn J hdim hJ)

/-- The smooth structure of the complex normal bundle, as a real vector bundle. -/
local notation "hNs" => (f.contMDiffVectorBundle_normalComplexStructure hn J G
  (m := ∞) (by simp) hdim hJ)

/-- The projection of the pullback of the tangent bundle of `X` to the complex normal bundle. -/
private def toNormalFiber (y : S) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    ((f.toContMDiffMap : S → X) *ᵖ (TangentSpace I')) y →L[ℝ] (JN).Fiber y :=
  letI := f.normalSpaceFiberBundle hn hdim
  letI := f.normalSpaceVectorBundle hn hdim
  (((JN).fiberEquiv y).symm : f.isImmersion.NormalSpace y hn →L[ℝ] (JN).Fiber y).comp
    (f.isImmersion.normalClassL y hn)

omit [I'.Boundaryless] in
private theorem fiberEquiv_toNormalFiber (y : S)
    (e : ((f.toContMDiffMap : S → X) *ᵖ (TangentSpace I')) y) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    (JN).fiberEquiv y (f.toNormalFiber J hn hdim hJ y e) = f.isImmersion.normalClass y hn e := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  exact (((JN).fiberEquiv y).apply_symm_apply _).trans
    (Manifold.IsImmersion.normalClassL_apply _ _ _ _)

omit [I'.Boundaryless] in
private theorem contMDiff_toNormalFiber :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    letI := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
    ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, V →L[ℝ] G)) ∞ fun y ↦
      TotalSpace.mk' (V →L[ℝ] G) (E := fun y ↦
        ((f.toContMDiffMap : S → X) *ᵖ (TangentSpace I')) y →L[ℝ] (JN).Fiber y) y
        (f.toNormalFiber J hn hdim hJ y) := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
  have hm : (∞ : ℕ∞ω) + 1 ≤ (∞ : ℕ∞ω) := by simp
  have : IsManifold 𝓘(ℝ, ℂ) ((∞ : ℕ∞ω) + 1) S := .of_le hm
  have : IsManifold I' ((∞ : ℕ∞ω) + 1) X := .of_le hm
  let := f.normalSpaceContMDiffVectorBundle hn hm hdim
  have hJN := f.contMDiff_normalComplexStructure hn J hm hdim hJ
  have hQ := f.contMDiff_normalClassL hn hm hdim
  have hI := (JN).contMDiff_hom_fiberEquiv_symm G hJN
  exact fun y ↦ (hI y).clm_bundle_comp
    (V₁ := (f.toContMDiffMap : S → X) *ᵖ (TangentSpace I')) (hQ y)

variable [RiemannianBundle (fun y : X ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' ∞ V (fun y : X ↦ TangentSpace I' y)]

/-- The normal operator on the projection of an ambient section. -/
private theorem normalCauchyRiemannOperator_toNormalFiber
    (hf : IsPseudoholomorphic (ofComplexManifold ℂ S) J f)
    {ξ : Π y, ((f.toContMDiffMap : S → X) *ᵖ (TangentSpace I')) y} {y : S}
    (hξ : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, V))
      (fun y ↦ TotalSpace.mk' V (E := (f.toContMDiffMap : S → X) *ᵖ (TangentSpace I')) y (ξ y))
        y) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    f.normalCauchyRiemannOperator P hn (ofComplexManifold ℂ S) J hdim hJ
        (fun y ↦ f.toNormalFiber J hn hdim hJ y (ξ y)) y =
      (f.toNormalFiber J hn hdim hJ y).comp
        (normalizedManifoldCauchyRiemannLinearization f.toContMDiffMap J ξ y) := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  refine ContinuousLinearMap.ext fun v ↦ ((JN).fiberEquiv y).injective ?_
  refine (normalClass_normalizedManifoldCauchyRiemannLinearization f J hn hdim hJ
    (Eventually.of_forall hf.isPseudoholomorphicAt) hξ
    (Eventually.of_forall fun z ↦ f.fiberEquiv_toNormalFiber J hn hdim hJ z _) v).symm.trans ?_
  exact (f.fiberEquiv_toNormalFiber J hn hdim hJ y _).symm

omit [I'.Boundaryless] [RiemannianBundle (fun y : X ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' ∞ V (fun y : X ↦ TangentSpace I' y)] in
/-- The projection to the complex normal bundle is injective on the vertical derivatives of `Θ` if
the projection to the normal space is. -/
private theorem injective_toNormalFiber_verticalDeriv
    {Θ : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      TotalSpace G (JN).Fiber → X}
    (hinj : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      letI := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
      ∀ y, Function.Injective fun v ↦
        f.isImmersion.normalClass y hn (verticalDeriv 𝓘(ℝ, ℂ) I' f.toContMDiffMap Θ y v)) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    letI := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
    ∀ y, Function.Injective fun v ↦
      f.toNormalFiber J hn hdim hJ y (verticalDeriv 𝓘(ℝ, ℂ) I' f.toContMDiffMap Θ y v) := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
  refine fun y v w hvw ↦ hinj y ?_
  have h := congrArg ((JN).fiberEquiv y) hvw
  simp only at h
  rwa [f.fiberEquiv_toNormalFiber J hn hdim hJ, f.fiberEquiv_toNormalFiber J hn hdim hJ] at h

/-- The estimate of `TauCeti.eventually_norm_inCoordinates_comp_linearization_le` for the normal
operator, uniformly over the charts of a finite atlas. -/
private theorem eventually_norm_coord_normalCauchyRiemannOperator_le
    (hf : IsPseudoholomorphic (ofComplexManifold ℂ S) J f)
    {Θ : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      TotalSpace G (JN).Fiber → X}
    (hΘ : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, G)) I' ∞ Θ)
    (h0 : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      ∀ y, Θ (zeroSection G (JN).Fiber y) = f y)
    (hinj : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      letI := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
      ∀ y, Function.Injective fun v ↦
        f.isImmersion.normalClass y hn (verticalDeriv 𝓘(ℝ, ℂ) I' f.toContMDiffMap Θ y v))
    (A : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      FiniteBundleAtlas ℂ S G (JN).Fiber)
    (hA : ∀ i, closure (A.dom i) ⊆ f ⁻¹' (extChartAt I' (f (A.center i))).source)
    {ε : ℝ} (hε : 0 < ε) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    letI := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
    ∀ᶠ q in 𝓝 (0 : G × (ℂ →L[ℝ] G)), ∀ i, ∀ z ∈ closure (A.image i : Set ℂ),
      ∀ s : Π y, (JN).Fiber y,
      ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, G)) ∞ (fun y ↦ TotalSpace.mk' G y (s y)) →
      A.coord i s z = q.1 → fderiv ℝ (A.coord i s) z = q.2 →
      (∀ y, MapsTo (J (Θ ⟨y, s y⟩)) (range (mfderiv 𝓘(ℝ, ℂ) I' (fun y ↦ Θ ⟨y, s y⟩) y))
        (range (mfderiv 𝓘(ℝ, ℂ) I' (fun y ↦ Θ ⟨y, s y⟩) y))) →
      let t := fun y ↦ f.toNormalFiber J hn hdim hJ y
        (verticalDeriv 𝓘(ℝ, ℂ) I' f.toContMDiffMap Θ y (s y))
      ‖A.tangentHom.coord i
          (f.normalCauchyRiemannOperator P hn (ofComplexManifold ℂ S) J hdim hJ t) z‖ ≤
        ε * (‖A.coord i t z‖ + ‖fderiv ℝ (A.coord i t) z‖) := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
  have := hNs
  have : FiniteDimensional ℝ G := FiniteDimensional.complexToReal G
  have hRf (y : S) (v : TangentSpace 𝓘(ℝ, ℂ) y) :
      f.toNormalFiber J hn hdim hJ y (mfderiv 𝓘(ℝ, ℂ) I' f.toContMDiffMap y v) = 0 :=
    ((JN).fiberEquiv y).injective <| (f.fiberEquiv_toNormalFiber J hn hdim hJ y _).trans <|
      (f.isImmersion.normalClass_mfderiv y hn v).trans (map_zero _).symm
  refine eventually_all.2 fun i ↦
    (A.isCompact_closure_image i).eventually_forall_of_forall_eventually fun z hz ↦ ?_
  obtain ⟨y₀, hy₀, rfl⟩ := A.closure_image_subset_chart_image_closure_dom i hz
  have h1 := eventually_norm_inCoordinates_comp_linearization_le (f := f.toContMDiffMap) hf hΘ h0
    hRf (f.contMDiff_toNormalFiber J hn hdim hJ) (A.closure_dom_subset_source i hy₀)
    (A.closure_dom_subset_baseSet i hy₀) (hA i hy₀) (f.isImmersion.mfderiv_injective hn y₀)
    (f.injective_toNormalFiber_verticalDeriv J hn hdim hJ hinj y₀) hε
  have h2 : Tendsto (fun w : (G × (ℂ →L[ℝ] G)) × ℂ ↦ (w.2, w.1.1, w.1.2))
      (𝓝 (0, A.chart i y₀)) (𝓝 (A.chart i y₀, 0, 0)) :=
    (by fun_prop : Continuous fun w : (G × (ℂ →L[ℝ] G)) × ℂ ↦ (w.2, w.1.1, w.1.2)).tendsto
      (0, A.chart i y₀)
  have h3 := h2.eventually h1
  simp only [A.preferredChartReading_center] at h3
  filter_upwards [h3] with w hw s hs hs0 hs1 hinv
  have hξ := contMDiff_verticalDeriv (f := f.toContMDiffMap) hΘ h0 hs
  dsimp only
  rw [A.coord_tangentHom, f.normalCauchyRiemannOperator_toNormalFiber J hn hdim hJ hf
    ((hξ _).mdifferentiableAt (by simp))]
  exact hw s hs hs0 hs1 (hinv _)

/-- **Small invariant normal graphs through the points are trivial.** Let `f` be an embedded closed
pseudoholomorphic curve whose incidence sign at the points `x i` is nonzero, and let `Θ` be a
smooth map from the total space of its complex normal bundle to `X` which is `f` on the zero
section and whose vertical derivative there is injective modulo the tangent planes of `f`, such as
the parametrization of a tubular neighbourhood. If a smooth section `s` of the normal bundle has
small coordinates and first derivatives in the charts of a suitable atlas, its graph `y ↦ Θ (s y)`
has `J`-invariant tangent planes, and `s` vanishes at the points `x i`, then `s = 0`. -/
theorem exists_pos_forall_eq_zero_of_mapsTo_range_mfderiv [T2Space S] [CompactSpace S]
    (hf : IsPseudoholomorphic (ofComplexManifold ℂ S) J f) {ι : Type*} [Finite ι] {x : ι → S}
    (h : f.normalIncidenceSign P G J hn hdim hJ hf x ≠ 0)
    {Θ : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      TotalSpace G (JN).Fiber → X}
    (hΘ : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, G)) I' ∞ Θ)
    (h0 : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      ∀ y, Θ (zeroSection G (JN).Fiber y) = f y)
    (hinj : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      letI := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
      ∀ y, Function.Injective fun v ↦
        f.isImmersion.normalClass y hn (verticalDeriv 𝓘(ℝ, ℂ) I' f.toContMDiffMap Θ y v)) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    ∃ A : FiniteBundleAtlas ℂ S G (JN).Fiber, ∃ r > 0, ∀ s : Π y, (JN).Fiber y,
      ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, G)) ∞ (fun y ↦ TotalSpace.mk' G y (s y)) →
      (∀ i, ∀ z ∈ closure (A.image i : Set ℂ),
        ‖A.coord i s z‖ < r ∧ ‖fderiv ℝ (A.coord i s) z‖ < r) →
      (∀ y, MapsTo (J (Θ ⟨y, s y⟩)) (range (mfderiv 𝓘(ℝ, ℂ) I' (fun y ↦ Θ ⟨y, s y⟩) y))
        (range (mfderiv 𝓘(ℝ, ℂ) I' (fun y ↦ Θ ⟨y, s y⟩) y))) →
      (∀ i, s (x i) = 0) → s = 0 := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
  have := hNs
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  have : FiniteDimensional ℝ G := FiniteDimensional.complexToReal G
  -- An atlas each of whose charts is mapped into a single chart of `X`.
  obtain ⟨A, hA⟩ := FiniteBundleAtlas.exists_closure_dom_subset (E := ℂ) (F := G)
    (V := (JN).Fiber) (fun b ↦ f ⁻¹' (extChartAt I' (f b)).source)
    (fun b ↦ (isOpen_extChartAt_source _).preimage f.contMDiff.continuous)
    (fun b ↦ mem_extChartAt_source _)
  have hc : SobolevSection.HasContinuousRepresentatives A volume (4 : ℝ≥0∞) 1 :=
    .of_two_lt_mul (by norm_num)
  have hD : IsRealCauchyRiemannOperator G (ofComplexManifold ℂ S)
      (f.normalCauchyRiemannOperator P hn (ofComplexManifold ℂ S) J hdim hJ) :=
    isRealCauchyRiemannOperator_normalCauchyRiemannOperator (f := f) (hn := hn) P G
      (by simp) hdim hf
  have hDs := f.contMDiffCovariantDerivativeOn_normalCauchyRiemannOperator (G := G) J hn hdim hJ hf
  rw [f.normalIncidenceSign_eq J hn hdim hJ hf x A (p := 4) (by norm_num) (by norm_num) hc] at h
  have hbij := not_not.1 ((IsRealCauchyRiemannOperator.incidenceSign_eq_zero_iff A hD hDs
    (by norm_num) (by norm_num) hc).not.1 h)
  obtain ⟨ε, hε, hrig⟩ := IsRealCauchyRiemannOperator.exists_pos_forall_eq_zero_of_norm_coord_le
    A hD hDs (by norm_num) (by norm_num) hc hbij.injective
  obtain ⟨r, hr, hQr⟩ := Metric.eventually_nhds_iff.1
    (f.eventually_norm_coord_normalCauchyRiemannOperator_le J hn hdim hJ hf hΘ h0 hinj A hA hε)
  refine ⟨A, r, hr, fun s hs hsr hinv hsx ↦ ?_⟩
  have hξ := contMDiff_verticalDeriv (f := f.toContMDiffMap) hΘ h0 hs
  have hs' : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, G)) ∞
      (fun y ↦ TotalSpace.mk' G y (f.toNormalFiber J hn hdim hJ y
        (verticalDeriv 𝓘(ℝ, ℂ) I' f.toContMDiffMap Θ y (s y)))) := fun y ↦
    ContMDiffAt.clm_bundle_apply (f.contMDiff_toNormalFiber J hn hdim hJ y) (hξ y)
  have hzero := hrig _ (hs'.of_le (by simp)) (fun i ↦ by simp only [hsx i, map_zero])
    fun i z hz ↦ hQr (y := (A.coord i s z, fderiv ℝ (A.coord i s) z))
      (by
        rw [dist_zero_right]
        exact max_lt (hsr i z (subset_closure hz)).1 (hsr i z (subset_closure hz)).2)
      i z (subset_closure hz) s hs rfl rfl hinv
  funext y
  exact f.injective_toNormalFiber_verticalDeriv J hn hdim hJ hinj y
    ((congrFun hzero y).trans (by simp only [Pi.zero_apply, map_zero]))

end TauCeti.SmoothEmbedding
