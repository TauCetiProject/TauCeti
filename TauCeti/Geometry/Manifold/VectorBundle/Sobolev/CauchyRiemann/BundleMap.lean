/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Smooth
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.BundleMap
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Atlas
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Fredholm
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.HigherOrder.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Complex
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.ZeroOneForm.Complex
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Density

/-!
# Bundle maps and realizations of real Cauchy–Riemann operators

Let `V` and `W` be smooth complex vector bundles over a closed Riemann surface and let
`Φ x : V x →L[ℂ] W x` be a smooth bundle map, not necessarily invertible. Composition with `Φ`
sends Sobolev `(0,1)`-forms with values in `V` to Sobolev `(0,1)`-forms with values in `W`
(`TauCeti.zeroOneBundleMapL`), because `Φ` is complex linear.

If `D` and `D'` are smooth real Cauchy–Riemann operators on `V` and `W` with `D' (Φ s) = Φ ∘ D s`
for all `C¹` sections `s`, then the maps induced by `Φ` intertwine their realizations
`W^{k+1,p} → W^{k,p}` for all orders `k` and all finite `p ≥ 1`
(`TauCeti.IsRealCauchyRiemannOperator.zeroOneBundleMapL_comp_sobolevSuccL`). For an isomorphism `Φ`
and the operator transported along it, this is
`TauCeti.IsRealCauchyRiemannOperator.zeroOneTransportEquivL_comp_sobolevSuccL`.

As in `TauCeti.SobolevSection.bundleMapL`, the Sobolev spaces of `W` use the charts of the finite
bundle atlas `A` of `V`, through `A.ofBaseSet h`.

## Main definitions

* `TauCeti.zeroOneBundleMapL`: the map `θ ↦ Φ ∘ θ` on Sobolev `(0,1)`-forms.

## Main results

* `TauCeti.mem_zeroOneSobolevSections_of_comp`: complex linear maps preserve Sobolev
  `(0,1)`-forms.
* `TauCeti.SectionChartData.IsCoeffMap.mapL_mem_zeroOneSobolevSections`: so do the maps they
  induce between Sobolev one-forms in two atlases with the same charts.
* `TauCeti.chartValueL_zeroOneBundleMapL_ae_coord`: the one-form of the image is `Φ ∘ θ`.
* `TauCeti.IsRealCauchyRiemannOperator.zeroOneBundleMapL_comp_sobolevSuccL`: bundle maps that
  intertwine two operators on `C¹` sections intertwine their realizations.
-/

public section

noncomputable section

open Bundle MeasureTheory Set
open scoped Manifold ENNReal ContDiff TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure FiniteBundleAtlas

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℂ F V]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace ℂ G] [IsScalarTower ℝ ℂ G]
  [FiniteDimensional ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)] [∀ x, AddCommGroup (W x)]
  [∀ x, Module ℝ (W x)] [∀ x, Module ℂ (W x)] [∀ x, IsScalarTower ℝ ℂ (W x)]
  [∀ x, TopologicalSpace (W x)] [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)]
  [FiberBundle G W] [VectorBundle ℂ G W]

local instance instVectorBundleRealBundleMapV : VectorBundle ℝ F V :=
  VectorBundle.restrictScalars ℝ ℂ F V

local instance instVectorBundleRealBundleMapW : VectorBundle ℝ G W :=
  VectorBundle.restrictScalars ℝ ℂ G W

/-! ### Sobolev `(0,1)`-forms -/

section

variable (μ : Measure ℂ) [μ.IsAddHaarMeasure] (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ)

omit [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] in
/-- **Complex linear maps preserve Sobolev `(0,1)`-forms.** An element of `W^{k,p}` of `W`-valued
one-forms whose chart data are the readings of `L ∘ θ`, for fibrewise complex linear maps `L` and a
one-form `θ` which is a `(0,1)`-form almost everywhere in every chart, is a Sobolev
`(0,1)`-form. -/
theorem mem_zeroOneSobolevSections_of_comp {B : FiniteBundleAtlas ℂ M G W}
    {w : SobolevSection B.tangentHom μ p k} (L : ∀ x, V x →L[ℂ] W x)
    {θ : ∀ x, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x}
    (hw : ∀ i, B.tangentHom.sectionChartData.chartValueL μ p k i w
      =ᵐ[μ.restrict (B.tangentHom.image i)]
        B.tangentHom.coord i fun x ↦ ((L x).restrictScalars ℝ).comp (θ x))
    (hθ : ∀ i, ∀ᵐ y ∂μ.restrict (B.image i),
      (ofComplexManifold ℂ M).IsZeroOneForm (θ ((B.chart i).symm y))) :
    w ∈ zeroOneSobolevSections B μ p k :=
  (mem_zeroOneSobolevSections_iff_isZeroOneForm hw).2 fun i ↦
    (ae_image_tangentHom_iff B μ i).2 <| (hθ i).mono fun _ hy ↦ hy.restrictScalars_comp _

/-- **Complex linear maps read in charts preserve Sobolev `(0,1)`-forms.** Let `hf` read the map
`θ ↦ L ∘ θ` of one-forms, for fibrewise complex linear maps `L`, in the charts of an atlas `B` of
`V` and of an atlas `B'` of `W`, each chart of `B'` being a chart of `B` on a smaller image. Then
`hf.mapL` sends Sobolev `(0,1)`-forms to Sobolev `(0,1)`-forms. -/
theorem SectionChartData.IsCoeffMap.mapL_mem_zeroOneSobolevSections
    {B : FiniteBundleAtlas ℂ M F V} {B' : FiniteBundleAtlas ℂ M G W} {L : ∀ x, V x →L[ℂ] W x}
    (hf : B.tangentHom.sectionChartData.IsCoeffMap B'.tangentHom.sectionChartData
      fun θ x ↦ ((L x).restrictScalars ℝ).comp (θ x))
    (hB : ∀ i : Fin B'.n, ∃ j : Fin B.n, B'.chart i = B.chart j ∧ B'.image i ≤ B.image j)
    {w : SobolevSection B.tangentHom μ p k} (hw : w ∈ zeroOneSobolevSections B μ p k) :
    hf.mapL μ p k w ∈ zeroOneSobolevSections B' μ p k := by
  obtain ⟨θ, hθ⟩ := SobolevSection.exists_ae_eq_coord w
  have h01 := (mem_zeroOneSobolevSections_iff_isZeroOneForm hθ).1 hw
  refine mem_zeroOneSobolevSections_of_comp μ p k L (θ := θ) (fun i ↦ ?_) fun i ↦ ?_
  · exact (B'.tangentHom.ae_eq_sectionChartData_coord_iff μ).1 <|
      hf.chartValueL_mapL_ae_coord
        (fun i ↦ (B.tangentHom.ae_eq_sectionChartData_coord_iff μ).2 (hθ i)) i
  · obtain ⟨j, hchart, himage⟩ := hB i
    rw [hchart]
    exact ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.2 himage)
      ((ae_image_tangentHom_iff B μ j).1 (h01 j))

end

variable [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, ℂ)] [ContMDiffVectorBundle ∞ G W 𝓘(ℝ, ℂ)]
  {Φ : ∀ x, V x →L[ℂ] W x}
  (A : FiniteBundleAtlas ℂ M F V)
  (h : ∀ i, closure (A.dom i) ⊆ (trivializationAt G W (A.center i)).baseSet)
  (hΦ : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, F →L[ℝ] G)) ∞ fun x ↦
    TotalSpace.mk' (F →L[ℝ] G) (E := fun x ↦ V x →L[ℝ] W x) x ((Φ x).restrictScalars ℝ))
  (μ : Measure ℂ) [μ.IsAddHaarMeasure] (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ)

/-- A smooth complex linear bundle map sends Sobolev `(0,1)`-forms to `(0,1)`-forms. -/
theorem tangentHomMapL_mem_zeroOneSobolevSections {w : SobolevSection A.tangentHom μ p k}
    (hw : w ∈ zeroOneSobolevSections A μ p k) :
    SobolevSection.tangentHomMapL A h hΦ μ p k w ∈
      zeroOneSobolevSections (A.ofBaseSet h) μ p k := by
  rw [SobolevSection.tangentHomMapL_eq_mapL]
  exact (A.isCoeffMap_tangentHomMap h hΦ).mapL_mem_zeroOneSobolevSections μ p k
    (fun i ↦ ⟨i, chart_ofBaseSet (h := h) i, (image_ofBaseSet (h := h) i).le⟩) hw

/-- **Complex bundle maps act on Sobolev `(0,1)`-forms.** The continuous linear map
`W^{k,p}(Λ^{0,1} ⊗ V) → W^{k,p}(Λ^{0,1} ⊗ W)` induced by a smooth complex bundle map `Φ`, sending a
`(0,1)`-form `θ` to `Φ ∘ θ`. It is the restriction of `TauCeti.SobolevSection.tangentHomMapL`. -/
def zeroOneBundleMapL :
    zeroOneSobolevSections A μ p k →L[ℝ] zeroOneSobolevSections (A.ofBaseSet h) μ p k :=
  ((SobolevSection.tangentHomMapL A h hΦ μ p k).comp
    (zeroOneSobolevSections A μ p k).subtypeL).codRestrict _ fun w ↦
      tangentHomMapL_mem_zeroOneSobolevSections A h hΦ μ p k w.property

/-- The underlying one-form of the image of a `(0,1)`-form under `zeroOneBundleMapL`. -/
@[simp]
theorem coe_zeroOneBundleMapL_apply (w : zeroOneSobolevSections A μ p k) :
    (zeroOneBundleMapL A h hΦ μ p k w : SobolevSection (A.ofBaseSet h).tangentHom μ p k) =
      SobolevSection.tangentHomMapL A h hΦ μ p k w :=
  (rfl)

variable {A h hΦ μ p k} in
/-- The image under `zeroOneBundleMapL` of a `(0,1)`-form with one-form `θ` has one-form
`Φ ∘ θ`. -/
theorem chartValueL_zeroOneBundleMapL_ae_coord {w : zeroOneSobolevSections A μ p k}
    {θ : ∀ x, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x}
    (hθ : ∀ i, A.tangentHom.sectionChartData.chartValueL μ p k i
      (w : SobolevSection A.tangentHom μ p k)
        =ᵐ[μ.restrict (A.tangentHom.image i)] A.tangentHom.coord i θ) (i : Fin A.n) :
    (A.ofBaseSet h).tangentHom.sectionChartData.chartValueL μ p k i
      (zeroOneBundleMapL A h hΦ μ p k w : SobolevSection (A.ofBaseSet h).tangentHom μ p k)
        =ᵐ[μ.restrict ((A.ofBaseSet h).tangentHom.image i)]
          (A.ofBaseSet h).tangentHom.coord i fun x ↦ ((Φ x).restrictScalars ℝ).comp (θ x) :=
  SobolevSection.chartValueL_tangentHomMapL_ae_coord hθ i

/-- A smooth complex linear bundle map `Ψ` from `W` back to `V` sends Sobolev `(0,1)`-forms, taken
in the charts `A.ofBaseSet h` of `W`, to Sobolev `(0,1)`-forms in the charts `A` of `V`. -/
theorem mapL_mem_zeroOneSobolevSections {Ψ : ∀ x, W x →L[ℂ] V x}
    (hΨ : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, G →L[ℝ] F)) ∞ fun x ↦
      TotalSpace.mk' (G →L[ℝ] F) (E := fun x ↦ W x →L[ℝ] V x) x ((Ψ x).restrictScalars ℝ))
    {w : SobolevSection (A.ofBaseSet h).tangentHom μ p k}
    (hw : w ∈ zeroOneSobolevSections (A.ofBaseSet h) μ p k) :
    (A.isCoeffMap_ofBaseSet_tangentHomMap h hΨ).mapL μ p k w ∈ zeroOneSobolevSections A μ p k :=
  (A.isCoeffMap_ofBaseSet_tangentHomMap h hΨ).mapL_mem_zeroOneSobolevSections μ p k
    (fun i ↦ ⟨i, (chart_ofBaseSet (h := h) i).symm, (image_ofBaseSet (h := h) i).ge⟩) hw

/-! ### Intertwining the realizations -/

namespace IsRealCauchyRiemannOperator

variable [T2Space M] {D : (Π x : M, V x) → Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x}
  (hD : IsRealCauchyRiemannOperator F (ofComplexManifold ℂ M) D)
  (hDs : ContMDiffCovariantDerivativeOn F ∞ D univ)
  {D' : (Π x : M, W x) → Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] W x}
  (hD' : IsRealCauchyRiemannOperator G (ofComplexManifold ℂ M) D')
  (hD's : ContMDiffCovariantDerivativeOn G ∞ D' univ)

/-- **Bundle maps that intertwine two operators intertwine their realizations.** Let `Φ` be a
smooth complex bundle map from `V` to `W`, and let `D` and `D'` be smooth real Cauchy–Riemann
operators on `V` and `W` with `D' (Φ s) = Φ ∘ D s` for every `C¹` section `s` of `V`. Then the maps
induced by `Φ` on `W^{k+1,p}` sections and on `W^{k,p}` `(0,1)`-forms intertwine the realizations
of `D` and `D'`, for finite `p ≥ 1`. -/
theorem zeroOneBundleMapL_comp_sobolevSuccL
    (hcomm : ∀ s : Cₛ^1⟮𝓘(ℝ, ℂ); F, V⟯, ∀ x,
      D' (fun y ↦ Φ y (s y)) x = ((Φ x).restrictScalars ℝ).comp (D s x)) (hp : p ≠ ⊤) :
    (zeroOneBundleMapL A h hΦ μ p k).comp (hD.sobolevSuccL A hDs μ p k) =
      (hD'.sobolevSuccL (A.ofBaseSet h) hD's μ p k).comp
        (SobolevSection.bundleMapL A h hΦ μ p (k + 1)) := by
  refine ContinuousLinearMap.ext fun w ↦
    (SobolevSection.denseRange_ofContMDiffSection A μ p (k + 1) hp).induction_on w
      (isClosed_eq (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _))
      fun s ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    SobolevSection.bundleMapL_ofContMDiffSection]
  -- Both sides represent the same `(0,1)`-form `Φ ∘ D s`.
  have hs : D' (fun y ↦ (Φ y).restrictScalars ℝ (s y)) =
      fun x ↦ ((Φ x).restrictScalars ℝ).comp (D s x) :=
    funext (hcomm ⟨s, s.contMDiff.of_le (by exact_mod_cast Nat.le_add_left 1 k)⟩)
  refine Subtype.ext (SobolevSection.eq_of_ae_eq_coord
    (s := fun x ↦ ((Φ x).restrictScalars ℝ).comp (D s x))
    (fun (i : Fin A.n) ↦ ?_) fun (i : Fin A.n) ↦ ?_)
  · refine chartValueL_zeroOneBundleMapL_ae_coord (fun (i : Fin A.n) ↦ ?_) i
    rw [image_tangentHom]
    exact chartValueL_sobolevSuccL_ofContMDiffSection_ae A hD hDs μ p k s i
  · have key := chartValueL_sobolevSuccL_ofContMDiffSection_ae (A.ofBaseSet h) hD' hD's μ p k
      ⟨fun x ↦ (Φ x).restrictScalars ℝ (s x),
        ContMDiff.clm_bundle_apply (hΦ.of_le (by exact_mod_cast le_top)) s.contMDiff⟩ i
    have hμ : μ.restrict ((A.ofBaseSet h).image i : Set ℂ) =
        μ.restrict ((A.ofBaseSet h).tangentHom.image i : Set ℂ) :=
      congrArg (fun U : TopologicalSpace.Opens ℂ ↦ μ.restrict (U : Set ℂ))
        ((A.ofBaseSet h).image_tangentHom i).symm
    simp only [hμ, ContMDiffSection.coeFn_mk, hs] at key
    exact key

end IsRealCauchyRiemannOperator

end TauCeti
