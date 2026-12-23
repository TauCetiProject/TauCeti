/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.BundleMap.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.ZeroOneForm.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.ZeroOneForm.Complex
import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Constructions

/-!
# Bundle maps acting on Sobolev `(0,1)`-forms

Let `V` and `W` be smooth complex vector bundles over a complex curve and let
`Φ x : V x →L[ℂ] W x` be a smooth bundle map, not necessarily invertible. Composition with `Φ`
sends Sobolev `(0,1)`-forms with values in `V` to Sobolev `(0,1)`-forms with values in `W`
(`TauCeti.zeroOneBundleMapL`), because `Φ` is complex linear, and this map commutes with
multiplication by `i`.

As in `TauCeti.SobolevSection.bundleMapL`, the Sobolev spaces of `W` use the charts of the finite
bundle atlas `A` of `V`, through `A.ofBaseSet h`.

## Main definitions

* `TauCeti.zeroOneBundleMapL`: the map `θ ↦ Φ ∘ θ` on Sobolev `(0,1)`-forms.

## Main results

* `TauCeti.mem_zeroOneSobolevSections_of_comp`: complex linear maps preserve Sobolev
  `(0,1)`-forms.
* `TauCeti.SectionChartData.IsCoeffMap.mapL_mem_zeroOneSobolevSections`: so do the maps they
  induce between Sobolev one-forms in two atlases.
* `TauCeti.chartValueL_zeroOneBundleMapL_ae_coord`: the one-form of the image is `Φ ∘ θ`.
* `TauCeti.zeroOneBundleMapL_almostComplexStructure`: the map commutes with multiplication by `i`.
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

local instance instVectorBundleRealZeroOneBundleMapV : VectorBundle ℝ F V :=
  VectorBundle.restrictScalars ℝ ℂ F V

local instance instVectorBundleRealZeroOneBundleMapW : VectorBundle ℝ G W :=
  VectorBundle.restrictScalars ℝ ℂ G W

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
`V` and of an atlas `B'` of `W`. Then `hf.mapL` sends Sobolev `(0,1)`-forms to Sobolev
`(0,1)`-forms. -/
theorem SectionChartData.IsCoeffMap.mapL_mem_zeroOneSobolevSections
    {B : FiniteBundleAtlas ℂ M F V} {B' : FiniteBundleAtlas ℂ M G W} {L : ∀ x, V x →L[ℂ] W x}
    (hf : B.tangentHom.sectionChartData.IsCoeffMap B'.tangentHom.sectionChartData
      fun θ x ↦ ((L x).restrictScalars ℝ).comp (θ x))
    {w : SobolevSection B.tangentHom μ p k} (hw : w ∈ zeroOneSobolevSections B μ p k) :
    hf.mapL μ p k w ∈ zeroOneSobolevSections B' μ p k := by
  have : ∀ x, ContinuousSMul ℂ (V x) := VectorBundle.continuousSMul ℂ F V
  obtain ⟨θ, hθ⟩ := SobolevSection.exists_ae_eq_coord w
  -- The `(0,1)`-part of `θ` also represents `w`, and it is a `(0,1)`-form at every point.
  have hθ' := fun i ↦ chartValueL_zeroOnePartSobolevL_ae_coord (hθ i)
  rw [coe_zeroOnePartSobolevL_eq_self_iff.2 hw] at hθ'
  exact mem_zeroOneSobolevSections_of_comp μ p k L
    (fun i ↦ (B'.tangentHom.ae_eq_sectionChartData_coord_iff μ).1 <|
      hf.chartValueL_mapL_ae_coord
        (fun i ↦ (B.tangentHom.ae_eq_sectionChartData_coord_iff μ).2 (hθ' i)) i)
    fun _ ↦ .of_forall fun _ ↦ isZeroOneForm_zeroOnePart _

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
  exact (A.isCoeffMap_tangentHomMap h hΦ).mapL_mem_zeroOneSobolevSections μ p k hw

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

variable [∀ x, ContinuousSMul ℂ (V x)] [∀ x, ContinuousSMul ℂ (W x)] in
/-- **Complex bundle maps are complex linear on Sobolev `(0,1)`-forms.** The map
`W^{k,p}(Λ^{0,1} ⊗ V) → W^{k,p}(Λ^{0,1} ⊗ W)` induced by a smooth complex bundle map `Φ`
(`TauCeti.zeroOneBundleMapL`) commutes with multiplication by `i`. -/
theorem zeroOneBundleMapL_almostComplexStructure (w : zeroOneSobolevSections A μ p k) :
    zeroOneBundleMapL A h hΦ μ p k (zeroOneSobolevSections.almostComplexStructure A μ p k w) =
      zeroOneSobolevSections.almostComplexStructure (A.ofBaseSet h) μ p k
        (zeroOneBundleMapL A h hΦ μ p k w) := by
  obtain ⟨θ, hθ⟩ := SobolevSection.exists_ae_eq_coord (w : SobolevSection A.tangentHom μ p k)
  rw [zeroOneSobolevSections.almostComplexStructure_apply,
    zeroOneSobolevSections.almostComplexStructure_apply]
  refine Subtype.ext (SobolevSection.eq_of_ae_eq_coord
    (s := Complex.I • fun x ↦ ((Φ x).restrictScalars ℝ).comp (θ x)) (fun i ↦ ?_) fun i ↦
      zeroOneSobolevSections.chartValueL_complexStructureL_ae_coord
        (chartValueL_zeroOneBundleMapL_ae_coord hθ i))
  refine (chartValueL_zeroOneBundleMapL_ae_coord
    (fun j ↦ zeroOneSobolevSections.chartValueL_complexStructureL_ae_coord (hθ j)) i).trans
    (.of_eq (congrArg _ (funext fun x ↦ ?_)))
  ext v
  simp

/-- A smooth complex linear bundle map `Ψ` from `W` back to `V` sends Sobolev `(0,1)`-forms, taken
in the charts `A.ofBaseSet h` of `W`, to Sobolev `(0,1)`-forms in the charts `A` of `V`. -/
theorem ofBaseSet_tangentHomMapL_mem_zeroOneSobolevSections {Ψ : ∀ x, W x →L[ℂ] V x}
    (hΨ : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, G →L[ℝ] F)) ∞ fun x ↦
      TotalSpace.mk' (G →L[ℝ] F) (E := fun x ↦ W x →L[ℝ] V x) x ((Ψ x).restrictScalars ℝ))
    {w : SobolevSection (A.ofBaseSet h).tangentHom μ p k}
    (hw : w ∈ zeroOneSobolevSections (A.ofBaseSet h) μ p k) :
    (A.isCoeffMap_ofBaseSet_tangentHomMap h hΨ).mapL μ p k w ∈ zeroOneSobolevSections A μ p k :=
  (A.isCoeffMap_ofBaseSet_tangentHomMap h hΨ).mapL_mem_zeroOneSobolevSections μ p k hw

end TauCeti
