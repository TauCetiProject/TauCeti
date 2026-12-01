/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.AEZeroOff
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.BundleDistribution
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Topology.Algebra.Module.FiniteDimension
import TauCeti.Geometry.Manifold.PartitionOfUnity.Square
import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.BaseSetChart
import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.LocalRep
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Density

/-!
# Distributional Sobolev sections of order zero

This is the inverse direction of `TauCeti.SobolevSection.memSobolev_toBundleDistribution`.
The proof uses `TauCeti.SquareChartPartition.reconstruction_localization` to reconstruct the
distribution, and `TemperedDistribution.memSobolev_zero_iff` to choose an `L²` representative of
each localization. The second copy of each cutoff localizes the representative to its chart,
where `TauCeti.SobolevSection.extendByZeroL` extends its order-zero components by zero.
The finite-dimensional double-dual identification converts the coordinates of dual-density tests
to primal sections. The Haar scalar factor accounts for the measure of the chart basis.

## Main results

* `TauCeti.SobolevSection.toBundleDistribution_apply_of_mem_aeZeroOff`: chart evaluation
  of a Sobolev section whose support lies inside one chart.
* `TauCeti.SobolevSection.memSobolev_zero_iff_exists_toBundleDistribution_eq_of_hasExtensionByZero`:
  the order-zero comparison for an atlas with extension by zero.
* `TauCeti.SobolevSection.memSobolev_zero_iff_exists_toBundleDistribution_eq`: the order-zero
  comparison for closed surfaces.
-/

public section

noncomputable section

open Bundle MeasureTheory Module Set Filter TopologicalSpace
open scoped ENNReal NNReal ContDiff Manifold Distributions SchwartzMap

namespace TauCeti.SobolevSection

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)]
  (A : FiniteBundleAtlas E M F V)

/-- For a Sobolev section vanishing almost everywhere off a subset of the domain of chart `i`,
its distributional evaluation at `φ` is the integral over the chart image, for the Haar measure of
the fixed basis of `E`, of the reading of `φ` in the preferred trivialization at the centre applied
to the chart data of `w`. -/
theorem toBundleDistribution_apply_of_mem_aeZeroOff
    {μ : Measure E} [μ.IsAddHaarMeasure]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ} {L : Set M} {i : Fin A.n}
    (hL : L ⊆ A.dom i) {w : SobolevSection A μ p k} (hw : w ∈ aeZeroOff A μ p k L)
    (φ : DualDensityTest 𝓘(ℝ, E) M F V) :
    toBundleDistribution A μ p k w φ = ∫ y in A.image i,
      (trivializationAt (F →L[ℝ] ℝ)
        (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x) (A.center i)
        ⟨(A.chart i).symm y, φ ((A.chart i).symm y)⟩).2
        (A.sectionChartData.chartValueL μ p k i w y) ∂(finBasis ℝ E).addHaar := by
  have := A.compactSpace
  obtain ⟨s, hs, hs0⟩ := exists_ae_eq_coord_eq_zero_off hw
  let d : RoughDensity 𝓘(ℝ, E) M (finrank ℝ E) := fun x ↦ φ x (s x)
  have hint : IntegrableDensity d := (locallyIntegrableSection hs).integrableDensity φ
  have hdom : {x | d x ≠ 0} ⊆ A.dom i := fun x hx ↦ hL (by
    by_contra h
    exact hx (by simp [d, hs0 x h]))
  have hsrc : {x | d x ≠ 0} ⊆ (extChartAt 𝓘(ℝ, E) (A.center i)).source := by
    simpa only [extChartAt_source] using hdom.trans (A.dom_subset_chart_source i)
  rw [toBundleDistribution_apply hs, integralDensity_eq_integral_inChartAt
    hint (finBasis ℝ E) (A.center i) hsrc]
  have hzero : ∀ y ∉ (A.image i : Set E),
      d.inChartAt (finBasis ℝ E) (A.center i) y = 0 := by
    intro y hy
    by_cases ht : y ∈ (extChartAt 𝓘(ℝ, E) (A.center i)).target
    · have hd : d ((extChartAt 𝓘(ℝ, E) (A.center i)).symm y) = 0 := by
        by_contra h
        exact hy ((A.image_extChartAt_center (𝕜 := ℝ) i) ▸
          ⟨_, hdom h, (extChartAt 𝓘(ℝ, E) (A.center i)).right_inv ht⟩)
      rw [d.inChartAt_of_mem_target _ _ ht, hd, Density.zero_apply]
    · exact d.inChartAt_of_notMem_target _ _ ht
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  have hac := Measure.absolutelyContinuous_isAddHaarMeasure (finBasis ℝ E).addHaar μ
  refine integral_congr_ae ?_
  filter_upwards [(hac.restrict _).ae_le (hs i),
    ae_restrict_mem (A.image i).isOpen.measurableSet] with y hy hyi
  have ht : y ∈ (extChartAt 𝓘(ℝ, E) (A.center i)).target := by
    obtain ⟨x, hx, rfl⟩ := A.mem_image.1 hyi
    exact (extChartAt 𝓘(ℝ, E) (A.center i)).map_source
      (by simpa only [extChartAt_source] using A.dom_subset_chart_source i hx)
  have hb : (A.chart i).symm y ∈ (A.triv i).baseSet :=
    A.dom_subset_baseSet i (A.symm_mem_dom hyi)
  dsimp only [d]
  rw [RoughDensity.inChartAt_pairing φ s (A.center i) ht hb, hy, A.coord_def]
  simp

section Reconstruction

variable (ρ : SmoothPartitionOfUnity (Fin A.n) 𝓘(ℝ, E) M univ) (hρ : ρ.IsSubordinate A.dom)

local notation "𝒫" => A.dualDensitySquareChartPartition ρ hρ

include hρ in
omit [MeasurableSpace E] [BorelSpace E] [T2Space M] [FiniteDimensional ℝ F]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)] in
private theorem sqrtNormalized_eq_zero_of_notMem_image (i : Fin A.n)
    {y : E} (hyc : y ∈ (A.dualDensityCenterChart i).target) (hy : y ∉ A.image i) :
    ρ.sqrtNormalized i ((A.dualDensityCenterChart i).symm y) = 0 := by
  by_contra h
  have hx := hρ.tsupport_sqrtNormalized_subset i (subset_tsupport (ρ.sqrtNormalized i) h)
  have hc : A.chart i ((A.dualDensityCenterChart i).symm y) = y :=
    (A.dualDensityCenterChart_apply_eq_chart i _).symm.trans
      ((A.dualDensityCenterChart i).right_inv hyc)
  exact hy (A.mem_image.2 ⟨_, hx, hc⟩)

omit [MeasurableSpace E] [BorelSpace E] [T2Space M] in
private theorem testLocalization_eq_zero_of_notMem_image (i : Fin A.n)
    (j : Fin (finrank ℝ (F →L[ℝ] ℝ))) (φ : DualDensityTest 𝓘(ℝ, E) M F V) {y : E}
    (hy : y ∉ A.image i) : (𝒫).testLocalization i j φ y = 0 := by
  by_cases hyc : y ∈ ((𝒫).chartData i).chart.target
  · have hz : (𝒫).cutoff i (((𝒫).chartData i).chart.symm y) = 0 := by
      simpa using sqrtNormalized_eq_zero_of_notMem_image A ρ hρ i (by simpa using hyc) hy
    rw [(𝒫).testLocalization_apply_of_mem i j φ hyc, hz, zero_mul, Complex.ofReal_zero]
  · exact (𝒫).testLocalization_apply_of_notMem i j φ hyc

/-- The primal chart reading from the real parts of the localized functions. -/
private def chartRepresentative (i : Fin A.n) (c : ℝ)
    (g : Fin (finrank ℝ (F →L[ℝ] ℝ)) → Lp ℂ 2 (volume : Measure E)) (y : E) : F :=
  ∑ j, (c * (((𝒫).chartCutoff i y).re * (g j y).re)) • (finBasis ℝ (F →L[ℝ] ℝ)).predualVector j

omit [T2Space M] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)] in
private theorem memLp_chartRepresentative (i : Fin A.n) (c : ℝ)
    (g : Fin (finrank ℝ (F →L[ℝ] ℝ)) → Lp ℂ 2 (volume : Measure E)) :
    MemLp (chartRepresentative A ρ hρ i c g) 2 (volume.restrict (A.image i)) := by
  have hcut : MemLp (fun y ↦ ((𝒫).chartCutoff i y).re) ⊤ (volume : Measure E) :=
    Complex.reCLM.comp_memLp' (((𝒫).chartCutoff i).continuous.memLp_top_of_hasCompactSupport
      ((𝒫).chartCutoff i).hasCompactSupport volume)
  have hmem (j : Fin (finrank ℝ (F →L[ℝ] ℝ))) :
      MemLp (fun y ↦ c * (((𝒫).chartCutoff i y).re * (g j y).re)) 2 (volume : Measure E) :=
    (hcut.mul (Complex.reCLM.comp_memLp (g j))).const_mul c
  unfold chartRepresentative
  apply MemLp.restrict
  exact memLp_finsetSum _ fun j _ ↦
    ((ContinuousLinearMap.id ℝ ℝ).smulRight
      ((finBasis ℝ (F →L[ℝ] ℝ)).predualVector j)).comp_memLp' (hmem j)

omit [T2Space M] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)] in
private theorem memLp_chartCoordinate (i : Fin A.n) (c : ℝ)
    (g : Fin (finrank ℝ (F →L[ℝ] ℝ)) → Lp ℂ 2 (volume : Measure E))
    (j : Fin (finrank ℝ F)) :
    MemLp (fun y ↦ (finBasis ℝ F).repr (chartRepresentative A ρ hρ i c g y) j) 2
      (volume.restrict (A.image i)) :=
  ((finBasis ℝ F).coord j).toContinuousLinearMap.comp_memLp'
    (memLp_chartRepresentative A ρ hρ i c g)

/-- The real order-zero components to extend by zero in a chart. -/
private def chartComponents (i : Fin A.n) (c : ℝ)
    (g : Fin (finrank ℝ (F →L[ℝ] ℝ)) → Lp ℂ 2 (volume : Measure E)) :
    chartAeZeroOff A volume 2 0 i (tsupport (ρ.sqrtNormalized i)) :=
  ⟨fun j ↦ (memLp_chartCoordinate A ρ hρ i c g j).toLp _, by
    refine mem_chartAeZeroOff.2 fun j ↦ ?_
    rw [Wkp.value_zero]
    filter_upwards [(memLp_chartCoordinate A ρ hρ i c g j).coeFn_toLp,
      ae_restrict_mem (A.image i).isOpen.measurableSet] with y hy hyi hyK
    have hyc := A.image_subset_dualDensityCenterChart_target i hyi
    have hz : ρ.sqrtNormalized i ((A.dualDensityCenterChart i).symm y) = 0 :=
      image_eq_zero_of_notMem_tsupport (by rwa [A.dualDensityCenterChart_symm_apply i hyc])
    rw [hy]
    simp [chartRepresentative, (𝒫).chartCutoff_apply_of_mem (y := y) (by simpa using hyc), hz]⟩

omit [T2Space M] in
private theorem eval_testLocalization_eq_setIntegral (i : Fin A.n)
    (j : Fin (finrank ℝ (F →L[ℝ] ℝ))) (φ : DualDensityTest 𝓘(ℝ, E) M F V)
    (g : Lp ℂ 2 (volume : Measure E)) :
    ((g : 𝓢'(E, ℂ)) ((𝒫).testLocalization i j φ)).re =
      ∫ y in A.image i, ((𝒫).testLocalization i j φ y • g y).re := by
  rw [Lp.toTemperedDistribution_apply]
  have hre := integral_re (Lp.integrable_schwartzMap_smul ((𝒫).testLocalization i j φ) g)
  refine hre.symm.trans (setIntegral_eq_integral_of_forall_compl_eq_zero ?_).symm
  intro y hy
  rw [testLocalization_eq_zero_of_notMem_image A ρ hρ i j φ hy, zero_smul, map_zero]

private theorem toBundleDistribution_extendByZero_chartComponents
    (hext : HasExtensionByZero A volume 2 0) (i : Fin A.n)
    (c : ℝ≥0) (hc : c ≠ 0) (hμ : (finBasis ℝ E).addHaar = c • (volume : Measure E))
    (g : Fin (finrank ℝ (F →L[ℝ] ℝ)) → Lp ℂ 2 (volume : Measure E))
    (φ : DualDensityTest 𝓘(ℝ, E) M F V) :
    toBundleDistribution A volume 2 0
        (extendByZeroL hext (isClosed_tsupport _) (hρ.tsupport_sqrtNormalized_subset i)
          (chartComponents A ρ hρ i (↑c : ℝ)⁻¹ g)) φ =
      ∑ j, ((g j : 𝓢'(E, ℂ)) ((𝒫).testLocalization i j φ)).re := by
  let L := tsupport (ρ.sqrtNormalized i)
  have hL : L ⊆ A.dom i := hρ.tsupport_sqrtNormalized_subset i
  let w := extendByZeroL hext (isClosed_tsupport _) hL
    (chartComponents A ρ hρ i (↑c : ℝ)⁻¹ g)
  have hw : w ∈ aeZeroOff A volume 2 0 L := extendByZeroL_mem_aeZeroOff _ _ _ _
  -- Name the extension by zero so that its supportedness and chart reading share the same term.
  change toBundleDistribution A volume 2 0 w φ = _
  rw [toBundleDistribution_apply_of_mem_aeZeroOff A hL hw, hμ, Measure.restrict_smul,
    integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul, ← integral_const_mul]
  have hcoeff (j : Fin (finrank ℝ F)) :
      Wkp.value 0 (w.val i j) =ᵐ[volume.restrict (A.image i)]
        fun y ↦ (finBasis ℝ F).repr (chartRepresentative A ρ hρ i (↑c : ℝ)⁻¹ g y) j := by
    have heq := congrFun (extendByZeroL_apply_self hext (isClosed_tsupport _) hL
      (chartComponents A ρ hρ i (↑c : ℝ)⁻¹ g)) j
    have hz : Wkp.value 0 (w.val i j) =
        (memLp_chartCoordinate A ρ hρ i (↑c : ℝ)⁻¹ g j).toLp _ :=
      (congrArg (fun u : Wkp volume (A.image i) 2 0 ↦ Wkp.value 0 u) heq).trans
        (Wkp.value_zero _)
    rw [hz]
    exact (memLp_chartCoordinate A ρ hρ i (↑c : ℝ)⁻¹ g j).coeFn_toLp
  have hint (j : Fin (finrank ℝ (F →L[ℝ] ℝ))) :
      Integrable (fun y ↦ ((𝒫).testLocalization i j φ y • g j y).re) (volume : Measure E) :=
    (Lp.integrable_schwartzMap_smul ((𝒫).testLocalization i j φ) (g j)).re
  simp_rw [eval_testLocalization_eq_setIntegral A ρ hρ i _ φ]
  rw [← integral_finsetSum Finset.univ (fun j _ ↦ (hint j).integrableOn)]
  apply integral_congr_ae
  filter_upwards [A.sectionChartData.chartValueL_apply_ae volume 2 0 i w, ae_all_iff.2 hcoeff,
    ae_restrict_mem (A.image i).isOpen.measurableSet] with y hy hcoef hyi
  have hyc : y ∈ ((𝒫).chartData i).chart.target := by
    simpa using A.image_subset_dualDensityCenterChart_target i hyi
  have hrep : A.sectionChartData.chartValueL volume 2 0 i w y =
      chartRepresentative A ρ hρ i (↑c : ℝ)⁻¹ g y := by
    rw [hy]
    simp_rw [hcoef]
    exact (finBasis ℝ F).sum_repr _
  rw [hrep, chartRepresentative, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [(𝒫).testLocalization_apply_of_mem i j φ hyc, (𝒫).chartCutoff_apply_of_mem hyc,
    FiniteBundleAtlas.dualDensitySquareChartPartition_chartData_chart,
    A.dualDensityCenterChart_symm_apply i (by simpa using hyc)]
  simp only [Complex.ofReal_re, map_smul, smul_eq_mul, Module.Basis.apply_predualVector,
    FiniteBundleAtlas.dualDensitySquareChartPartition_chartData_trivialization,
    Complex.re_ofReal_mul]
  field_simp [NNReal.coe_ne_zero.mpr hc]

end Reconstruction

/-- Every distributional `H⁰` section comes from a chartwise `L²` section, provided the atlas has
extension by zero at order zero. -/
theorem exists_toBundleDistribution_eq_of_memSobolev_zero_of_hasExtensionByZero
    (hext : HasExtensionByZero A volume 2 0) {κ : Type*} [Fintype κ]
    (P : SquareChartPartition κ 𝓘(ℝ, E) (F →L[ℝ] ℝ)
      (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x))
    {T : BundleDistribution 𝓘(ℝ, E) M F V} (hT : P.MemSobolev 0 T) :
    ∃ w : SobolevSection A volume 2 0, toBundleDistribution A volume 2 0 w = T := by
  have := A.compactSpace
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E) isClosed_univ A.dom
    A.isOpen_dom fun x _ ↦ A.iUnion_dom.symm ▸ mem_univ x
  let B := A.dualDensitySquareChartPartition ρ hρ
  have hB : B.MemSobolev 0 T := (P.memSobolev_iff_memSobolev B).1 hT
  choose g hg using fun (i : Fin A.n) (j : Fin (finrank ℝ (F →L[ℝ] ℝ))) ↦
    TemperedDistribution.memSobolev_zero_iff.1 (B.memSobolev_iff.1 hB i j)
  let c := Measure.addHaarScalarFactor (finBasis ℝ E).addHaar (volume : Measure E)
  have hc : c ≠ 0 := (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure
    (finBasis ℝ E).addHaar volume).ne'
  have hμ : (finBasis ℝ E).addHaar = c • (volume : Measure E) :=
    Measure.isAddLeftInvariant_eq_smul _ _
  let w (i : Fin A.n) := extendByZeroL hext (isClosed_tsupport _)
    (hρ.tsupport_sqrtNormalized_subset i) (chartComponents A ρ hρ i (↑c : ℝ)⁻¹ (g i))
  refine ⟨∑ i, w i, ?_⟩
  ext φ
  rw [map_sum]
  have hsum : (∑ i, toBundleDistribution A volume 2 0 (w i)) φ =
      ∑ i, toBundleDistribution A volume 2 0 (w i) φ := by
    simp only [FunLike.coe_sum, Finset.sum_apply]
  rw [hsum, ← B.reconstruction_localization T, B.reconstruction_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [toBundleDistribution_extendByZero_chartComponents A ρ hρ hext i c hc hμ]
  exact Finset.sum_congr rfl fun j _ ↦ congrArg Complex.re
    (congrArg (fun S : 𝓢'(E, ℂ) ↦ S (B.testLocalization i j φ)) (hg i j).symm)


/-- A distributional section is of order zero exactly when it comes from a chartwise `L²` section
in an atlas admitting order-zero extension by zero. -/
theorem memSobolev_zero_iff_exists_toBundleDistribution_eq_of_hasExtensionByZero
    (hext : HasExtensionByZero A volume 2 0) {κ : Type*} [Fintype κ]
    (B : SquareChartPartition κ 𝓘(ℝ, E) (F →L[ℝ] ℝ)
      (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x))
    (T : BundleDistribution 𝓘(ℝ, E) M F V) :
    B.MemSobolev 0 T ↔
      ∃ w : SobolevSection A volume 2 0, toBundleDistribution A volume 2 0 w = T := by
  refine ⟨exists_toBundleDistribution_eq_of_memSobolev_zero_of_hasExtensionByZero A hext B, ?_⟩
  rintro ⟨w, rfl⟩
  simpa using memSobolev_toBundleDistribution B w


end TauCeti.SobolevSection

namespace TauCeti.SobolevSection

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℝ, ℂ) ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, ℂ)]
  (A : FiniteBundleAtlas ℂ M F V)

/-- **Order-zero carrier comparison on surfaces.** A distributional section is `H⁰` exactly
when it is the distribution of a chartwise `L²` section. -/
theorem memSobolev_zero_iff_exists_toBundleDistribution_eq {κ : Type*} [Fintype κ]
    (B : SquareChartPartition κ 𝓘(ℝ, ℂ) (F →L[ℝ] ℝ)
      (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, ℂ) M x))
    (T : BundleDistribution 𝓘(ℝ, ℂ) M F V) :
    B.MemSobolev 0 T ↔
      ∃ w : SobolevSection A volume 2 0, toBundleDistribution A volume 2 0 w = T :=
  memSobolev_zero_iff_exists_toBundleDistribution_eq_of_hasExtensionByZero A
    (hasExtensionByZero (n := ∞) (by simp) (by simp)) B T

end TauCeti.SobolevSection
