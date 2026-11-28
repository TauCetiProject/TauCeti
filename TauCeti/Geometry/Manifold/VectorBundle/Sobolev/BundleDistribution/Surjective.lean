/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.AEZeroOff
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.BundleDistribution
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Geometry.Manifold.PartitionOfUnity.Square
import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.BaseSetChart
import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.LocalRep
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Density

/-!
# Distributional Sobolev sections of order zero

A distributional section of order zero is reconstructed from its square chart partition
localizations. Each localization in `H^0` is the distribution of an `L²` function.
The second copy of each cutoff in the reconstruction localizes the representative to
the chart, where its order-zero components can be extended by zero.
The finite-dimensional double-dual identification converts the coordinates of dual-density tests
to primal sections. The Haar scalar factor accounts for the measure of the chart basis.

## Main results

* `TauCeti.SobolevSection.toBundleDistribution_apply_of_mem_aeZeroOff`: chart evaluation
  of a Sobolev section whose support lies inside one chart.
* `TauCeti.SobolevSection.exists_toBundleDistribution_eq_of_memSobolev_zero_of_hasExtensionByZero`:
  distributional `H⁰` sections come from chartwise `L²` sections using extension by zero.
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

private abbrev DualDensity (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] (V : M → Type*) [∀ x, TopologicalSpace (V x)]
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] (x : M) :=
  V x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x

private abbrev centreChart (i : Fin A.n) : OpenPartialHomeomorph M E :=
  baseSetChart (F →L[ℝ] ℝ) 𝓘(ℝ, E) (DualDensity E M V) (A.center i)

private abbrev dualFrame (i : Fin A.n) :
    Trivialization (F →L[ℝ] ℝ) (π (F →L[ℝ] ℝ) (DualDensity E M V)) :=
  trivializationAt (F →L[ℝ] ℝ) (DualDensity E M V) (A.center i)

/-- A square chart partition using the preferred charts and frames at the centres of `A`. -/
private def adaptedPartition (ρ : SmoothPartitionOfUnity (Fin A.n) 𝓘(ℝ, E) M univ)
    (hρ : ρ.IsSubordinate A.dom) :
    SquareChartPartition (Fin A.n) 𝓘(ℝ, E) (F →L[ℝ] ℝ) (DualDensity E M V) where
  chartData i :=
    { chart := centreChart A i
      trivialization := dualFrame A i
      contMDiffOn_chart := contMDiffOn_baseSetChart _ _
      source_subset := baseSetChart_source_subset _ _ }
  contMDiffOn_chart_symm i := contMDiffOn_baseSetChart_symm _ _
  cutoff := ρ.sqrtNormalized
  isCompact_tsupport_cutoff i := (A.isCompact_closure_dom i).of_isClosed_subset
    (isClosed_tsupport _) ((hρ.tsupport_sqrtNormalized_subset i).trans subset_closure)
  tsupport_cutoff_subset i :=
    (hρ.tsupport_sqrtNormalized_subset i).trans (A.dom_subset_baseSetChart_source i)
  sum_sq_cutoff x := by
    rw [← finsum_eq_sum_of_fintype]
    exact ρ.sum_sq_sqrtNormalized_eq_one (mem_univ x)

omit [MeasurableSpace E] [BorelSpace E] [T2Space M] [FiniteDimensional ℝ F]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)] in
private theorem image_subset_centreChart_target (i : Fin A.n) :
    (A.image i : Set E) ⊆ (centreChart A i).target := by
  rw [← A.image_extChartAt_center (𝕜 := ℝ), ← coe_baseSetChart (F := F →L[ℝ] ℝ)
    (I := 𝓘(ℝ, E)) (V := DualDensity E M V)]
  exact image_subset_iff.2 fun _ hx ↦
    (centreChart A i).map_source (A.dom_subset_baseSetChart_source i hx)

omit [MeasurableSpace E] [BorelSpace E] [T2Space M] [FiniteDimensional ℝ F]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)] in
private theorem centreChart_symm_eq (i : Fin A.n) {y : E} (hy : y ∈ (centreChart A i).target) :
    (centreChart A i).symm y = (A.chart i).symm y := by
  exact symm_eq_extChartAt_symm (centreChart A i) (baseSetChart_source_subset _ _)
    (fun _ _ ↦ congrFun (coe_baseSetChart (F := F →L[ℝ] ℝ) (I := 𝓘(ℝ, E))
      (V := DualDensity E M V) (A.center i)) _) hy

omit [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)] in
/-- Recover a representative of a Sobolev section which is zero pointwise outside an a.e.
support set. -/
private theorem exists_ae_eq_coord_eq_zero_off {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ}
    {L : Set M} {w : SobolevSection A volume p k} (hw : w ∈ aeZeroOff A volume p k L) :
    ∃ s : ∀ x, V x,
      (∀ (i : Fin A.n), A.sectionChartData.chartValueL volume p k i w
        =ᵐ[volume.restrict (A.image i)] A.coord i s) ∧
      ∀ x ∉ L, s x = 0 := by
  classical
  obtain ⟨s, hs⟩ := exists_ae_eq_coord w
  let t : ∀ x, V x := fun x ↦ if x ∈ L then s x else 0
  refine ⟨t, fun i ↦ ?_, fun x hx ↦ ite_eq_right hx⟩
  filter_upwards [hs i, mem_aeZeroOff.1 hw i, ae_restrict_mem (A.image i).isOpen.measurableSet]
    with y hy hzero hyi
  by_cases h : (A.chart i).symm y ∈ L
  · exact hy.trans (by rw [A.coord_def i s, A.coord_def i t, show t _ = s _ from ite_eq_left h])
  · exact (hzero h).trans (A.coord_eq_zero hyi (ite_eq_right h)).symm

/-- For a section vanishing off a subset of one chart domain, its distributional evaluation
is the integral of the test frame paired with the chart data. -/
theorem toBundleDistribution_apply_of_mem_aeZeroOff
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ} {L : Set M} {i : Fin A.n}
    (hL : L ⊆ A.dom i) {w : SobolevSection A volume p k} (hw : w ∈ aeZeroOff A volume p k L)
    (φ : DualDensityTest 𝓘(ℝ, E) M F V) :
    toBundleDistribution A volume p k w φ = ∫ y in A.image i,
      (trivializationAt (F →L[ℝ] ℝ)
        (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x) (A.center i)
        ⟨(A.chart i).symm y, φ ((A.chart i).symm y)⟩).2
        (A.sectionChartData.chartValueL volume p k i w y) ∂(finBasis ℝ E).addHaar := by
  have := A.compactSpace
  obtain ⟨s, hs, hs0⟩ := exists_ae_eq_coord_eq_zero_off A hw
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
      rw [d.inChartAt_of_mem_target _ _ ht, hd]
      rfl
    · exact d.inChartAt_of_notMem_target _ _ ht
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  have hac := Measure.absolutelyContinuous_isAddHaarMeasure
    (finBasis ℝ E).addHaar (volume : Measure E)
  refine integral_congr_ae ?_
  filter_upwards [(hac.restrict _).ae_le (hs i),
    ae_restrict_mem (A.image i).isOpen.measurableSet] with y hy hyi
  have ht : y ∈ (extChartAt 𝓘(ℝ, E) (A.center i)).target := by
    obtain ⟨x, hx, rfl⟩ := A.mem_image.1 hyi
    exact (extChartAt 𝓘(ℝ, E) (A.center i)).map_source
      (by simpa only [extChartAt_source] using A.dom_subset_chart_source i hx)
  have hb : (A.chart i).symm y ∈ (A.triv i).baseSet :=
    A.dom_subset_baseSet i (A.symm_mem_dom hyi)
  rw [show d = (fun x ↦ φ x (s x)) from rfl,
    RoughDensity.inChartAt_pairing φ s (A.center i) ht hb, hy, A.coord_def]
  rfl

section Reconstruction

variable (ρ : SmoothPartitionOfUnity (Fin A.n) 𝓘(ℝ, E) M univ) (hρ : ρ.IsSubordinate A.dom)

local notation "𝒫" => adaptedPartition A ρ hρ

omit [MeasurableSpace E] [BorelSpace E] [T2Space M] [FiniteDimensional ℝ F]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)] in
private theorem adaptedCutoff_eq_zero_of_notMem_image (i : Fin A.n)
    {y : E} (hyc : y ∈ (centreChart A i).target) (hy : y ∉ A.image i) :
    (𝒫).cutoff i ((centreChart A i).symm y) = 0 := by
  by_contra h
  have hx := hρ.tsupport_sqrtNormalized_subset i (subset_tsupport ((𝒫).cutoff i) h)
  have hc : A.chart i ((centreChart A i).symm y) = y := by
    have hcoord := congrFun (coe_baseSetChart (F := F →L[ℝ] ℝ) (I := 𝓘(ℝ, E))
      (V := DualDensity E M V) (A.center i)) ((centreChart A i).symm y)
    exact hcoord.symm.trans ((centreChart A i).right_inv hyc)
  exact hy (A.mem_image.2 ⟨_, hx, hc⟩)

omit [MeasurableSpace E] [BorelSpace E] [T2Space M] in
private theorem testLocalization_eq_zero_of_notMem_image (i : Fin A.n)
    (j : Fin (finrank ℝ (F →L[ℝ] ℝ))) (φ : DualDensityTest 𝓘(ℝ, E) M F V) {y : E}
    (hy : y ∉ A.image i) : (𝒫).testLocalization i j φ y = 0 := by
  by_cases hyc : y ∈ (centreChart A i).target
  · have h := (𝒫).testLocalization_apply_of_mem i j φ hyc
    have hz : (𝒫).cutoff i (((𝒫).chartData i).chart.symm y) = 0 :=
      adaptedCutoff_eq_zero_of_notMem_image A ρ hρ i hyc hy
    rw [h, hz, zero_mul, Complex.ofReal_zero]
  · exact (𝒫).testLocalization_apply_of_notMem i j φ hyc

/-- The primal vector representing one coordinate of the chosen basis of continuous covectors. -/
private def dualCoordinateVector (j : Fin (finrank ℝ (F →L[ℝ] ℝ))) : F :=
  (Module.evalEquiv ℝ F).symm
    (((finBasis ℝ (F →L[ℝ] ℝ)).coord j).comp LinearMap.toContinuousLinearMap.toLinearMap)

private theorem apply_dualCoordinateVector (j : Fin (finrank ℝ (F →L[ℝ] ℝ))) (ℓ : F →L[ℝ] ℝ) :
    ℓ (dualCoordinateVector j) = (finBasis ℝ (F →L[ℝ] ℝ)).repr ℓ j := by
  let e : Module.Dual ℝ F ≃ₗ[ℝ] F →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
  have h := congrArg (fun v : Module.Dual ℝ (Module.Dual ℝ F) ↦ v (e.symm ℓ))
    ((Module.evalEquiv ℝ F).apply_symm_apply
      (((finBasis ℝ (F →L[ℝ] ℝ)).coord j).comp e.toLinearMap))
  simp only [Module.evalEquiv_apply, Module.Dual.eval_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, e.apply_symm_apply, Basis.coord_apply] at h
  have he : e.symm ℓ = ℓ.toLinearMap := congrFun LinearMap.coe_toContinuousLinearMap_symm ℓ
  rw [he] at h
  exact h

/-- The primal chart reading from the real parts of the localized functions. -/
private def chartRepresentative (i : Fin A.n) (c : ℝ)
    (g : Fin (finrank ℝ (F →L[ℝ] ℝ)) → Lp ℂ 2 (volume : Measure E)) (y : E) : F :=
  ∑ j, (c * (((𝒫).chartCutoff i y).re * (g j y).re)) • dualCoordinateVector j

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
  apply MemLp.restrict
  change MemLp (fun y ↦ ∑ j, (c * (((𝒫).chartCutoff i y).re * (g j y).re)) •
    dualCoordinateVector j) 2 (volume : Measure E)
  exact memLp_finsetSum _ fun j _ ↦
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (dualCoordinateVector j)).comp_memLp' (hmem j)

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
    chartAeZeroOff A volume 2 0 i (tsupport ((𝒫).cutoff i)) :=
  ⟨fun j ↦ (memLp_chartCoordinate A ρ hρ i c g j).toLp _, by
    refine mem_chartAeZeroOff.2 fun j ↦ ?_
    rw [Wkp.value_zero]
    filter_upwards [(memLp_chartCoordinate A ρ hρ i c g j).coeFn_toLp,
      ae_restrict_mem (A.image i).isOpen.measurableSet] with y hy hyi hyK
    have hyc := image_subset_centreChart_target A i hyi
    have hz : (𝒫).cutoff i (((𝒫).chartData i).chart.symm y) = 0 :=
      image_eq_zero_of_notMem_tsupport (by
        change (centreChart A i).symm y ∉ tsupport ((𝒫).cutoff i)
        rwa [centreChart_symm_eq A i hyc])
    rw [hy]
    simp [chartRepresentative, (𝒫).chartCutoff_apply_of_mem hyc, hz]⟩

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
  let L := tsupport ((𝒫).cutoff i)
  have hL : L ⊆ A.dom i := hρ.tsupport_sqrtNormalized_subset i
  let w := extendByZeroL hext (isClosed_tsupport _) hL
    (chartComponents A ρ hρ i (↑c : ℝ)⁻¹ g)
  have hw : w ∈ aeZeroOff A volume 2 0 L := extendByZeroL_mem_aeZeroOff _ _ _ _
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
  have hyc := image_subset_centreChart_target A i hyi
  have hrep : A.sectionChartData.chartValueL volume 2 0 i w y =
      chartRepresentative A ρ hρ i (↑c : ℝ)⁻¹ g y := by
    rw [hy]
    simp_rw [hcoef]
    exact (finBasis ℝ F).sum_repr _
  rw [hrep, chartRepresentative, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [(𝒫).testLocalization_apply_of_mem i j φ hyc, (𝒫).chartCutoff_apply_of_mem hyc,
    Complex.ofReal_re, map_smul, smul_eq_mul, apply_dualCoordinateVector]
  change (c : ℝ) * ((c : ℝ)⁻¹ * ((𝒫).cutoff i ((centreChart A i).symm y) * (g j y).re) *
     (finBasis ℝ (F →L[ℝ] ℝ)).repr
       ((dualFrame A i) ⟨(A.chart i).symm y, φ ((A.chart i).symm y)⟩).2 j) = _
  have hyframe : ((𝒫).chartData i).chart.symm y = (A.chart i).symm y :=
    centreChart_symm_eq A i hyc
  have hframe : ((𝒫).chartData i).trivialization = dualFrame A i := rfl
  rw [hframe, hyframe, centreChart_symm_eq A i hyc, smul_eq_mul, Complex.re_ofReal_mul]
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
  let B := adaptedPartition A ρ hρ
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
      ∃ w : SobolevSection A volume 2 0, toBundleDistribution A volume 2 0 w = T := by
  refine ⟨exists_toBundleDistribution_eq_of_memSobolev_zero_of_hasExtensionByZero A
    (hasExtensionByZero (n := ∞) (by simp) (by simp)) B, ?_⟩
  rintro ⟨w, rfl⟩
  simpa using memSobolev_toBundleDistribution B w

end TauCeti.SobolevSection
