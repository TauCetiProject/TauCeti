/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
public import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.BaseSetChart
public import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.OfSection
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.BesselPotential
public import TauCeti.Topology.Algebra.Module.PredualVector
import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.LocalRep

/-!
# The distributional section of a section supported in one chart

Let `A` be a finite bundle atlas of a smooth vector bundle `V → M` over a manifold without boundary
modelled on a finite-dimensional real inner product space `E`, and let `s` be a locally integrable
section of `V` vanishing off the domain of chart `i`. Its distributional section
`TauCeti.BundleDistribution.ofSection` pairs a test `φ` of the dual-density bundle `V →L |Λ|` as a
single integral over the chart image: the integral of the reading of `φ` in the preferred frame of
the dual-density bundle at the centre of chart `i`, applied to the reading `A.coord i s` of `s`,
for the Haar measure of the fixed basis of `E`
(`TauCeti.FiniteBundleAtlas.ofSection_apply_of_forall_notMem_eq_zero`).

Decomposing a test along chart cutoffs subordinate to the chart domains of `A`, the pairing of a
test `φ` with the distributional section of a section whose readings in the charts of `A` are
bounded by `K` is at most `C K`, for a constant `C` depending only on `φ`
(`TauCeti.FiniteBundleAtlas.exists_abs_ofSection_apply_le`). This is how distributional sections
depend continuously on sections in norms controlling the supremum of their readings, such as the
Hölder norms.

This is how distributional sections assembled chart by chart, for instance from the localizations
of a distribution over a partition of unity, are compared with the distributions they come from.
For the square chart partition `TauCeti.FiniteBundleAtlas.dualDensitySquareChartPartition` built
from `A` and a partition of unity, with cutoffs `χᵢ` and test localizations `φᵢⱼ`, a section
supported in chart `i` reading almost everywhere as `χᵢ c⁻¹ ∑ⱼ Re gⱼ eⱼ` there, for `Lᵖ`
functions `gⱼ`, the predual basis `eⱼ` of the model fibre and the factor `c` between the Haar
measure of the fixed basis of `E` and `volume`, pairs `φ` as `∑ⱼ Re gⱼ(φᵢⱼ)`
(`TauCeti.FiniteBundleAtlas.ofSection_apply_eq_sum_re_testLocalization`). The section
`x ↦ ρ.sqrtNormalized i x • A.chartSection i G x` built from the partition of unity `ρ` reads as
`χᵢ • G` on the image of chart `i`
(`TauCeti.FiniteBundleAtlas.coord_sqrtNormalized_smul_chartSection`), so it is such a section when
`G` is `c⁻¹ ∑ⱼ Re gⱼ eⱼ`. Summing these sections over the charts reconstructs a
distributional section `T` from its localizations: if they are the distributions of `Lᵖ`
functions agreeing almost everywhere with functions of class `Cⁿ` on the chart images, then `T` is
the distributional section of a `Cⁿ` section
(`TauCeti.FiniteBundleAtlas.exists_contMDiff_ofSection_eq_of_localization_eq`).
-/

public section

noncomputable section

open Bundle Set MeasureTheory Module
open scoped ENNReal Manifold ContDiff SchwartzMap Distributions

universe u

namespace TauCeti.FiniteBundleAtlas

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)] {A : FiniteBundleAtlas E M F V}

/-- **The distributional section of a section supported in one chart.** For a locally integrable
section `s` vanishing off the domain of chart `i`, the distributional section pairs a test `φ` of
the dual-density bundle as the integral over the image of chart `i`, for the Haar measure of the
fixed basis of `E`, of the reading of `φ` in the preferred frame at the centre of chart `i` applied
to the reading of `s` in chart `i`. -/
theorem ofSection_apply_of_forall_notMem_eq_zero {i : Fin A.n} {s : ∀ x, V x}
    (hs : LocallyIntegrableSection 𝓘(ℝ, E) F s) (h0 : ∀ x ∉ A.dom i, s x = 0)
    (φ : DualDensityTest 𝓘(ℝ, E) M F V) :
    BundleDistribution.ofSection 𝓘(ℝ, E) F s φ = ∫ y in A.image i,
      (trivializationAt (F →L[ℝ] ℝ) (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x) (A.center i)
        ⟨(A.chart i).symm y, φ ((A.chart i).symm y)⟩).2 (A.coord i s y)
        ∂(finBasis ℝ E).addHaar := by
  let d : RoughDensity 𝓘(ℝ, E) M (finrank ℝ E) := fun x ↦ φ x (s x)
  have hdom : {x | d x ≠ 0} ⊆ A.dom i := fun x hx ↦ by
    by_contra h
    exact hx (by simp [d, h0 x h])
  have hsrc : {x | d x ≠ 0} ⊆ (extChartAt 𝓘(ℝ, E) (A.center i)).source := by
    simpa only [extChartAt_source] using hdom.trans (A.dom_subset_chart_source i)
  rw [BundleDistribution.ofSection_apply hs, integralDensity_eq_integral_inChartAt
    (hs.integrableDensity φ) (finBasis ℝ E) (A.center i) hsrc]
  -- The density read in the chart vanishes off the chart image.
  have hzero : ∀ y ∉ (A.image i : Set E), d.inChartAt (finBasis ℝ E) (A.center i) y = 0 := by
    intro y hy
    by_cases ht : y ∈ (extChartAt 𝓘(ℝ, E) (A.center i)).target
    · have hd : d ((extChartAt 𝓘(ℝ, E) (A.center i)).symm y) = 0 := by
        by_contra h
        exact hy ((A.image_extChartAt_center (𝕜 := ℝ) i) ▸
          ⟨_, hdom h, (extChartAt 𝓘(ℝ, E) (A.center i)).right_inv ht⟩)
      rw [d.inChartAt_of_mem_target _ _ ht, hd, Density.zero_apply]
    · exact d.inChartAt_of_notMem_target _ _ ht
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  refine setIntegral_congr_fun (A.image i).isOpen.measurableSet fun y hyi ↦ ?_
  have ht : y ∈ (extChartAt 𝓘(ℝ, E) (A.center i)).target := by
    obtain ⟨x, hx, rfl⟩ := A.mem_image.1 hyi
    exact (extChartAt 𝓘(ℝ, E) (A.center i)).map_source
      (by simpa only [extChartAt_source] using A.dom_subset_chart_source i hx)
  have hb : (A.chart i).symm y ∈ (A.triv i).baseSet :=
    A.dom_subset_baseSet i (A.symm_mem_dom hyi)
  dsimp only [d]
  rw [RoughDensity.inChartAt_pairing φ s (A.center i) ht (by simpa using hb), A.coord_def]
  simp

/-! ### Sections with bounded readings -/

/-- **The distributional section of a section with bounded readings.** For every test `φ` of the
dual-density bundle there is a constant `C` such that every locally integrable section whose
readings in the charts of `A` are bounded by `K` on the chart images pairs with `φ` to at most
`C * K` in absolute value. -/
theorem exists_abs_ofSection_apply_le (φ : DualDensityTest 𝓘(ℝ, E) M F V) :
    ∃ C, ∀ {s : ∀ x, V x} {K : ℝ}, LocallyIntegrableSection 𝓘(ℝ, E) F s →
      (∀ i, ∀ y ∈ A.image i, ‖A.coord i s y‖ ≤ K) →
        |BundleDistribution.ofSection 𝓘(ℝ, E) F s φ| ≤ C * K := by
  obtain ⟨C, -, ht, hcα, htgt⟩ := A.exists_chartCutoffs_dualDensityDomChart
  set t := fun i : Fin A.n ↦
    trivializationAt (F →L[ℝ] ℝ) (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x) (A.center i)
  set ψ := fun i ↦ C.localize t ht i φ
  refine ⟨∑ i ∈ C.meeting _ (BundleTest.isCompact_tsupport φ),
    ∫ y, ‖ψ i y‖ ∂(finBasis ℝ E).addHaar, fun {s K} hs hK ↦ ?_⟩
  -- Decompose `φ` into the chart extensions of its localizations `ψᵢ`.
  conv_lhs => rw [← C.sum_chartTestCLM_localize t ht (BundleTest.isCompact_tsupport φ) subset_rfl]
  rw [map_sum, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  -- Each extension pairs with `s` as the integral of `ψᵢ` against the reading of `s` in chart `i`.
  have hu := hs.locallyIntegrableOn_target (C.chart i).toPartialEquiv
    ((ht i).trans (baseSet_trivializationAt_dualDensity _).le) (hcα i)
  rw [BundleDistribution.ofSection_apply hs,
    integralDensity_chartTestCLM _ (C.contMDiffOn_chart i) (ht i) (hcα i) hu,
    TestFunction.integralAgainstBilinCLM_eq_integral hu, ← Real.norm_eq_abs,
    ← integral_mul_const]
  refine norm_integral_le_of_norm_le
    (((ψ i).continuous.integrable_of_hasCompactSupport (ψ i).hasCompactSupport).norm.mul_const K)
    (Filter.Eventually.of_forall fun y ↦ ?_)
  by_cases hy : y ∈ (C.chart i).target
  · rw [ContinuousLinearMap.id_apply, A.localRep_center]
    exact ((ψ i y).le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (hK i y (by rwa [htgt i] at hy)) (norm_nonneg _))
  · rw [(ψ i).zero_on_compl hy]
    simp

/-! ### Sections reading as localizations in one chart -/

section Reconstruction

variable [FiniteDimensional ℝ F]

variable (ρ : SmoothPartitionOfUnity (Fin A.n) 𝓘(ℝ, E) M univ) (hρ : ρ.IsSubordinate A.dom)

local notation "𝒫" => A.dualDensitySquareChartPartition ρ hρ

omit [MeasurableSpace E] [BorelSpace E] [T2Space M] [SigmaCompactSpace M] in
/-- The localizations of a test along `A.dualDensitySquareChartPartition ρ hρ` in chart `i`
vanish off the image of chart `i`. -/
theorem testLocalization_eq_zero_of_notMem_image (i : Fin A.n)
    (j : Fin (finrank ℝ (F →L[ℝ] ℝ))) (φ : DualDensityTest 𝓘(ℝ, E) M F V) {y : E}
    (hy : y ∉ A.image i) : (𝒫).testLocalization i j φ y = 0 :=
  (𝒫).testLocalization_apply_eq_zero i j φ fun hyc ↦
    A.dualDensitySquareChartPartition_cutoff_symm_eq_zero ρ hρ i hyc hy

omit [MeasurableSpace E] [BorelSpace E] [T2Space M] [SigmaCompactSpace M]
  [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)] in
/-- On the image of chart `i`, the section `x ↦ ρ.sqrtNormalized i x • A.chartSection i G x`,
supported in chart `i`, reads as `χᵢ • G`, for the chart cutoff `χᵢ` of
`A.dualDensitySquareChartPartition ρ hρ`. -/
theorem coord_sqrtNormalized_smul_chartSection {i : Fin A.n} (G : E → F) {y : E}
    (hy : y ∈ A.image i) :
    A.coord i (fun x ↦ ρ.sqrtNormalized i x • A.chartSection i G x) y =
      ((𝒫).chartCutoff i y).re • G y := by
  have hyc : y ∈ ((𝒫).chartData i).chart.target := by
    simpa using A.image_subset_dualDensityCenterChart_target i hy
  rw [A.coord_fun_smul i _ _ hy, coord_chartSection _ hy, (𝒫).chartCutoff_apply_of_mem hyc]
  simp

omit [T2Space M] [SigmaCompactSpace M] in
/-- The real part of the pairing of an `Lᵖ` function `g` with a localization of a test along
`A.dualDensitySquareChartPartition ρ hρ` in chart `i` is an integral over the image of chart
`i`. -/
theorem eval_testLocalization_eq_setIntegral {p : ℝ≥0∞} [Fact (1 ≤ p)] (i : Fin A.n)
    (j : Fin (finrank ℝ (F →L[ℝ] ℝ))) (φ : DualDensityTest 𝓘(ℝ, E) M F V)
    (g : Lp ℂ p (volume : Measure E)) :
    ((g : 𝓢'(E, ℂ)) ((𝒫).testLocalization i j φ)).re =
      ∫ y in A.image i, ((𝒫).testLocalization i j φ y • g y).re := by
  rw [Lp.toTemperedDistribution_apply]
  have hre := integral_re (Lp.integrable_schwartzMap_smul ((𝒫).testLocalization i j φ) g)
  refine hre.symm.trans (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_).symm
  rw [A.testLocalization_eq_zero_of_notMem_image ρ hρ i j φ hy, zero_smul, map_zero]

/-- **Reconstruction in one chart.** Let `c` be the factor between the Haar measure of the fixed
basis of `E` and `volume`, and let `gⱼ` be `Lᵖ` functions. A locally integrable section vanishing
off the domain of chart `i` whose reading in chart `i` is almost everywhere
`χᵢ • c⁻¹ • ∑ⱼ Re gⱼ • eⱼ` on the chart image, for the chart cutoff `χᵢ` of
`A.dualDensitySquareChartPartition ρ hρ`, pairs a test `φ` as the sum over `j` of the real parts
of the regular distributions of `gⱼ` at the localizations `φᵢⱼ`. -/
theorem ofSection_apply_eq_sum_re_testLocalization {p : ℝ≥0∞} [Fact (1 ≤ p)] {i : Fin A.n}
    {g : Fin (finrank ℝ (F →L[ℝ] ℝ)) → Lp ℂ p (volume : Measure E)} {s : ∀ x, V x}
    (hs : LocallyIntegrableSection 𝓘(ℝ, E) F s) (h0 : ∀ x ∉ A.dom i, s x = 0)
    (hcoord : A.coord i s =ᵐ[volume.restrict (A.image i)] fun y ↦
      ((𝒫).chartCutoff i y).re • (finBasis ℝ (F →L[ℝ] ℝ)).sumReSmulPredualVector
        (Measure.addHaarScalarFactor (finBasis ℝ E).addHaar (volume : Measure E) : ℝ)⁻¹
        (fun j ↦ g j) y)
    (φ : DualDensityTest 𝓘(ℝ, E) M F V) :
    BundleDistribution.ofSection 𝓘(ℝ, E) F s φ =
      ∑ j, ((g j : 𝓢'(E, ℂ)) ((𝒫).testLocalization i j φ)).re := by
  set c := Measure.addHaarScalarFactor (finBasis ℝ E).addHaar (volume : Measure E)
  have hc : c ≠ 0 := (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure
    (finBasis ℝ E).addHaar volume).ne'
  have hμ : (finBasis ℝ E).addHaar = c • (volume : Measure E) :=
    Measure.isAddLeftInvariant_eq_smul _ _
  have hint (j : Fin (finrank ℝ (F →L[ℝ] ℝ))) :
      Integrable (fun y ↦ ((𝒫).testLocalization i j φ y • g j y).re) (volume : Measure E) :=
    (Lp.integrable_schwartzMap_smul ((𝒫).testLocalization i j φ) (g j)).re
  rw [A.ofSection_apply_of_forall_notMem_eq_zero hs h0 φ, hμ, Measure.restrict_smul,
    integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul, ← integral_const_mul]
  simp_rw [A.eval_testLocalization_eq_setIntegral ρ hρ i _ φ]
  rw [← integral_finsetSum _ fun j _ ↦ (hint j).integrableOn]
  refine integral_congr_ae ?_
  filter_upwards [hcoord, ae_restrict_mem (A.image i).isOpen.measurableSet] with y hy hyi
  have hyc : y ∈ ((𝒫).chartData i).chart.target := by
    simpa using A.image_subset_dualDensityCenterChart_target i hyi
  rw [hy, (𝒫).chartCutoff_apply_of_mem hyc, map_smul, Basis.apply_sumReSmulPredualVector]
  simp only [smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [(𝒫).testLocalization_apply_of_mem i j φ hyc,
    dualDensitySquareChartPartition_chartData_chart,
    A.dualDensityCenterChart_symm_apply i y]
  simp only [Complex.ofReal_re, Complex.re_ofReal_mul,
    dualDensitySquareChartPartition_chartData_trivialization]
  field_simp

/-- **Reconstruction in one chart.** Let `c` be the factor between the Haar measure of the fixed
basis of `E` and `volume`. For `Lᵖ` functions `gⱼ` agreeing almost everywhere on the image of
chart `i` with functions `Gⱼ`, the section supported in chart `i` that reads as
`χᵢ • c⁻¹ • ∑ⱼ Re Gⱼ • eⱼ`, for the chart cutoff `χᵢ` of `A.dualDensitySquareChartPartition ρ hρ`,
pairs a test `ψ` as the sum over `j` of the real parts of the regular distributions of `gⱼ` at the
localizations `ψᵢⱼ`. -/
private theorem ofSection_sqrtNormalized_smul_chartSection_apply {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (i : Fin A.n) {g : Fin (finrank ℝ (F →L[ℝ] ℝ)) → Lp ℂ p (volume : Measure E)}
    {G : Fin (finrank ℝ (F →L[ℝ] ℝ)) → E → ℂ}
    (hgG : ∀ j, g j =ᵐ[volume.restrict (A.image i)] G j)
    (hs : Continuous fun x ↦ TotalSpace.mk' F x (ρ.sqrtNormalized i x •
      A.chartSection i ((finBasis ℝ (F →L[ℝ] ℝ)).sumReSmulPredualVector
        (Measure.addHaarScalarFactor (finBasis ℝ E).addHaar (volume : Measure E) : ℝ)⁻¹ G) x))
    (ψ : DualDensityTest 𝓘(ℝ, E) M F V) :
    BundleDistribution.ofSection 𝓘(ℝ, E) F (fun x ↦ ρ.sqrtNormalized i x •
      A.chartSection i ((finBasis ℝ (F →L[ℝ] ℝ)).sumReSmulPredualVector
        (Measure.addHaarScalarFactor (finBasis ℝ E).addHaar (volume : Measure E) : ℝ)⁻¹ G) x) ψ =
      ∑ j, ((g j : 𝓢'(E, ℂ)) ((𝒫).testLocalization i j ψ)).re := by
  refine A.ofSection_apply_eq_sum_re_testLocalization ρ hρ (hs.locallyIntegrableSection _)
    (fun x hx ↦ by rw [chartSection_eq_zero fun h ↦ absurd h hx, smul_zero]) ?_ ψ
  filter_upwards [ae_all_iff.2 hgG, ae_restrict_mem (A.image i).isOpen.measurableSet]
    with y hy hyi
  rw [A.coord_sqrtNormalized_smul_chartSection ρ hρ _ hyi]
  simp only [Basis.sumReSmulPredualVector_apply, hy]

/-- **Sections from regular localizations.** Let `T` be a distributional section of `V` whose
localizations, for the square chart partition built from the finite bundle atlas `A` and a
subordinate partition of unity, are the tempered distributions of `Lᵖ` functions `gᵢⱼ` which agree
almost everywhere on the image of chart `i` with functions `Gᵢⱼ` of class `Cⁿ` there. Then `T` is
the distributional section of a `Cⁿ` section. -/
theorem exists_contMDiff_ofSection_eq_of_localization_eq {n : ℕ∞} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {T : BundleDistribution 𝓘(ℝ, E) M F V}
    {g : Fin A.n → Fin (finrank ℝ (F →L[ℝ] ℝ)) → Lp ℂ p (volume : Measure E)}
    {G : Fin A.n → Fin (finrank ℝ (F →L[ℝ] ℝ)) → E → ℂ}
    (hg : ∀ i j, (𝒫).localization i j T = (g i j : 𝓢'(E, ℂ)))
    (hgG : ∀ i j, g i j =ᵐ[volume.restrict (A.image i)] G i j)
    (hGn : ∀ i j, ContDiffOn ℝ n (G i j) (A.image i)) :
    ∃ s : ∀ x, V x, ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) n
      (fun x ↦ TotalSpace.mk' F x (s x)) ∧ BundleDistribution.ofSection 𝓘(ℝ, E) F s = T := by
  -- The section `∑ᵢ uᵢ`, where `uᵢ` reads as `χᵢ • c⁻¹ • ∑ⱼ Re Gᵢⱼ • eⱼ` in chart `i`, for
  -- the chart cutoff `χᵢ`.
  set c := Measure.addHaarScalarFactor (finBasis ℝ E).addHaar (volume : Measure E)
  let u (i : Fin A.n) : ∀ x, V x := fun x ↦ ρ.sqrtNormalized i x •
    A.chartSection i
      ((finBasis ℝ (F →L[ℝ] ℝ)).sumReSmulPredualVector (c : ℝ)⁻¹ (G i)) x
  have := IsManifold.of_le (I := 𝓘(ℝ, E)) (M := M) (m := n) (n := ∞) (by exact_mod_cast le_top)
  have := ContMDiffVectorBundle.of_le (F := F) (E := V) (IB := 𝓘(ℝ, E)) (m := n) (n := ∞)
    (by exact_mod_cast le_top)
  have hG (i : Fin A.n) : ContDiffOn ℝ n
      ((finBasis ℝ (F →L[ℝ] ℝ)).sumReSmulPredualVector (c : ℝ)⁻¹ (G i))
      (A.image i) := by
    rw [funext (Basis.sumReSmulPredualVector_apply _ _ _)]
    exact contDiffOn_const.smul (.sum fun j _ ↦
      (Complex.reCLM.contDiff.comp_contDiffOn (hGn i j)).smul contDiffOn_const)
  have hu (i : Fin A.n) : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) n
      fun x ↦ TotalSpace.mk' F x (u i x) :=
    A.contMDiff_smul_chartSection ((ρ.sqrtNormalized i).contMDiff.of_le (by exact_mod_cast le_top))
      (A.image i).isOpen
      ((hρ.tsupport_sqrtNormalized_subset i).trans (A.dom_subset_dom_inter_preimage_image i))
      (hG i)
  refine ⟨fun x ↦ ∑ i, u i x, .sum_section fun i _ ↦ hu i, ?_⟩
  -- It reconstructs `T` from its localizations.
  ext ψ
  rw [BundleDistribution.ofSection_sum _ fun i _ ↦ (hu i).continuous.locallyIntegrableSection _,
    ← (𝒫).reconstruction_localization T,
    SquareChartPartition.reconstruction_apply, Fintype.sum_prod_type]
  simp only [FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ofSection_sqrtNormalized_smul_chartSection_apply ρ hρ i (hgG i) (hu i).continuous]
  simp_rw [hg i]

end Reconstruction

end TauCeti.FiniteBundleAtlas
