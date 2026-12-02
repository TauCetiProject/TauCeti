/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.PartitionOfUnity
public import TauCeti.Geometry.Manifold.ExtChartAt.Measure
public import TauCeti.Geometry.Manifold.Measure.PositiveDensity.Basic
import TauCeti.Geometry.Manifold.ExtChartAt.Integral
import TauCeti.Geometry.Manifold.ExtChartAt.Measurable
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Det
import TauCeti.Topology.Compactness.Paracompact

/-!
# Existence of positive continuous density measures on manifolds

Every Hausdorff paracompact finite-dimensional real `C¹` manifold `M` (possibly with boundary or
corners) admits a positive continuous density measure (`TauCeti.exists_isPositiveDensityMeasure`),
built by summing chart-localized additive Haar measures (`OpenPartialHomeomorph.localChartMeasure`)
weighted by a continuous partition of unity subordinate to a covering `C¹` atlas
(`MeasureTheory.Measure.isPositiveDensityMeasure_sum_localChartMeasure`). In particular, every
Hausdorff Lindelöf `C¹` manifold admits one (`TauCeti.exists_isPositiveDensityMeasure_of_lindelof`).

## Main results

* `MeasureTheory.Measure.isPositiveDensityMeasure_sum_localChartMeasure`: summing
  `localChartMeasure` weighted by a supplied continuous partition of unity subordinate to any family
  of charts in the `C¹` maximal atlas produces a positive continuous density measure, with no
  Hausdorff or paracompactness assumption.
* `TauCeti.exists_isPositiveDensityMeasure`: existence of a positive continuous density measure on
  every Hausdorff paracompact `C¹` manifold via a partition of unity.
* `TauCeti.exists_isPositiveDensityMeasure_of_lindelof`: existence on every Hausdorff Lindelöf `C¹`
  manifold.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal Manifold Topology

noncomputable section

namespace TauCeti

section Existence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M]

open Classical in
/-- Coordinate summand attached to an atlas `φ`, partition of unity `ρ`, and chart `e₀`. -/
private def partitionSummand {ι : Type*} (φ : ι → OpenPartialHomeomorph M H)
    (ρ : PartitionOfUnity ι M univ) (e₀ : OpenPartialHomeomorph M H) (i : ι) : E → ℝ :=
  (I.extendCoordChange e₀ (φ i)).source.indicator fun y ↦
    |(fderivWithin ℝ (I.extendCoordChange e₀ (φ i)) (range I) y).det| *
      ρ i ((e₀.extend I).symm y)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [ChartedSpace H M]
  [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M] in
private theorem partitionSummand_nonneg {ι : Type*} (φ : ι → OpenPartialHomeomorph M H)
    (ρ : PartitionOfUnity ι M univ) (e₀ : OpenPartialHomeomorph M H) (i : ι) (y : E) :
    0 ≤ partitionSummand (I := I) φ ρ e₀ i y :=
  indicator_nonneg (fun _ _ ↦ mul_nonneg (abs_nonneg _) (ρ.nonneg i _)) y

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [ChartedSpace H M]
  [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M] in
private theorem locallyFinite_partitionSummand {ι : Type*} (φ : ι → OpenPartialHomeomorph M H)
    (ρ : PartitionOfUnity ι M univ) (e₀ : OpenPartialHomeomorph M H) :
    LocallyFinite fun i : ι ↦
      {y : (e₀.extend I).target | partitionSummand (I := I) φ ρ e₀ i y.val ≠ 0} := by
  refine (ρ.locallyFinite.preimage_continuous
    (continuousOn_iff_continuous_domRestrict.1 e₀.continuousOn_extend_symm)).subset ?_
  intro i y hy
  exact fun hzero ↦ hy (indicator_apply_eq_zero.2 fun _ ↦ by
    rw [domRestrict_apply] at hzero; rw [hzero, mul_zero])

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M] in
private theorem continuousOn_finsum_partitionSummand {ι : Type*}
    (φ : ι → OpenPartialHomeomorph M H) (hφ : ∀ i, φ i ∈ IsManifold.maximalAtlas I 1 M)
    (ρ : PartitionOfUnity ι M univ) (hρ : ρ.IsSubordinate fun i ↦ (φ i).source)
    {e₀ : OpenPartialHomeomorph M H} (he₀ : e₀ ∈ IsManifold.maximalAtlas I 1 M) :
    ContinuousOn (fun y ↦ ∑ᶠ i : ι, partitionSummand (I := I) φ ρ e₀ i y)
      (e₀.extend I).target := by
  refine continuousOn_iff_continuous_domRestrict.2 <|
    continuous_finsum (f := fun i (y : (e₀.extend I).target) ↦
        partitionSummand (I := I) φ ρ e₀ i y.val)
      (fun i ↦ continuousOn_iff_continuous_domRestrict.1
        (e₀.continuousOn_indicator_abs_det_fderivWithin_extendCoordChange_mul (φ i) I
          he₀ (hφ i) (ρ i).continuous (hρ i))) ?_
  exact locallyFinite_partitionSummand (I := I) φ ρ e₀

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M] in
private theorem finsum_partitionSummand_pos {ι : Type*}
    (φ : ι → OpenPartialHomeomorph M H) (hφ : ∀ i, φ i ∈ IsManifold.maximalAtlas I 1 M)
    (ρ : PartitionOfUnity ι M univ) (hρ : ρ.IsSubordinate fun i ↦ (φ i).source)
    {e₀ : OpenPartialHomeomorph M H} (he₀ : e₀ ∈ IsManifold.maximalAtlas I 1 M)
    {y : E} (hy : y ∈ (e₀.extend I).target) :
    0 < ∑ᶠ i : ι, partitionSummand (I := I) φ ρ e₀ i y := by
  have hfin : (Function.support fun i ↦ partitionSummand (I := I) φ ρ e₀ i y).Finite :=
    (locallyFinite_partitionSummand (I := I) φ ρ e₀).point_finite ⟨y, hy⟩
  obtain ⟨i, hi_pos⟩ := ρ.exists_pos (mem_univ ((e₀.extend I).symm y))
  have hyΦ : y ∈ (I.extendCoordChange e₀ (φ i)).source :=
    I.mem_extendCoordChange_source_iff.2 ⟨hy, hρ i (subset_tsupport _ hi_pos.ne')⟩
  have hhi_pos : 0 < partitionSummand (I := I) φ ρ e₀ i y := by
    rw [partitionSummand, indicator_of_mem hyΦ]
    exact mul_pos (I.abs_det_fderivWithin_extendCoordChange_pos he₀ (hφ i) hyΦ) hi_pos
  exact finsum_pos (partitionSummand_nonneg (I := I) φ ρ e₀ · y) ⟨i, hhi_pos⟩ hfin

omit [MeasurableSpace E] [BorelSpace E] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M] in
private theorem countable_support_partitionSummand {ι : Type*}
    (φ : ι → OpenPartialHomeomorph M H) (ρ : PartitionOfUnity ι M univ)
    (e₀ : OpenPartialHomeomorph M H) :
    {i : ι | ((e₀.extend I).target ∩
      Function.support (partitionSummand (I := I) φ ρ e₀ i)).Nonempty}.Countable := by
  have : LocallyCompactSpace (e₀.extend I).target := by
    rw [e₀.extend_target]
    exact ((e₀.open_target.preimage I.continuous_symm).isLocallyClosed.inter
      I.isClosed_range.isLocallyClosed).locallyCompactSpace
  have : SigmaCompactSpace (e₀.extend I).target :=
    sigmaCompactSpace_of_locallyCompact_secondCountable
  set S := {i : ι | ((e₀.extend I).target ∩
    Function.support (partitionSummand (I := I) φ ρ e₀ i)).Nonempty}
  have hlf : LocallyFinite fun i : S ↦
      {y : (e₀.extend I).target | partitionSummand (I := I) φ ρ e₀ i.val y.val ≠ 0} :=
    (locallyFinite_partitionSummand (I := I) φ ρ e₀).comp_injective Subtype.val_injective
  have hne : ∀ i : S,
      {y : (e₀.extend I).target | partitionSummand (I := I) φ ρ e₀ i.val y.val ≠ 0}.Nonempty :=
    fun ⟨_, y, hyT, hy⟩ ↦ ⟨⟨y, hyT⟩, hy⟩
  exact Set.countable_coe_iff.1 (countable_univ_iff.1 (hlf.countable_univ hne))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [ChartedSpace H M]
  [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M] in
private theorem tsum_ofReal_partitionSummand {ι : Type*}
    (φ : ι → OpenPartialHomeomorph M H) (ρ : PartitionOfUnity ι M univ)
    (e₀ : OpenPartialHomeomorph M H) {y : E} (hy : y ∈ (e₀.extend I).target) :
    ∑' i : {i : ι | ((e₀.extend I).target ∩
        Function.support (partitionSummand (I := I) φ ρ e₀ i)).Nonempty},
        ENNReal.ofReal (partitionSummand (I := I) φ ρ e₀ i.val y) =
      ENNReal.ofReal (∑ᶠ i : ι, partitionSummand (I := I) φ ρ e₀ i y) := by
  have hfin : (Function.support fun i : ι ↦ partitionSummand (I := I) φ ρ e₀ i y).Finite :=
    (locallyFinite_partitionSummand (I := I) φ ρ e₀).point_finite ⟨y, hy⟩
  rw [tsum_subtype_eq_of_support_subset
      (s := {i : ι | ((e₀.extend I).target ∩
        Function.support (partitionSummand (I := I) φ ρ e₀ i)).Nonempty})
      (f := fun i ↦ ENNReal.ofReal (partitionSummand (I := I) φ ρ e₀ i y))
      (fun i hi ↦ ⟨y, hy, fun h0 ↦ hi (by simp [h0])⟩),
    ← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ partitionSummand_nonneg (I := I) φ ρ e₀ i y)
      (summable_of_hasFiniteSupport hfin),
    tsum_eq_finsum hfin]

omit [FiniteDimensional ℝ E] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M] in
private theorem setLIntegral_ofReal_partitionSummand_eq_zero {ι : Type*} (ν : Measure E)
    (φ : ι → OpenPartialHomeomorph M H) (ρ : PartitionOfUnity ι M univ)
    (e₀ : OpenPartialHomeomorph M H) {A : Set E} (hA : MeasurableSet A)
    {i : ι} (hi : ¬((e₀.extend I).target ∩
      Function.support (partitionSummand (I := I) φ ρ e₀ i)).Nonempty) :
    ∫⁻ y in A ∩ (e₀.extend I).target,
      ENNReal.ofReal (partitionSummand (I := I) φ ρ e₀ i y) ∂ν = 0 := by
  have hzero : EqOn (fun y ↦ ENNReal.ofReal (partitionSummand (I := I) φ ρ e₀ i y))
      (fun _ ↦ 0) (A ∩ (e₀.extend I).target) := fun y hy ↦ by
    have h0 : partitionSummand (I := I) φ ρ e₀ i y = 0 := by
      by_contra hne
      exact hi ⟨y, hy.2, hne⟩
    simp [h0]
  rw [setLIntegral_congr_fun (hA.inter (e₀.measurableSet_extend_target I)) hzero, lintegral_zero]

omit [IsManifold I 1 M] in
/-- Pushing the partition-of-unity sum of local chart measures forward into chart `e₀` yields
the finsum density `∑ᶠ i, partitionSummand φ ρ e₀ i`. -/
private theorem map_restrict_sum_localChartMeasure (ν : Measure E) [ν.IsAddHaarMeasure]
    {ι : Type*} (φ : ι → OpenPartialHomeomorph M H) (hφ : ∀ i, φ i ∈ IsManifold.maximalAtlas I 1 M)
    (ρ : PartitionOfUnity ι M univ) (hρ : ρ.IsSubordinate fun i ↦ (φ i).source)
    {e₀ : OpenPartialHomeomorph M H} (he₀ : e₀ ∈ IsManifold.maximalAtlas I 1 M) :
    (((Measure.sum fun i : ι ↦
        (φ i).localChartMeasure I ν fun y ↦
          ENNReal.ofReal (ρ i (((φ i).extend I).symm y))).restrict e₀.source).map
        (e₀.extend I)) =
      (ν.restrict (e₀.extend I).target).withDensity
        fun y ↦ ENNReal.ofReal (∑ᶠ i : ι, partitionSummand (I := I) φ ρ e₀ i y) := by
  classical
  set S := {i : ι | ((e₀.extend I).target ∩
    Function.support (partitionSummand (I := I) φ ρ e₀ i)).Nonempty}
  have : Countable S := (countable_support_partitionSummand (I := I) φ ρ e₀).to_subtype
  have hT₀ : MeasurableSet (e₀.extend I).target := e₀.measurableSet_extend_target I
  ext A hA
  have hpre := e₀.measurableSet_preimage_extend_inter I hA
  rw [e₀.map_restrict_extend_apply I _ hA, Measure.sum_apply _ hpre,
    withDensity_apply _ hA, Measure.restrict_restrict hA]
  have hterm (i : ι) : ((φ i).localChartMeasure I ν fun y ↦
        ENNReal.ofReal (ρ i (((φ i).extend I).symm y)))
      (e₀.extend I ⁻¹' A ∩ e₀.source) =
      ∫⁻ y in A ∩ (e₀.extend I).target,
        ENNReal.ofReal (partitionSummand (I := I) φ ρ e₀ i y) ∂ν := by
    rw [← e₀.map_restrict_extend_apply I _ hA,
      e₀.map_restrict_localChartMeasure_apply (φ i) I he₀ (hφ i) ν _ hA]
    refine setLIntegral_congr_fun (hA.inter hT₀) fun y _ ↦ ?_
    by_cases hy : y ∈ (I.extendCoordChange e₀ (φ i)).source
    · simp only [indicator_of_mem hy, partitionSummand, ENNReal.ofReal_mul (abs_nonneg _),
        I.extend_symm_extendCoordChange hy]
    · simp only [indicator_of_notMem hy, partitionSummand, ENNReal.ofReal_zero]
  have haem (i : S) : AEMeasurable
      (fun y ↦ ENNReal.ofReal (partitionSummand (I := I) φ ρ e₀ i.val y))
      (ν.restrict (A ∩ (e₀.extend I).target)) :=
    ((ENNReal.continuous_ofReal.comp_continuousOn
      (e₀.continuousOn_indicator_abs_det_fderivWithin_extendCoordChange_mul (φ i.val) I
        he₀ (hφ i.val) (ρ i.val).continuous (hρ i.val))).aemeasurable hT₀).mono_measure
      (Measure.restrict_mono inter_subset_right le_rfl)
  simp_rw [hterm]
  rw [← tsum_subtype_eq_of_support_subset (s := S) fun i hi ↦ not_not.mp fun hiS ↦
      hi (setLIntegral_ofReal_partitionSummand_eq_zero (I := I) ν φ ρ e₀ hA hiS),
    ← lintegral_tsum haem]
  exact setLIntegral_congr_fun (hA.inter hT₀) fun y hy ↦
    tsum_ofReal_partitionSummand (I := I) φ ρ e₀ hy.2

/-- **Partition-of-unity sum measure.** Given an additive Haar measure `ν` on the model and a
continuous partition of unity `ρ` subordinate to a family of charts `φ` in the `C¹` maximal atlas,
summing the weighted local chart measures yields a positive continuous density measure. -/
theorem _root_.MeasureTheory.Measure.isPositiveDensityMeasure_sum_localChartMeasure
    (ν : Measure E) [ν.IsAddHaarMeasure]
    {ι : Type*} (φ : ι → OpenPartialHomeomorph M H) (hφ : ∀ i, φ i ∈ IsManifold.maximalAtlas I 1 M)
    (ρ : PartitionOfUnity ι M univ) (hρ : ρ.IsSubordinate fun i ↦ (φ i).source) :
    IsPositiveDensityMeasure I
      (Measure.sum fun i : ι ↦
        (φ i).localChartMeasure I ν fun y ↦
          ENNReal.ofReal (ρ i (((φ i).extend I).symm y))) := by
  refine (isPositiveDensityMeasure_iff_of_isAddHaarMeasure ν).2 fun x₀ ↦ ?_
  refine ⟨fun y ↦ ∑ᶠ i : ι, partitionSummand (I := I) φ ρ (chartAt H x₀) i y, ?_, ?_, ?_⟩
  · simpa only [extChartAt] using
      continuousOn_finsum_partitionSummand (I := I) φ hφ ρ hρ
        (IsManifold.chart_mem_maximalAtlas x₀)
  · intro _ hy
    rw [extChartAt] at hy
    exact finsum_partitionSummand_pos (I := I) φ hφ ρ hρ
      (IsManifold.chart_mem_maximalAtlas x₀) hy
  · simpa only [extChartAt, (chartAt H x₀).extend_source] using
      map_restrict_sum_localChartMeasure (I := I) ν φ hφ ρ hρ
        (IsManifold.chart_mem_maximalAtlas x₀)

/-- **Existence of a positive continuous density measure.** Every Hausdorff paracompact
finite-dimensional `C¹` manifold (possibly with boundary or corners) admits a positive continuous
density measure, built from a continuous partition of unity subordinate to the preferred charts. -/
theorem exists_isPositiveDensityMeasure [T2Space M] [ParacompactSpace M] :
    ∃ μ : Measure M, IsPositiveDensityMeasure I μ := by
  have : NormalSpace M := NormalSpace.of_paracompactSpace_r1Space
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate (X := M) isClosed_univ
    (fun x : M ↦ (chartAt H x).source) (fun x ↦ (chartAt H x).open_source)
    fun x _ ↦ mem_iUnion.2 ⟨x, mem_chart_source H x⟩
  exact ⟨_, (Module.finBasis ℝ E).addHaar.isPositiveDensityMeasure_sum_localChartMeasure (I := I)
    (chartAt H) (fun x ↦ IsManifold.chart_mem_maximalAtlas x) ρ hρ⟩

/-- Every Hausdorff Lindelöf finite-dimensional `C¹` manifold admits a positive continuous density
measure. -/
theorem exists_isPositiveDensityMeasure_of_lindelof [T2Space M] [LindelofSpace M] :
    ∃ μ : Measure M, IsPositiveDensityMeasure I μ := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  exact exists_isPositiveDensityMeasure (I := I)

end Existence

end TauCeti
