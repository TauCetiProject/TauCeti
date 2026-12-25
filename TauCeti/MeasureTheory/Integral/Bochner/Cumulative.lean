/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.Order.Cadlag
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Cumulative Bochner integrals on ordered spaces

An integrable function has a bounded-variation cumulative integral. If the measure has no
atoms at singletons, this cumulative integral is continuous. For an arbitrary measure, the integral
over `(a, t]` is right-continuous in `t`. These statements apply in
particular to nonnegative real time, without extending the integrand to negative times.
-/

public section

open Set Filter
open scoped Topology

namespace MeasureTheory

variable {ι E : Type*} [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
  [MeasurableSpace ι] [OpensMeasurableSpace ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {μ : Measure ι} {f : ι → E}

/-- The cumulative Bochner integral of an integrable function is continuous for a measure
vanishing on singletons. -/
theorem Integrable.continuous_integral_Iic [FirstCountableTopology ι] [NullSingletonClass μ]
    (hf : Integrable f μ) :
    Continuous (fun t => ∫ s in Iic t, f s ∂μ) := by
  rw [continuous_iff_continuousAt]
  intro t
  simp_rw [← integral_indicator measurableSet_Iic]
  apply continuousAt_of_dominated (bound := fun s => ‖f s‖)
  · exact Eventually.of_forall fun u => hf.aestronglyMeasurable.indicator measurableSet_Iic
  · exact Eventually.of_forall fun u => ae_of_all _ fun s => norm_indicator_le_norm_self _ _
  · exact hf.norm
  · have hne : ∀ᵐ s ∂μ, s ≠ t := by
      simpa only [ae_iff, not_not, ofPred_eq_eq_singleton] using measure_singleton t
    filter_upwards [hne] with s hs
    rcases lt_or_gt_of_ne hs with hst | hts
    · apply (continuousAt_const (y := f s)).congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds hst] with u hu
      simp [hu.le]
    · apply (continuousAt_const (y := (0 : E))).congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds hts] with u hu
      simp [not_le.mpr hu]

/-- The total variation of a cumulative Bochner integral is bounded by the integral of the
norm. Atoms are allowed. -/
theorem Integrable.eVariationOn_integral_Iic_le (hf : Integrable f μ) :
    eVariationOn (fun t => ∫ s in Iic t, f s ∂μ) univ ≤
      ENNReal.ofReal (∫ s, ‖f s‖ ∂μ) := by
  simp only [eVariationOn, iSup_le_iff]
  rintro ⟨n, u, hu, -⟩
  have hcell (i : ℕ) :
      edist (∫ s in Iic (u (i + 1)), f s ∂μ) (∫ s in Iic (u i), f s ∂μ) ≤
        ENNReal.ofReal ((∫ s in Iic (u (i + 1)), ‖f s‖ ∂μ) -
          ∫ s in Iic (u i), ‖f s‖ ∂μ) := by
    rw [eDist_eq_eNorm_sub, ← ofReal_norm, ← setIntegral_sdiff measurableSet_Iic
      hf.integrableOn (Iic_subset_Iic.mpr (hu (Nat.le_succ i))),
      ← setIntegral_sdiff measurableSet_Iic hf.norm.integrableOn
        (Iic_subset_Iic.mpr (hu (Nat.le_succ i)))]
    exact ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm _)
  calc
    _ ≤ ∑ i ∈ Finset.range n, ENNReal.ofReal
        ((∫ s in Iic (u (i + 1)), ‖f s‖ ∂μ) - ∫ s in Iic (u i), ‖f s‖ ∂μ) :=
      Finset.sum_le_sum fun i _ => hcell i
    _ = ENNReal.ofReal ((∫ s in Iic (u n), ‖f s‖ ∂μ) -
        ∫ s in Iic (u 0), ‖f s‖ ∂μ) := by
      rw [← ENNReal.ofReal_sum_of_nonneg]
      · exact congrArg ENNReal.ofReal (Finset.sum_range_sub
          (fun i => ∫ s in Iic (u i), ‖f s‖ ∂μ) n)
      · intro i _
        exact sub_nonneg.mpr (setIntegral_mono_set hf.norm.integrableOn
          (ae_of_all _ fun s => norm_nonneg _)
          (ae_of_all _ (Iic_subset_Iic.mpr (hu (Nat.le_succ i)))))
    _ ≤ ENNReal.ofReal (∫ s, ‖f s‖ ∂μ) := by
      apply ENNReal.ofReal_le_ofReal
      exact (sub_le_self _ (integral_nonneg fun s => norm_nonneg _)).trans
        (integral_mono_measure Measure.restrict_le_self (ae_of_all _ fun s => norm_nonneg _)
          hf.norm)

/-- A path integrable on a finite horizon has a continuous accumulated integral throughout
that horizon for a measure vanishing on singletons. -/
theorem IntegrableOn.continuousOn_integral_Ioc [FirstCountableTopology ι]
    [NullSingletonClass μ] {a b : ι} (hf : IntegrableOn f (Ioc a b) μ) :
    ContinuousOn (fun t => ∫ s in Ioc a t, f s ∂μ) (Iic b) := by
  refine hf.continuous_integral_Iic.continuousOn.congr ?_
  intro t ht
  simp only [Measure.restrict_restrict measurableSet_Iic, Iic_inter_Ioc_of_le ht]

/-- Local integrability on every finite horizon gives a continuous accumulated integral
for a measure vanishing on singletons. No integrability on the whole space is required. -/
theorem continuous_integral_Ioc [FirstCountableTopology ι] [NullSingletonClass μ]
    {a : ι} (hf : ∀ b, IntegrableOn f (Ioc a b) μ) :
    Continuous (fun t => ∫ s in Ioc a t, f s ∂μ) := by
  refine continuous_iff_continuousAt.2 fun t ↦ ?_
  by_cases ht : ∃ T, t < T
  · obtain ⟨T, ht⟩ := ht
    exact ((hf T).continuousOn_integral_Ioc t ht.le).continuousAt (Iic_mem_nhds ht)
  · have htop : Iic t = univ := by
      ext u
      simp only [mem_Iic, mem_univ, iff_true]
      exact le_of_not_gt (fun hu ↦ ht ⟨u, hu⟩)
    exact ((hf t).continuousOn_integral_Ioc t le_rfl).continuousAt (by rw [htop]; exact univ_mem)

/-- The variation of an accumulated integral on a finite horizon is bounded by its pathwise
integral norm. No atomlessness or integrability outside the horizon is required. -/
theorem IntegrableOn.eVariationOn_integral_Ioc_le {a b : ι}
    (hf : IntegrableOn f (Ioc a b) μ) :
    eVariationOn (fun t => ∫ s in Ioc a t, f s ∂μ) (Iic b) ≤
      ENNReal.ofReal (∫ s in Ioc a b, ‖f s‖ ∂μ) := by
  have heq : EqOn (fun t => ∫ s in Iic t, f s ∂μ.restrict (Ioc a b))
      (fun t => ∫ s in Ioc a t, f s ∂μ) (Iic b) := by
    intro t ht
    simp only [Measure.restrict_restrict measurableSet_Iic, Iic_inter_Ioc_of_le ht]
  rw [← eVariationOn.congr heq]
  exact (eVariationOn.mono _ (subset_univ _)).trans hf.eVariationOn_integral_Iic_le

/-- The total variation of an accumulated integral is bounded by the integral of the norm. Atoms are
allowed, and both sides may be infinite. -/
theorem eVariationOn_integral_Ioc_le_lintegral {a : ι}
    (hf : ∀ b, AEStronglyMeasurable f (μ.restrict (Ioc a b))) :
    eVariationOn (fun t => ∫ s in Ioc a t, f s ∂μ) univ ≤ ∫⁻ s in Ioi a, ‖f s‖ₑ ∂μ := by
  rcases eq_or_ne (∫⁻ s in Ioi a, ‖f s‖ₑ ∂μ) ⊤ with h | h
  · exact h ▸ le_top
  have hle (b : ι) : ∫⁻ s in Ioc a b, ‖f s‖ₑ ∂μ ≤ ∫⁻ s in Ioi a, ‖f s‖ₑ ∂μ :=
    lintegral_mono_set Ioc_subset_Ioi_self
  have hint (b : ι) : IntegrableOn f (Ioc a b) μ := ⟨hf b, (hle b).trans_lt h.lt_top⟩
  rw [eVariationOn.eq_biSup_inter_Icc]
  refine iSup₂_le fun p _ ↦ (eVariationOn.mono _
    (inter_subset_right.trans Icc_subset_Iic_self)).trans
      ((hint p.2).eVariationOn_integral_Ioc_le.trans ?_)
  rw [ofReal_integral_norm_eq_lintegral_eNorm (hint p.2)]
  exact hle p.2

omit [OrderTopology ι] in
/-- The increment over `(s, t]` of an accumulated integral is the integral over `(s, t]`. -/
theorem setIntegral_Ioc_sub_setIntegral_Ioc [OrderClosedTopology ι] {a s t : ι}
    (hf : IntegrableOn f (Ioc a t) μ) (has : a ≤ s) (hst : s ≤ t) :
    ∫ u in Ioc a t, f u ∂μ - ∫ u in Ioc a s, f u ∂μ = ∫ u in Ioc s t, f u ∂μ := by
  rw [← Ioc_union_Ioc_eq_Ioc has hst] at hf ⊢
  rw [setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hf.left_of_union
    hf.right_of_union, add_sub_cancel_left]

/-- Local integrability on every finite horizon gives a right-continuous accumulated integral. The
measure may have atoms, and no integrability on the whole space is required. -/
theorem isRightContinuous_integral_Ioc [FirstCountableTopology ι] {a : ι}
    (hf : ∀ b, IntegrableOn f (Ioc a b) μ) :
    IsRightContinuous (fun t => ∫ s in Ioc a t, f s ∂μ) := by
  intro t
  by_cases ht : ∃ T, t < T
  · obtain ⟨T, hT⟩ := ht
    simp_rw [ContinuousWithinAt, ← integral_indicator measurableSet_Ioc]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun s => ‖(Ioc a T).indicator f s‖) (Eventually.of_forall fun u =>
        (aestronglyMeasurable_indicator_iff measurableSet_Ioc).2 (hf u).aestronglyMeasurable) ?_
      ((hf T).integrable_indicator measurableSet_Ioc).norm (ae_of_all _ fun s => ?_)
    · filter_upwards [Ioo_mem_nhdsGT hT] with u hu
      exact ae_of_all _ fun s =>
        norm_indicator_le_of_subset (Ioc_subset_Ioc_right hu.2.le) f s
    · refine tendsto_const_nhds.congr' ?_
      rcases le_or_gt s t with hs | hs
      · filter_upwards [self_mem_nhdsWithin] with u hu
        simp [indicator, hs, hs.trans (le_of_lt hu)]
      · filter_upwards [Ioo_mem_nhdsGT hs] with u hu
        simp [indicator, hs.not_ge, hu.2.not_ge]
  · have hempty : Ioi t = ∅ := eq_empty_of_forall_notMem fun b hb ↦ ht ⟨b, hb⟩
    simp [ContinuousWithinAt, hempty]

end MeasureTheory
