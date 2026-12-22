/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Cumulative Bochner integrals on ordered spaces

An integrable function has a bounded-variation cumulative integral. If the measure has no
atoms at singletons, this cumulative integral is continuous. In general it is right-continuous, and
its limit from the left at `t` is the integral over the points strictly before `t`. These statements
apply in particular to nonnegative real time, without extending the integrand to negative times.

## Provenance

`MeasureTheory.IntegrableOn.tendsto_integral_Ioc_nhdsGT` is adapted from
`tendsto_setIntegral_Ioc_nhdsGT` of `BrownianMotion/Ito/Pathwise.lean` in brownian-motion
(https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne.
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

omit [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι] [OpensMeasurableSpace ι] in
/-- If each point is eventually in `S u` exactly when it is in `S₀`, and `S u` is eventually
contained in a set on which `f` is integrable, then the integrals of `f` over `S u` tend to its
integral over `S₀`. -/
private theorem tendsto_setIntegral_of_eventually_mem_iff {α : Type*} {l : Filter α}
    [l.IsCountablyGenerated] {S : α → Set ι} {S₀ B : Set ι} (hB : MeasurableSet B)
    (hf : IntegrableOn f B μ) (hSm : ∀ u, MeasurableSet (S u)) (hS₀ : MeasurableSet S₀)
    (hS : ∀ s, ∀ᶠ u in l, s ∈ S u ↔ s ∈ S₀) (hSB : ∀ᶠ u in l, S u ⊆ B) :
    Tendsto (fun u ↦ ∫ s in S u, f s ∂μ) l (𝓝 (∫ s in S₀, f s ∂μ)) := by
  simp_rw [← integral_indicator (hSm _), ← integral_indicator hS₀]
  refine tendsto_integral_filter_of_dominated_convergence (B.indicator fun s ↦ ‖f s‖) ?_ ?_
    (IntegrableOn.integrable_indicator (f := fun s ↦ ‖f s‖) hf.norm hB)
    (ae_of_all _ fun s ↦ tendsto_const_nhds.congr' ?_)
  · filter_upwards [hSB] with u hu
    exact ((hf.mono_set hu).integrable_indicator (hSm u)).aestronglyMeasurable
  · filter_upwards [hSB] with u hu
    refine ae_of_all _ fun s ↦ ?_
    rw [norm_indicator_eq_indicator_norm]
    exact indicator_le_indicator_of_subset hu (fun _ ↦ norm_nonneg _) s
  · filter_upwards [hS s] with u hu
    by_cases hs : s ∈ S₀ <;> simp [hs, hu]

/-- A cumulative Bochner integral is right-continuous at `t` if the function is integrable up to
some point after `t`. Atoms are allowed. -/
theorem IntegrableOn.tendsto_integral_Iic_nhdsGT [FirstCountableTopology ι] {t T : ι}
    (hf : IntegrableOn f (Iic T) μ) (htT : t < T) :
    Tendsto (fun u ↦ ∫ s in Iic u, f s ∂μ) (𝓝[>] t) (𝓝 (∫ s in Iic t, f s ∂μ)) := by
  refine tendsto_setIntegral_of_eventually_mem_iff measurableSet_Iic hf
    (fun _ ↦ measurableSet_Iic) measurableSet_Iic (fun s ↦ ?_) ?_
  · rcases le_or_gt s t with hst | hts
    · filter_upwards [self_mem_nhdsWithin] with u hu
      simp [hst, hst.trans (le_of_lt hu)]
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hts)] with u hu
      simp [not_le.2 hts, not_le.2 hu]
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds htT)] with u hu
    exact Iic_subset_Iic.2 (le_of_lt hu)

/-- The limit from the left at `t` of a cumulative Bochner integral is the integral over the points
strictly before `t`. Atoms are allowed. -/
theorem IntegrableOn.tendsto_integral_Iic_nhdsLT [FirstCountableTopology ι] {t : ι}
    (hf : IntegrableOn f (Iio t) μ) :
    Tendsto (fun u ↦ ∫ s in Iic u, f s ∂μ) (𝓝[<] t) (𝓝 (∫ s in Iio t, f s ∂μ)) := by
  refine tendsto_setIntegral_of_eventually_mem_iff measurableSet_Iio hf
    (fun _ ↦ measurableSet_Iic) measurableSet_Iio (fun s ↦ ?_) ?_
  · rcases lt_or_ge s t with hst | hts
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hst)] with u hu
      simp [hst, le_of_lt hu]
    · filter_upwards [self_mem_nhdsWithin] with u hu
      simp [not_lt.2 hts, not_le.2 (lt_of_lt_of_le hu hts)]
  · filter_upwards [self_mem_nhdsWithin] with u hu
    exact Iic_subset_Iio.2 hu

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

/-- An accumulated integral over `(a, u]` is right-continuous in `u` at `t` if the function is
integrable on `(a, T]` for some `T` after `t`. Atoms are allowed. -/
theorem IntegrableOn.tendsto_integral_Ioc_nhdsGT [FirstCountableTopology ι] {a t T : ι}
    (hf : IntegrableOn f (Ioc a T) μ) (htT : t < T) :
    Tendsto (fun u ↦ ∫ s in Ioc a u, f s ∂μ) (𝓝[>] t) (𝓝 (∫ s in Ioc a t, f s ∂μ)) := by
  have h := (Integrable.integrableOn (s := Iic T) hf).tendsto_integral_Iic_nhdsGT htT
  simp only [Measure.restrict_restrict measurableSet_Iic, Iic_inter_Ioc_of_le htT.le] at h
  refine h.congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds htT)] with u hu
  rw [Iic_inter_Ioc_of_le (le_of_lt hu)]

/-- The limit from the left at `t` of an accumulated integral over `(a, u]` is the integral over
`(a, t)`. Atoms are allowed. -/
theorem IntegrableOn.tendsto_integral_Ioc_nhdsLT [FirstCountableTopology ι] {a t : ι}
    (hf : IntegrableOn f (Ioo a t) μ) :
    Tendsto (fun u ↦ ∫ s in Ioc a u, f s ∂μ) (𝓝[<] t) (𝓝 (∫ s in Ioo a t, f s ∂μ)) := by
  have h := (Integrable.integrableOn (s := Iio t) hf).tendsto_integral_Iic_nhdsLT
  rw [Measure.restrict_restrict measurableSet_Iio,
    inter_eq_right.2 (Ioo_subset_Iio_self : Ioo a t ⊆ Iio t)] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hset : Iic u ∩ Ioo a t = Ioc a u := by
    ext s
    exact ⟨fun hs ↦ ⟨hs.2.1, hs.1⟩, fun hs ↦ ⟨hs.2, hs.1, lt_of_le_of_lt hs.2 hu⟩⟩
  rw [Measure.restrict_restrict measurableSet_Iic, hset]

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

end MeasureTheory
