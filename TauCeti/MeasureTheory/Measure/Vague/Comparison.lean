/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-!
# Vague convergence from open and compact comparisons

For measures finite on compact sets, lower bounds on relatively compact open sets and
upper bounds on compact sets give convergence against compactly supported continuous tests.
Layer cake reduces to convergence on almost every positive superlevel set.

## References

* The layer-cake argument follows
  `MeasureTheory.lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure`
  in `Mathlib.MeasureTheory.Measure.Portmanteau`.
* P. Mattila, *Geometry of Sets and Measures in Euclidean Spaces*, Chapter 1
  (weak convergence of Radon measures).
-/

public section

open Filter Set
open scoped ENNReal Topology

namespace MeasureTheory

variable {X ι : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X} [IsFiniteMeasureOnCompacts μ] {l : Filter ι} [l.IsCountablyGenerated]
  {μs : ι → Measure X} {U : Set X}

/-- Open-set lower bounds and compact-set upper bounds imply convergence of extended integrals
of nonnegative continuous tests whose compact support is contained in the comparison region.
Only the target measure needs to be finite on compact sets. -/
theorem tendsto_lintegral_of_liminf_open_limsup_compact
    (hlower : ∀ G : Set X, IsOpen G → IsCompact (closure G) → closure G ⊆ U →
      μ G ≤ liminf (fun i ↦ μs i G) l)
    (hupper : ∀ K : Set X, IsCompact K → K ⊆ U →
      limsup (fun i ↦ μs i K) l ≤ μ K)
    {f : X → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f)
    (hfs : tsupport f ⊆ U) (hf₀ : ∀ x, 0 ≤ f x) :
    Tendsto (fun i ↦ ∫⁻ x, ENNReal.ofReal (f x) ∂μs i) l
      (𝓝 (∫⁻ x, ENNReal.ofReal (f x) ∂μ)) := by
  have hCclosed (t : ℝ) : IsClosed {x | t ≤ f x} := isClosed_le continuous_const hf
  have hCL (t : ℝ) : {x | t < f x} ⊆ {x | t ≤ f x} := by
    simp only [subset_def, mem_ofPred_eq]
    exact fun _ h ↦ h.le
  have hCs (t : ℝ) (ht : 0 < t) : {x | t ≤ f x} ⊆ tsupport f := fun x hx ↦
    subset_tsupport f (ne_of_gt (ht.trans_le hx))
  have htend : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      Tendsto (fun i ↦ μs i {x | t < f x}) l (𝓝 (μ {x | t < f x})) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi,
      meas_le_ae_eq_meas_lt μ (volume.restrict (Ioi (0 : ℝ))) f] with t ht heq
    have hcc := hfc.of_isClosed_subset (hCclosed t) (hCs t ht)
    have hclos : closure {x | t < f x} ⊆ tsupport f :=
      (closure_minimal (hCL t) (hCclosed t)).trans (hCs t ht)
    apply tendsto_of_le_liminf_of_limsup_le
      (hlower {x | t < f x} (isOpen_lt continuous_const hf)
        (hfc.of_isClosed_subset isClosed_closure hclos) (hclos.trans hfs))
    exact (limsup_le_limsup (Eventually.of_forall fun _ ↦ measure_mono (hCL t))).trans
      ((hupper {x | t ≤ f x} hcc ((hCs t ht).trans hfs)).trans_eq heq)
  obtain ⟨B, hB⟩ := hfc.exists_bound_of_continuous hf
  obtain ⟨M, hM, hMfin⟩ := exists_between (hfc.measure_lt_top (μ := μ))
  have hevent : ∀ᶠ i in l, μs i (tsupport f) < M :=
    eventually_lt_of_limsup_lt ((hupper _ hfc hfs).trans_lt hM)
  simp_rw [lintegral_eq_lintegral_meas_lt _ (Eventually.of_forall hf₀)
    hf.measurable.aemeasurable]
  apply tendsto_lintegral_filter_of_dominated_convergence'
    ((Iic B).indicator (fun _ ↦ M)) ?_ ?_ ?_ htend
  · have hanti (i : ι) : Antitone (fun t ↦ μs i {x | t < f x}) :=
      fun _ _ h ↦ measure_mono fun _ hx ↦ h.trans_lt hx
    exact Eventually.of_forall fun i ↦ (hanti i).measurable.aemeasurable
  · filter_upwards [hevent] with i hi
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    by_cases h : t ≤ B
    · rw [indicator_of_mem h]
      exact (measure_mono ((hCL t).trans (hCs t ht))).trans hi.le
    · have hL : {x | t < f x} = ∅ := by
        apply eq_empty_iff_forall_notMem.2
        intro x hx
        have hfx : f x ≤ B := (le_abs_self (f x)).trans (hB x)
        exact h (hx.le.trans hfx)
      rw [hL, measure_empty]
      exact zero_le
  · rw [lintegral_indicator measurableSet_Iic, setLIntegral_const,
      Measure.restrict_apply measurableSet_Iic, inter_comm]
    rw [Ioi_inter_Iic]
    exact ENNReal.mul_ne_top hMfin.ne (by simp [Real.volume_Ioc])

private theorem tendsto_integral_of_liminf_open_limsup_compact_nonneg
    [∀ i, IsFiniteMeasureOnCompacts (μs i)]
    (hlower : ∀ G : Set X, IsOpen G → IsCompact (closure G) → closure G ⊆ U →
      μ G ≤ liminf (fun i ↦ μs i G) l)
    (hupper : ∀ K : Set X, IsCompact K → K ⊆ U →
      limsup (fun i ↦ μs i K) l ≤ μ K)
    {f : X → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f)
    (hfs : tsupport f ⊆ U) (hf₀ : ∀ x, 0 ≤ f x) :
    Tendsto (fun i ↦ ∫ x, f x ∂μs i) l (𝓝 (∫ x, f x ∂μ)) := by
  have heq (ν : Measure X) [IsFiniteMeasureOnCompacts ν] :
      ENNReal.ofReal (∫ x, f x ∂ν) = ∫⁻ x, ENNReal.ofReal (f x) ∂ν :=
    ofReal_integral_eq_lintegral_ofReal (hf.integrable_of_hasCompactSupport hfc)
      (Eventually.of_forall hf₀)
  have hfin : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≠ ∞ := by
    rw [← heq μ]
    exact ENNReal.ofReal_ne_top
  have h := (ENNReal.tendsto_toReal hfin).comp
    (tendsto_lintegral_of_liminf_open_limsup_compact hlower hupper hf hfc hfs hf₀)
  simpa only [Function.comp_def, ← heq, ENNReal.toReal_ofReal (integral_nonneg hf₀)] using h

/-- Open-set lower bounds and compact-set upper bounds imply convergence of integrals against
continuous real tests whose compact support is contained in the comparison region. -/
theorem tendsto_integral_of_liminf_open_limsup_compact
    [∀ i, IsFiniteMeasureOnCompacts (μs i)]
    (hlower : ∀ G : Set X, IsOpen G → IsCompact (closure G) → closure G ⊆ U →
      μ G ≤ liminf (fun i ↦ μs i G) l)
    (hupper : ∀ K : Set X, IsCompact K → K ⊆ U →
      limsup (fun i ↦ μs i K) l ≤ μ K)
    {f : X → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) (hfs : tsupport f ⊆ U) :
    Tendsto (fun i ↦ ∫ x, f x ∂μs i) l (𝓝 (∫ x, f x ∂μ)) := by
  have hpos := tsupport_comp_subset (g := fun y : ℝ ↦ max y 0) (by simp) f
  have hneg := tsupport_comp_subset (g := fun y : ℝ ↦ max (-y) 0) (by simp) f
  have hcpos := hfc.comp_left (g := fun y : ℝ ↦ max y 0) (by simp)
  have hcneg := hfc.comp_left (g := fun y : ℝ ↦ max (-y) 0) (by simp)
  have hfp : Continuous (fun x ↦ max (f x) 0) := hf.max continuous_const
  have hfn : Continuous (fun x ↦ max (-f x) 0) := hf.neg.max continuous_const
  have hp := tendsto_integral_of_liminf_open_limsup_compact_nonneg hlower hupper hfp hcpos
    (hpos.trans hfs) (fun x ↦ le_max_right (f x) 0)
  have hn := tendsto_integral_of_liminf_open_limsup_compact_nonneg hlower hupper hfn hcneg
    (hneg.trans hfs) (fun x ↦ le_max_right (-f x) 0)
  have heq (ν : Measure X) [IsFiniteMeasureOnCompacts ν] :
      (∫ x, max (f x) 0 ∂ν) - (∫ x, max (-f x) 0 ∂ν) = ∫ x, f x ∂ν := by
    rw [← integral_sub (hfp.integrable_of_hasCompactSupport hcpos)
      (hfn.integrable_of_hasCompactSupport hcneg)]
    simp only [max_zero_sub_max_neg_zero_eq_self]
  simpa only [heq] using hp.sub hn

end MeasureTheory
