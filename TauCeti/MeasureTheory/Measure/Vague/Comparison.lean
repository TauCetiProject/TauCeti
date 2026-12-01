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
-/

public section

open Filter Set
open scoped ENNReal Topology

namespace MeasureTheory

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [IsFiniteMeasureOnCompacts μ] {μn : ℕ → Measure X} {U : Set X}

private theorem tendsto_lintegral_of_liminf_open_limsup_compact
    (hlower : ∀ G : Set X, IsOpen G → IsCompact (closure G) → closure G ⊆ U →
      μ G ≤ liminf (fun n ↦ μn n G) atTop)
    (hupper : ∀ K : Set X, IsCompact K → K ⊆ U →
      limsup (fun n ↦ μn n K) atTop ≤ μ K)
    {f : X → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f)
    (hfs : tsupport f ⊆ U) (hf₀ : ∀ x, 0 ≤ f x) :
    Tendsto (fun n ↦ ∫⁻ x, ENNReal.ofReal (f x) ∂μn n) atTop
      (𝓝 (∫⁻ x, ENNReal.ofReal (f x) ∂μ)) := by
  let L (t : ℝ) : Set X := {x | t < f x}
  let C (t : ℝ) : Set X := {x | t ≤ f x}
  have hCclosed (t : ℝ) : IsClosed (C t) := isClosed_le continuous_const hf
  have hCL (t : ℝ) : L t ⊆ C t := fun x h ↦
    show t ≤ f x from le_of_lt (show t < f x from h)
  have hCs (t : ℝ) (ht : 0 < t) : C t ⊆ tsupport f := fun x hx ↦
    subset_tsupport f (ne_of_gt (ht.trans_le (show t ≤ f x from hx)))
  have htend : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      Tendsto (fun n ↦ μn n (L t)) atTop (𝓝 (μ (L t))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi,
      meas_le_ae_eq_meas_lt μ (volume.restrict (Ioi (0 : ℝ))) f] with t ht heq
    have hc := (hCclosed t)
    have hcc := hfc.of_isClosed_subset hc (hCs t ht)
    have hclos : closure (L t) ⊆ tsupport f := (closure_minimal (hCL t) hc).trans (hCs t ht)
    apply tendsto_of_le_liminf_of_limsup_le
      (hlower (L t) (isOpen_lt continuous_const hf)
        (hfc.of_isClosed_subset isClosed_closure hclos) (hclos.trans hfs))
    exact (limsup_le_limsup (Eventually.of_forall fun _ ↦ measure_mono (hCL t))).trans
      ((hupper (C t) hcc ((hCs t ht).trans hfs)).trans_eq heq)
  obtain ⟨B, hB⟩ := hfc.exists_bound_of_continuous hf
  obtain ⟨M, hM, hMfin⟩ := exists_between (hfc.measure_lt_top (μ := μ))
  have hevent : ∀ᶠ n in atTop, μn n (tsupport f) < M :=
    eventually_lt_of_limsup_lt ((hupper _ hfc hfs).trans_lt hM)
  simp_rw [lintegral_eq_lintegral_meas_lt _ (Eventually.of_forall hf₀)
    hf.measurable.aemeasurable]
  apply tendsto_lintegral_filter_of_dominated_convergence'
    ((Iic B).indicator (fun _ ↦ M)) ?_ ?_ ?_ htend
  · exact Eventually.of_forall fun n ↦
      (show Antitone (fun t ↦ μn n (L t)) from
        fun _ _ h ↦ measure_mono fun _ hx ↦ h.trans_lt hx).measurable.aemeasurable
  · filter_upwards [hevent] with n hn
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    by_cases h : t ≤ B
    · rw [indicator_of_mem h]
      exact (measure_mono ((hCL t).trans (hCs t ht))).trans hn.le
    · have hL : L t = ∅ := by
        apply eq_empty_iff_forall_notMem.2
        intro x hx
        have hfx : f x ≤ B := (le_abs_self (f x)).trans (hB x)
        exact h ((show t < f x from hx).le.trans hfx)
      rw [hL, measure_empty]
      exact zero_le
  · rw [lintegral_indicator measurableSet_Iic, setLIntegral_const,
      Measure.restrict_apply measurableSet_Iic, inter_comm]
    exact ENNReal.mul_ne_top hMfin.ne
      ((measure_mono (show Ioi (0 : ℝ) ∩ Iic B ⊆ Ioc 0 B from fun _ hx ↦ hx)).trans_lt
        (by simp [Real.volume_Ioc])).ne

private theorem tendsto_integral_of_liminf_open_limsup_compact_nonneg
    [∀ n, IsFiniteMeasureOnCompacts (μn n)]
    (hlower : ∀ G : Set X, IsOpen G → IsCompact (closure G) → closure G ⊆ U →
      μ G ≤ liminf (fun n ↦ μn n G) atTop)
    (hupper : ∀ K : Set X, IsCompact K → K ⊆ U →
      limsup (fun n ↦ μn n K) atTop ≤ μ K)
    {f : X → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f)
    (hfs : tsupport f ⊆ U) (hf₀ : ∀ x, 0 ≤ f x) :
    Tendsto (fun n ↦ ∫ x, f x ∂μn n) atTop (𝓝 (∫ x, f x ∂μ)) := by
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
    [∀ n, IsFiniteMeasureOnCompacts (μn n)]
    (hlower : ∀ G : Set X, IsOpen G → IsCompact (closure G) → closure G ⊆ U →
      μ G ≤ liminf (fun n ↦ μn n G) atTop)
    (hupper : ∀ K : Set X, IsCompact K → K ⊆ U →
      limsup (fun n ↦ μn n K) atTop ≤ μ K)
    {f : X → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) (hfs : tsupport f ⊆ U) :
    Tendsto (fun n ↦ ∫ x, f x ∂μn n) atTop (𝓝 (∫ x, f x ∂μ)) := by
  have hpos : tsupport (fun x ↦ max (f x) 0) ⊆ tsupport f :=
    closure_mono fun x hx ↦ by
      by_contra h
      exact hx (by simp [Function.notMem_support.1 h])
  have hneg : tsupport (fun x ↦ max (-f x) 0) ⊆ tsupport f :=
    closure_mono fun x hx ↦ by
      by_contra h
      exact hx (by simp [Function.notMem_support.1 h])
  have hcpos := hfc.of_isClosed_subset isClosed_closure hpos
  have hcneg := hfc.of_isClosed_subset isClosed_closure hneg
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
