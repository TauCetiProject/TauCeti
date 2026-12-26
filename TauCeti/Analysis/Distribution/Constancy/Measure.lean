/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.MeasureTheory.Integral.CompactlySupported
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive.Basic

/-!
# Measures with vanishing derivative on an interval

A measure finite on compact subsets of an interval whose integral against derivatives of
supported tests vanishes agrees there with a constant multiple of Lebesgue measure.
The proof follows
`MeasureTheory.LocallyIntegrableOn.exists_ae_eq_const_Ioo_of_integral_deriv_smul_eq_zero`,
using measure extensionality for the final step.
-/

public section

open Set
open scoped CompactlySupported ContDiff ENNReal Topology

namespace MeasureTheory.Measure

/-- A measure finite on compact subsets of a bounded open interval whose distributional derivative
vanishes there is a constant multiple of Lebesgue measure on that interval. -/
theorem exists_restrict_Ioo_eq_smul_volume_of_integral_deriv_eq_zero (μ : Measure ℝ)
    {a b : ℝ} (hab : a < b) (hfin : ∀ K, IsCompact K → K ⊆ Ioo a b → μ K < ⊤)
    (h : ∀ ψ : ℝ → ℝ, ContDiff ℝ 1 ψ → tsupport ψ ⊆ Ioo a b →
      ∫ x, deriv ψ x ∂μ = 0) :
    ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ μ.restrict (Ioo a b) = c • volume.restrict (Ioo a b) := by
  obtain ⟨ρ, hρs, hρnonneg, hρint⟩ := TestFunction.exists_nonneg_integral_eq_one
    (Ω := ⟨Ioo a b, isOpen_Ioo⟩) (n := 0) (μ := (volume : Measure ℝ))
    isOpen_Ioo (nonempty_Ioo.mpr hab) Subset.rfl
  have hint {g : ℝ → ℝ} (hg : Continuous g) (hgc : HasCompactSupport g)
      (hgs : tsupport g ⊆ Ioo a b) : Integrable g μ :=
    (integrableOn_iff_integrable_of_support_subset (subset_tsupport g)).1
      (hg.continuousOn.integrableOn_of_subset_isCompact hgc (isClosed_tsupport g).measurableSet
        Subset.rfl (hfin _ hgc hgs).ne)
  let c := ∫ x, ρ x ∂μ
  have hc : 0 ≤ c := integral_nonneg hρnonneg
  refine ⟨ENNReal.ofReal c, ENNReal.ofReal_ne_top, ?_⟩
  apply ext_of_integral_eq_on_compactlySupported_of_isOpen (s := Ioo a b) isOpen_Ioo
  · simp [Measure.restrict_apply measurableSet_Ioo.compl]
  · simp [Measure.restrict_apply measurableSet_Ioo.compl]
  · intro K hK hKs
    rw [Measure.restrict_apply hK.measurableSet, inter_eq_left.mpr hKs]
    exact hfin K hK hKs
  · intro K hK hKs
    simp only [_root_.smul_apply, smul_eq_mul, Measure.restrict_apply hK.measurableSet,
      inter_eq_left.mpr hKs]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top
  · intro g hgs
    let m := ∫ x, g x
    have hgdiff : ContDiff ℝ ((0 : ℕ∞) : ℕ∞ω) (fun x ↦ g x) := by
      simpa using (contDiff_zero (𝕜 := ℝ)).mpr g.continuous
    have hρdiff : ContDiff ℝ ((0 : ℕ∞) : ℕ∞ω) (fun x ↦ ρ x) := by
      simpa using ρ.contDiff
    obtain ⟨ψ, hψ, hψs, hψd⟩ :=
      hgdiff.exists_contDiff_deriv_eq_sub_integral_mul (n := 0) hgs hρdiff hρs hρint
    have hgint : ∫ x, g x ∂μ = m * c := by
      have hρμ : Integrable ρ μ := hint ρ.continuous ρ.hasCompactSupport hρs
      have hzero : (∫ x, (g x - m * ρ x) ∂μ) = 0 := by
        have hψzero := h ψ (hψ.of_le (by norm_num)) hψs
        rwa [hψd] at hψzero
      have hgμ : Integrable (fun x ↦ g x) μ := hint g.continuous g.hasCompactSupport hgs
      rw [integral_sub hgμ (hρμ.const_mul m), integral_const_mul, sub_eq_zero] at hzero
      exact hzero
    rw [integral_smul_measure, ENNReal.toReal_ofReal hc, smul_eq_mul]
    have hg0 : ∀ x ∉ Ioo a b, g x = 0 := fun x hx ↦
      image_eq_zero_of_notMem_tsupport (fun hx' ↦ hx (hgs hx'))
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hg0,
      setIntegral_eq_integral_of_forall_compl_eq_zero hg0, hgint, mul_comm]

end MeasureTheory.Measure
