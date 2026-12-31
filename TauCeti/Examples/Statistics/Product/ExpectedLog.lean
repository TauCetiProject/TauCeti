/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Bernoulli
public import TauCeti.Statistics.EValue.Utility.Product
import TauCeti.MeasureTheory.Integral.EReal.Jensen
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Topology.UnitInterval.Half

/-!
# Examples: expected logarithms for two equal bits

For a fair bit `B`, let the alternative be the law of `(B, B)`, and let the null be that of two
independent fair bits. The two marginals of the alternative are in the null for one bit, so their
maximal expected logarithms are `0`. The maximal expected logarithm for the pair is `log 2`, the
mutual information of the two bits. So the inequality for dependent observations can be strict.
-/

public section

open MeasureTheory ProbabilityTheory Set unitInterval
open scoped ENNReal

namespace TauCeti.Examples.ProductExpectedLog

/-- For the law `Ber((true, true), (false, false), 1/2)` of two equal fair bits, and the null of two
independent fair bits, the maximal expected logarithm is `log 2`. -/
theorem maxEVarUtility_log_equal_bits :
    Ber((true, true), (false, false), half).maxEVarUtility
        {Ber(true, false, half).prod Ber(true, false, half)} .log =
      ((Real.log 2 : ℝ) : EReal) := by
  have hprod (Z : Bool × Bool → ℝ≥0∞) :
      ∫⁻ z, Z z ∂Ber(true, false, half).prod Ber(true, false, half) =
        2⁻¹ * (2⁻¹ * Z (true, true) + 2⁻¹ * Z (true, false)) +
          2⁻¹ * (2⁻¹ * Z (false, true) + 2⁻¹ * Z (false, false)) := by
    rw [lintegral_prod _ (measurable_of_finite Z).aemeasurable]
    simp only [Probability.lintegral_bernoulliMeasure, symm_half, toNNReal_half, ENNReal.smul_def,
      smul_eq_mul, ENNReal.coe_inv_two]
  have hlog : ENNReal.log 2 = ((Real.log 2 : ℝ) : EReal) := by
    rw [← ENNReal.ofReal_ofNat, ENNReal.log_ofReal_of_pos two_pos]
  rw [← hlog, Measure.maxEVarUtility_def]
  simp only [EVarUtility.log_apply]
  refine le_antisymm (iSup₂_le fun Z hZ ↦ ?_)
    (le_iSup₂_of_le (fun z ↦ if z.1 = z.2 then 2 else 0) ?_ ?_)
  · refine (erealIntegral_log_le_log_lintegral hZ.measurable.aemeasurable).trans
      (ENNReal.log_le_log ?_)
    -- The mean of `Z` for two equal bits is at most twice its mean for two independent bits.
    calc ∫⁻ z, Z z ∂Ber((true, true), (false, false), half)
        = 2⁻¹ * Z (true, true) + 2⁻¹ * Z (false, false) := by
          simp [Probability.lintegral_bernoulliMeasure, ENNReal.smul_def]
      _ = 2 * (2⁻¹ * (2⁻¹ * Z (true, true)) + 2⁻¹ * (2⁻¹ * Z (false, false))) := by
          rw [← mul_add 2⁻¹ (2⁻¹ * _), ← mul_assoc 2,
            ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
      _ ≤ 2 * ∫⁻ z, Z z ∂Ber(true, false, half).prod Ber(true, false, half) := by
          rw [hprod]
          gcongr
          · exact le_self_add
          · exact le_add_self
      _ ≤ 2 := mul_le_of_le_one_right' (hZ.lintegral_le_one rfl)
  · refine isEVar_singleton_iff.2 ⟨measurable_of_finite _, ?_⟩
    rw [hprod]
    simp [ENNReal.inv_mul_cancel, ENNReal.inv_two_add_inv_two]
  · rw [Probability.erealIntegral_bernoulliMeasure]
    simp only [ite_true, hlog]
    norm_cast
    exact le_of_eq (by ring)

/-- The inequality `MeasureTheory.Measure.maxEVarUtility_log_fst_add_snd_le` is strict for two equal
fair bits. -/
theorem maxEVarUtility_log_fst_add_snd_lt_equal_bits :
    (Ber((true, true), (false, false), half) : Measure (Bool × Bool)).fst.maxEVarUtility
          {Ber(true, false, half)} .log +
        (Ber((true, true), (false, false), half) : Measure (Bool × Bool)).snd.maxEVarUtility
          {Ber(true, false, half)} .log <
      Ber((true, true), (false, false), half).maxEVarUtility
        (image2 Measure.prod {Ber(true, false, half)} {Ber(true, false, half)}) .log := by
  have hfst : (Ber((true, true), (false, false), half) : Measure (Bool × Bool)).fst =
      Ber(true, false, half) := by simp [Measure.fst]
  have hsnd : (Ber((true, true), (false, false), half) : Measure (Bool × Bool)).snd =
      Ber(true, false, half) := by simp [Measure.snd]
  -- One fair bit gives no evidence against the law of a fair bit.
  have hzero : Ber(true, false, half).maxEVarUtility {Ber(true, false, half)} .log = 0 := by
    refine le_antisymm (Measure.maxEVarUtility_le_iff.2 fun X hX ↦ ?_)
      (Measure.maxEVarUtility_log_nonneg _ (by simp))
    simp only [EVarUtility.log_apply]
    exact (erealIntegral_log_le_log_lintegral hX.measurable.aemeasurable).trans
      (ENNReal.log_le_zero_iff.2 (hX.lintegral_le_one rfl))
  rw [image2_singleton, maxEVarUtility_log_equal_bits, hfst, hsnd, hzero, add_zero, EReal.coe_pos]
  exact Real.log_pos one_lt_two

end TauCeti.Examples.ProductExpectedLog
