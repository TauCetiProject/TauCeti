/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Bernoulli
public import TauCeti.Statistics.EValue.Utility.Product
public import TauCeti.Topology.UnitInterval.Quarter
import TauCeti.Examples.MeasureTheory.Integral.EReal.Jensen
import TauCeti.Examples.Statistics.EValue
import TauCeti.MeasureTheory.Integral.EReal.Jensen
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Topology.UnitInterval.Half

/-!
# Examples: expected logarithms for two coin tosses

* For two independent tosses, with the null `Ber (1/4)` and the alternative `Ber (1/2)` for each
  one, the greatest expected logarithm of an e-variable is `log (4 / 3)`. It is twice the value
  `log (4 / 3) / 2` for one toss.
* For a fair bit `B`, let the alternative be the law of `(B, B)`, and let the null be that of two
  independent fair bits. The two marginals of the alternative are in the null for one bit, so their
  greatest expected logarithms are `0`. The greatest expected logarithm for the pair is `log 2`, the
  mutual information of the two bits. So the inequality for dependent observations can be strict.
-/

public section

open MeasureTheory ProbabilityTheory Set unitInterval
open scoped ENNReal

namespace TauCeti.Examples.ProductExpectedLog

/-! ### Two independent tosses -/

/-- The greatest expected logarithm for two independent tosses, with the null `Ber (1/4)` and the
alternative `Ber (1/2)` for each one, is `log (4 / 3)`. -/
theorem iSup_erealIntegral_log_quarter_half_prod :
    ⨆ (Z : Bool × Bool → ℝ≥0∞)
        (_ : IsEVar Z {Ber(true, false, quarter).prod Ber(true, false, quarter)}),
        erealIntegral (Ber(true, false, half).prod Ber(true, false, half))
          (fun z ↦ ENNReal.log (Z z)) =
      ((Real.log (4 / 3) : ℝ) : EReal) := by
  have hone : ⨆ (X : Bool → ℝ≥0∞) (_ : IsEVar X {Ber(true, false, quarter)}),
      erealIntegral Ber(true, false, half) (fun b ↦ ENNReal.log (X b)) =
        ((Real.log (4 / 3) / 2 : ℝ) : EReal) := by
    rw [← ERealJensenExample.iSup_erealIntegral_log_coin]
    refine iSup_congr fun X ↦ iSup_congr_Prop ?_ fun _ ↦ rfl
    rw [EValue.isEVar_bernoulliMeasure_quarter_iff]
    simp [lintegral_add_measure, lintegral_smul_measure, div_eq_mul_inv, mul_comm, mul_assoc]
  -- The likelihood ratio of `Ber (1/2)` with respect to `Ber (1/4)` has values `2` and `2 / 3`.
  have h := iSup_erealIntegral_log_prod_eq_add (S := {Ber(true, false, quarter)}) (by simp)
    (by simp) Ber(true, false, half) (Q := Ber(true, false, half))
    EValue.isEVar_bernoulliMeasure_quarter_cond fun Y' hY' ↦ by
      refine le_of_eq_of_le ?_ (EValue.isEVar_bernoulliMeasure_quarter_iff.1 hY')
      have h4 : (2⁻¹ : ℝ≥0∞) * 2⁻¹ = 4⁻¹ := by
        rw [← ENNReal.mul_inv (by simp) (by simp)]
        norm_num
      simp only [Probability.lintegral_bernoulliMeasure, symm_half, toNNReal_half, ENNReal.smul_def,
        smul_eq_mul, Bool.cond_true, Bool.cond_false, div_eq_mul_inv, ENNReal.coe_inv_two, ← h4]
      rw [ENNReal.mul_inv (by simp) (by simp), inv_inv]
      ring
  rw [image2_singleton, hone, ← EReal.coe_add, add_halves] at h
  exact h

/-! ### Two equal bits -/

/-- For the law `Ber((true, true), (false, false), 1/2)` of two equal fair bits, and the null of two
independent fair bits, the greatest expected logarithm is `log 2`. -/
theorem iSup_erealIntegral_log_equal_bits :
    ⨆ (Z : Bool × Bool → ℝ≥0∞)
        (_ : IsEVar Z {Ber(true, false, half).prod Ber(true, false, half)}),
        erealIntegral Ber((true, true), (false, false), half) (fun z ↦ ENNReal.log (Z z)) =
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
  rw [← hlog]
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

/-- The inequality `iSup_erealIntegral_log_fst_add_snd_le` is strict for two equal fair bits. -/
theorem iSup_erealIntegral_log_fst_add_snd_lt_equal_bits :
    (⨆ (X : Bool → ℝ≥0∞) (_ : IsEVar X {Ber(true, false, half)}),
          erealIntegral (Ber((true, true), (false, false), half) : Measure (Bool × Bool)).fst
            (fun x ↦ ENNReal.log (X x))) +
        ⨆ (Y : Bool → ℝ≥0∞) (_ : IsEVar Y {Ber(true, false, half)}),
          erealIntegral (Ber((true, true), (false, false), half) : Measure (Bool × Bool)).snd
            (fun y ↦ ENNReal.log (Y y)) <
      ⨆ (Z : Bool × Bool → ℝ≥0∞)
        (_ : IsEVar Z (image2 Measure.prod {Ber(true, false, half)} {Ber(true, false, half)})),
        erealIntegral Ber((true, true), (false, false), half) (fun z ↦ ENNReal.log (Z z)) := by
  have hfst : (Ber((true, true), (false, false), half) : Measure (Bool × Bool)).fst =
      Ber(true, false, half) := by simp [Measure.fst]
  have hsnd : (Ber((true, true), (false, false), half) : Measure (Bool × Bool)).snd =
      Ber(true, false, half) := by simp [Measure.snd]
  -- One fair bit gives no evidence against the law of a fair bit.
  have hzero : ⨆ (X : Bool → ℝ≥0∞) (_ : IsEVar X {Ber(true, false, half)}),
      erealIntegral Ber(true, false, half) (fun b ↦ ENNReal.log (X b)) = 0 := by
    refine le_antisymm (iSup₂_le fun X hX ↦ ?_)
      (le_iSup₂_of_le 1 (isEVar_one_iff.2 (by simp)) (by simp))
    exact (erealIntegral_log_le_log_lintegral hX.measurable.aemeasurable).trans
      (ENNReal.log_le_zero_iff.2 (hX.lintegral_le_one rfl))
  rw [image2_singleton, iSup_erealIntegral_log_equal_bits, hfst, hsnd, hzero, add_zero,
    EReal.coe_pos]
  exact Real.log_pos one_lt_two

end TauCeti.Examples.ProductExpectedLog
