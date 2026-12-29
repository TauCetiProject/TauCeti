/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Bernoulli
public import TauCeti.MeasureTheory.Integral.EReal.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Topology.UnitInterval.Half

/-!
# Examples: randomization, data processing and iterated extended integrals

* The integral of an extended-real function against a mixture may be `-∞` while its iterated
  integral is `0`, so `MeasureTheory.erealIntegral_bind` needs an integrability hypothesis.
* Randomization can increase the supremum of the expected values of a function which is not concave:
  for `x ↦ x ^ 2` and the functions bounded by `1`, a fair coin with values `0` and `2` does better
  than every function.
* A Markov kernel does not increase the supremum of the expected logarithms of the measurable
  functions with integral at most `1` for a set of measures. The inequality can be strict. On two
  points, the supremum of the expected logarithms under a fair coin, for the functions of mean at
  most `1` under a coin of parameter `1 / 4`, is `log (4 / 3) / 2`. It becomes `0` when the two
  points are merged.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal unitInterval

namespace TauCeti

namespace ERealJensenExample

/-! ### A mixture for which the iterated integral is larger -/

/-- The integral against a mixture may be `⊥` while the iterated integral is `0`: take infinitely
many copies of the counting measure on two points, and the function with values `1` and `-1`. -/
theorem erealIntegral_bind_eq_bot_and_iterated_eq_zero :
    erealIntegral ((Measure.count : Measure ℕ).bind fun _ ↦ (Measure.count : Measure Bool))
        (fun b ↦ ((if b then 1 else -1 : ℝ) : EReal)) = ⊥ ∧
      erealIntegral (Measure.count : Measure ℕ) (fun _ ↦
        erealIntegral (Measure.count : Measure Bool)
          fun b ↦ ((if b then 1 else -1 : ℝ) : EReal)) = 0 := by
  constructor
  · rw [erealIntegral_eq_bot_iff, Measure.lintegral_bind aemeasurable_const (by fun_prop)]
    simp [← EReal.coe_neg, lintegral_count, Measure.count_univ]
  · rw [erealIntegral_coe (Integrable.of_finite)]
    simp [integral_count, erealIntegral_def]

/-! ### Randomization for a convex function -/

/-- The square is not concave, and randomization increases the supremum of its expected values among
the functions bounded by `1`, already on a space with one point. -/
theorem iSup_erealIntegral_sq_lt_kernel :
    ⨆ X ∈ {X : Unit → ℝ≥0∞ | ∀ a, X a ≤ 1},
        erealIntegral (Measure.dirac ()) (fun a ↦ ((X a ^ 2 : ℝ≥0∞) : EReal)) <
      ⨆ (κ : Kernel Unit ℝ≥0∞) (_ : IsMarkovKernel κ)
        (_ : (fun a ↦ ∫⁻ x, x ∂κ a) ∈ {X : Unit → ℝ≥0∞ | ∀ a, X a ≤ 1}),
        erealIntegral (κ ∘ₘ Measure.dirac ()) (fun x ↦ ((x ^ 2 : ℝ≥0∞) : EReal)) := by
  have hleft : ⨆ X ∈ {X : Unit → ℝ≥0∞ | ∀ a, X a ≤ 1},
      erealIntegral (Measure.dirac ()) (fun a ↦ ((X a ^ 2 : ℝ≥0∞) : EReal)) ≤ 1 := by
    refine iSup₂_le fun X hX ↦ ?_
    have h1 : ((X () ^ 2 : ℝ≥0∞) : EReal) ≤ 1 := mod_cast pow_le_one₀ zero_le (hX ())
    rw [erealIntegral_congr_ae (ae_eq_dirac _)]
    unfold Function.const
    rw [erealIntegral_const]
    simpa using h1
  -- The fair coin with values `2` and `0` has mean `1`, and its square has mean `2`.
  set κ : Kernel Unit ℝ≥0∞ := Kernel.const Unit Ber(2, 0, unitInterval.half)
  have hmean : (fun a ↦ ∫⁻ x, x ∂κ a) ∈ {X : Unit → ℝ≥0∞ | ∀ a, X a ≤ 1} := fun a ↦ by
    simp [κ, lintegral_bernoulliMeasure, unitInterval.toNNReal_half, ENNReal.smul_def,
      ENNReal.inv_mul_cancel]
  refine hleft.trans_lt (lt_of_lt_of_le ?_
    (le_iSup_of_le κ <| le_iSup₂_of_le inferInstance hmean le_rfl))
  have hlt : (1 : EReal) < ((2⁻¹ : ℝ) : EReal) * ((2 : ℝ≥0∞) : EReal) ^ 2 := by
    rw [← ENNReal.ofReal_ofNat, EReal.coe_ennreal_ofReal, max_eq_left zero_le_two]
    norm_cast
    norm_num
  simpa [κ, erealIntegral_bernoulliMeasure] using hlt

/-! ### Data processing for the logarithm -/

/-- Data processing for expected logarithms: let `S` be a set of measures. The supremum of the
expected logarithms under `P` of the measurable functions with integral at most `1` for every
measure of `S` does not increase when a Markov kernel is applied to `P` and to the measures of
`S`. -/
theorem iSup_erealIntegral_log_comp_le {α β : Type*} {mα : MeasurableSpace α}
    {mβ : MeasurableSpace β} (P : Measure α) (S : Set (Measure α)) (κ : Kernel α β)
    [IsMarkovKernel κ] :
    ⨆ Y ∈ {Y : β → ℝ≥0∞ | Measurable Y ∧ ∀ μ ∈ S, ∫⁻ b, Y b ∂(κ ∘ₘ μ) ≤ 1},
        erealIntegral (κ ∘ₘ P) (fun b ↦ ENNReal.log (Y b)) ≤
      ⨆ X ∈ {X : α → ℝ≥0∞ | Measurable X ∧ ∀ μ ∈ S, ∫⁻ a, X a ∂μ ≤ 1},
        erealIntegral P (fun a ↦ ENNReal.log (X a)) := by
  refine strictConcaveOn_log_Ioi.concaveOn.iSup_erealIntegral_comp_le
    ENNReal.continuous_log.lowerSemicontinuous ENNReal.continuous_log.continuousAt
    (fun _ hx ↦ ENNReal.log_ofReal_of_pos hx) (fun Y hY ↦ hY.1.aemeasurable)
    fun Y hY ↦ ⟨hY.1.lintegral_kernel, fun μ hμ ↦ ?_⟩
  rw [← Measure.lintegral_bind κ.aemeasurable hY.1.aemeasurable]
  exact hY.2 μ hμ

/-- The supremum of the expected logarithms under a fair coin, for the functions of mean at most `1`
under a coin of parameter `1 / 4`, is `log (4 / 3) / 2`. -/
theorem iSup_erealIntegral_log_coin :
    ⨆ X ∈ {X : Bool → ℝ≥0∞ |
        ∫⁻ b, X b ∂((4⁻¹ : ℝ≥0∞) • Measure.dirac true + (3 / 4 : ℝ≥0∞) • Measure.dirac false) ≤ 1},
        erealIntegral Ber(true, false, unitInterval.half) (fun b ↦ ENNReal.log (X b)) =
      ((Real.log (4 / 3) / 2 : ℝ) : EReal) := by
  -- The integral under a fair coin is half of the sum of the two values.
  have hcoin (h : Bool → EReal) : erealIntegral Ber(true, false, unitInterval.half) h =
      ((2⁻¹ : ℝ) : EReal) * (h true + h false) := by
    rw [erealIntegral_bernoulliMeasure, EReal.left_distrib_of_nonneg_of_ne_top
      (EReal.coe_nonneg.2 (by norm_num)) (EReal.coe_ne_top _)]
    norm_num
  simp only [hcoin, ← ENNReal.log_mul_add, lintegral_add_measure,
    lintegral_smul_measure, lintegral_dirac, smul_eq_mul, Set.mem_ofPred_eq]
  have hval : ((Real.log (4 / 3) / 2 : ℝ) : EReal) =
      ((2⁻¹ : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal (4 / 3)) := by
    rw [ENNReal.log_ofReal_of_pos (by norm_num), ← EReal.coe_mul]
    congr 1
    ring
  rw [hval]
  refine le_antisymm (iSup₂_le fun X hX ↦ ?_) ?_
  · gcongr
    have ht : X true ≠ ∞ := fun h ↦ by simp [h, ENNReal.mul_top] at hX
    have hf : X false ≠ ∞ := fun h ↦ by simp [h, ENNReal.mul_top] at hX
    lift X true to ℝ≥0 using ht with x
    lift X false to ℝ≥0 using hf with y
    have h34 : (3 / 4 : ℝ≥0∞) = ((3 / 4 : ℝ≥0) : ℝ≥0∞) := by simp
    have h14 : (4⁻¹ : ℝ≥0∞) = ((4⁻¹ : ℝ≥0) : ℝ≥0∞) := by simp
    rw [h34, h14] at hX
    norm_cast at hX
    have hX' : (4⁻¹ * x + 3 / 4 * y : ℝ) ≤ 1 := by exact_mod_cast hX
    rw [← ENNReal.coe_mul, ← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal ?_
    push_cast
    nlinarith [sq_nonneg ((x : ℝ) - 3 * y), x.coe_nonneg, y.coe_nonneg]
  · -- The value is reached at the function equal to `2` at `true` and to `2 / 3` at `false`.
    refine le_iSup₂_of_le (fun b ↦ if b then 2 else ENNReal.ofReal (2 / 3)) ?_ ?_
    · have h23 : (3 / 4 : ℝ≥0∞) * ENNReal.ofReal (2 / 3) = 2⁻¹ := by
        rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by simp)]
        norm_num
      have h2 : (4⁻¹ : ℝ≥0∞) * 2 = 2⁻¹ := by
        rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by simp)]
        norm_num
      simp [h23, h2, ENNReal.inv_two_add_inv_two]
    · gcongr
      simp only [ite_true, Bool.false_eq_true, ite_false]
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by simp)]
      norm_num

/-- After the two points are merged, the supremum of the expected logarithms is `0`. -/
theorem iSup_erealIntegral_log_merged (P Q : Measure Bool) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] :
    ⨆ X ∈ {X : Unit → ℝ≥0∞ | ∫⁻ a, X a ∂Q.map (fun _ ↦ ()) ≤ 1},
        erealIntegral (P.map fun _ ↦ ()) (fun a ↦ ENNReal.log (X a)) = 0 := by
  simp only [Measure.map_const, measure_univ, one_smul, lintegral_dirac, Set.mem_ofPred_eq]
  have h (X : Unit → ℝ≥0∞) :
      erealIntegral (Measure.dirac ()) (fun a ↦ ENNReal.log (X a)) = ENNReal.log (X ()) := by
    rw [erealIntegral_congr_ae (ae_eq_dirac _)]
    unfold Function.const
    rw [erealIntegral_const]
    simp
  simp only [h]
  refine le_antisymm (iSup₂_le fun X hX ↦ by simpa using hX) ?_
  exact le_iSup₂_of_le (fun _ ↦ 1) le_rfl (by simp)

end ERealJensenExample

end TauCeti
