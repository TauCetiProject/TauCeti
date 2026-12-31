/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Probability.RandomSums.Deletion
public import TauCeti.Probability.Distributions.Rademacher.Realization
import TauCeti.Probability.IdentDistrib.Basic

/-!
# The sharp constant for deleting independent symmetric summands

On any probability space carrying two independent signs, the least uniform multiplier
for deleting symmetric terms from an independent sum in a nonzero real normed space is
`ENNReal.LpAddConst p` at each nonzero exponent. For `p ≥ 1` this is one. For `0 < p < 1`
it is strictly larger than one, and deleting either of two equal sign coefficients attains
it. This computes the loss in the reflection argument even when all terms are symmetric.

The two-coordinate test uses `TauCeti.rademacherMoment_const_fin_two` and the realization
of Rademacher moments by independent signs.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §6.1 and Theorem 6.6.1.
-/

public section

open MeasureTheory TauCeti.Probability
open scoped ENNReal

namespace ProbabilityTheory.iIndepFun

variable {Ω E : Type*} [MeasurableSpace Ω] [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  {μ : Measure Ω} {r : Fin 2 → Ω → ℝ} {p : ℝ≥0∞}

private theorem eLpNorm_sum_const_fin_two (hi : iIndepFun r μ)
    (hr : ∀ i, HasLaw (r i) rademacherMeasure μ) (x : E) (hp : p ≠ 0) (hf : p ≠ ∞) :
    eLpNorm (fun ω ↦ ∑ j, r j ω • x) p μ =
      ENNReal.ofReal ((2 : ℝ) ^ (1 - 1 / p.toReal) * ‖x‖) := by
  have hp' := ENNReal.toReal_pos hp hf
  simpa only [ENNReal.ofReal_toReal hf, TauCeti.rademacherMoment_const_fin_two hp'.ne'] using
    hi.eLpNorm_sum_smul_eq_ofReal_rademacherMoment hr hp' (fun _ ↦ x)

/-- Deleting one of two equal sign coefficients multiplies the moment norm by
`2 ^ (1 / p - 1)` at every positive finite exponent. -/
theorem eLpNorm_smul_eq_two_rpow_mul_eLpNorm_sum_of_rademacherMeasure
    (hi : iIndepFun r μ)
    (hr : ∀ i, HasLaw (r i) rademacherMeasure μ) (i : Fin 2) (x : E)
    (hp : p ≠ 0) (hf : p ≠ ∞) :
    eLpNorm (fun ω ↦ r i ω • x) p μ =
      (2 : ℝ≥0∞) ^ (1 / p.toReal - 1) * eLpNorm (fun ω ↦ ∑ j, r j ω • x) p μ := by
  have := hi.isProbabilityMeasure
  have hx : eLpNorm (fun ω ↦ r i ω • x) p μ = ‖x‖ₑ := by
    rw [eLpNorm_congr_eNorm_ae ((hr i).aemeasurable.aestronglyMeasurable.smul_const x)
      (aestronglyMeasurable_const (b := x))
      ((hr i).ae_norm_eq_one_of_rademacherMeasure.mono fun ω hω ↦ by
        simp [← ofReal_norm, norm_smul, hω])]
    simp [eLpNorm_const x hp (IsProbabilityMeasure.ne_zero μ)]
  rw [hx, hi.eLpNorm_sum_const_fin_two hr x hp hf, ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_rpow_of_pos two_pos, ENNReal.ofReal_ofNat, ofReal_norm,
    ← mul_assoc, ← ENNReal.rpow_add _ _ two_ne_zero ENNReal.ofNat_ne_top,
    sub_add_sub_cancel, sub_self, ENNReal.rpow_zero, one_mul]

/-- On a space carrying two independent signs, the admissible constants for deleting
symmetric summands from independent finite sums are precisely those at least
`ENNReal.LpAddConst p`. This includes the essential supremum. -/
theorem forall_eLpNorm_finsetSum_le_mul_iff (hi : iIndepFun r μ)
    (hr : ∀ i, HasLaw (r i) rademacherMeasure μ) (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    (hp : p ≠ 0) {C : ℝ≥0∞} :
    (∀ (n : ℕ) (Z : Fin n → Ω → E), iIndepFun Z μ →
      (∀ i, AEStronglyMeasurable (Z i) μ) → ∀ s : Finset (Fin n),
      (∀ i ∉ s, (μ.map (Z i)).IsNegInvariant) →
      eLpNorm (fun ω ↦ ∑ i ∈ s, Z i ω) p μ ≤ C * eLpNorm (fun ω ↦ ∑ i, Z i ω) p μ) ↔
      ENNReal.LpAddConst p ≤ C := by
  have := hi.isProbabilityMeasure
  refine ⟨fun h ↦ ?_, fun h n Z hZ hm s hs ↦ ?_⟩
  · obtain ⟨x, hx⟩ := exists_norm_eq E (by norm_num : (0 : ℝ) ≤ 1)
    rcases lt_or_ge p 1 with hp₁ | hp₁
    · have hsymm (i : Fin 2) : (μ.map (fun ω ↦ r i ω • x)).IsNegInvariant := by
        have hid := ((Measure.measurePreserving_neg rademacherMeasure).fun_comp_hasLaw
          (hr i)).identDistrib (hr i)
        apply IdentDistrib.isNegInvariant_map
        simpa only [Function.comp_def, neg_smul] using
          hid.comp (by fun_prop : Measurable fun z : ℝ ↦ z • x)
      have hle := h 2 (fun i ω ↦ r i ω • x) (hi.comp (fun _ z ↦ z • x) (by fun_prop))
        (fun i ↦ (hr i).aemeasurable.aestronglyMeasurable.smul_const x) {0} (fun i _ ↦ hsymm i)
      have hf := (hp₁.trans ENNReal.one_lt_top).ne
      simp only [Finset.sum_singleton,
        hi.eLpNorm_smul_eq_two_rpow_mul_eLpNorm_sum_of_rademacherMeasure hr 0 x hp hf] at hle
      rw [hi.eLpNorm_sum_const_fin_two hr x hp hf, hx] at hle
      rw [ENNReal.LpAddConst, ite_eq_left (show p ∈ Set.Ioo 0 1 from ⟨hp.bot_lt, hp₁⟩)]
      exact (ENNReal.mul_le_mul_iff_left (by positivity) ENNReal.ofReal_ne_top).mp hle
    · have hle := h 1 (fun _ _ ↦ x) iIndepFun.of_subsingleton
        (fun _ ↦ aestronglyMeasurable_const) Finset.univ (by simp)
      simpa [ENNReal.LpAddConst_of_one_le hp₁, eLpNorm_const x hp (IsProbabilityMeasure.ne_zero μ),
        ← ofReal_norm, hx] using hle
  · exact ((hZ.restrict Finset.univ).eLpNorm_finsetSum_le_LpAddConst_mul_of_subset
      (fun i _ ↦ hm i) (fun i _ ↦ hs i) (Finset.subset_univ s) p).trans
        (mul_le_mul_left h _)

end ProbabilityTheory.iIndepFun
