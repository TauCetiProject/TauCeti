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

For a nonzero real normed space and `p ≥ 1`, the least uniform multiplier for deleting
symmetric terms from an independent sum is one on every probability space. For `0 < p < 1`
on a space carrying two independent signs, it is `ENNReal.LpAddConst p > 1`. Deleting
either of two equal sign coefficients attains this factor, so the loss in the reflection
argument is sharp even when all terms are symmetric.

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

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞}

/-- For a nontrivial real normed target and `p ≠ 0`, the admissible constants for deleting
symmetric summands from independent finite sums are precisely those at least
`ENNReal.LpAddConst p`. Only for `p < 1` must the probability space carry two independent
signs. The characterization includes the essential supremum. -/
theorem forall_eLpNorm_finsetSum_le_mul_iff [IsProbabilityMeasure μ]
    (hsigns : p < 1 → ∃ r : Fin 2 → Ω → ℝ, iIndepFun r μ ∧ ∀ i, HasLaw (r i) rademacherMeasure μ)
    (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    (hp : p ≠ 0) {C : ℝ≥0∞} :
    (∀ (n : ℕ) (Z : Fin n → Ω → E), iIndepFun Z μ →
      (∀ i, AEStronglyMeasurable (Z i) μ) → ∀ s : Finset (Fin n),
      (∀ i ∉ s, (μ.map (Z i)).IsNegInvariant) →
      eLpNorm (fun ω ↦ ∑ i ∈ s, Z i ω) p μ ≤ C * eLpNorm (fun ω ↦ ∑ i, Z i ω) p μ) ↔
      ENNReal.LpAddConst p ≤ C := by
  refine ⟨fun h ↦ ?_, fun h n Z hZ hm s hs ↦ ?_⟩
  · obtain ⟨x, hx⟩ := exists_norm_eq E (by norm_num : (0 : ℝ) ≤ 1)
    rcases lt_or_ge p 1 with hp₁ | hp₁
    · obtain ⟨r, hi, hr⟩ := hsigns hp₁
      have hsymm (i : Fin 2) : (μ.map (fun ω ↦ r i ω • x)).IsNegInvariant := by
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
