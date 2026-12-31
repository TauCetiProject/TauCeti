/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Probability.RandomSums.Deletion
public import TauCeti.Probability.Distributions.Rademacher.Basic
import TauCeti.Probability.IdentDistrib.Basic
import TauCeti.Probability.Independence.FinTwo

/-!
# The sharp constant for deleting independent symmetric summands

For a nonzero real normed space and `p ≥ 1`, the least uniform multiplier for deleting
symmetric terms from an independent sum is one on every probability space. For `0 < p < 1`
on a space carrying a single random sign `r`, it is `ENNReal.LpAddConst p > 1`. Indeed,
retaining `x` in `x + r • x` attains this factor, since the sum is equally likely to be
zero or twice `x`. With two independent signs the same factor is attained even when both
terms are symmetric, as shown in `TauCeti.Probability.Distributions.Rademacher.Realization`.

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
`ENNReal.LpAddConst p`. Only for `p < 1` must the probability space carry a random
sign. The characterization includes the essential supremum. -/
theorem forall_eLpNorm_finsetSum_le_mul_iff [IsProbabilityMeasure μ]
    (hsign : p < 1 → ∃ r : Ω → ℝ, HasLaw r rademacherMeasure μ)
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
    · obtain ⟨r, hr⟩ := hsign hp₁
      let Y := fun ω ↦ r ω • x
      have hsymm : (μ.map Y).IsNegInvariant := by
        have hid := ((Measure.measurePreserving_neg rademacherMeasure).fun_comp_hasLaw
          hr).identDistrib hr
        apply IdentDistrib.isNegInvariant_map
        simpa only [Y, Function.comp_def, neg_smul] using
          hid.comp (by fun_prop : Measurable fun z : ℝ ↦ z • x)
      have hi : iIndepFun ![fun _ ↦ x, Y] μ :=
        iIndepFun_fin_two_iff.2 (indepFun_const_left x Y)
      have hle := h 2 _ hi (Fin.forall_fin_two.2 ⟨aestronglyMeasurable_const,
        hr.aemeasurable.aestronglyMeasurable.smul_const x⟩) {0}
        (Fin.forall_fin_two.2 ⟨by simp, fun _ ↦ hsymm⟩)
      have heq : (fun ω ↦ x + Y ω) =ᵐ[μ] (r ⁻¹' {1}).indicator (fun _ ↦ (2 : ℝ) • x) := by
        filter_upwards [ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure hr.map_eq] with ω hω
        rcases hω with hω | hω <;> norm_num [Set.indicator, Y, hω, two_smul]
      simp only [Finset.sum_singleton, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one] at hle
      rw [eLpNorm_const x hp (IsProbabilityMeasure.ne_zero μ), eLpNorm_congr_ae heq,
        eLpNorm_indicator_const (hr.aemeasurable.nullMeasurableSet_preimage
          (measurableSet_singleton 1)) hp (hp₁.trans ENNReal.one_lt_top).ne,
        hr.measure_preimage_singleton_of_rademacherMeasure (.inl rfl)] at hle
      norm_num [← ofReal_norm, norm_smul, hx, ENNReal.inv_rpow] at hle
      rw [ENNReal.LpAddConst, ite_eq_left (show p ∈ Set.Ioo 0 1 from ⟨hp.bot_lt, hp₁⟩),
        ENNReal.rpow_sub _ _ two_ne_zero ENNReal.ofNat_ne_top, ENNReal.rpow_one,
        ENNReal.div_le_iff two_ne_zero ENNReal.ofNat_ne_top]
      rw [← mul_assoc, ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (.inl (by positivity))
        (.inl (by finiteness)), one_mul] at hle
      simpa only [one_div] using hle
    · have hle := h 1 (fun _ _ ↦ x) iIndepFun.of_subsingleton
        (fun _ ↦ aestronglyMeasurable_const) Finset.univ (by simp)
      simpa [ENNReal.LpAddConst_of_one_le hp₁, eLpNorm_const x hp (IsProbabilityMeasure.ne_zero μ),
        ← ofReal_norm, hx] using hle
  · exact ((hZ.restrict Finset.univ).eLpNorm_finsetSum_le_LpAddConst_mul_of_subset
      (fun i _ ↦ hm i) (fun i _ ↦ hs i) (Finset.subset_univ s) p).trans
        (mul_le_mul_left h _)

end ProbabilityTheory.iIndepFun
