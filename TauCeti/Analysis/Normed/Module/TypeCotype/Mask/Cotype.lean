/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TypeCotype.Mask.FiniteRepresentability
public import TauCeti.Analysis.Normed.Module.TypeCotype.Realification
import TauCeti.Analysis.Normed.Module.TypeCotype.OperatorMatrix
import TauCeti.Analysis.Normed.Module.TypeCotype.Universality
import TauCeti.Probability.RandomSums.Norm.Comparison

/-!
# Bounded triangular truncation forces finite cotype

If triangular truncation is bounded on double sign sums at a single nonzero moment,
the space has finite cotype. Otherwise it would contain almost isometric copies of
the operators on Euclidean spaces of every dimension, whose triangular constants grow at least
logarithmically. For complex spaces, comparison of signs with phases in each variable
passes boundedness to the underlying real space, and hence gives finite phase cotype.

The conclusions also apply to the full multiplier bound by
`TauCeti.TypeCotype.maskConst_le_maskConst_full`. No completeness is required.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §§7.3 and 7.5.c, in particular 7.5.10–7.5.14, pp. 137–140.
-/

public section

open Filter MeasureTheory MeasureTheory.Measure TauCeti.Probability
open scoped ENNReal Real Topology

namespace TauCeti.TypeCotype

variable {E : Type*} [NormedAddCommGroup E] {s : ℝ≥0∞}

/-- If all finite square operator spaces on Euclidean space are finitely representable
in `E`, the triangular constant is infinite at every nonzero moment for every
sign-symmetric unimodular probability law. -/
theorem maskConst_lower_eq_top_of_forall_finitelyRepresentable {𝕜 : Type*} [RCLike 𝕜]
    [NormedSpace 𝕜 E] {ν : Measure 𝕜} [IsProbabilityMeasure ν] [ν.IsNegInvariant]
    (hν : ∀ᵐ z ∂ν, ‖z‖ = 1) (hs : s ≠ 0)
    (h : ∀ n : ℕ, FinitelyRepresentable 𝕜
      (EuclideanSpace 𝕜 (Fin n) →L[𝕜] EuclideanSpace 𝕜 (Fin n)) E) :
    maskConst E .lower ν s = ∞ := by
  have hlim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((Real.log n - 1) / π)) atTop (𝓝 ∞) := by
    refine ENNReal.tendsto_ofReal_atTop.comp (Tendsto.atTop_div_const Real.pi_pos ?_)
    simp only [sub_eq_add_neg]
    exact tendsto_atTop_add_const_right _ (-1)
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  exact top_unique (le_of_tendsto hlim (.of_forall fun n ↦
    (ofReal_log_sub_one_div_pi_le_maskConst_continuousLinearMap_lower hν hs n).trans
      (h n).maskConst_le))

/-- A finite triangular constant for real signs at any nonzero moment forces finite
Rademacher cotype. -/
theorem exists_cot_rademacherMeasure_lt_top_of_maskConst_lower_lt_top [NormedSpace ℝ E]
    (hs : s ≠ 0) (h : maskConst E .lower rademacherMeasure s < ∞) :
    ∃ q : ℝ≥0∞, 2 ≤ q ∧ q < ∞ ∧ cot E rademacherMeasure q q < ∞ := by
  by_contra hc
  exact h.ne (maskConst_lower_eq_top_of_forall_finitelyRepresentable
    isUnitLaw_rademacherMeasure.ae_norm_eq_one hs fun _ ↦
      finitelyRepresentable_of_not_exists_cot_rademacherMeasure_lt_top hc)

variable [NormedSpace ℂ E]

/-- Passing from phases to real signs increases either mask constant by at most
`(π / 2) ^ 4` at moments at least one, including infinity. -/
theorem maskConst_rademacherMeasure_le_pi_div_two_pow_four_mul_phaseLaw {M : Mask} (hs : 1 ≤ s) :
    maskConst E M rademacherMeasure s ≤
      ENNReal.ofReal (π / 2) ^ 4 * maskConst E M phaseLaw s := by
  have := isUnitLaw_phaseLaw.symmetricLaw.isNegInvariant
  refine maskConst_le_of_forall fun n x a ha ↦ ?_
  let b := fun ij ↦ (a ij : ℂ)
  have hb : M.Allowed b := by
    cases M with
    | full =>
      simp only [Mask.allowed_full_iff, b, Complex.norm_real]
      exact Mask.allowed_full_iff.mp ha
    | lower =>
      simp [Mask.allowed_lower_iff, b, Mask.allowed_lower_iff.mp ha, apply_ite]
  have hab : a • x = b • x := by
    ext ij
    simp only [Pi.smul_apply', b, Complex.coe_smul]
  let K := ENNReal.ofReal (π / 2)
  calc
    _ ≤ K * K * doubleNorm phaseLaw s (a • x) :=
      doubleNorm_le_mul_of_lawNorm_le (lawNorm_rademacherMeasure_le_pi_div_two_mul_phaseLaw hs)
        (lawNorm_rademacherMeasure_le_pi_div_two_mul_phaseLaw hs) _
    _ ≤ K * K * (maskConst E M phaseLaw s * doubleNorm phaseLaw s x) := by
      rw [hab]
      exact mul_le_mul' le_rfl (doubleNorm_smul_le_maskConst_mul ae_norm_eq_one_phaseLaw x hb)
    _ ≤ K * K * (maskConst E M phaseLaw s * (K * K * doubleNorm rademacherMeasure s x)) :=
      mul_le_mul' le_rfl (mul_le_mul' le_rfl
        (doubleNorm_le_mul_of_lawNorm_le (lawNorm_phaseLaw_le_pi_div_two_mul_rademacherMeasure hs)
          (lawNorm_phaseLaw_le_pi_div_two_mul_rademacherMeasure hs) _))
    _ = _ := by unfold K; ring

/-- A finite triangular constant for independent phases at a single moment at least one
forces finite phase cotype on a complex normed space. -/
theorem exists_cot_phaseLaw_lt_top_of_maskConst_lower_lt_top
    (hs : 1 ≤ s) (h : maskConst E .lower phaseLaw s < ∞) :
    ∃ q : ℝ≥0∞, 2 ≤ q ∧ q < ∞ ∧ cot E phaseLaw q q < ∞ := by
  have hr := (maskConst_rademacherMeasure_le_pi_div_two_pow_four_mul_phaseLaw hs).trans_lt
    (ENNReal.mul_lt_top (by finiteness) h)
  obtain ⟨q, hq, hq', hC⟩ := exists_cot_rademacherMeasure_lt_top_of_maskConst_lower_lt_top
    (one_pos.trans_le hs).ne' hr
  exact ⟨q, hq, hq', cot_phaseLaw_le_rademacherMeasure.trans_lt hC⟩

end TauCeti.TypeCotype
