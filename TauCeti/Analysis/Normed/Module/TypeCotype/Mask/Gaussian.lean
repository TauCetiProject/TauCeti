/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TypeCotype.Mask
import TauCeti.Analysis.Normed.Module.TypeCotype.Gaussian
import TauCeti.Analysis.Normed.Module.TypeCotype.Mask.FiniteRepresentability
import TauCeti.Analysis.Normed.Module.TypeCotype.Mask.Schatten
import TauCeti.Analysis.Normed.Module.TypeCotype.Schatten
import TauCeti.Analysis.Normed.Module.TypeCotype.Sum
import TauCeti.Analysis.Normed.Module.TypeCotype.Universality
import TauCeti.MeasureTheory.Function.Lp.InfiniteDimensional
import TauCeti.Probability.RandomSums.MomentBound.Complex
import TauCeti.Probability.RandomSums.Norm.Comparison
import TauCeti.Probability.RandomSums.Norm.Index
import TauCeti.Probability.RandomSums.Norm.Symmetric

/-!
# Gaussian products and the contraction property

For real signs or uniform complex phases, boundedness of the full mask constant at moment two
is equivalent to two-sided comparison between independent Gaussian entries and products of
independent Gaussian row and column coefficients. All bounds are uniform over rectangular
arrays, and the space need not be complete.

At finite cotype the Gaussian and unit norms are comparable for single sums, hence also for
double sums by `MeasureTheory.Measure.doubleNorm_le_sq_mul_of_lawNorm_le`. To detect finite
cotype in the converse direction we use a test space. The Schatten class of exponent four
has type two, hence finite cotype, but fails the contraction property. Thus its Gaussian
mask constant is infinite as well. A space without finite cotype would contain this test
space finitely representably, so it could not have bounded Gaussian masks. The two facts
about the test space are `TauCeti.SchattenClass.tau_two_two_le_of_isUnitLaw` and
`TauCeti.TypeCotype.maskConst_schattenClass_full_lt_top_iff`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Proposition 7.5.19, p. 144.
-/

public section

open MeasureTheory MeasureTheory.Measure TauCeti.Probability
open scoped ENNReal NNReal

namespace TauCeti.TypeCotype

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {u g : Measure 𝕜} [IsProbabilityMeasure u]

private theorem exists_unit_le_gaussian (hu : IsUnitLaw u) (hg : IsStandardGaussianLaw g) :
    ∃ B : ℝ≥0∞, B < ∞ ∧ ∀ (n : ℕ) (x : Fin n → E), lawNorm u 2 x ≤ B * lawNorm g 2 x := by
  have := hg.isProbabilityMeasure
  have h₀ : eLpNorm id 1 g ≠ 0 := by
    intro h
    exact one_ne_zero (hg.eLpNorm_id_two.symm.trans
      ((eLpNorm_eq_zero_iff two_ne_zero).2 ((eLpNorm_eq_zero_iff one_ne_zero).1 h)))
  refine ⟨(eLpNorm id 1 g)⁻¹, ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr h₀), fun _ x ↦ ?_⟩
  rw [← ENNReal.mul_le_mul_iff_right h₀ (hg.memLp_id ENNReal.one_ne_top).eLpNorm_ne_top,
    ← mul_assoc, ENNReal.mul_inv_cancel h₀ (hg.memLp_id ENNReal.one_ne_top).eLpNorm_ne_top, one_mul]
  exact eLpNorm_one_mul_lawNorm_le hu hg.symmetricLaw one_le_two x

private theorem unit_mask_of_gaussian_mask (hu : IsUnitLaw u) (hg : IsStandardGaussianLaw g)
    {A : ℝ≥0∞} (hA : A < ∞)
    (h : ∀ (n : ℕ) (x : Fin n → E), lawNorm g 2 x ≤ A * lawNorm u 2 x)
    (hm : maskConst E .full g 2 < ∞) : maskConst E .full u 2 < ∞ := by
  have := hg.isProbabilityMeasure
  obtain ⟨B, hB, h'⟩ := exists_unit_le_gaussian (E := E) hu hg
  refine ((LinearMap.id (R := 𝕜) (M := E)).maskConst_le_mul_of_doubleNorm_le
    (A := B ^ 2) (B := A ^ 2) (ν := g) (p := 2) (by finiteness)
    (fun _ x ↦ doubleNorm_le_sq_mul_of_lawNorm_le h' x)
    (fun _ x ↦ doubleNorm_le_sq_mul_of_lawNorm_le h x)).trans_lt ?_
  finiteness

private theorem gaussian_products_of_comparison (hu : IsUnitLaw u) (hg : IsStandardGaussianLaw g)
    {A : ℝ≥0∞} (hA : A < ∞)
    (h : ∀ (n : ℕ) (x : Fin n → E), lawNorm g 2 x ≤ A * lawNorm u 2 x)
    (hm : maskConst E .full u 2 < ∞) :
    alphaPlus E g 2 < ∞ ∧ alphaMinus E g 2 < ∞ := by
  have := hg.isProbabilityMeasure
  have := hu.symmetricLaw.isNegInvariant
  obtain ⟨B, hB, h'⟩ := exists_unit_le_gaussian (E := E) hu hg
  have hp := (alphaPlus_le_maskConst_full hu).trans_lt hm
  have hn := (alphaMinus_le_maskConst_full hu).trans_lt hm
  constructor
  · refine lt_of_le_of_lt (alphaPlus_le_of_forall fun k l x ↦ ?_)
      (show A * alphaPlus E u 2 * B ^ 2 < ∞ by finiteness)
    calc
      _ ≤ A * lawNorm u 2 x := by simpa using h _ (x ∘ (Fintype.equivFin _).symm)
      _ ≤ A * (alphaPlus E u 2 * doubleNorm u 2 x) :=
        mul_le_mul' le_rfl (lawNorm_le_alphaPlus_mul hu.ae_norm_eq_one x)
      _ ≤ A * (alphaPlus E u 2 * (B ^ 2 * doubleNorm g 2 x)) :=
        mul_le_mul' le_rfl (mul_le_mul' le_rfl (doubleNorm_le_sq_mul_of_lawNorm_le h' x))
      _ = _ := by simp only [mul_assoc]
  · refine lt_of_le_of_lt (alphaMinus_le_of_forall fun k l x ↦ ?_)
      (show A ^ 2 * alphaMinus E u 2 * B < ∞ by finiteness)
    calc
      _ ≤ A ^ 2 * doubleNorm u 2 x := doubleNorm_le_sq_mul_of_lawNorm_le h x
      _ ≤ A ^ 2 * (alphaMinus E u 2 * lawNorm u 2 x) :=
        mul_le_mul' le_rfl (doubleNorm_le_alphaMinus_mul hu.ae_norm_eq_one x)
      _ ≤ A ^ 2 * (alphaMinus E u 2 * (B * lawNorm g 2 x)) := by
        gcongr
        simpa using h' _ (x ∘ (Fintype.equivFin _).symm)
      _ = _ := by simp only [mul_assoc]

section TestSpace

local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

private abbrev TestSpace (𝕜 : Type*) [RCLike 𝕜] :=
  SchattenClass 𝕜 4 (Lp 𝕜 2 (volume : Measure ℝ)) (Lp 𝕜 2 (volume : Measure ℝ))

private theorem exists_missing_block (hu : IsUnitLaw u) {K : ℝ≥0} (hK : MomentBound u 𝕜 4 2 K) :
    ∃ n : ℕ, ¬ FinitelyRepresentable 𝕜 (PiLp 1 (fun _ : Fin n ↦ 𝕜)) (TestSpace 𝕜) := by
  refine exists_not_finitelyRepresentable_piLp_one_of_tau_lt_top (E := TestSpace 𝕜)
    hu.ae_norm_eq_one
    one_lt_two two_pos ?_
  rw [ENNReal.ofReal_ofNat]
  exact (SchattenClass.tau_two_two_le_of_isUnitLaw hu (n := 2) (by norm_num) hK).trans_lt
    ENNReal.coe_lt_top

-- The two alternatives come from the same finite-cotype dichotomy, applied first in the
-- original space and then in the test space.
private theorem gaussian_products_of_alternative (hu : IsUnitLaw u) (hg : IsStandardGaussianLaw g)
    (hE : (∃ A : ℝ≥0∞, A < ∞ ∧ ∀ (n : ℕ) (x : Fin n → E),
      lawNorm g 2 x ≤ A * lawNorm u 2 x) ∨ FinitelyRepresentable 𝕜 (TestSpace 𝕜) E)
    (hS : ∃ A : ℝ≥0∞, A < ∞ ∧ ∀ (n : ℕ) (x : Fin n → TestSpace 𝕜),
      lawNorm g 2 x ≤ A * lawNorm u 2 x) :
    maskConst E .full u 2 < ∞ ↔ alphaPlus E g 2 < ∞ ∧ alphaMinus E g 2 < ∞ := by
  have := hg.isProbabilityMeasure
  have hmask (hp : alphaPlus E g 2 < ∞) (hn : alphaMinus E g 2 < ∞) :=
    maskConst_full_lt_top_of_alphaPlus_lt_top_of_alphaMinus_lt_top hg.symmetricLaw one_le_two hp hn
  rcases hE with ⟨A, hA, h⟩ | hrep
  · exact ⟨gaussian_products_of_comparison hu hg hA h,
      fun ⟨hp, hn⟩ ↦ unit_mask_of_gaussian_mask hu hg hA h (hmask hp hn)⟩
  have hdim := not_finiteDimensional_Lp_of_infinite (E := 𝕜) 𝕜 (volume : Measure ℝ) 2
  have hbad : ¬ maskConst (TestSpace 𝕜) .full u 2 < ∞ :=
    fun h ↦ (by norm_num : (4 : ℝ≥0∞) ≠ 2)
      ((maskConst_schattenClass_full_lt_top_iff hdim hdim hu).mp h)
  obtain ⟨A, hA, h⟩ := hS
  exact iff_of_false (fun hm ↦ hbad (hrep.maskConst_le.trans_lt hm)) fun ⟨hp, hn⟩ ↦
    hbad (unit_mask_of_gaussian_mask hu hg hA h (hrep.maskConst_le.trans_lt (hmask hp hn)))

private theorem real_alternative [NormedSpace ℝ E] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {γ : Measure ℝ} (hγ : IsStandardGaussianLaw γ) :
    (∃ A : ℝ≥0∞, A < ∞ ∧ ∀ (n : ℕ) (x : Fin n → E),
      lawNorm γ 2 x ≤ A * lawNorm rademacherMeasure 2 x) ∨ FinitelyRepresentable ℝ F E := by
  by_cases hc : ∃ q : ℝ≥0∞, 2 ≤ q ∧ q < ∞ ∧ cot E rademacherMeasure q q < ∞
  · obtain ⟨q, hq, ht, hc⟩ := hc
    have hqr : 0 < q.toReal := ENNReal.toReal_pos (two_pos.trans_le hq).ne' ht.ne
    have hK := momentBound_rademacherMeasure (E := E) two_pos hqr
    rw [ENNReal.ofReal_ofNat, ENNReal.ofReal_toReal ht.ne] at hK
    exact .inl (exists_lawNorm_two_le_mul_of_cot_lt_top isUnitLaw_rademacherMeasure hγ hq ht hc hK)
  exact .inr (finitelyRepresentable_of_not_exists_cot_rademacherMeasure_lt_top hc)

private theorem complex_alternative [NormedSpace ℂ E] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] {γ : Measure ℂ} (hγ : IsStandardGaussianLaw γ) :
    (∃ A : ℝ≥0∞, A < ∞ ∧ ∀ (n : ℕ) (x : Fin n → E),
      lawNorm γ 2 x ≤ A * lawNorm phaseLaw 2 x) ∨ FinitelyRepresentable ℂ F E := by
  by_cases hc : ∃ q : ℝ≥0∞, 2 ≤ q ∧ q < ∞ ∧ cot E phaseLaw q q < ∞
  · obtain ⟨q, hq, ht, hc⟩ := hc
    have hK := momentBound_of_isUnitLaw_or_isStandardGaussianLaw (E := E) (q := q.toReal)
      (.inl isUnitLaw_phaseLaw) two_pos (s := 1) le_rfl
    rw [ENNReal.ofReal_ofNat, ENNReal.ofReal_toReal ht.ne] at hK
    exact .inl (exists_lawNorm_two_le_mul_of_cot_lt_top isUnitLaw_phaseLaw hγ hq ht hc hK)
  exact .inr (finitelyRepresentable_of_not_exists_cot_phaseLaw_lt_top hc)

/-- **Gaussian products over the reals.** The full contraction property for real signs is
equivalent to uniform two-sided comparison of sums with independent Gaussian entries and
sums with products of independent Gaussian row and column coefficients at moment two. -/
theorem maskConst_rademacherMeasure_full_lt_top_iff_gaussian_products [NormedSpace ℝ E]
    {γ : Measure ℝ} (hγ : IsStandardGaussianLaw γ) :
    maskConst E .full rademacherMeasure 2 < ∞ ↔ alphaPlus E γ 2 < ∞ ∧ alphaMinus E γ 2 < ∞ := by
  have hK := momentBound_rademacherMeasure (E := ℝ) two_pos (by norm_num : (0 : ℝ) < 4)
  rw [ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat] at hK
  obtain ⟨n, hn⟩ := exists_missing_block isUnitLaw_rademacherMeasure hK
  exact gaussian_products_of_alternative isUnitLaw_rademacherMeasure hγ (real_alternative hγ)
    ((real_alternative hγ).resolve_right hn)

/-- **Gaussian products over the complex numbers.** The full contraction property for uniform
phases is equivalent to uniform two-sided comparison of sums with independent circular Gaussian
entries and sums with products of independent circular Gaussian row and column coefficients
at moment two. -/
theorem maskConst_phaseLaw_full_lt_top_iff_gaussian_products [NormedSpace ℂ E]
    {γ : Measure ℂ} (hγ : IsStandardGaussianLaw γ) :
    maskConst E .full phaseLaw 2 < ∞ ↔ alphaPlus E γ 2 < ∞ ∧ alphaMinus E γ 2 < ∞ := by
  have hK := momentBound_of_isUnitLaw_or_isStandardGaussianLaw (E := ℂ) (q := 4)
    (.inl isUnitLaw_phaseLaw) two_pos (s := 1) le_rfl
  rw [ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat] at hK
  obtain ⟨n, hn⟩ := exists_missing_block isUnitLaw_phaseLaw hK
  exact gaussian_products_of_alternative isUnitLaw_phaseLaw hγ (complex_alternative hγ)
    ((complex_alternative hγ).resolve_right hn)

end TestSpace

end TauCeti.TypeCotype
