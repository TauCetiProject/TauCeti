/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TypeCotype.Basic
public import TauCeti.Analysis.Normed.Module.TypeCotype.Mask
public import TauCeti.Probability.RandomSums.CoefficientLaw
import TauCeti.Analysis.Normed.Module.TypeCotype.Gaussian
import TauCeti.Analysis.Normed.Module.TypeCotype.Mask.Cotype
import TauCeti.Analysis.Normed.Module.TypeCotype.Mask.Schatten
import TauCeti.Analysis.Normed.Module.TypeCotype.Schatten.Geometry
import TauCeti.Analysis.Normed.Module.TypeCotype.Universality
import TauCeti.Data.ENNReal.Inv
import TauCeti.MeasureTheory.Function.Lp.InfiniteDimensional
import TauCeti.Probability.RandomSums.Norm.Comparison
import TauCeti.Probability.RandomSums.Norm.Symmetric

/-!
# Gaussian products and the contraction property

Let `u` be a unit probability law, that is, the law of uniform signs over `ℝ` or uniform phases
over `ℂ`, and let `g` be the standard Gaussian law over the same field. A normed space `E` has
Pisier's contraction property when its full mask constant `maskConst E .full u s` is finite. This
file characterizes that property by Gaussian random sums, at every finite moment `s ≥ 1`.

* `TauCeti.TypeCotype.maskConst_full_lt_top_iff_alphaPlus_lt_top_and_alphaMinus_lt_top`: `E` has
  the contraction property if and only if the random norms with independent Gaussian entries and
  with products of Gaussian row and column coefficients are comparable, in both directions and
  uniformly over all finite arrays.
* `TauCeti.TypeCotype.maskConst_full_lt_top_iff_of_isStandardGaussianLaw`: the full mask constant
  is finite for `g` if and only if it is finite for `u`.
* `TauCeti.TypeCotype.exists_cot_lt_top_of_maskConst_full_lt_top_of_isStandardGaussianLaw`: a
  finite full mask constant for `g` forces finite cotype.
* `TauCeti.TypeCotype.maskConst_lt_top_iff_of_cot_lt_top`: in a space of finite cotype, the full
  and the triangular mask constants are each finite for `g` if and only if they are finite for `u`.

In a space of finite cotype the Gaussian and the unit norms of single random sums are comparable,
and so are those of double random sums. This transfers all constants between the two laws, and it
remains to derive finite cotype from Gaussian masks. For that we test on the Schatten class `S₄` of
an infinite-dimensional Hilbert space. It has cotype four, so its Gaussian and unit mask constants
are finite together, but its unit mask constant is infinite. A space without finite cotype contains
almost isometric copies of all finite-dimensional subspaces of `S₄`, so its Gaussian mask constant
is infinite too.

No completeness is required.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Proposition 7.5.19, p. 144.
-/

public section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal

namespace TauCeti.TypeCotype

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {g u : Measure 𝕜} [IsProbabilityMeasure u] {q s : ℝ≥0∞} {M : Mask}

/-- **Gaussian and unit masks at finite cotype.** If `E` has finite cotype at some finite exponent,
then at every finite moment `s ≥ 1` the full mask constant, and likewise the triangular one, is
finite for the standard Gaussian law if and only if it is finite for the unit law. -/
theorem maskConst_lt_top_iff_of_cot_lt_top (hg : IsStandardGaussianLaw g) (hu : IsUnitLaw u)
    (hq : q ≠ ∞) (hcot : cot E u q q < ∞) (hs : 1 ≤ s) (hs' : s ≠ ∞) :
    maskConst E M g s < ∞ ↔ maskConst E M u s < ∞ := by
  have := hg.isProbabilityMeasure
  refine ⟨fun h ↦ ?_, (maskConst_le_maskConst_of_symmetricLaw hg.symmetricLaw
    hu.ae_norm_eq_one).trans_lt⟩
  obtain ⟨A, hA⟩ := exists_lawNorm_le_mul_of_cot_lt_top_of_isStandardGaussianLaw
    hg hu hq hcot hs'
  obtain ⟨B, hB⟩ := exists_lawNorm_le_mul_of_isStandardGaussianLaw (E := E) hg hu hs
  exact ((LinearMap.id (R := 𝕜) (M := E)).maskConst_le_mul_of_doubleNorm_le
    (A := B ^ 2) (B := A ^ 2) (by finiteness)
    (fun _ ↦ doubleNorm_le_sq_mul_of_lawNorm_le hB le_rfl)
    (fun _ ↦ doubleNorm_le_sq_mul_of_lawNorm_le hA le_rfl)).trans_lt (by finiteness)

/-- **Bounded Gaussian masks force finite cotype.** If the full mask constant for the standard
Gaussian law is finite at some finite moment `s ≥ 1`, then `E` has finite cotype. -/
theorem exists_cot_lt_top_of_maskConst_full_lt_top_of_isStandardGaussianLaw
    (hg : IsStandardGaussianLaw g) (hu : IsUnitLaw u) (hs : 1 ≤ s) (hs' : s ≠ ∞)
    (h : maskConst E .full g s < ∞) :
    ∃ q : ℝ≥0∞, 2 ≤ q ∧ q < ∞ ∧ cot E u q q < ∞ := by
  have := hu.symmetricLaw.isNegInvariant
  by_contra hcot
  -- The test space is the Schatten class `S₄` on an infinite-dimensional Hilbert space.
  let H := Lp 𝕜 2 (volume : Measure ℝ)
  have hH : ¬ FiniteDimensional 𝕜 H := not_finiteDimensional_Lp_of_infinite 𝕜 volume 2
  have hrep : FinitelyRepresentable 𝕜 (SchattenClass 𝕜 4 H H) E :=
    finitelyRepresentable_of_not_exists_cot_lt_top hu hcot
  have hS : cot (SchattenClass 𝕜 4 H H) u 4 4 < ∞ :=
    (cot_schattenClass_le_one hu (by norm_num)).trans_lt ENNReal.one_lt_top
  exact ((maskConst_lt_top_iff_of_cot_lt_top hg hu ENNReal.ofNat_ne_top hS hs hs').1
    (hrep.maskConst_le.trans_lt h)).ne
      (maskConst_schattenClass_full_eq_top hH hH hu.ae_norm_eq_one (one_pos.trans_le hs).ne'
        (by norm_num))

/-- **Gaussian masks characterize the contraction property.** At every finite moment `s ≥ 1` the
full mask constant is finite for the standard Gaussian law if and only if it is finite for the
unit law. Nothing is assumed about the cotype of `E`. -/
theorem maskConst_full_lt_top_iff_of_isStandardGaussianLaw (hg : IsStandardGaussianLaw g)
    (hu : IsUnitLaw u) (hs : 1 ≤ s) (hs' : s ≠ ∞) :
    maskConst E .full g s < ∞ ↔ maskConst E .full u s < ∞ := by
  have := hg.isProbabilityMeasure
  refine ⟨fun h ↦ ?_, (maskConst_le_maskConst_of_symmetricLaw hg.symmetricLaw
    hu.ae_norm_eq_one).trans_lt⟩
  obtain ⟨q, -, hq, hcot⟩ :=
    exists_cot_lt_top_of_maskConst_full_lt_top_of_isStandardGaussianLaw hg hu hs hs' h
  exact (maskConst_lt_top_iff_of_cot_lt_top hg hu hq.ne hcot hs hs').1 h

/-- **Gaussian products characterize the contraction property.** At every finite moment `s ≥ 1`,
the full mask constant of `E` for the unit law is finite if and only if the random norms with
independent standard Gaussian entries and with products of independent Gaussian row and column
coefficients bound each other, up to constants, uniformly over all finite arrays. -/
theorem maskConst_full_lt_top_iff_alphaPlus_lt_top_and_alphaMinus_lt_top
    (hg : IsStandardGaussianLaw g) (hu : IsUnitLaw u) (hs : 1 ≤ s) (hs' : s ≠ ∞) :
    maskConst E .full u s < ∞ ↔ alphaPlus E g s < ∞ ∧ alphaMinus E g s < ∞ := by
  have := hg.isProbabilityMeasure
  constructor
  · intro h
    obtain ⟨q, -, hq, hcot⟩ := exists_cot_lt_top_of_maskConst_lower_lt_top hu
      (one_pos.trans_le hs).ne' (maskConst_le_maskConst_full.trans_lt h)
    obtain ⟨A, hA⟩ := exists_lawNorm_le_mul_of_cot_lt_top_of_isStandardGaussianLaw
      hg hu hq.ne hcot hs'
    obtain ⟨B, hB⟩ := exists_lawNorm_le_mul_of_isStandardGaussianLaw (E := E) hg hu hs
    have hplus := (alphaPlus_le_maskConst_full hu).trans_lt h
    have hminus := (alphaMinus_le_maskConst_full hu).trans_lt h
    exact ⟨(alphaPlus_le_mul_of_lawNorm_le hA hB).trans_lt (by finiteness),
      (alphaMinus_le_mul_of_lawNorm_le hA hB).trans_lt (by finiteness)⟩
  · rintro ⟨hplus, hminus⟩
    exact (maskConst_full_lt_top_iff_of_isStandardGaussianLaw hg hu hs hs').1
      ((maskConst_full_le_alphaPlus_mul_alphaMinus hg.symmetricLaw hs).trans_lt
        (ENNReal.mul_lt_top hplus hminus))

end TauCeti.TypeCotype
