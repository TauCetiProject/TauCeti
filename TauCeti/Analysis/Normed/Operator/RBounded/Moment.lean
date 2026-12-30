/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.RBounded.Basic
public import TauCeti.Probability.RandomSums.MomentBound.Rademacher

/-!
# Changing the moments in a family bound

A comparison of random-sum moments on the output space and a comparison in the reverse
direction on the input space transfer an operator family's bound between two pairs of
moments. The two comparison factors are paid independently, and only the output factor is paid
when the input moment does not change. The coefficient law need not be a sign or Gaussian
law. If the input comparison factor is zero, its scalar moment at the old input exponent must
be nonzero. Zero comparison factors and zero spaces are allowed.

For real signs, Kahane's inequality supplies explicit factors at all positive finite
moments. Consequently, finiteness of the two-moment family bound is independent of both
moments in this range.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §8.1.a, pp. 165–167.
* J.-P. Kahane, *Some Random Series of Functions*, 2nd ed., Cambridge Univ. Press,
  1985, §2.5, for the moment comparison used in the real-sign specialization.
-/

public noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal

namespace TauCeti.RBounded

section MomentBound

variable {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [OpensMeasurableSpace 𝕜]
  {X Y : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  {ν : Measure 𝕜} {p q r s : ℝ≥0∞} {A B : ℝ≥0}
  {S : Set (X →L[𝕜] Y)}

/-- Changing the output moment from `s` to `p` and the input moment from `r` to `q`
costs the respective moment-comparison factors `A` and `B`. The old input scalar moment
must be nonzero only when `B = 0`; all moments and the family bound may be infinite. -/
theorem familyBound_le_mul_of_momentBound (hr : B ≠ 0 ∨ eLpNorm id r ν ≠ 0)
    (hout : MomentBound ν Y p s A) (hin : MomentBound ν X r q B) :
    familyBound ν p q S ≤ (A : ℝ≥0∞) * familyBound ν s r S * B := by
  have hout' (k : ℕ) (y : Fin k → Y) : lawNorm ν p y ≤ A * lawNorm ν s y :=
    by simpa only [lawNorm_def] using momentBound_iff.1 hout k y
  have hin' (k : ℕ) (x : Fin k → X) : lawNorm ν r x ≤ B * lawNorm ν q x :=
    by simpa only [lawNorm_def] using momentBound_iff.1 hin k x
  by_cases hA : A = 0
  · refine familyBound_le_of_forall fun k T _ x ↦ ?_
    have hz := hout' k (fun i ↦ T i (x i))
    simp only [hA, ENNReal.coe_zero, zero_mul] at hz ⊢
    exact hz
  by_cases hB : B = 0
  · have hr := hr.resolve_left (not_not_intro hB)
    have hx (x : X) : x = 0 := by
      have hz := hin' 1 (fun _ ↦ x)
      rw [aestronglyMeasurable_id.lawNorm_of_subsingleton (0 : Fin 1), hB,
        ENNReal.coe_zero, zero_mul] at hz
      exact eNorm_eq_zero.mp ((mul_eq_zero.mp (nonpos_iff_eq_zero.mp hz)).resolve_left hr)
    refine familyBound_le_of_forall fun k T _ x ↦ ?_
    have hz : (fun i ↦ T i (x i)) = 0 := by ext i; simp only [hx, map_zero, Pi.zero_apply]
    rw [hz, lawNorm_zero]
    exact zero_le
  rcases eq_or_ne (familyBound ν s r S) ∞ with hS | hS
  · simp [hS, hA, hB]
  rw [familyBound_def]
  refine iSup_le fun k ↦ iSup_le fun T ↦ iSup_le fun hT ↦ iSup_le fun x ↦ ?_
  by_cases hx : lawNorm ν q x = ∞
  · simp [hx]
  have hxr : lawNorm ν r x ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hx) (hin' k x)
  apply ENNReal.div_le_of_le_mul
  calc
    lawNorm ν p (fun i ↦ T i (x i)) ≤ A * lawNorm ν s (fun i ↦ T i (x i)) :=
      hout' k _
    _ ≤ A * (familyBound ν s r S * lawNorm ν r x) :=
      mul_le_mul_right (lawNorm_le_familyBound_mul hS hT hxr) _
    _ ≤ A * (familyBound ν s r S * (B * lawNorm ν q x)) := by gcongr; exact hin' k x
    _ = (A : ℝ≥0∞) * familyBound ν s r S * B * lawNorm ν q x := by ac_rfl

omit [OpensMeasurableSpace 𝕜] in
/-- Changing only the output moment from `s` to `p` costs the moment-comparison factor `A` of the
output space. All moments and the family bound may be infinite. -/
theorem familyBound_le_mul_familyBound_of_momentBound (hout : MomentBound ν Y p s A) :
    familyBound ν p q S ≤ A * familyBound ν s q S := by
  rw [familyBound_def]
  refine iSup_le fun k ↦ iSup_le fun T ↦ iSup_le fun hT ↦ iSup_le fun x ↦ ?_
  calc
    lawNorm ν p (fun i ↦ T i (x i)) / lawNorm ν q x
        ≤ A * lawNorm ν s (fun i ↦ T i (x i)) / lawNorm ν q x :=
      ENNReal.div_le_div_right
        (by simpa only [lawNorm_def] using momentBound_iff.1 hout k fun i ↦ T i (x i)) _
    _ = A * (lawNorm ν s (fun i ↦ T i (x i)) / lawNorm ν q x) := mul_div_assoc ..
    _ ≤ A * familyBound ν s q S := by gcongr; exact div_le_familyBound hT x

end MomentBound

section Rademacher

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {S : Set (X →L[ℝ] Y)} {a b c d : ℝ}

/-- Kahane's inequality changes both moments of a real-sign family bound. The output
factor is `kahaneConst c a`, and the input factor is `kahaneConst b d`. -/
theorem familyBound_rademacherMeasure_le_mul (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) :
    familyBound Probability.rademacherMeasure (.ofReal a) (.ofReal b) S ≤
      (kahaneConst c a : ℝ≥0∞) *
        familyBound Probability.rademacherMeasure (.ofReal c) (.ofReal d) S *
          kahaneConst b d := by
  exact familyBound_le_mul_of_momentBound (.inl (kahaneConst_ne_zero b d))
    (momentBound_rademacherMeasure hc ha) (momentBound_rademacherMeasure hb hd)

/-- For real signs, finiteness of the family bound is independent of both positive
finite moment exponents. -/
theorem familyBound_rademacherMeasure_lt_top_iff (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) :
    familyBound Probability.rademacherMeasure (.ofReal a) (.ofReal b) S < ∞ ↔
      familyBound Probability.rademacherMeasure (.ofReal c) (.ofReal d) S < ∞ := by
  constructor
  · intro h
    exact (familyBound_rademacherMeasure_le_mul hc hd ha hb).trans_lt
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top h) ENNReal.coe_lt_top)
  · intro h
    exact (familyBound_rademacherMeasure_le_mul ha hb hc hd).trans_lt
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top h) ENNReal.coe_lt_top)

end Rademacher

end TauCeti.RBounded
