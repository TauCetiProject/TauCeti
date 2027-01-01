/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.RBounded.Basic
public import TauCeti.Probability.RandomSums.MomentBound.Rademacher
import TauCeti.Analysis.Normed.Operator.RBounded.SquareFunction

/-!
# Changing the coefficient law and the moments in a family bound

A comparison of random sums on the output space and a comparison in the reverse
direction on the input space transfer an operator family's bound between two coefficient laws
and two pairs of moments (`TauCeti.RBounded.familyBound_le_mul_of_lawNorm_le`). For a single law
the comparisons are moment comparisons
(`TauCeti.RBounded.familyBound_le_mul_of_momentBound`). The two comparison factors are paid
independently, and only the output factor is paid when the law and the input moment do not change.
The coefficient laws need not be sign or Gaussian laws. If the input comparison factor is zero, the
scalar moment of the old law at the old input exponent must be nonzero. Zero comparison factors and
zero spaces are allowed.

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

section CoefficientLaws

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [MeasurableSpace 𝕜] [OpensMeasurableSpace 𝕜]
  [SecondCountableTopology 𝕜] {X Y : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] {μ ν : Measure 𝕜} {p q r s : ℝ≥0∞} {A B : ℝ≥0}

/-- **Changing the coefficient law and the moments.** Suppose that the `p`-th random norm for `μ`
is at most `A` times the `s`-th random norm for `ν` on tuples in the output space, and that the
`r`-th random norm for `ν` is at most `B` times the `q`-th random norm for `μ` on tuples in the
input space. Then the `μ`-bound of a family with output moment `p` and input moment `q` is at most
`A * B` times its `ν`-bound with output moment `s` and input moment `r`. The `r`-th scalar moment
of `ν` must be nonzero only when `B = 0`; all moments and the family bounds may be infinite. -/
theorem familyBound_le_mul_of_lawNorm_le (hr : B ≠ 0 ∨ eLpNorm id r ν ≠ 0)
    (hout : ∀ (k : ℕ) (y : Fin k → Y), lawNorm μ p y ≤ A * lawNorm ν s y)
    (hin : ∀ (k : ℕ) (x : Fin k → X), lawNorm ν r x ≤ B * lawNorm μ q x)
    (S : Set (X →L[𝕜] Y)) :
    familyBound μ p q S ≤ (A : ℝ≥0∞) * familyBound ν s r S * B := by
  rw [familyBound_eq_squareBound]
  exact squareBound_le_mul_familyBound_mul_of_ne_top aestronglyMeasurable_id ENNReal.coe_ne_top
    (hr.imp_left ENNReal.coe_ne_zero.2) (fun x ↦ hin _ x) fun y ↦ hout _ y

end CoefficientLaws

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
    familyBound ν p q S ≤ (A : ℝ≥0∞) * familyBound ν s r S * B :=
  familyBound_le_mul_of_lawNorm_le hr (momentBound_iff_forall_lawNorm_le.1 hout)
    (momentBound_iff_forall_lawNorm_le.1 hin) S

omit [OpensMeasurableSpace 𝕜] in
/-- Changing only the output moment from `s` to `p` costs the moment-comparison factor `A` of the
output space. All moments and the family bound may be infinite. -/
theorem familyBound_le_mul_familyBound_of_momentBound (hout : MomentBound ν Y p s A) :
    familyBound ν p q S ≤ A * familyBound ν s q S := by
  rw [familyBound_eq_squareBound, familyBound_eq_squareBound]
  simpa only [mul_one] using squareBound_le_mul_squareBound_mul (S := S)
    (PX := fun {_} x ↦ lawNorm ν q x) (PY := fun {_} y ↦ lawNorm ν s y) one_ne_zero
    ENNReal.one_ne_top (fun x ↦ (one_mul (lawNorm ν q x)).ge)
    fun y ↦ momentBound_iff_forall_lawNorm_le.1 hout _ y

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
