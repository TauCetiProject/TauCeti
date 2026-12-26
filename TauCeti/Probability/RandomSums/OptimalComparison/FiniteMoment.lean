/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Probability.RandomSums.OptimalComparison.Upper
import TauCeti.Probability.RandomSums.Norm.Realification
import TauCeti.Probability.RandomSums.Norm.Map
import TauCeti.Probability.RandomSums.Norm.EssentialSupremum

/-!
# Optimal upper comparison of circular coefficients with signs

At every fixed finite moment exponent at least one, the least multiplier comparing
finite sums with circular scalar coefficients to real-sign sums, uniformly over complex
normed spaces, is `π / 2` times the scalar essential supremum. In particular an unbounded
circular law admits no finite universal multiplier. No scalar moment assumption is needed.

The necessary bound is supplied by the independent-block tests in
`MeasureTheory.Measure.pi_div_two_mul_eLpNorm_top_le_of_forall_lawNorm_le_mul_rademacherMeasure`.
For sufficiency, independent phase randomization and contraction bound the circular sum
by its scalar essential supremum times the phase sum, and phase/sign comparison finishes.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §6.1, pp. 12–14.
-/

public noncomputable section

open MeasureTheory
open TauCeti.Probability (rademacherMeasure phaseLaw)
open scoped ENNReal NNReal Real

namespace MeasureTheory.Measure

universe u

/-- **Optimal upper circular-to-sign comparison at a finite moment.** For any fixed
`p ≥ 1`, a finite multiplier works in every complex normed space exactly when it is at
least `π / 2` times the essential supremum of the circular coefficient law. This includes
the zero law and unbounded laws, and does not require the coefficient to belong to `Lᵖ`. -/
theorem forall_lawNorm_le_mul_rademacherMeasure_iff (ν : Measure ℂ)
    [IsProbabilityMeasure ν] (hν : TauCeti.SymmetricLaw ℂ id ν)
    {p : ℝ} (hp : 1 ≤ p) (K : ℝ≥0) :
    (∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E] (n : ℕ) (x : Fin n → E),
      ν.lawNorm (.ofReal p) x ≤ K * rademacherMeasure.lawNorm (.ofReal p) x) ↔
      ENNReal.ofReal (π / 2) * eLpNorm id ∞ ν ≤ K := by
  constructor
  · intro h
    apply ν.pi_div_two_mul_eLpNorm_top_le_of_forall_lawNorm_le_mul_rademacherMeasure
      hν (ENNReal.ofReal_pos.mpr (zero_lt_one.trans_le hp)).ne'
    intro m n x
    -- Both lifts send each vector to the same ULift.up tuple. The lifted real module
    -- structure is definitionally the restriction of the lifted complex module structure.
    rw [← LinearIsometry.lawNorm_comp
        (LinearIsometryEquiv.ulift.{_, _, u} ℂ (Fin m → ℂ)).symm.toLinearIsometry,
      ← LinearIsometry.lawNorm_comp
        (LinearIsometryEquiv.ulift.{_, _, u} ℝ (Fin m → ℂ)).symm.toLinearIsometry]
    exact h _ n _
  · intro hK E _ _ n x
    have hp' : (1 : ℝ≥0∞) ≤ .ofReal p := ENNReal.one_le_ofReal.mpr hp
    calc
      _ ≤ eLpNorm id ∞ ν * phaseLaw.lawNorm (.ofReal p) x :=
        lawNorm_le_eLpNorm_top_mul_of_symmetricLaw hν isUnitLaw_phaseLaw hp' x
      _ ≤ eLpNorm id ∞ ν * (ENNReal.ofReal (π / 2) * rademacherMeasure.lawNorm (.ofReal p) x) := by
        gcongr
        exact lawNorm_phaseLaw_le_pi_div_two_mul_rademacherMeasure hp' x
      _ = (ENNReal.ofReal (π / 2) * eLpNorm id ∞ ν) *
          rademacherMeasure.lawNorm (.ofReal p) x := by ring
      _ ≤ K * rademacherMeasure.lawNorm (.ofReal p) x := mul_le_mul' hK le_rfl

end MeasureTheory.Measure
