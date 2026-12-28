/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Analysis.OrthogonalPolynomials.Basic
import TauCeti.LinearAlgebra.Matrix.Hankel.RepresentingMeasure
import TauCeti.Probability.Distributions.Cauchy.Basic
import TauCeti.Probability.Distributions.Cauchy.Support

/-!
# Ranks of moment Hankel sections

The rank counts support points up to the size of the section. We compare the zero measure,
a point mass, the symmetric two-point law and Lebesgue measure on the unit interval.
The case of two unit masses at zero and one is in
`TauCeti.LinearAlgebra.Matrix.Hankel.RepresentingMeasure`.

Integrability matters even for probability measures. The standard Cauchy law has full
support but its Bochner integrals of powers agree with those of the point mass at zero.
Consequently all its nonempty sections formed from these integrals have rank one.

## References

* K. Schmüdgen, *Ten Lectures on the Moment Problem*, arXiv:2008.12698, Proposition 9.10
  (rank for finitely atomic measures).
-/

open MeasureTheory ProbabilityTheory

namespace TauCeti

/-- All sections of the zero measure have rank zero, including the empty section. -/
example (n : ℕ) : Represents 0 0 ∧ (hankelMatrix (0 : ℕ → ℝ) n).rank = 0 := by
  refine ⟨represents_zero, ?_⟩
  have hz : hankelMatrix (0 : ℕ → ℝ) n = 0 := by ext; simp [hankelMatrix_apply]
  rw [hz, Matrix.rank_zero]

/-- The fair law on `{-1, 1}` has alternating moments and ranks `1, 2, 2, …`. -/
example (n : ℕ) :
    let m : ℕ → ℝ := fun k => if Even k then 1 else 0
    Represents Probability.rademacherMeasure m ∧
      ((hankelMatrix m (n + 1)).rank : ℕ∞) = min ((n : ℕ∞) + 1) 2 := by
  intro m
  refine ⟨represents_rademacherMeasure, ?_⟩
  rw [(represents_rademacherMeasure.representsUpTo (2 * n)).rank_hankelMatrix_eq_min,
    Probability.support_rademacherMeasure, Set.encard_pair (by norm_num)]

/-- The Hilbert matrices of Lebesgue moments on the unit interval have full rank. -/
example (n : ℕ) :
    let m : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
    Represents (volume.restrict (Set.Icc 0 1)) m ∧
      (hankelMatrix m (n + 1)).rank = n + 1 := by
  intro m
  have h := OrthogonalPolynomials.isOrthogonalityMeasure_volume_restrict_Icc zero_lt_one
  have hm := represents_volume_restrict_Icc_zero_one
  refine ⟨hm, ?_⟩
  apply Nat.cast_injective (R := ℕ∞)
  simpa [m, h.support_infinite.encard_eq] using
    (hm.representsUpTo (2 * n)).rank_hankelMatrix_eq_min

/-- Dropping integrability would assign the standard Cauchy law the moments of the
point mass at zero, giving rank one even for arbitrarily large sections. -/
example (n : ℕ) :
    let μ := cauchyMeasure 0 1
    let m := fun k : ℕ => ∫ x, x ^ k ∂μ
    μ.support = Set.univ ∧ ¬ RepresentsUpTo μ m 1 ∧
      m = (fun k => (0 : ℝ) ^ k) ∧ Represents (Measure.dirac 0) m ∧
      (hankelMatrix m (n + 1)).rank = 1 := by
  intro μ m
  have hid : ¬ Integrable id μ := Probability.not_integrable_id_cauchyMeasure 0 one_ne_zero
  have hm : m = fun k => (0 : ℝ) ^ k := by
    ext k
    cases k with
    | zero => simp [m, μ]
    | succ k =>
      rw [zero_pow (Nat.succ_ne_zero k)]
      exact integral_undef (Probability.not_integrable_pow_cauchyMeasure 0 one_ne_zero
        (Nat.succ_pos k))
  have hd : Represents (Measure.dirac 0) m := hm.symm ▸ represents_dirac 0
  refine ⟨by simp [μ], fun h => hid ?_, hm, hd, ?_⟩
  · have hi := h.integrable_pow (le_refl 1)
    simp only [pow_one] at hi
    exact hi
  · have h := (hd.representsUpTo (2 * n)).rank_hankelMatrix_eq_min
    simpa [min_eq_right] using h

end TauCeti
