/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Rademacher.Basic
public import TauCeti.Probability.Distributions.SparseSign.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import TauCeti.Data.Nat.Factorial.DoubleFactorial
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Entry laws of Johnson–Lindenstrauss matrices

A random projection matrix has independent entries with a common law. This file names the three
standard entry laws: the standard Gaussian law, the Rademacher law and the sparse sign law.

## Main definitions

* `TauCeti.Probability.IsJLEntryLaw`: `ν` is `gaussianReal 0 1`, `rademacherMeasure` or
  `sparseSignMeasure`.

## Main statements

* `TauCeti.Probability.IsJLEntryLaw.integral_pow_two_mul_le`: the even moments of each of the three
  laws are at most `(2m - 1)‼`, the even moments of the standard Gaussian law.
* `TauCeti.Probability.IsJLEntryLaw.hasSubgaussianMGF_id`: each of the three laws is sub-Gaussian
  with variance proxy `1`.
* `TauCeti.Probability.IsJLEntryLaw.integral_sq` and
  `TauCeti.Probability.IsJLEntryLaw.integral_pow_four_le`: each of the three laws has second
  moment `1` and fourth moment at most `3`.

## References

* D. Achlioptas, *Database-friendly random projections*, Proceedings of the twentieth ACM
  SIGMOD-SIGACT-SIGART symposium on Principles of database systems (PODS 2001), 274–281.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Nat

namespace TauCeti.Probability

/-- The three entry laws of Johnson–Lindenstrauss matrices: the standard Gaussian law, the
Rademacher law and the sparse sign law. -/
def IsJLEntryLaw (ν : Measure ℝ) : Prop :=
  ν = gaussianReal 0 1 ∨ ν = rademacherMeasure ∨ ν = sparseSignMeasure

/-- The defining property of a Johnson–Lindenstrauss entry law. -/
theorem isJLEntryLaw_iff {ν : Measure ℝ} :
    IsJLEntryLaw ν ↔ ν = gaussianReal 0 1 ∨ ν = rademacherMeasure ∨ ν = sparseSignMeasure :=
  Iff.rfl

/-- The standard Gaussian law is a Johnson–Lindenstrauss entry law. -/
theorem isJLEntryLaw_gaussianReal : IsJLEntryLaw (gaussianReal 0 1) :=
  Or.inl rfl

/-- The Rademacher law is a Johnson–Lindenstrauss entry law. -/
theorem isJLEntryLaw_rademacherMeasure : IsJLEntryLaw rademacherMeasure :=
  Or.inr (Or.inl rfl)

/-- The sparse sign law is a Johnson–Lindenstrauss entry law. -/
theorem isJLEntryLaw_sparseSignMeasure : IsJLEntryLaw sparseSignMeasure :=
  Or.inr (Or.inr rfl)

/-- The even moments of a Johnson–Lindenstrauss entry law are at most `(2m - 1)‼`, the even
moments of the standard Gaussian law. -/
theorem IsJLEntryLaw.integral_pow_two_mul_le {ν : Measure ℝ} (hν : IsJLEntryLaw ν) (m : ℕ) :
    ∫ x, x ^ (2 * m) ∂ν ≤ (2 * m - 1)‼ := by
  rcases hν with rfl | rfl | rfl
  · simpa using (integral_sub_pow_two_mul_gaussianReal 0 1 m).le
  · simpa using Nat.succ_le_of_lt (Nat.doubleFactorial_pos (2 * m - 1))
  · rcases eq_or_ne m 0 with rfl | hm
    · simp
    rw [integral_pow_two_mul_sparseSignMeasure hm]
    exact_mod_cast Nat.three_pow_sub_one_le_doubleFactorial_two_mul_sub_one m

/-- A Johnson–Lindenstrauss entry law has second moment `1`. -/
theorem IsJLEntryLaw.integral_sq {ν : Measure ℝ} (hν : IsJLEntryLaw ν) : ∫ x, x ^ 2 ∂ν = 1 := by
  rcases hν with rfl | rfl | rfl
  · simp [integral_sq_gaussianReal]
  · simp
  · simp

/-- A Johnson–Lindenstrauss entry law has fourth moment at most `3`, the fourth moment of the
standard Gaussian law. -/
theorem IsJLEntryLaw.integral_pow_four_le {ν : Measure ℝ} (hν : IsJLEntryLaw ν) :
    ∫ x, x ^ 4 ∂ν ≤ 3 := by
  simpa [Nat.doubleFactorial] using hν.integral_pow_two_mul_le 2

/-- A Johnson–Lindenstrauss entry law is sub-Gaussian with variance proxy `1`. -/
theorem IsJLEntryLaw.hasSubgaussianMGF_id {ν : Measure ℝ} (hν : IsJLEntryLaw ν) :
    HasSubgaussianMGF id 1 ν := by
  rcases hν with rfl | rfl | rfl
  · exact ⟨fun _ ↦ integrable_exp_mul_gaussianReal _, fun t ↦ by simp [mgf_id_gaussianReal]⟩
  · exact ⟨fun _ ↦ integrable_rademacherMeasure _, fun t ↦ by
      simpa using Real.cosh_le_exp_half_sq t⟩
  · exact hasSubgaussianMGF_id_sparseSignMeasure

end TauCeti.Probability
