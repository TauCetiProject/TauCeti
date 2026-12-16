/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Finite atomic laws and real Gaussian laws

A finite weighted sum of point masses with total weight one assigns positive mass to
some singleton. A real Gaussian law with nonzero variance gives every singleton mass zero.

## Main results

* `TauCeti.Probability.atomic_ne_gaussianReal`: a finite atomic law differs from such a Gaussian.
* `TauCeti.Probability.gradedLaw`: the law obtained by weighting slopes by their ranks.
* `TauCeti.Probability.gradedLaw_ne_gaussianReal`: the corresponding result for rank weights.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι]

/-- A finite sum of point masses with total weight one differs from every real Gaussian
law with nonzero variance. -/
theorem atomic_ne_gaussianReal (s : ι → ℝ) (c : ι → ℝ≥0∞)
    (hc : ∑ i, c i = 1) (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    (∑ i, c i • Measure.dirac (s i)) ≠ gaussianReal m v := by
  classical
  intro h
  let : NullSingletonClass (gaussianReal m v) := nullSingletonClass_gaussianReal hv
  have hne : (∑ i, c i) ≠ 0 := by simp [hc]
  obtain ⟨i, hi, hci⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hle : c i • Measure.dirac (s i) ≤ ∑ j, c j • Measure.dirac (s j) :=
    Finset.single_le_sum (f := fun j => c j • Measure.dirac (s j))
      (fun j _ => Measure.zero_le _) hi
  have hmass : c i ≤ (∑ j, c j • Measure.dirac (s j)) {s i} := by
    calc
      c i = (c i • Measure.dirac (s i)) {s i} := by
        have hmem : s i ∈ ({s i} : Set ℝ) := rfl
        rw [smul_apply, Measure.dirac_apply_of_mem hmem, smul_eq_mul, mul_one]
      _ ≤ _ := Measure.le_iff'.mp hle {s i}
  rw [h, measure_singleton] at hmass
  exact hci (le_antisymm hmass (by simp))

/-- The slope law of a finite graded object assigns each slope its rank divided by
the total rank. Repeated slopes contribute to the same point mass. -/
noncomputable def gradedLaw (s : ι → ℝ) (r : ι → ℕ) : Measure ℝ :=
  ∑ i, ((r i : ℝ≥0∞) / (∑ j, r j : ℕ)) • Measure.dirac (s i)

/-- The slope law of a finite graded object with positive total rank differs from
every real Gaussian law with nonzero variance. -/
theorem gradedLaw_ne_gaussianReal (s : ι → ℝ) (r : ι → ℕ)
    (hr : 0 < ∑ j, r j) (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    gradedLaw s r ≠ gaussianReal m v := by
  unfold gradedLaw
  apply atomic_ne_gaussianReal _ _ _ m hv
  have hN : ((∑ j, r j : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast hr.ne'
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, ← Nat.cast_sum]
  exact ENNReal.mul_inv_cancel hN (ENNReal.natCast_ne_top _)

end TauCeti.Probability
