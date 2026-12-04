/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# The fair-sign law on the integers

The integer Rademacher law `signLaw` assigns half the mass to each of `1` and `-1`.
It is invariant under negation, and its image in the reals is `rademacherMeasure`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal unitInterval

namespace TauCeti.Probability

/-- The fair-sign law on `ℤ`, given by a Bernoulli measure with parameter `1 / 2`. -/
noncomputable def signLaw : Measure ℤ :=
  Ber((-1 : ℤ), 1, ⟨(1 / 2 : ℝ), by constructor <;> norm_num⟩)

/-- The mass of a set under `signLaw` is half the number of signs it contains. -/
@[simp low] theorem signLaw_apply {s : Set ℤ} :
    signLaw s = (2 : ℝ≥0∞)⁻¹ * (s.indicator 1 (1 : ℤ) + s.indicator 1 (-1)) := by
  have h : signLaw =
      (1 / 2 : ℝ≥0) • Measure.dirac (-1 : ℤ) + (1 / 2 : ℝ≥0) • Measure.dirac 1 := by
    rw [signLaw, bernoulliMeasure_def]
    congr 2
    · ext
      norm_num
  rw [h, mul_add]
  simp only [_root_.add_apply, _root_.smul_apply, Measure.dirac_apply, ENNReal.smul_def]
  rw [add_comm]
  simp [one_div]

/-- The integer fair-sign law is a probability measure. -/
instance isProbabilityMeasure_signLaw : IsProbabilityMeasure signLaw := by
  rw [signLaw]
  infer_instance

/-- A singleton has mass `2⁻¹` at either sign and zero elsewhere. -/
@[simp] theorem signLaw_singleton (x : ℤ) :
    signLaw {x} = if x = 1 ∨ x = -1 then (2 : ℝ≥0∞)⁻¹ else 0 := by
  rw [signLaw_apply]
  by_cases hp : x = 1 <;> by_cases hn : x = -1 <;>
    simp_all [eq_comm]

/-- The integer fair-sign law is invariant under reflection in the origin. -/
theorem signLaw_map_neg : signLaw.map (fun x : ℤ ↦ -x) = signLaw := by
  rw [signLaw, map_bernoulliMeasure]
  simp only [neg_neg, bernoulliMeasure_def]
  rw [add_comm]
  congr 2 <;> (ext; norm_num)

/-- The integer fair-sign law is invariant under negation. -/
instance : signLaw.IsNegInvariant :=
  ⟨by simpa only [Measure.neg_def] using signLaw_map_neg⟩

/-- Casting the integer fair-sign law to `ℝ` gives the Rademacher law. -/
@[simp] theorem signLaw_map_intCast : signLaw.map (Int.cast : ℤ → ℝ) = rademacherMeasure := by
  rw [signLaw, map_bernoulliMeasure]
  simp only [Int.cast_neg, Int.cast_one, rademacherMeasure_eq, bernoulliMeasure_def]
  congr 2
  · ext
    norm_num

end TauCeti.Probability
