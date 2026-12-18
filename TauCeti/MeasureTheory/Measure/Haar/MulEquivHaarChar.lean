/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar

/-!
# Haar measure under iterates of a continuous group automorphism

The Haar factor of an automorphism gives the measure of the preimage under each iterate.
The set can be arbitrary because the measure is regular.
-/

public section

open scoped ENNReal

namespace MeasureTheory

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- The `n`th power of the Haar factor times the measure of the preimage under the
`n`th iterate equals the measure of the original set. -/
theorem mulEquivHaarChar_pow_mul_preimage_iterate (m : Measure G) [m.IsHaarMeasure]
    [m.Regular] (D : G ≃ₜ* G) (X : Set G) (n : ℕ) :
    (mulEquivHaarChar D : ℝ≥0∞) ^ n * m (D^[n] ⁻¹' X) = m X := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hs := mulEquivHaarChar_smul_preimage m (X := D^[n] ⁻¹' X) D
    rw [ENNReal.smul_def, smul_eq_mul] at hs
    rw [Function.iterate_succ, Set.preimage_comp, pow_succ, mul_assoc, hs, ih]

end MeasureTheory
