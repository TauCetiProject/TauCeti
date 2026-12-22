/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar
import TauCeti.Algebra.Group.Basic

/-!
# Haar measure under automorphisms

`MeasureTheory.Measure.measure_preimage_mulEquiv` divides the measure of a set
by the Haar character of a continuous group automorphism.
For a regular Haar measure, preimages of any set under the `n`th inverse iterate
of `D` scale its measure by `(mulEquivHaarChar D)^n`.
-/

public section

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal

variable {V : Type*} [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
  [LocallyCompactSpace V] [MeasurableSpace V] [BorelSpace V]
  (m : Measure V) [m.IsHaarMeasure] [m.Regular]

/-- A continuous automorphism scales preimage measures by the reciprocal Haar character. -/
theorem MeasureTheory.Measure.measure_preimage_mulEquiv (D : V ≃ₜ* V) (s : Set V) :
    m (D ⁻¹' s) = m s / (mulEquivHaarChar D : ℝ≥0∞) := by
  have he := mulEquivHaarChar_smul_preimage m (X := s) D
  rw [ENNReal.smul_def, smul_eq_mul] at he
  have hn : (mulEquivHaarChar D : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (mulEquivHaarChar_pos D).ne'
  rw [← he, mul_comm, ENNReal.mul_div_cancel_right hn ENNReal.coe_ne_top]

/-- The inverse iterate scales preimage measures by a power of the Haar factor. -/
theorem MeasureTheory.Measure.measure_preimage_iterate_symm (D : V ≃ₜ* V) (A : Set V) (n : ℕ) :
    m (D.symm^[n] ⁻¹' A) = (mulEquivHaarChar D : ℝ≥0∞) ^ n * m A := by
  rw [Set.preimage_iterate_eq]
  refine TauCeti.apply_iterate_eq_pow_mul (h := fun s ↦ m s) ?_ n A
  intro s
  have h := mulEquivHaarChar_smul_preimage m (X := D.symm ⁻¹' s) D
  rw [← preimage_comp, D.symm_comp_self, preimage_id, ENNReal.smul_def, smul_eq_mul] at h
  exact h.symm
