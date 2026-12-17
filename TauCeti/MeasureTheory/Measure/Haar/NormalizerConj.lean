/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar
public import TauCeti.Topology.Algebra.Group.Conjugacy

/-!
# Haar measure under conjugation by a normalizer element

Conjugation scales Haar measure by the Haar character. An additional left
translation does not change this factor.
-/

public section

open Set MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace MeasureTheory

/-- The inverse Haar character gives the measure of the preimage of any set under
conjugation by a normalizer element followed by left translation. -/
theorem measure_preimage_mul_normalizerConj {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {N : Subgroup G} [MeasurableSpace N] [BorelSpace N]
    [LocallyCompactSpace N] (m : Measure N) [m.IsHaarMeasure] [m.Regular]
    (g : Subgroup.normalizer (N : Set G)) (a : N) (S : Set N) :
    m (((a * ·) ∘ N.normalizerConj g) ⁻¹' S) =
      (mulEquivHaarChar (N.normalizerConj g) : ℝ≥0∞)⁻¹ * m S := by
  let D := N.normalizerConj g
  have he := mulEquivHaarChar_smul_preimage m (X := (a * ·) ⁻¹' S) D
  rw [measure_preimage_mul, ENNReal.smul_def, smul_eq_mul] at he
  rw [Set.preimage_comp, ← he,
    ENNReal.inv_mul_cancel_left (by exact_mod_cast (mulEquivHaarChar_pos D).ne')
    ENNReal.coe_ne_top]

end MeasureTheory
