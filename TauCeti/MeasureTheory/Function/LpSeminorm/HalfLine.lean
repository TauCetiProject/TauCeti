/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import TauCeti.MeasureTheory.Measure.Real

/-!
# Even extensions in `Lᵖ`

Folding the real line by absolute value extends `Lᵖ` functions from the positive half-line
under a reflection-invariant measure with no atom at zero.
-/

public section

open Set
open scoped ENNReal

namespace MeasureTheory

/-- The even extension of an `Lᵖ` function on the positive half-line is in `Lᵖ` for a
reflection-invariant measure with no atom at the origin. -/
theorem MemLp.comp_abs {E : Type*} [TopologicalSpace E] [ContinuousENorm E]
    {μ : Measure ℝ} [μ.IsNegInvariant] {f : ℝ → E} {p : ℝ≥0∞}
    (hf : MemLp f p (μ.restrict (Ioi 0))) (h0 : μ {0} = 0) :
    MemLp (fun x ↦ f |x|) p μ := by
  have hmap : μ.map (|·|) = μ.restrict (Ioi 0) + μ.restrict (Ioi 0) := by
    rw [Measure.map_abs_eq_restrict_add_restrict, Measure.neg_eq_self,
      Measure.restrict_congr_set (Ioi_ae_eq_Ici' h0).symm]
  have hm : MemLp f p (μ.map (|·|)) := by
    rw [hmap, ← two_smul ℝ≥0∞]
    exact hf.smul_measure (by norm_num)
  exact hm.comp_of_map (by fun_prop)

end MeasureTheory
