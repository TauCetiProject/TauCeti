/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.SkorokhodSpace.Absorbed

/-!
# Examples: a deterministic absorbed family

The paths `t ↦ (x - t)₊`, which decrease linearly from `x` and are absorbed at zero at time `x`,
form a deterministic semiflow, so their point masses are an absorbed strong Markov family
(`TauCeti.Examples.CadlagAbsorbed.isAbsorbed_dirac_tsub`, an instance of
`TauCeti.Cadlag.isAbsorbed_dirac`). The paths reach zero in finite time, so the family is not
degenerate.
-/

public section

open MeasureTheory TauCeti.Cadlag
open scoped NNReal

namespace TauCeti.Examples.CadlagAbsorbed

/-- The paths `t ↦ (x - t)₊`, which decrease linearly and are absorbed at zero at time `x`, form an
absorbed family. -/
theorem isAbsorbed_dirac_tsub :
    IsAbsorbed fun x : ℝ≥0 ↦ Measure.dirac (ofFun fun t ↦ ((x - t : ℝ≥0) : ℝ)) := by
  have hc (x : ℝ≥0) : IsCadlag fun t : ℝ≥0 ↦ ((x - t : ℝ≥0) : ℝ) :=
    (NNReal.continuous_coe.comp (continuous_const.sub continuous_id)).isCadlag
  refine isAbsorbed_dirac ?_ (fun x ↦ ?_) (fun x s ↦ ?_) ?_
  · refine measurable_iff_eval.2 fun t ↦ ?_
    simp_rw [coe_ofFun (hc _)]
    exact (measurable_id.sub_const t).coe_nnreal_real
  · simp
  · ext t
    simp only [shift_apply, coe_ofFun (hc _), Real.toNNReal_coe]
    rw [tsub_tsub]
  · ext t
    rw [const_apply]
    exact (congrFun (coe_ofFun (hc 0)) t).trans (by simp)

end TauCeti.Examples.CadlagAbsorbed
