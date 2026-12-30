/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import TauCeti.Analysis.Asymptotics.RegularVariation.Basic
public import TauCeti.Analysis.CompletelyMonotone.Laplace.TailFunction
public import TauCeti.Probability.Distributions.Sibuya.Basic
import TauCeti.Analysis.Asymptotics.RegularVariation.Sequence
import TauCeti.Analysis.Complex.SingularityAnalysis.RingChoose

/-!
# Tail function and Laplace transform of the Sibuya laws

The Sibuya law of parameter `0 < α ≤ 1` lives on `ℕ`. Its image in `ℝ≥0` has a tail function on
the real line and a Laplace transform. For `0 < α < 1` the tail is asymptotic to
`x ^ (-α) / Γ(1 - α)`, so it is regularly varying with index `-α` and the mean is infinite.

## Main results

* `TauCeti.Probability.tailFn_map_cast_sibuyaMeasure`: the tail at `x` is
  `Ring.multichoose (1 - α) ⌊x⌋₊`.
* `TauCeti.Probability.tendsto_tailFn_map_cast_sibuyaMeasure_div_rpow`: the power asymptotics of
  the tail.
* `TauCeti.Probability.isRegularlyVarying_tailFn_map_cast_sibuyaMeasure`: the tail is regularly
  varying with index `-α`.
* `TauCeti.Probability.laplaceTransform_map_cast_sibuyaMeasure`: the Laplace transform is
  `1 - (1 - e ^ (-s)) ^ α`.

## References

* M. Sibuya, *Generalized hypergeometric, digamma and trigamma distributions*, Ann. Inst. Statist.
  Math. 31 (1979), 373–390.
-/

public section

open Filter MeasureTheory Measure Set
open scoped NNReal Topology

namespace TauCeti

namespace Probability

variable {α : ℝ}

/-- The tail of the Sibuya gap law at `x` is `Ring.multichoose (1 - α) ⌊x⌋₊`. For `x < 0` both
sides are `1`. -/
theorem tailFn_map_cast_sibuyaMeasure (hα0 : 0 < α) (hα1 : α ≤ 1) (x : ℝ) :
    tailFn ((sibuyaMeasure α).map ((↑) : ℕ → ℝ≥0)) x = Ring.multichoose (1 - α) ⌊x⌋₊ := by
  have := isProbabilityMeasure_sibuyaMeasure hα0 hα1
  rcases lt_or_ge x 0 with hx | hx
  · rw [tailFn_of_neg _ hx, map_measureReal_apply (measurable_of_countable _) .univ]
    simp [Nat.floor_of_nonpos hx.le]
  · lift x to ℝ≥0 using hx
    rw [tailFn_coe, map_measureReal_apply (measurable_of_countable _) measurableSet_Ioi,
      Nat.preimage_Ioi zero_le, sibuyaMeasure_real_Ioi hα0 hα1]
    rfl

/-- For `0 < α < 1` the tail of the Sibuya gap law is asymptotic to `x ^ (-α) / Γ(1 - α)`. At
`α = 1` the tail vanishes on `[1, ∞)`, and the limit is `0` by the convention `Γ(0) = 0`. -/
theorem tendsto_tailFn_map_cast_sibuyaMeasure_div_rpow (hα0 : 0 < α) (hα1 : α ≤ 1) :
    Tendsto (fun x ↦ tailFn ((sibuyaMeasure α).map ((↑) : ℕ → ℝ≥0)) x / x ^ (-α)) atTop
      (𝓝 (Real.Gamma (1 - α))⁻¹) := by
  simp only [tailFn_map_cast_sibuyaMeasure hα0 hα1]
  refine ((isRegularlyVarying_rpow (-α)).tendsto_comp_natFloor_div_iff
    (a := Ring.multichoose (1 - α)) ⟨0, by fun_prop⟩).2 ?_
  simpa using tendsto_multichoose_div_rpow (1 - α)

/-- For `0 < α < 1` the tail of the Sibuya gap law is regularly varying with index `-α`. -/
theorem isRegularlyVarying_tailFn_map_cast_sibuyaMeasure (hα0 : 0 < α) (hα1 : α < 1) :
    IsRegularlyVarying (-α) (tailFn ((sibuyaMeasure α).map ((↑) : ℕ → ℝ≥0))) :=
  (isRegularlyVarying_rpow (-α)).of_tendsto_div
    (tendsto_tailFn_map_cast_sibuyaMeasure_div_rpow hα0 hα1.le)
    (inv_pos.2 (Real.Gamma_pos_of_pos (sub_pos.2 hα1)))

/-- The Laplace transform of the Sibuya gap law is `1 - (1 - e ^ (-s)) ^ α` for `s ≥ 0`. -/
theorem laplaceTransform_map_cast_sibuyaMeasure (hα0 : 0 < α) (hα1 : α ≤ 1) {s : ℝ} (hs : 0 ≤ s) :
    laplaceTransform ((sibuyaMeasure α).map ((↑) : ℕ → ℝ≥0)) s =
      1 - (1 - Real.exp (-s)) ^ α := by
  rw [laplaceTransform_apply, integral_map (measurable_of_countable _).aemeasurable
    (by fun_prop), ← pgf_sibuyaMeasure hα0 hα1 (t := Real.exp (-s))
      (by rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_one_iff.2 (by linarith)), pgf_def]
  simp only [NNReal.coe_natCast, id_eq, ← neg_mul, ← Real.exp_natCast_mul, mul_comm]

end Probability

end TauCeti
