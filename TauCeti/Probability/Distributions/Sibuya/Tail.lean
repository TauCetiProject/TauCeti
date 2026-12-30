/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Asymptotics.RegularVariation.Basic
public import TauCeti.Analysis.CompletelyMonotone.Laplace.TailFunction
public import TauCeti.Probability.Distributions.Sibuya.Basic
import TauCeti.Analysis.Asymptotics.RegularVariation.Sequence
import TauCeti.Analysis.SpecialFunctions.Gamma.Multichoose

/-!
# The tail of the Sibuya distribution

The tail function `x ↦ P(X > x)` of the Sibuya law of parameter `α`, carried to `ℝ≥0`, is
`Ring.multichoose (1 - α) ⌊x⌋₊` for `x ≥ 0`. For `0 < α < 1` it is asymptotic to
`x ^ (-α) / Γ(1 - α)`, hence regularly varying with index `-α`.

## Main results

* `TauCeti.Probability.tailFn_map_natCast_sibuyaMeasure`: the tail function.
* `TauCeti.Probability.tendsto_tailFn_map_natCast_sibuyaMeasure_div_rpow`: its power asymptotic.
* `TauCeti.Probability.isRegularlyVarying_tailFn_map_natCast_sibuyaMeasure`: regular variation.
-/

public section

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace TauCeti

namespace Probability

variable {α : ℝ}

/-- The tail function of the Sibuya law at `x ≥ 0`. -/
theorem tailFn_map_natCast_sibuyaMeasure (hα : α ∈ Ioc 0 1) {x : ℝ} (hx : 0 ≤ x) :
    tailFn ((sibuyaMeasure α).map (Nat.cast : ℕ → ℝ≥0)) x =
      _root_.Ring.multichoose (1 - α) ⌊x⌋₊ := by
  rw [tailFn_map_natCast _ hx, sibuyaMeasure_real_Ioi hα]

/-- The tail of the Sibuya law is asymptotic to `x ^ (-α) / Γ(1 - α)`. For `α = 1` it vanishes from
`1` on, and the limit is `0` since Mathlib sets `Γ(0) = 0`. -/
theorem tendsto_tailFn_map_natCast_sibuyaMeasure_div_rpow (hα : α ∈ Ioc 0 1) :
    Tendsto (fun x ↦ tailFn ((sibuyaMeasure α).map (Nat.cast : ℕ → ℝ≥0)) x / x ^ (-α)) atTop
      (𝓝 (Real.Gamma (1 - α))⁻¹) := by
  have h := Real.tendsto_multichoose_div_natCast_rpow (1 - α)
  rw [sub_sub_cancel_left] at h
  refine (((isRegularlyVarying_rpow (-α)).tendsto_comp_natFloor_div_iff
    ⟨0, by fun_prop⟩).2 h).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with x hx
  rw [tailFn_map_natCast_sibuyaMeasure hα hx]

/-- For `0 < α < 1`, the tail of the Sibuya law is regularly varying with index `-α`. -/
theorem isRegularlyVarying_tailFn_map_natCast_sibuyaMeasure (hα : α ∈ Ioo 0 1) :
    IsRegularlyVarying (-α) (tailFn ((sibuyaMeasure α).map (Nat.cast : ℕ → ℝ≥0))) :=
  (isRegularlyVarying_rpow (-α)).of_tendsto_div
    (tendsto_tailFn_map_natCast_sibuyaMeasure_div_rpow ⟨hα.1, hα.2.le⟩)
    (inv_pos.2 (Real.Gamma_pos_of_pos (sub_pos.2 hα.2)))

end Probability

end TauCeti
