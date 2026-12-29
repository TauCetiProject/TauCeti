/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Vanishing of power-weighted integrals on the half-line

For `p > 0` and a real `b`, the power-weighted integral `∫_{(0, ∞)} f(t)^p t^b dt` of an almost
everywhere measurable `f : ℝ → ℝ≥0∞` vanishes exactly when `f` vanishes almost everywhere on
`(0, ∞)`, because the weight `t^b` is positive there. The negation of this integral identity is
the nondegeneracy hypothesis of the strict one-dimensional Hardy inequalities
`TauCeti.hardy_rpow_weight_lt` and `TauCeti.hardy_tail_rpow_weight_lt`.

## Main statements

* `TauCeti.setLIntegral_Ioi_rpow_mul_ofReal_rpow_eq_zero_iff`: the power-weighted integral on
  `(0, ∞)` vanishes iff `f` vanishes almost everywhere on `(0, ∞)`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

/-- For `p > 0`, the power-weighted integral `∫_{(0, ∞)} f^p t^b` vanishes exactly when `f`
vanishes almost everywhere on `(0, ∞)`. -/
theorem setLIntegral_Ioi_rpow_mul_ofReal_rpow_eq_zero_iff {f : ℝ → ℝ≥0∞} {p b : ℝ} (hp : 0 < p)
    (hf : AEMeasurable f (volume.restrict (Ioi 0))) :
    ∫⁻ t in Ioi 0, f t ^ p * ENNReal.ofReal (t ^ b) = 0 ↔ f =ᵐ[volume.restrict (Ioi 0)] 0 := by
  have hm : AEMeasurable (fun t ↦ f t ^ p * ENNReal.ofReal (t ^ b)) (volume.restrict (Ioi 0)) :=
    (hf.pow_const p).mul (measurable_id.pow_const _).ennreal_ofReal.aemeasurable
  rw [lintegral_eq_zero_iff' hm]
  refine Filter.eventually_congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  simp [ENNReal.rpow_eq_zero_iff_of_pos hp, (Real.rpow_pos_of_pos ht b).not_ge]

end TauCeti
