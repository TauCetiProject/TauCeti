/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Horizon
public import Mathlib.MeasureTheory.Measure.Tilted
import TauCeti.Probability.BrownianMotion.Girsanov

/-!
# Girsanov's theorem holds up to the horizon only

Let `W` be a Brownian motion for a filtration under `P`, and let `Q` be the measure with density
`exp (θ W_T - θ² T / 2)`. By Girsanov's theorem `W t - θ t` is a Brownian motion on `[0, T]` under
`Q`. The horizon cannot be extended: after `T` the increments of `W` have no drift under `Q`, so
`W t - θ t` has mean `-θ (t - T)`. Hence `W t - θ t` is a Brownian motion on `[0, S]` if and only if
`S ≤ T` or `θ = 0`. For example, for `θ = T = 1` the variable `W 2` has mean `1` under `Q`, and
`W 2 - 2` has mean `-1`.

## Main results

* `TauCeti.Examples.GirsanovHorizon.integral_eval_tilted`: the mean of `W t` under `Q` is
  `θ * min t T`.
* `TauCeti.Examples.GirsanovHorizon.isBrownianOn_sub_mul_iff`: the horizons on which `W t - θ t` is
  a Brownian motion under `Q`, if the paths of `W` are almost surely continuous there.

## References

* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, §3.5.
-/

public section

open MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped NNReal

namespace TauCeti.Examples.GirsanovHorizon

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {W : ℝ≥0 → Ω → ℝ}

/-- Under the measure with density `exp (θ W_T - θ² T / 2)` the mean of `W t` is `θ * min t T`. For
`θ = 2` and `T = 3` the mean of `W 3` is `6`. -/
theorem integral_eval_tilted (hW : IsFilteredPreBrownianReal ℱ W P) (θ : ℝ) (T t : ℝ≥0) :
    ∫ ω, W t ω ∂P.tilted (fun ω ↦ θ * W T ω) = θ * (min t T : ℝ≥0) :=
  by simpa using (gaussianReal_add_const ((hW.sub_mul_min_tilted_mul_eval θ T).hasLaw_eval t)
    (θ * (min t T : ℝ≥0))).integral_eq.trans integral_id_gaussianReal

/-- Let the paths of `W` be almost surely continuous on `[0, S]`. Under the measure with density
`exp (θ W_T - θ² T / 2)` the process `W t - θ t` is a Brownian motion on `[0, S]` if and only if
`S ≤ T` or `θ = 0`. -/
theorem isBrownianOn_sub_mul_iff (hW : IsFilteredPreBrownianReal ℱ W P)
    {S : ℝ≥0} (hc : ∀ᵐ ω ∂P, ContinuousOn (W · ω) (Iic S)) (θ : ℝ) (T : ℝ≥0) :
    IsBrownianOn ℱ (fun t ω ↦ W t ω - θ * t) S (P.tilted fun ω ↦ θ * W T ω) ↔ S ≤ T ∨ θ = 0 := by
  constructor
  · intro h
    have h1 : ∫ ω, W S ω ∂P.tilted (fun ω ↦ θ * W T ω) = θ * S := by
      simpa using (gaussianReal_add_const (h.hasLaw_eval le_rfl) (θ * S)).integral_eq.trans
        integral_id_gaussianReal
    have h0 := h1.symm.trans (integral_eval_tilted hW θ T S)
    rw [mul_eq_mul_left_iff, NNReal.coe_inj] at h0
    exact h0.imp_left fun h ↦ min_eq_left_iff.1 h.symm
  · refine fun h ↦ ((hW.sub_mul_min_tilted_mul_eval θ T).isBrownianOn ?_).congr
      (fun t ↦ ((hW.adapted t).sub_const _).stronglyMeasurable) (.of_forall fun ω t ht ↦ ?_)
    · filter_upwards [(tilted_absolutelyContinuous _ _).ae_le hc] with ω hω
      exact hω.sub (by fun_prop)
    · rcases h with h | rfl
      · simp only [min_eq_left ((mem_Iic.1 ht).trans h)]
      · simp

end TauCeti.Examples.GirsanovHorizon
