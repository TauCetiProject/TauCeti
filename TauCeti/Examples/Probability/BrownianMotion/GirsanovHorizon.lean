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
  a Brownian motion under `Q`.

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

/-- If `X - c` has law `N(0, v)`, then `X` has mean `c`. -/
private theorem integral_eq_of_hasLaw_sub {Q : Measure Ω} {X : Ω → ℝ} {c : ℝ} {v : ℝ≥0}
    (h : HasLaw (fun ω ↦ X ω - c) (gaussianReal 0 v) Q) : ∫ ω, X ω ∂Q = c := by
  have := h.isProbabilityMeasure
  have hi : Integrable (fun ω ↦ X ω - c) Q :=
    (h.memLp (memLp_id_gaussianReal' 1 ENNReal.one_ne_top)).integrable le_rfl
  calc ∫ ω, X ω ∂Q = ∫ ω, (X ω - c + c) ∂Q := by simp only [sub_add_cancel]
    _ = c := by
      rw [integral_add hi (integrable_const c), h.integral_eq, integral_id_gaussianReal]
      simp

/-- Under the measure with density `exp (θ W_T - θ² T / 2)` the mean of `W t` is `θ * min t T`. For
`θ = 2` and `T = 3` the mean of `W 3` is `6`. -/
theorem integral_eval_tilted (hW : IsFilteredPreBrownianReal ℱ W P) (θ : ℝ) (T t : ℝ≥0) :
    ∫ ω, W t ω ∂P.tilted (fun ω ↦ θ * W T ω) = θ * (min t T : ℝ≥0) :=
  integral_eq_of_hasLaw_sub ((hW.sub_mul_min_tilted_mul_eval θ T).hasLaw_eval t)

/-- Under the measure with density `exp (θ W_T - θ² T / 2)` the process `W t - θ t` is a Brownian
motion on `[0, S]` if and only if `S ≤ T` or `θ = 0`. -/
theorem isBrownianOn_sub_mul_iff (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (W · ω)) (θ : ℝ) (S T : ℝ≥0) :
    IsBrownianOn ℱ (fun t ω ↦ W t ω - θ * t) S (P.tilted fun ω ↦ θ * W T ω) ↔ S ≤ T ∨ θ = 0 := by
  constructor
  · intro h
    have h0 := (integral_eq_of_hasLaw_sub (h.hasLaw_eval le_rfl)).symm.trans
      (integral_eval_tilted hW θ T S)
    rw [mul_eq_mul_left_iff, NNReal.coe_inj] at h0
    exact h0.imp_left fun h ↦ min_eq_left_iff.1 h.symm
  · refine fun h ↦ ((hW.sub_mul_min_tilted_mul_eval θ T).isBrownianOn ?_).congr
      (fun t ↦ ((hW.adapted t).sub_const _).stronglyMeasurable) (.of_forall fun ω t ht ↦ ?_)
    · filter_upwards [(tilted_absolutelyContinuous _ _).ae_le hc] with ω hω
      fun_prop
    · rcases h with h | rfl
      · simp only [min_eq_left ((mem_Iic.1 ht).trans h)]
      · simp

end TauCeti.Examples.GirsanovHorizon
