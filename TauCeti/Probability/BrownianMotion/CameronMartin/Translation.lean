/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.CameronMartin
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Composing Cameron–Martin translations of Wiener measure

Let the path `h` be a Cameron–Martin shift with velocity `u` on `[0, T]` that is constant after `T`.
Under Wiener measure the law of `ω + h` has the density `D_u ω = exp (∫₀ᵀ u dω - ½ ∫₀ᵀ u²)`, by
`TauCeti.map_add_wienerMeasure_eq_withDensity`. This file computes how the densities of two
translations combine and what the translation by `h` does to Wiener integrals.

Two translations compose to the translation by the sum of the paths. In the density of the sum, the
density of the translation applied first appears at the path translated back by the second one, and
the comparison of the logarithms gives the formula for the Wiener integral.

## Main results

Let `f` and `v` be square integrable on `(0, T]`, and write `D_v ω` for
`exp (∫₀ᵀ v dω - ½ ∫₀ᵀ v²)`, as for `u`.

* `TauCeti.exp_wienerIntegral_add_ae_eq_mul`: the cocycle identity
  `D_(u + v) ω = D_u ω * D_v (ω - h)` for almost every path `ω` under Wiener measure.
* `TauCeti.wienerIntegral_add_right_ae_eq`: for almost every path `ω` under Wiener measure, the
  Wiener integral of `f` along `ω + h` is the one along `ω` plus `∫₀ᵀ u f`.

## References

* D. Revuz, M. Yor, *Continuous Martingales and Brownian Motion*, Chapter VIII.
-/

public section

open MeasureTheory ProbabilityTheory Set
open TauCeti.Probability
open scoped NNReal

namespace TauCeti

variable {T : ℝ≥0} {h : C(ℝ≥0, ℝ)} {u v : ℝ≥0 → ℝ}

/-- **The cocycle identity for the Cameron–Martin densities.** Let the path `h` be a Cameron–Martin
shift with velocity `u` on `[0, T]` that is constant after `T`, let `v` be square integrable on
`(0, T]`, and write `D_u ω` for `exp (∫₀ᵀ u dω - ½ ∫₀ᵀ u²)`. Then
`D_(u + v) ω = D_u ω * D_v (ω - h)` for almost every path `ω` under Wiener measure. For the velocity
`v` of a second shift `k` that is constant after `T`, this computes the density of the translation
by `h + k` from those of the translations by `h` and `k`. -/
theorem exp_wienerIntegral_add_ae_eq_mul (hh : IsCameronMartinShift T h u)
    (hT : ∀ t, T ≤ t → h t = h T) (hv : MemLp v 2 (timeMeasure T)) :
    (fun ω ↦ Real.exp (isPreBrownianReal_eval_wienerMeasure.wienerIntegral T
        ((hh.memLp.add hv).toLp (u + v)) ω - (∫ s, (u s + v s) ^ 2 ∂timeMeasure T) / 2))
      =ᵐ[wienerMeasure] fun ω ↦
        Real.exp (isPreBrownianReal_eval_wienerMeasure.wienerIntegral T (hh.memLp.toLp u) ω -
          (∫ s, u s ^ 2 ∂timeMeasure T) / 2) *
        Real.exp (isPreBrownianReal_eval_wienerMeasure.wienerIntegral T (hv.toLp v) (ω - h) -
          (∫ s, v s ^ 2 ∂timeMeasure T) / 2) := by
  -- The argument is that of `MeasureTheory.Measure.IsQuasiInvariantWith.cocycle`, for the two
  -- translations by `k` and by `h`, where `k` is a path whose velocity is almost everywhere `v`.
  obtain ⟨k, hk, hkT⟩ := exists_continuousMap_isCameronMartinShift
    (Lp.stronglyMeasurable (hv.toLp v)) (Lp.memLp (hv.toLp v))
  have hhk : IsCameronMartinShift T ⇑(h + k) (u + hv.toLp v) := by
    rw [FunLike.coe_add]
    exact hh.add hk
  have hsum := map_add_wienerMeasure_eq_tilted hhk fun t ht ↦ by simp [hT t ht, hkT t ht]
  rw [MemLp.toLp_add hh.memLp hk.memLp, Lp.toLp_coeFn, ← MemLp.toLp_add hh.memLp hv,
    isPreBrownianReal_eval_wienerMeasure.tilted_wienerIntegral_toLp] at hsum
  have hmap := map_add_wienerMeasure_eq_tilted hk hkT
  rw [Lp.toLp_coeFn, isPreBrownianReal_eval_wienerMeasure.tilted_wienerIntegral_toLp] at hmap
  -- Translating by `h + k` is translating by `k` and then by `h`: compare the two densities.
  have hcomp : wienerMeasure.map (· + (h + k)) = (wienerMeasure.map (· + k)).map (· + h) := by
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    simp [Function.comp_def, add_assoc, add_comm k h]
  rw [hsum, hmap, ← MeasurableEquiv.coe_addRight h, MeasurableEquiv.map_withDensity,
    MeasurableEquiv.coe_addRight, map_add_wienerMeasure_eq_withDensity hh hT] at hcomp
  rw [← withDensity_mul₀ (by fun_prop) (by fun_prop),
    withDensity_eq_iff_of_sigmaFinite (by fun_prop) (by fun_prop)] at hcomp
  filter_upwards [hcomp] with ω hω
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul (Real.exp_nonneg _),
    ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)] at hω
  simpa [sub_eq_add_neg] using hω

/-- **The Wiener integral along a translated path.** Let the path `h` be a Cameron–Martin shift with
velocity `u` on `[0, T]` that is constant after `T`, and let `f` be square integrable on `(0, T]`.
For almost every path `ω` under Wiener measure, the Wiener integral of `f` at `ω + h` is the one at
`ω` plus `∫₀ᵀ u f`. -/
theorem wienerIntegral_add_right_ae_eq (hh : IsCameronMartinShift T h u)
    (hT : ∀ t, T ≤ t → h t = h T) (f : Lp ℝ 2 (timeMeasure T)) :
    (fun ω ↦ isPreBrownianReal_eval_wienerMeasure.wienerIntegral T f (ω + h)) =ᵐ[wienerMeasure]
      fun ω ↦ isPreBrownianReal_eval_wienerMeasure.wienerIntegral T f ω +
        ∫ s, u s * f s ∂timeMeasure T := by
  -- Take logarithms in the cocycle identity for `u` and `f`, at `ω + h`.
  have hlog := exp_wienerIntegral_add_ae_eq_mul hh hT (Lp.memLp f)
  rw [MemLp.toLp_add hh.memLp (Lp.memLp f), map_add, Lp.toLp_coeFn,
    hh.memLp.integral_add_sq (Lp.memLp f)] at hlog
  filter_upwards [(quasiMeasurePreserving_add_right_wienerMeasure hh hT).ae hlog,
    (quasiMeasurePreserving_add_right_wienerMeasure hh hT).ae (Lp.coeFn_add
      (isPreBrownianReal_eval_wienerMeasure.wienerIntegral T (hh.memLp.toLp u))
      (isPreBrownianReal_eval_wienerMeasure.wienerIntegral T f))] with ω hω hadd
  rw [hadd, Pi.add_apply, ← Real.exp_add, Real.exp_eq_exp, add_sub_cancel_right] at hω
  linarith

end TauCeti
