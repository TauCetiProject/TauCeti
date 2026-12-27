/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Bridge.Standard
public import TauCeti.Probability.BrownianMotion.Excursion.Marginal
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Topology.UnitInterval.Half

/-!
# Examples: the normalized excursion and the Brownian bridge at a fixed time

Let `e` be a normalized Brownian excursion and `b` a Brownian bridge.

* At time `1 / 2`, `e` has the density `(8 √2 / √π) x² exp (-2x²)` on `(0, ∞)` and the mean
  `√(2 / π)`, while `b` is centred Gaussian of variance `1 / 4`. In particular a normalized
  excursion is not a Brownian bridge.
* At each time `s` of `(0, 1)`, `e(s)` has the law of the Euclidean norm of the values at `s` of
  three independent Brownian bridges.
-/

public section

open MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability unitInterval

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {e : Ω → C(I, ℝ)}
  {P : Measure Ω} {P' : Measure Ω'}

/-- The density of the normalized excursion at time `1 / 2`. -/
example (he : IsNormalizedExcursion e P) :
    P.map (fun ω ↦ e ω half) = (volume.restrict (Ioi 0)).withDensity
      fun x ↦ ENNReal.ofReal (8 * √2 / √π * x ^ 2 * exp (-2 * x ^ 2)) := by
  rw [(he.hasLaw_eval half_mem_Ioo.1 half_mem_Ioo.2).map_eq, chiMeasure_eq_withDensity three_pos,
    ← withDensity_indicator measurableSet_Ioi]
  congr 1 with x
  by_cases hx : 0 < x
  · rw [indicator_of_mem (mem_Ioi.2 hx), chiPDF_eq_ofReal,
      ← excursionDensity_fin_one_eq_chiPDFReal _ hx.le, coe_half, excursionDensity_half]
  · simp [hx, chiPDF_of_nonpos (not_lt.1 hx)]

/-- The mean of the normalized excursion at time `1 / 2` is `√(2 / π)`. -/
example (he : IsNormalizedExcursion e P) : ∫ ω, e ω half ∂P = √(2 / π) := by
  rw [he.integral_eval, show 2 * ((half : ℝ) * (1 - half)) / π = 2 / π / 2 ^ 2 by norm_num; ring,
    sqrt_div' _ (by positivity), sqrt_sq zero_le_two]
  ring

/-- The Brownian bridge at time `1 / 2` is centred Gaussian of variance `1 / 4`. -/
example {b : Ω → C(I, ℝ)} (hb : IsBrownianBridge b P) :
    HasLaw (fun ω ↦ b ω half) (gaussianReal 0 (1 / 4)) P := by
  have hv : unitInterval.toNNReal half * unitInterval.toNNReal (σ half) = 1 / 4 := by
    ext
    norm_num [symm_half]
  exact hv ▸ (hasLaw_eval_standardBrownianBridgeMeasure half).fun_comp hb.hasLaw

/-- A normalized excursion is not a Brownian bridge: at time `1 / 2` it is positive in mean, and the
bridge is centred. -/
example (he : IsNormalizedExcursion e P) : ¬ IsBrownianBridge e P := fun hb ↦ by
  have h := (he.integral_eval half).symm.trans (hb.2.1 half)
  have hpos : 0 < 2 * √(2 * ((half : ℝ) * (1 - half)) / π) := by
    rw [coe_half]
    positivity
  exact hpos.ne' h

/-- At each time `s` of `(0, 1)`, the normalized excursion has the law of the Euclidean norm of the
values at `s` of three independent Brownian bridges. -/
example (he : IsNormalizedExcursion e P) {b : Fin 3 → Ω' → C(I, ℝ)}
    (hb : ∀ i, IsBrownianBridge (b i) P') (hindep : iIndepFun b P') {s : I} (h0 : 0 < s)
    (h1 : s < 1) :
    IdentDistrib (fun ω ↦ e ω s)
      (fun ω ↦ ‖(WithLp.toLp 2 fun i ↦ b i ω s : EuclideanSpace ℝ (Fin 3))‖) P P' := by
  have hv : unitInterval.toNNReal s * unitInterval.toNNReal (σ s) ≠ 0 := by
    simp [← NNReal.coe_ne_zero, h0.ne', sub_ne_zero.2 (coe_lt_one.2 h1).ne']
  have h := (hindep.comp (fun _ x ↦ x s) fun _ ↦
    ContinuousMap.measurable_eval s).hasLaw_norm_gaussianReal hv fun i ↦
      (hasLaw_eval_standardBrownianBridgeMeasure s).fun_comp (hb i).hasLaw
  exact (he.hasLaw_eval h0 h1).identDistrib (by simpa using h)
