/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.GeneralizedExtremeValue.Basic
public import TauCeti.Probability.Distributions.Stable.Basic
public import TauCeti.Probability.Distributions.Stable.Tails
public import TauCeti.Probability.InfinitelyDivisible.Exponent
public import TauCeti.Probability.LevyProcesses.Basic
public import TauCeti.Probability.Process.SkorokhodSpace.MaxJump
import TauCeti.Probability.Distributions.GeneralizedGamma.Relations
import TauCeti.Probability.Distributions.Stable.LevyMeasure.Triplet
import TauCeti.Probability.HasLaw
import TauCeti.Probability.LevyProcesses.Jump.Poisson
import TauCeti.Probability.Process.SkorokhodSpace.Extrema
import TauCeti.Probability.Process.SkorokhodSpace.Measurable

/-!
# The largest jump of a Lévy process

Let the random càdlàg path `Y` be a Lévy process, and let `ν` be the Lévy measure of the law of
`Y 1`. The largest absolute jump of `Y` on `[0, t]` is at most `r ≥ 0` exactly when no jump up to
time `t` lies in `{x | r < |x|}`. The jumps form a Poisson random measure of intensity `ds ⊗ ν`, so
this has probability `exp (-t ν {x | r < |x|})`.

If `Y 1` has the stable law `S₀(α, β, s, m)`, then `ν {x | r < |x|} = 2 C (s / r) ^ α` for `r > 0`,
with `C = TauCeti.Probability.stableTailConstant α`. So for `α < 2`, `s > 0` and `t > 0` the largest
jump has the Fréchet law with shape `α` and scale `σ = (2 C t) ^ (1 / α) s`, whose cdf is
`exp (-(r / σ) ^ (-α))` for `r > 0`. This is the generalized extreme value law with location `σ`,
scale `σ / α` and shape `1 / α`. For `α = 2` or `s = 0` the constant `C` or the scale `s` vanishes,
and the largest jump is almost surely `0`.

## Main results

* `TauCeti.IsLevyProcessInLaw.measure_maxJump_le`,
  `TauCeti.IsLevyProcessInLaw.measureReal_maxJump_le`: the distribution function of the largest jump
  of a Lévy process, for `r ≥ 0` and `r > 0`.
* `TauCeti.IsLevyProcessInLaw.ae_maxJump_ne`: the law of the largest jump has no atom at `r ≠ 0` if
  `ν {x | |x| = r} = 0`.
* `TauCeti.IsLevyProcessInLaw.measureReal_maxJump_le_of_stableMeasure`,
  `TauCeti.IsLevyProcessInLaw.hasLaw_maxJump_of_stableMeasure`: the distribution function and the
  law of the largest jump of a stable process.

## References

* K. Sato, *Lévy Processes and Infinitely Divisible Distributions*, Cambridge Studies in
  Advanced Mathematics 68, Cambridge University Press, 1999, Theorem 19.2, for the Poisson random
  measure of the jumps.
-/

public section

open MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal

namespace TauCeti.IsLevyProcessInLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {Y : Ω → Cadlag ℝ} {T : LevyTriplet}
  {r α β m : ℝ} {s t : ℝ≥0}

/-- **The largest jump of a Lévy process.** Let the random càdlàg path `Y` be a Lévy process, and
let `ν` be the Lévy measure of the law of `Y 1`. For `r ≥ 0`, the largest absolute jump of `Y` on
`[0, t]` is at most `r` with probability `exp (-t ν {x | r < |x|})`. For `r = 0` this is the
probability that `Y` has no jump up to time `t`, which is `0` if `ν` is infinite and `t > 0`. -/
theorem measure_maxJump_le (hY : IsLevyProcessInLaw (fun t ω ↦ Y ω t) P)
    (hT : HasLevyTriplet (P.map fun ω ↦ Y ω 1) T) (t : ℝ≥0) (hr : 0 ≤ r) :
    P {ω | (Y ω).maxJump t ≤ r} = ENNReal.expNeg (t * T.levyMeasure {x | r < |x|}) := by
  have hL : IsLevyProcess (fun t ω ↦ Y ω t) P := ⟨hY, .of_forall fun ω ↦ (Y ω).isCadlag⟩
  rw [← hL.measure_forall_sub_leftLim_notMem hT (by measurability) (by simpa using hr) t]
  simp [Cadlag.maxJump_le_iff, Cadlag.jumpSize_eq_dist, Real.dist_eq, abs_sub_comm]

/-- **The largest jump of a Lévy process**, for real-valued measures. Let the random càdlàg path `Y`
be a Lévy process, and let `ν` be the Lévy measure of the law of `Y 1`. For `r > 0`, the largest
absolute jump of `Y` on `[0, t]` is at most `r` with probability `exp (-t ν {x | r < |x|})`. -/
theorem measureReal_maxJump_le (hY : IsLevyProcessInLaw (fun t ω ↦ Y ω t) P)
    (hT : HasLevyTriplet (P.map fun ω ↦ Y ω 1) T) (t : ℝ≥0) (hr : 0 < r) :
    P.real {ω | (Y ω).maxJump t ≤ r} = Real.exp (-(t * T.levyMeasure.real {x | r < |x|})) := by
  have hfin : t * T.levyMeasure {x | r < |x|} ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (T.measure_abs_gt_lt_top hr).ne
  rw [measureReal_def, hY.measure_maxJump_le hT t hr.le, ENNReal.coe_toReal,
    ENNReal.coe_expNeg_eq_exp_neg_toReal hfin, ENNReal.toReal_mul, ENNReal.coe_toReal,
    measureReal_def]

/-- Let the random càdlàg path `Y` be a Lévy process. If the Lévy measure of the law of `Y 1` does
not charge `{x | |x| = r}`, with `r ≠ 0`, then the largest absolute jump of `Y` on `[0, t]` is
almost surely not `r`. -/
theorem ae_maxJump_ne (hY : IsLevyProcessInLaw (fun t ω ↦ Y ω t) P)
    (hT : HasLevyTriplet (P.map fun ω ↦ Y ω 1) T) (t : ℝ≥0) (hr : r ≠ 0)
    (h : T.levyMeasure {x | |x| = r} = 0) : ∀ᵐ ω ∂P, (Y ω).maxJump t ≠ r := by
  have hL : IsLevyProcess (fun t ω ↦ Y ω t) P := ⟨hY, .of_forall fun ω ↦ (Y ω).isCadlag⟩
  filter_upwards [(hL.ae_forall_sub_leftLim_notMem_iff hT
    (by measurability) (by simpa using hr.symm)).2 h] with ω hω heq
  obtain ⟨u, -, hu⟩ := (Y ω).exists_jumpSize_eq_maxJump t
  rw [Cadlag.jumpSize_eq_dist, heq, dist_comm, Real.dist_eq] at hu
  exact hω u hu

/-- **The largest jump of a stable process.** Let the random càdlàg path `Y` be a Lévy process such
that `Y 1` has the stable law `S₀(α, β, s, m)`. For `r > 0`, the largest absolute jump of `Y` on
`[0, t]` is at most `r` with probability `exp (-2 C t (s / r) ^ α)`, where
`C = stableTailConstant α`. For `α = 2` or `s = 0` this probability is `1`. -/
theorem measureReal_maxJump_le_of_stableMeasure (hY : IsLevyProcessInLaw (fun t ω ↦ Y ω t) P)
    (hY1 : P.map (fun ω ↦ Y ω 1) = stableMeasure α β s m) (t : ℝ≥0) (hr : 0 < r) :
    P.real {ω | (Y ω).maxJump t ≤ r} =
      Real.exp (-(2 * stableTailConstant α * t * (s / r) ^ α)) := by
  obtain ⟨T, hT⟩ := hY.exists_hasLevyTriplet
  rw [hY.measureReal_maxJump_le hT t hr,
    HasLevyTriplet.measureReal_levyMeasure_abs_gt_of_stableMeasure (hY1 ▸ hT) hr]
  ring_nf

/-- **The largest jump of a stable process has a Fréchet law.** Let the random càdlàg path `Y` be a
Lévy process such that `Y 1` has the stable law `S₀(α, β, s, m)` with `α < 2` and `s > 0`, and let
`t > 0`. Then the largest absolute jump of `Y` on `[0, t]` has the Fréchet law with shape `α` and
scale `σ = (2 C t) ^ (1 / α) s`, where `C = stableTailConstant α`. This is the generalized extreme
value law with location `σ`, scale `σ / α` and shape `1 / α`. -/
theorem hasLaw_maxJump_of_stableMeasure (hY : IsLevyProcessInLaw (fun t ω ↦ Y ω t) P)
    (hY1 : P.map (fun ω ↦ Y ω 1) = stableMeasure α β s m) (hα : α < 2) (hs : 0 < s) (ht : 0 < t) :
    HasLaw (fun ω ↦ (Y ω).maxJump t)
      (generalizedExtremeValueMeasure ((2 * stableTailConstant α * t) ^ α⁻¹ * s)
        ((2 * stableTailConstant α * t) ^ α⁻¹ * s / α) α⁻¹) P := by
  have := hY.isProbabilityMeasure
  obtain ⟨T, hT⟩ := hY.exists_hasLevyTriplet
  have hα' : α ∈ Ioo 0 2 :=
    ⟨(isProbabilityMeasure_stableMeasure_iff.1 (hY1 ▸ hT.isProbabilityMeasure)).1.1, hα⟩
  have hC := stableTailConstant_pos hα'
  have hα0 := hα'.1
  set σ : ℝ := (2 * stableTailConstant α * t) ^ α⁻¹ * s
  have hσ : 0 < σ := by positivity
  have := isProbabilityMeasure_generalizedExtremeValueMeasure (div_pos hσ hα0) σ α⁻¹
  have hm : Measurable fun ω ↦ (Y ω).maxJump t :=
    (Cadlag.measurable_maxJump t).comp (Cadlag.measurable_iff_eval.2 hY.measurable)
  have := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 ‹IsProbabilityMeasure P›
  refine ⟨hm.aemeasurable, Measure.eq_of_cdf _ _ (StieltjesFunction.ext fun x ↦ ?_)⟩
  -- The two cdfs agree on `(0, ∞)`, hence at `0` by right-continuity. There they are `0`, and so
  -- they are `0` on `(-∞, 0)`.
  have hpos (r : ℝ) (hr : 0 < r) : cdf (P.map fun ω ↦ (Y ω).maxJump t) r =
      cdf (generalizedExtremeValueMeasure σ (σ / α) α⁻¹) r := by
    have hexp : (r / σ) ^ (-α) = 2 * stableTailConstant α * t * (s / r) ^ α := by
      rw [Real.rpow_neg_eq_inv_rpow, inv_div, mul_div_assoc,
        Real.mul_rpow (by positivity) (by positivity), Real.rpow_inv_rpow (by positivity) hα0.ne']
    rw [cdf_generalizedExtremeValueMeasure_frechet hα0 hσ, ite_eq_right hr.not_ge, hexp,
      ← HasLaw.measureReal_le_eq_cdf ⟨hm.aemeasurable, rfl⟩,
      hY.measureReal_maxJump_le_of_stableMeasure hY1 t hr]
  have h0 : cdf (P.map fun ω ↦ (Y ω).maxJump t) 0 = 0 := by
    rw [← StieltjesFunction.iInf_Ioi_eq, iInf_congr fun r : Ioi (0 : ℝ) ↦ hpos r r.property,
      StieltjesFunction.iInf_Ioi_eq, cdf_generalizedExtremeValueMeasure_frechet hα0 hσ,
      ite_eq_left le_rfl]
  rcases le_or_gt x 0 with hx | hx
  · rw [cdf_generalizedExtremeValueMeasure_frechet hα0 hσ, ite_eq_left hx]
    exact ((monotone_cdf _ hx).trans_eq h0).antisymm (cdf_nonneg _ _)
  · exact hpos x hx

end TauCeti.IsLevyProcessInLaw
