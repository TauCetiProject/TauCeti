/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.MeasureTheory.Measure.BoundedFn.Basic
public import TauCeti.Probability.RandomField.CanonicalDist

import TauCeti.MeasureTheory.Measure.BoundedFn.Tight
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Intrinsic semimetrics and sample-path continuity for tight Gaussian laws on `ℓ^∞(T)`

For a tight Borel law `L` on `ℓ^∞(T)` whose increments `z ↦ z s - z t` are Gaussian, the canonical
`L²(L)` increment distance `ρ = TauCeti.canonicalDist (fun t z ↦ z t) L` (equal to the standard
deviation of the increments in the centred case) is a semimetric via
`TauCeti.canonicalDist_triangle_of_memLp`. Moreover, `(T, ρ)` is totally bounded and `L` is
concentrated on `UC(T, ρ)` (van der Vaart, Lemma 18.15).

## Main results

* `TauCeti.BoundedFn.totallyBounded_of_isTightMeasureSet_of_gaussian`: for a tight Borel law `L` on
  `ℓ^∞(T)` with Gaussian increments, `(T, ρ)` is totally bounded for
  `ρ = TauCeti.canonicalDist (fun t z ↦ z t) L`.
*
  `TauCeti.BoundedFn.measure_uniformContinuousSubmodule_compl_eq_zero_of_isTightMeasureSet_of_gaussian`:
  for a tight Borel law `L` on `ℓ^∞(T)` with Gaussian increments, `L (UC(T, ρ))ᶜ = 0` for
  `ρ = TauCeti.canonicalDist (fun t z ↦ z t) L`.

## References

* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, §18.2,
  Lemma 18.15, pp. 262–263.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace TauCeti.BoundedFn

variable {T : Type*}

private theorem measurable_sub_eval (s t : T) : Measurable (fun z : BoundedFn T ↦ z s - z t) :=
  ((measurable_pi_apply s).comp measurable_coeFn).sub
    ((measurable_pi_apply t).comp measurable_coeFn)

/-- Uniform lower tail at scale `canonicalDist (fun t z ↦ z t) L` for Gaussian increments. -/
private theorem exists_pos_le_measure_of_gaussian {L : Measure (BoundedFn T)}
    (hG : ∀ s t : T,
      ∃ (m : ℝ) (v : ℝ≥0), L.map (fun z : BoundedFn T ↦ z s - z t) = gaussianReal m v) :
    ∃ c > 0, ∀ s t,
      c ≤ L {z | canonicalDist (fun t (z : BoundedFn T) ↦ z t) L s t ≤ |z s - z t|} := by
  refine ⟨gaussianReal 0 1 (Ici 1), TauCeti.Probability.gaussianReal_Ici_pos 0 one_ne_zero 1,
    fun s t ↦ ?_⟩
  obtain ⟨m, v, hv⟩ := hG s t
  have hlaw : HasLaw (fun z : BoundedFn T ↦ z s - z t) (gaussianReal m v) L :=
    ⟨(measurable_sub_eval s t).aemeasurable, hv⟩
  have hsq : ∫ z, (z s - z t) ^ 2 ∂L = (v : ℝ) + m ^ 2 := by
    simpa using hlaw.integral_sq_gaussianReal
  rw [canonicalDist_def, hsq]
  let b : ℝ := if 0 ≤ m then √(v : ℝ) else -√(v : ℝ)
  have hb_sq : b ^ 2 = v := by
    dsimp only [b]; split_ifs <;> simp [Real.sq_sqrt v.coe_nonneg]
  have hmb : 0 ≤ m * b := by
    dsimp only [b]
    split_ifs with hm
    · exact mul_nonneg hm (Real.sqrt_nonneg _)
    · exact mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge hm) (neg_nonpos.2 (Real.sqrt_nonneg _))
  have hset : MeasurableSet {x : ℝ | √((v : ℝ) + m ^ 2) ≤ |x|} :=
    (isClosed_le continuous_const continuous_abs).measurableSet
  have hscale : HasLaw (fun x : ℝ ↦ m + b * x) (gaussianReal m v) (gaussianReal 0 1) :=
    ⟨by fun_prop, by
      rw [TauCeti.Probability.gaussianReal_map_const_add_const_mul, mul_zero, add_zero, mul_one]
      exact congrArg (gaussianReal m) (NNReal.eq hb_sq)⟩
  rw [hlaw.measure_eq hset, ← hscale.measure_eq hset]
  refine measure_mono fun x hx ↦ Real.sqrt_le_iff.2 ⟨abs_nonneg _, ?_⟩
  rw [mem_Ici] at hx
  have hx2 : 1 ≤ x ^ 2 := by nlinarith
  nlinarith [sq_abs (m + b * x), hb_sq, mul_nonneg hmb (zero_le_one.trans hx),
    mul_le_mul_of_nonneg_left hx2 (sq_nonneg b)]

/-- **Total boundedness of the intrinsic semimetric for a tight Gaussian law on `ℓ^∞(T)`**
(van der Vaart, Lemma 18.15). If `L` is a tight Borel law on `ℓ^∞(T)` whose increments
`z ↦ z s - z t` are Gaussian, then `T` is totally bounded for the canonical `L²(L)` increment
semimetric `ρ = TauCeti.canonicalDist (fun t z ↦ z t) L` (equal to the standard-deviation
semimetric when the increments are centred). -/
theorem totallyBounded_of_isTightMeasureSet_of_gaussian {L : Measure (BoundedFn T)}
    (hL : IsTightMeasureSet {L})
    (hG : ∀ s t : T,
      ∃ (m : ℝ) (v : ℝ≥0), L.map (fun z : BoundedFn T ↦ z s - z t) = gaussianReal m v) :
    ∀ δ > 0, ∃ S : Finset T, ∀ t, ∃ s ∈ S,
      canonicalDist (fun t (z : BoundedFn T) ↦ z t) L s t < δ :=
  let ⟨c, hc, hle⟩ := exists_pos_le_measure_of_gaussian hG
  totallyBounded_of_isTightMeasureSet_of_le_measure hL ⟨c, hc, fun s t _ ↦ hle s t⟩

/-- **Sample-path continuity for a tight Gaussian law on `ℓ^∞(T)`** (van der Vaart,
Lemma 18.15). If `L` is a tight Borel law on `ℓ^∞(T)` whose increments `z ↦ z s - z t` are
Gaussian, then `L` is concentrated on `UC(T, ρ)` for the canonical `L²(L)` increment semimetric
`ρ = TauCeti.canonicalDist (fun t z ↦ z t) L` (equal to the standard-deviation semimetric when
the increments are centred). -/
theorem measure_uniformContinuousSubmodule_compl_eq_zero_of_isTightMeasureSet_of_gaussian
    {L : Measure (BoundedFn T)} (hL : IsTightMeasureSet {L})
    (hG : ∀ s t : T,
      ∃ (m : ℝ) (v : ℝ≥0), L.map (fun z : BoundedFn T ↦ z s - z t) = gaussianReal m v) :
    L (uniformContinuousSubmodule (canonicalDist (fun t (z : BoundedFn T) ↦ z t) L) :
      Set (BoundedFn T))ᶜ = 0 :=
  measure_uniformContinuousSubmodule_compl_eq_zero_of_isTightMeasureSet_of_memLp hL fun s t ↦
    let ⟨_, _, hst⟩ := hG s t
    (HasLaw.mk (measurable_sub_eval s t).aemeasurable hst).memLp
      (memLp_id_gaussianReal' 2 (by simp))

end TauCeti.BoundedFn
