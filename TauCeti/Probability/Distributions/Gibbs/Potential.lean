/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Strong.InnerProductSpace
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Tilted

import TauCeti.MeasureTheory.Integral.Exp.StrongConvex

/-!
# The Gibbs law of a potential

For a potential `V : E → ℝ` on a measure space `E`, the Gibbs law `TauCeti.gibbsMeasure V` is the
probability measure with density `exp (-V) / Z` against the reference measure `volume`, where
`Z = ∫ exp (-V)`: it is Mathlib's exponential tilt `volume.tilted (-V)`
(`TauCeti.gibbsMeasure_def`). It is a probability measure when `volume` is nonzero and
`exp (-V)` is `volume`-integrable (`TauCeti.isProbabilityMeasure_gibbsMeasure`), the zero measure
when `exp (-V)` is not integrable (`TauCeti.gibbsMeasure_of_not_integrable`), and it is absolutely
continuous with respect to `volume` (`TauCeti.gibbsMeasure_absolutelyContinuous`). Measures of
sets, integrals, integrability and the Radon-Nikodym derivative against the Gibbs law are given by
the density `exp (-V) / Z` (`TauCeti.gibbsMeasure_apply`, `TauCeti.integral_gibbsMeasure`,
`TauCeti.integrable_gibbsMeasure_iff`, `TauCeti.rnDeriv_gibbsMeasure`).

On a finite-dimensional real inner product space with an additive Haar measure as `volume`, the
Gibbs law of an `m`-strongly convex potential with `m > 0`, a strongly log-concave law, is a
probability measure (`StrongConvexOn.isProbabilityMeasure_gibbsMeasure`). It has Gaussian moments:
`exp (c ‖x‖ ^ 2)` is integrable for every `c < m / 2`
(`StrongConvexOn.integrable_exp_mul_sq_norm_gibbsMeasure`), and hence so is every power `‖x‖ ^ n`
(`StrongConvexOn.integrable_norm_pow_gibbsMeasure`).

## References

* N. Gozlan and C. Léonard, *Transport inequalities. A survey*, Markov Processes and Related
  Fields 16 (2010), 635–736, Section 7.
-/

public section

open MeasureTheory Set

open scoped Nat

namespace TauCeti

section MeasureSpace

variable {E : Type*} [MeasureSpace E] {V : E → ℝ}

/-- The Gibbs law of a potential `V`, with density `exp (-V) / ∫ exp (-V)` against `volume`:
Mathlib's exponential tilt `volume.tilted (-V)`. It is a probability measure when `volume` is
nonzero and `exp (-V)` is `volume`-integrable, and the zero measure when `exp (-V)` is not
integrable. -/
noncomputable def gibbsMeasure (V : E → ℝ) : Measure E :=
  (volume : Measure E).tilted fun x ↦ -V x

/-- The Gibbs law of `V` is the exponential tilt of `volume` by `-V`. -/
theorem gibbsMeasure_def (V : E → ℝ) :
    gibbsMeasure V = (volume : Measure E).tilted fun x ↦ -V x := (rfl)

/-- The Gibbs law of a potential whose `exp (-V)` is not integrable is the zero measure. -/
@[simp]
theorem gibbsMeasure_of_not_integrable (hV : ¬Integrable fun x ↦ Real.exp (-V x)) :
    gibbsMeasure V = 0 :=
  tilted_of_not_integrable hV

/-- When `volume` is nonzero, the Gibbs law of a potential `V` with `volume`-integrable
`exp (-V)` is a probability measure. -/
theorem isProbabilityMeasure_gibbsMeasure [NeZero (volume : Measure E)]
    (hV : Integrable fun x ↦ Real.exp (-V x)) : IsProbabilityMeasure (gibbsMeasure V) :=
  isProbabilityMeasure_tilted hV

/-- A Gibbs law is either the zero measure or a probability measure. -/
instance : IsZeroOrProbabilityMeasure (gibbsMeasure V) := by
  rw [gibbsMeasure_def]
  infer_instance

/-- A Gibbs law is absolutely continuous with respect to the reference measure `volume`. -/
theorem gibbsMeasure_absolutelyContinuous (V : E → ℝ) : gibbsMeasure V ≪ volume :=
  tilted_absolutelyContinuous _ _

/-- The Gibbs law of a set `s` is the integral over `s` of the density `exp (-V) / ∫ exp (-V)`. -/
theorem gibbsMeasure_apply [SFinite (volume : Measure E)] (V : E → ℝ) (s : Set E) :
    gibbsMeasure V s =
      ∫⁻ x in s, ENNReal.ofReal (Real.exp (-V x) / ∫ y, Real.exp (-V y)) :=
  tilted_apply _ _ _

/-- The Radon-Nikodym derivative of the Gibbs law of an a.e.-measurable potential `V` with respect
to `volume` is the density `exp (-V) / ∫ exp (-V)`. -/
theorem rnDeriv_gibbsMeasure [SigmaFinite (volume : Measure E)] (hV : AEMeasurable V) :
    (gibbsMeasure V).rnDeriv volume =ᵐ[volume]
      fun x ↦ ENNReal.ofReal (Real.exp (-V x) / ∫ y, Real.exp (-V y)) :=
  rnDeriv_tilted_left_self hV.neg

section integral

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Integrating against the Gibbs law of `V` is integrating against `volume` with the density
`exp (-V) / ∫ exp (-V)`. -/
theorem integral_gibbsMeasure (V : E → ℝ) (g : E → F) :
    ∫ x, g x ∂gibbsMeasure V = ∫ x, (Real.exp (-V x) / ∫ y, Real.exp (-V y)) • g x :=
  integral_tilted _ _

/-- When `exp (-V)` is integrable, a function is integrable against the Gibbs law of `V` if and
only if its product with `exp (-V)` is integrable against `volume`. -/
theorem integrable_gibbsMeasure_iff (hV : Integrable fun x ↦ Real.exp (-V x)) {g : E → F} :
    Integrable g (gibbsMeasure V) ↔ Integrable fun x ↦ Real.exp (-V x) • g x :=
  integrable_tilted_iff hV g

end integral

end MeasureSpace

end TauCeti

open TauCeti

namespace StrongConvexOn

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] {V : E → ℝ} {m c : ℝ}

/-- The Gibbs law of an `m`-strongly convex potential with `m > 0` on a finite-dimensional real
inner product space is a probability measure. -/
theorem isProbabilityMeasure_gibbsMeasure (hV : StrongConvexOn univ m V) (hm : 0 < m) :
    IsProbabilityMeasure (gibbsMeasure V) :=
  TauCeti.isProbabilityMeasure_gibbsMeasure (hV.integrable_exp_neg hm volume)

/-- The Gibbs law of an `m`-strongly convex potential on a finite-dimensional real inner product
space integrates `exp (c ‖x‖ ^ 2)` for every `c < m / 2`. -/
theorem integrable_exp_mul_sq_norm_gibbsMeasure (hV : StrongConvexOn univ m V) (hc : c < m / 2) :
    Integrable (fun x ↦ Real.exp (c * ‖x‖ ^ 2)) (gibbsMeasure V) := by
  by_cases hZ : Integrable fun x ↦ Real.exp (-V x)
  · rw [integrable_gibbsMeasure_iff hZ]
    refine (hV.integrable_exp_mul_sq_norm_sub hc volume).congr (.of_forall fun x ↦ ?_)
    simp only [smul_eq_mul, ← Real.exp_add, neg_add_eq_sub]
  · rw [gibbsMeasure_of_not_integrable hZ]
    exact integrable_zero_measure

/-- The Gibbs law of an `m`-strongly convex potential with `m > 0` on a finite-dimensional real
inner product space has moments of every order: it integrates `‖x‖ ^ n` for every `n`. -/
theorem integrable_norm_pow_gibbsMeasure (hV : StrongConvexOn univ m V) (hm : 0 < m) (n : ℕ) :
    Integrable (fun x ↦ ‖x‖ ^ n) (gibbsMeasure V) := by
  have hc : 0 < m / 4 := by positivity
  refine ((hV.integrable_exp_mul_sq_norm_gibbsMeasure (c := m / 4) (by linarith)).const_mul
    (n ! * Real.exp ((m / 4)⁻¹ * (1 / 2) ^ 2))).mono'
    (by fun_prop : Continuous fun x : E ↦ ‖x‖ ^ n).aestronglyMeasurable (.of_forall fun x ↦ ?_)
  -- `‖x‖ ^ n ≤ n! exp ‖x‖` and `‖x‖ ≤ (m / 4) ‖x‖ ^ 2 + (m / 4)⁻¹ / 4`.
  have hpow : ‖x‖ ^ n ≤ n ! * Real.exp ‖x‖ := by
    have := Real.pow_div_factorial_le_exp _ (norm_nonneg x) n
    rwa [div_le_iff₀' (by positivity)] at this
  have hamgm := two_mul_le_add_mul_sq (a := ‖x‖) (b := 1 / 2) hc
  rw [norm_pow, norm_norm, mul_assoc, ← Real.exp_add]
  refine hpow.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity))
  linarith

end StrongConvexOn
