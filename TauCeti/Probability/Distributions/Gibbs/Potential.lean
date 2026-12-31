/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Convex.Strong.InnerProductSpace
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Tilted

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Convex.Strong
import TauCeti.Analysis.SpecialFunctions.Gaussian.Basic
import TauCeti.MeasureTheory.Function.PolynomialMemLp
import TauCeti.MeasureTheory.Integral.Exp.StrongConvex
import TauCeti.MeasureTheory.Measure.Tilted

/-!
# The Gibbs law of a potential

For a potential `V : E → ℝ` on a measure space `E`, the Gibbs law `TauCeti.gibbsMeasure V` is the
probability measure with density `exp (-V) / Z` against the reference measure `volume`, where
`Z = ∫ exp (-V)`: it is Mathlib's exponential tilt `volume.tilted (-V)`
(`TauCeti.gibbsMeasure_def`). It is a probability measure when `volume` is nonzero and
`exp (-V)` is `volume`-integrable (`TauCeti.isProbabilityMeasure_gibbsMeasure`), the zero measure
when `exp (-V)` is not integrable (`TauCeti.gibbsMeasure_of_not_integrable`), so it is nonzero
exactly in the first case (`TauCeti.gibbsMeasure_ne_zero_iff`), and it is absolutely
continuous with respect to `volume` (`TauCeti.gibbsMeasure_absolutelyContinuous`). Measures of
sets, integrals, integrability and the Radon-Nikodym derivative against the Gibbs law are given by
the density `exp (-V) / Z` (`TauCeti.gibbsMeasure_apply`, `TauCeti.integral_gibbsMeasure`,
`TauCeti.integrable_gibbsMeasure_iff`, `TauCeti.rnDeriv_gibbsMeasure`). On a normed space, the
density has derivative `-(exp (-V) / Z) • DV` wherever `V` is differentiable
(`TauCeti.hasFDerivAt_gibbsDensity`).

On a finite-dimensional real inner product space with an additive Haar measure as `volume`, the
Gibbs law of an `m`-strongly convex potential with `m > 0`, a strongly log-concave law, is a
probability measure (`StrongConvexOn.isProbabilityMeasure_gibbsMeasure`). It has Gaussian moments:
`exp (c ‖x‖ ^ 2)` is integrable for every `c < m / 2`
(`StrongConvexOn.integrable_exp_mul_sq_norm_gibbsMeasure`), as are polynomial-times-Gaussian
weights `(1 + ‖x‖) ^ n * exp (c ‖x‖ ^ 2)`
(`StrongConvexOn.integrable_one_add_norm_pow_mul_exp_mul_sq_norm_gibbsMeasure`), and hence every
power `‖x‖ ^ n` (`StrongConvexOn.integrable_norm_pow_gibbsMeasure`): the identity lies in every
`Lᵖ` with `p < ∞` (`StrongConvexOn.memLp_id_gibbsMeasure`). For the quadratic potential
`κ / 2 * ‖x‖ ^ 2` this holds for every real `κ`
(`TauCeti.memLp_id_gibbsMeasure_div_two_mul_norm_sq`), since for `κ ≤ 0` the Gibbs law of a
nontrivial space is the zero measure.

## References

* N. Gozlan and C. Léonard, *Transport inequalities. A survey*, Markov Processes and Related
  Fields 16 (2010), 635–736, Section 7.
-/

public section

open MeasureTheory Set
open scoped ENNReal Nat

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

/-- A Gibbs law is nonzero exactly when the reference measure `volume` is nonzero and `exp (-V)` is
`volume`-integrable. -/
theorem gibbsMeasure_ne_zero_iff :
    gibbsMeasure V ≠ 0 ↔ (volume : Measure E) ≠ 0 ∧ Integrable fun x ↦ Real.exp (-V x) := by
  rw [gibbsMeasure_def, Measure.tilted_ne_zero_iff]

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

section Deriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E] {V : E → ℝ}

/-- The density `exp (-V) / ∫ exp (-V)` of the Gibbs law of `V` (`TauCeti.integral_gibbsMeasure`)
has derivative `-(exp (-V x) / ∫ exp (-V)) • DV(x)` at every point `x` where `V` is
differentiable. -/
theorem hasFDerivAt_gibbsDensity {x : E} (hV : DifferentiableAt ℝ V x) :
    HasFDerivAt (fun y ↦ Real.exp (-V y) / ∫ z, Real.exp (-V z))
      (-(Real.exp (-V x) / ∫ z, Real.exp (-V z)) • fderiv ℝ V x) x := by
  refine (hV.hasFDerivAt.neg.exp.mul_const (∫ z, Real.exp (-V z))⁻¹).congr_fderiv ?_
  ext h
  simp only [Pi.neg_apply, smul_neg, neg_apply, smul_apply, smul_eq_mul, div_eq_mul_inv, neg_smul,
    neg_inj]
  ring

end Deriv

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

/-- The Gibbs law of an `m`-strongly convex potential on a finite-dimensional real inner product
space integrates `(1 + ‖x‖) ^ n * exp (c ‖x‖ ^ 2)` for every `n : ℕ` and `c < m / 2`. -/
theorem integrable_one_add_norm_pow_mul_exp_mul_sq_norm_gibbsMeasure (hV : StrongConvexOn univ m V)
    (hc : c < m / 2) (n : ℕ) :
    Integrable (fun x ↦ (1 + ‖x‖) ^ n * Real.exp (c * ‖x‖ ^ 2)) (gibbsMeasure V) := by
  let c' : ℝ := (c + m / 2) / 2
  have hc' : c' < m / 2 := by dsimp [c']; linarith
  have hδ : 0 < c' - c := by dsimp [c']; linarith
  let M : ℝ := n ! / ((c' - c) / 2) ^ n * Real.exp (c' - c)
  refine ((hV.integrable_exp_mul_sq_norm_gibbsMeasure hc').const_mul M).mono'
    (by fun_prop) (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hexp : Real.exp (c * ‖x‖ ^ 2) =
      Real.exp (-(c' - c) * ‖x‖ ^ 2) * Real.exp (c' * ‖x‖ ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  calc (1 + ‖x‖) ^ n * Real.exp (c * ‖x‖ ^ 2)
      = ((1 + ‖x‖) ^ n * Real.exp (-(c' - c) * ‖x‖ ^ 2)) * Real.exp (c' * ‖x‖ ^ 2) := by
        rw [hexp]; ring
    _ ≤ M * Real.exp (c' * ‖x‖ ^ 2) :=
        mul_le_mul_of_nonneg_right (one_add_pow_mul_exp_neg_mul_sq_le hδ n) (Real.exp_pos _).le

/-- The Gibbs law of an `m`-strongly convex potential with `m > 0` on a finite-dimensional real
inner product space has moments of every order: it integrates `‖x‖ ^ n` for every `n`. -/
theorem integrable_norm_pow_gibbsMeasure (hV : StrongConvexOn univ m V) (hm : 0 < m) (n : ℕ) :
    Integrable (fun x ↦ ‖x‖ ^ n) (gibbsMeasure V) := by
  refine (hV.integrable_one_add_norm_pow_mul_exp_mul_sq_norm_gibbsMeasure (c := 0)
    (by positivity) n).mono' (by fun_prop) (.of_forall fun x ↦ ?_)
  simp only [zero_mul, Real.exp_zero, mul_one, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg (norm_nonneg x) n)]
  exact pow_le_pow_left₀ (norm_nonneg x) (le_add_of_nonneg_left zero_le_one) n

/-- The Gibbs law of an `m`-strongly convex potential with `m > 0` on a finite-dimensional real
inner product space has finite moments of every order `p < ∞`. -/
theorem memLp_id_gibbsMeasure (hV : StrongConvexOn univ m V) (hm : 0 < m) {p : ℝ≥0∞}
    (hp : p ≠ ∞) : MemLp id p (gibbsMeasure V) := by
  refine (memLp_norm_iff aestronglyMeasurable_id).1 ?_
  simpa using memLp_pow_of_forall_integrable_pow (g := fun x : E ↦ ‖x‖) (fun x _ _ ↦ norm_pow x _)
    hp (hV.integrable_norm_pow_gibbsMeasure hm) 1

end StrongConvexOn

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- The Gibbs law of the quadratic potential `κ / 2 * ‖x‖ ^ 2` has finite moments of every order
`p < ∞`, for every real `κ`. For `κ ≤ 0` the weight `exp (-κ / 2 * ‖x‖ ^ 2)` is not integrable on a
nontrivial space, and the Gibbs law is the zero measure. -/
theorem memLp_id_gibbsMeasure_div_two_mul_norm_sq (κ : ℝ) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp id p (gibbsMeasure fun x : E ↦ κ / 2 * ‖x‖ ^ 2) := by
  rcases lt_or_ge 0 κ with hκ | hκ
  · exact (convex_univ.strongConvexOn_div_two_mul_norm_sq κ).memLp_id_gibbsMeasure hκ hp
  rcases subsingleton_or_nontrivial E with hE | hE
  · rw [show (id : E → E) = 0 from Subsingleton.elim _ _]
    exact MemLp.zero
  · have := NormedSpace.noncompactSpace ℝ E
    rw [gibbsMeasure_of_not_integrable fun h ↦ ?_]
    · exact memLp_measure_zero
    have h1 : Integrable fun _ : E ↦ (1 : ℝ) := by
      refine h.mono' (by fun_prop) (.of_forall fun x ↦ ?_)
      rw [norm_one, Real.one_le_exp_iff]
      nlinarith [sq_nonneg ‖x‖]
    simp [integrable_const_iff, isFiniteMeasure_iff] at h1

end TauCeti
