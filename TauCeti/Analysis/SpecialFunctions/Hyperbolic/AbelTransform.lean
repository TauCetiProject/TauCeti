/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Calculus.RealCharts

/-!
# The Abel transform of real hyperbolic space

For a radial profile `F : ℝ → ℂ` on the real hyperbolic space `ℍ^{m+1}`, the Abel transform
`𝒜F(s) = e^{-ms/2} ∫_{ℝ^m} F(arcosh(cosh s + |v|² e^{-s}/2)) dv`
integrates `F(d(o, ·))` over the horosphere through the point at distance `s` from the origin `o`,
in horospherical coordinates (Heckman–Schlichtkrull, *Harmonic Analysis and Special Functions on
Symmetric Spaces*, Part I, §5.4, (5.4.2)–(5.4.5), pp. 83–84). This file proves the two Euclidean
properties of the transform: it is even, and on `ℍ³` it is a single integral over `[cosh s, ∞)`.

## Main definitions

* `TauCeti.abelTransform m F s`: the Abel transform `𝒜F(s)` on `ℍ^{m+1}`.

## Main results

* `TauCeti.abelTransform_neg`: `𝒜F(-s) = 𝒜F(s)`, for every `F`.
* `TauCeti.abelTransform_two`: on `ℍ³`, `𝒜F(s) = 2π ∫_{cosh s}^∞ F(arcosh u) du`.
* `TauCeti.abelTransform_zero`: on `ℍ¹`, `𝒜F(s) = F(|s|)`.

No integrability hypothesis is needed: each identity is a change of variables, under which the
two integrands are integrable together, and both sides are `0` otherwise.

The proofs of `abelTransform_neg` and `abelTransform_two` are adapted from lean-SFVK
(<https://github.com/bjbraams/lean-SFVK>), `SFVK/RankOne/Spherical.lean`, and the definition from
`SFVK/RankOne/Basic/Hyperbolic.lean`.
-/

public section

open MeasureTheory Set

namespace TauCeti

/-- The Abel transform on the real hyperbolic space `ℍ^{m+1}`,
`𝒜F(s) = e^{-ms/2} ∫_{ℝ^m} F(arcosh(cosh s + |v|² e^{-s}/2)) dv`: the integral of the radial
function `F(d(o, ·))` over the horosphere through the point at distance `s` from the origin, in
horospherical coordinates, with the factor `e^{-ρs}`, `ρ = m/2`. -/
noncomputable def abelTransform (m : ℕ) (F : ℝ → ℂ) (s : ℝ) : ℂ :=
  Real.exp (-(m * s / 2)) *
    ∫ v : Fin m → ℝ, F (Real.arcosh (Real.cosh s + (∑ i, v i ^ 2) * Real.exp (-s) / 2))

/-- The defining integral of the Abel transform. -/
theorem abelTransform_def (m : ℕ) (F : ℝ → ℂ) (s : ℝ) :
    abelTransform m F s = Real.exp (-(m * s / 2)) *
      ∫ v : Fin m → ℝ, F (Real.arcosh (Real.cosh s + (∑ i, v i ^ 2) * Real.exp (-s) / 2)) := by
  rw [abelTransform]

/-- **The Abel transform of `ℍ¹`**: with no horospherical variable, `𝒜F(s) = F(|s|)`. -/
@[simp]
theorem abelTransform_zero (F : ℝ → ℂ) (s : ℝ) : abelTransform 0 F s = F |s| := by
  rw [abelTransform_def]
  simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_mul, zero_div, add_zero,
    CharP.cast_eq_zero, neg_zero, Real.exp_zero, Complex.ofReal_one, one_mul]
  rw [integral_const, Complex.real_smul, Measure.real_def, volume_pi, Measure.pi_univ,
    Finset.univ_eq_empty, Finset.prod_empty, ENNReal.toReal_one, Complex.ofReal_one, one_mul,
    ← Real.cosh_abs s, Real.arcosh_cosh (abs_nonneg s)]

/-- **The Abel transform is even**: `𝒜F(-s) = 𝒜F(s)`, for every `F`. The substitution
`v ↦ e^{s} v` turns the horosphere at `-s` into the one at `s`. -/
@[simp]
theorem abelTransform_neg (m : ℕ) (F : ℝ → ℂ) (s : ℝ) :
    abelTransform m F (-s) = abelTransform m F s := by
  set g : (Fin m → ℝ) → ℂ := fun v ↦
    F (Real.arcosh (Real.cosh s + (∑ i, v i ^ 2) * Real.exp (-s) / 2))
  have hfun : (fun v : Fin m → ℝ ↦
      F (Real.arcosh (Real.cosh (-s) + (∑ i, v i ^ 2) * Real.exp (- -s) / 2))) =
      fun v ↦ g (Real.exp s • v) := by
    funext v
    have he : Real.exp s ^ 2 * Real.exp (-s) = Real.exp s := by
      rw [sq, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    simp only [g, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, Real.cosh_neg, neg_neg]
    congr 3
    linear_combination -(∑ i, v i ^ 2) / 2 * he
  rw [abelTransform_def, abelTransform_def, hfun,
    Measure.integral_comp_smul_of_nonneg volume g (Real.exp s) (hR := (Real.exp_pos s).le),
    Module.finrank_pi, Fintype.card_fin, ← Real.exp_natCast_mul, ← Real.exp_neg, Complex.real_smul,
    ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
  congr 3
  ring

/-- The parabola `r ↦ cosh s + r² e^{-s}/2` maps `(0, ∞)` onto `(cosh s, ∞)`. -/
private theorem image_cosh_add_sq_mul_exp (s : ℝ) :
    (fun r : ℝ ↦ Real.cosh s + r ^ 2 * Real.exp (-s) / 2) '' Ioi 0 = Ioi (Real.cosh s) := by
  -- The parabola is the square chart `z ↦ z ^ 2 / (2 / e^{-s})` followed by a translation.
  have hcomp : (fun r : ℝ ↦ Real.cosh s + r ^ 2 * Real.exp (-s) / 2) =
      (Real.cosh s + ·) ∘ fun z : ℝ ↦ z ^ 2 / (2 / Real.exp (-s)) := by
    ext r
    simp [div_div_eq_mul_div, mul_div_assoc]
  rw [hcomp, image_comp, image_sq_div_const_Ioi (by positivity) le_rfl, image_const_add_Ioi]
  simp

/-- **The Abel transform of `ℍ³`**: `𝒜F(s) = 2π ∫_{cosh s}^∞ F(arcosh u) du`, for every `F`.
In polar coordinates on `ℝ²` the substitution is `u = cosh s + r² e^{-s}/2`. -/
theorem abelTransform_two (F : ℝ → ℂ) (s : ℝ) :
    abelTransform 2 F s = 2 * Real.pi * ∫ u in Ioi (Real.cosh s), F (Real.arcosh u) := by
  set u : ℝ → ℝ := fun r ↦ Real.cosh s + r ^ 2 * Real.exp (-s) / 2
  set g : ℝ → ℂ := fun r ↦ F (Real.arcosh (u r))
  have hmono : MonotoneOn u (Ioi 0) := fun r hr q _ hle ↦ by
    have := Real.exp_pos (-s)
    simp only [u]
    gcongr
    exact le_of_lt hr
  have hderiv (r : ℝ) : HasDerivAt u (r * Real.exp (-s)) r := by
    convert (((hasDerivAt_pow 2 r).mul_const (Real.exp (-s))).div_const 2).const_add
      (Real.cosh s) using 1
    push_cast
    ring
  have hint : ∫ x in Ioi (Real.cosh s), F (Real.arcosh x) =
      Real.exp (-s) • ∫ r in Ioi (0 : ℝ), r • g r := by
    rw [← image_cosh_add_sq_mul_exp s, integral_image_eq_integral_deriv_smul_of_monotoneOn
      measurableSet_Ioi (fun r _ ↦ (hderiv r).hasDerivWithinAt) hmono, ← integral_smul]
    exact integral_congr_ae (ae_of_all _ fun r ↦ by simp only [g, smul_smul, mul_comm])
  -- `ℝ²` with the sup structure carries the same volume as the Euclidean plane
  have hLp : (∫ v : Fin 2 → ℝ, F (Real.arcosh
      (Real.cosh s + (∑ i, v i ^ 2) * Real.exp (-s) / 2))) =
      ∫ v : EuclideanSpace ℝ (Fin 2), g ‖v‖ := by
    simpa only [Function.comp_apply, g, u, EuclideanSpace.real_norm_sq_eq] using
      (PiLp.volume_preserving_toLp (Fin 2)).integral_comp
        (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurableEmbedding
        (fun v : EuclideanSpace ℝ (Fin 2) ↦ g ‖v‖)
  have hvol : (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (Metric.ball 0 1) =
      Real.pi := by
    rw [Measure.real_def, EuclideanSpace.volume_ball_fin_two]
    simp [Real.pi_pos.le]
  rw [abelTransform_def, hint, hLp, integral_fun_norm_addHaar volume g, finrank_euclideanSpace,
    Fintype.card_fin, hvol]
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, nsmul_eq_mul, Complex.real_smul]
  have hs : -(2 * s / 2) = -s := by ring
  rw [hs]
  push_cast
  ring

end TauCeti
