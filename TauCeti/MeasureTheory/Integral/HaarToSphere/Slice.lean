/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Integral.HaarToSphere.Complex
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Integration in polar coordinates along complex lines

Let `E` be a nontrivial complex normed space of finite dimension `n`, with an additive Haar measure
`μ` and the surface measure `μ.toSphere` on its unit sphere. Every nonzero vector lies on the
complex line `ℂ u` through a unit vector `u`, which is determined up to a rotation `u ↦ ζ u`,
`|ζ| = 1`. The surface measure is invariant under these rotations, so averaging the real polar
coordinates `x = r u` over them gives polar coordinates in which the rays are replaced by complex
lines:

`∫ x, f x ∂μ = (2π)⁻¹ ∫ u ∈ S, ∫ t : ℂ, |t| ^ (2n - 2) f (t u) dt ∂μ.toSphere`.

An integral bound on every complex line through a point thus integrates to a bound on the space,
which is how estimates for subharmonic functions of one complex variable pass to plurisubharmonic
functions of several.

## Main results

* `TauCeti.lintegral_toSphere_smul`: `μ.toSphere` is invariant under multiplication by a complex
  number of modulus one.
* `TauCeti.lintegral_eq_lintegral_toSphere_lintegral_complex`: the formula above, for nonnegative
  functions.
* `TauCeti.setLIntegral_ball_eq_lintegral_toSphere_setLIntegral_ball`: the same over a ball with an
  arbitrary centre, whose slices are discs.
* `TauCeti.setLIntegral_ball_le_of_forall_setLIntegral_ball_le`: a uniform bound on the integrals
  over the discs through the centre of a ball bounds the integral over the ball.
-/

public section

open MeasureTheory Metric Module Set
open scoped ENNReal Real

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

/-- The surface measure of the unit sphere of a complex normed space is invariant under
multiplication by a complex number `c` of modulus one. -/
theorem lintegral_toSphere_smul {c : ℂ} (hc : ‖c‖ = 1) (f : E → ℝ≥0∞) :
    ∫⁻ u : sphere (0 : E) 1, f (c • (u : E)) ∂μ.toSphere =
      ∫⁻ u : sphere (0 : E) 1, f u ∂μ.toSphere := by
  by_cases hE : FiniteDimensional ℂ E
  swap
  · -- In infinite dimension the surface measure is zero by convention.
    have h0 : finrank ℝ E = 0 := by rw [finrank_real_of_complex, finrank_of_not_finite hE, mul_zero]
    simp [Measure.toSphere, h0]
  have hc0 : c ≠ 0 := norm_ne_zero_iff.1 (by simp [hc])
  let e : E ≃ₗᵢ[ℝ] E :=
    { (LinearEquiv.smulOfNeZero ℂ E c hc0).restrictScalars ℝ with
      norm_map' := fun x ↦ by simp [norm_smul, hc] }
  let g : sphere (0 : E) 1 ≃ₜ sphere (0 : E) 1 := e.toHomeomorph.subtype fun x ↦ by simp
  have hg : μ.toSphere.map g = μ.toSphere :=
    (e.map_toSphere μ).trans (by rw [e.map_addHaar μ])
  conv_rhs => rw [← hg, g.measurableEmbedding.lintegral_map]
  simp [g, e]

variable [FiniteDimensional ℂ E] [Nontrivial E]

/-- **Polar coordinates along complex lines**, for nonnegative functions. On a complex normed space
of dimension `n`, a measurable function is integrated by first integrating over each complex line
`t ↦ t • u`, against the Jacobian `‖t‖ ^ (2 * n - 2)`, and then over the unit sphere against
`μ.toSphere`. Each line is counted once for every unit vector it contains, whence the factor
`(2π)⁻¹`. -/
theorem lintegral_eq_lintegral_toSphere_lintegral_complex {f : E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂μ = (ENNReal.ofReal (2 * π))⁻¹ * ∫⁻ u : sphere (0 : E) 1,
      (∫⁻ t : ℂ, ENNReal.ofReal (‖t‖ ^ (2 * finrank ℂ E - 2)) * f (t • (u : E))) ∂μ.toSphere := by
  have hn : 0 < finrank ℂ E := finrank_pos
  -- Polar coordinates on the line: the ray in the direction `ζ` of the line through `u` is the
  -- real ray through `ζ • u`.
  have hslice (u : E) : ∫⁻ t : ℂ, ENNReal.ofReal (‖t‖ ^ (2 * finrank ℂ E - 2)) * f (t • u) =
      ∫⁻ ζ : sphere (0 : ℂ) 1, (∫⁻ r in Ioi (0 : ℝ),
        ENNReal.ofReal (r ^ (finrank ℝ E - 1)) * f (r • ((ζ : ℂ) • u))) ∂volume.toSphere := by
    rw [lintegral_eq_lintegral_toSphere_lintegral_Ioi (by fun_prop)]
    refine lintegral_congr fun ζ ↦ setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    have hr0 : 0 < r := hr
    have hnorm : ‖r • (ζ : ℂ)‖ = r := by simp [abs_of_pos hr0]
    have hexp : finrank ℝ ℂ - 1 + (2 * finrank ℂ E - 2) = finrank ℝ E - 1 := by
      rw [Complex.finrank_real_complex, finrank_real_of_complex]
      omega
    rw [hnorm, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← pow_add, hexp, smul_assoc]
  -- Exchange the two spheres: for a fixed `ζ` the rotation by `ζ` drops out.
  have hray (ζ : sphere (0 : ℂ) 1) : ∫⁻ u : sphere (0 : E) 1, (∫⁻ r in Ioi (0 : ℝ),
      ENNReal.ofReal (r ^ (finrank ℝ E - 1)) * f (r • ((ζ : ℂ) • (u : E)))) ∂μ.toSphere =
        ∫⁻ x, f x ∂μ := by
    rw [lintegral_toSphere_smul (norm_eq_of_mem_sphere ζ) fun x ↦ ∫⁻ r in Ioi (0 : ℝ),
        ENNReal.ofReal (r ^ (finrank ℝ E - 1)) * f (r • x),
      lintegral_eq_lintegral_toSphere_lintegral_Ioi hf]
  have hm : Measurable fun p : (sphere (0 : E) 1 × sphere (0 : ℂ) 1) ↦
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (finrank ℝ E - 1)) *
        f (r • ((p.2 : ℂ) • (p.1 : E))) :=
    Measurable.lintegral_prod_right' (f := fun q : (sphere (0 : E) 1 × sphere (0 : ℂ) 1) × ℝ ↦
      ENNReal.ofReal (q.2 ^ (finrank ℝ E - 1)) * f (q.2 • ((q.1.2 : ℂ) • (q.1.1 : E))))
      (by fun_prop)
  simp_rw [hslice]
  rw [lintegral_lintegral_swap hm.aemeasurable]
  simp_rw [hray]
  rw [lintegral_const, toSphere_univ_eq_ofReal_two_mul_pi, mul_comm (∫⁻ x, f x ∂μ), ← mul_assoc,
    ENNReal.inv_mul_cancel (by simp [Real.pi_pos]) ENNReal.ofReal_ne_top, one_mul]

/-- **Polar coordinates along complex lines, on a ball.** The integral of a nonnegative function
over the ball `ball c r` of an `n`-dimensional complex normed space is `(2π)⁻¹` times the integral
over the unit vectors `u` of its integrals over the discs `{c + t • u | ‖t‖ < r}`, against the
Jacobian `‖t‖ ^ (2 * n - 2)`. -/
theorem setLIntegral_ball_eq_lintegral_toSphere_setLIntegral_ball {f : E → ℝ≥0∞} {c : E} {r : ℝ}
    (hf : Measurable ((ball c r).indicator f)) :
    ∫⁻ x in ball c r, f x ∂μ = (ENNReal.ofReal (2 * π))⁻¹ * ∫⁻ u : sphere (0 : E) 1,
      (∫⁻ t in ball (0 : ℂ) r, ENNReal.ofReal (‖t‖ ^ (2 * finrank ℂ E - 2)) *
        f (c + t • (u : E))) ∂μ.toSphere := by
  rw [← lintegral_indicator measurableSet_ball, ← lintegral_add_left_eq_self _ c,
    lintegral_eq_lintegral_toSphere_lintegral_complex (f := fun x ↦ (ball c r).indicator f (c + x))
      (hf.comp (measurable_const_add c))]
  congr 1
  refine lintegral_congr fun u ↦ ?_
  rw [← lintegral_indicator measurableSet_ball]
  refine lintegral_congr fun t ↦ ?_
  have hmem : c + t • (u : E) ∈ ball c r ↔ t ∈ ball (0 : ℂ) r := by
    simp [norm_smul]
  by_cases ht : t ∈ ball (0 : ℂ) r
  · rw [indicator_of_mem ht, indicator_of_mem (hmem.2 ht)]
  · rw [indicator_of_notMem ht, indicator_of_notMem (mt hmem.1 ht), mul_zero]

/-- **Integrating a bound on complex lines.** If the integral of a nonnegative function over every
disc `{c + t • u | ‖t‖ < r}`, `‖u‖ = 1`, of an `n`-dimensional complex normed space is at most `K`,
then its integral over the ball `ball c r` is at most `n / π * r ^ (2 * n - 2) * μ(ball 0 1) * K`. -/
theorem setLIntegral_ball_le_of_forall_setLIntegral_ball_le {f : E → ℝ≥0∞} {c : E} {r K : ℝ}
    (hf : Measurable ((ball c r).indicator f)) (hK : 0 ≤ K)
    (h : ∀ u : E, ‖u‖ = 1 → ∫⁻ t in ball (0 : ℂ) r, f (c + t • u) ≤ ENNReal.ofReal K) :
    ∫⁻ x in ball c r, f x ∂μ ≤
      ENNReal.ofReal (finrank ℂ E / π * r ^ (2 * finrank ℂ E - 2) * μ.real (ball 0 1) * K) := by
  rcases le_or_gt r 0 with hr | hr
  · simp [ball_eq_empty.2 hr]
  have hslice (u : sphere (0 : E) 1) :
      ∫⁻ t in ball (0 : ℂ) r, ENNReal.ofReal (‖t‖ ^ (2 * finrank ℂ E - 2)) * f (c + t • (u : E)) ≤
        ENNReal.ofReal (r ^ (2 * finrank ℂ E - 2) * K) := by
    rw [ENNReal.ofReal_mul (by positivity)]
    refine le_trans ?_ (mul_le_mul_right (h u (norm_eq_of_mem_sphere u)) _)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_ball fun t ht ↦ ?_
    gcongr
    exact (mem_ball_zero_iff.1 ht).le
  calc ∫⁻ x in ball c r, f x ∂μ
      ≤ (ENNReal.ofReal (2 * π))⁻¹ * ∫⁻ _ : sphere (0 : E) 1,
          ENNReal.ofReal (r ^ (2 * finrank ℂ E - 2) * K) ∂μ.toSphere := by
        rw [setLIntegral_ball_eq_lintegral_toSphere_setLIntegral_ball hf]
        gcongr with u
        exact hslice u
    _ = ENNReal.ofReal ((2 * π)⁻¹ * (r ^ (2 * finrank ℂ E - 2) * K *
          ((2 * finrank ℂ E : ℕ) * μ.real (ball 0 1)))) := by
        rw [lintegral_const, ← ofReal_measureReal, Measure.toSphere_real_apply_univ,
          finrank_real_of_complex, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    _ = _ := by
        congr 1
        push_cast
        field_simp

end TauCeti
