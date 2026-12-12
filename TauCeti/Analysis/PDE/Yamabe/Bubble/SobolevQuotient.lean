/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Yamabe.Bubble.Energy
public import TauCeti.Analysis.PDE.Yamabe.SphereConstant
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# The Sobolev quotient of the Yamabe bubbles

Let `E` be a real inner product space of dimension `n`, with Lebesgue measure, and let
`U = U_{t,b}` be the bubble of scale `t > 0` centred at `b` (`TauCeti.Yamabe.bubble`). With
`aₙ = 4 (n - 1) / (n - 2)`, `pₙ = 2 n / (n - 2)` and `|Sⁿ|` the area of the unit round sphere
(`TauCeti.roundSphereVolume`), this file identifies the critical norm and the energy of a
bubble with the round sphere:

* `∫ U ^ pₙ = |Sⁿ|` for `n ≠ 2`, `n > 0`;
* `aₙ ∫ ‖dU‖² = n (n - 1) |Sⁿ|` for `n > 2`, equivalently `∫ ‖dU‖² = (n (n - 2) / 4) |Sⁿ|`.

Consequently, for `n > 2`, the bubbles attain the constant `Y(Sⁿ) = n (n - 1) |Sⁿ| ^ (2 / n)`
(`TauCeti.Yamabe.sphereYamabeConstant`) in the Sobolev quotient:

`aₙ ∫ ‖dU‖² = Y(Sⁿ) (∫ U ^ pₙ) ^ (2 / pₙ)`.

This is the equality case of the sharp Euclidean Sobolev inequality
`aₙ ∫ ‖du‖² ≥ Y(Sⁿ) (∫ |u| ^ pₙ) ^ (2 / pₙ)`; the inequality itself is not proved here. All three
identities are independent of the scale `t` and the centre `b`.

## Main declarations

* `TauCeti.Yamabe.integral_bubble_rpow_criticalExponent_eq_roundSphereVolume`: `∫ U ^ pₙ = |Sⁿ|`.
* `TauCeti.Yamabe.mul_integral_bubbleRadialWeight_eq_roundSphereVolume`: sphere-volume
  normalization of `bubbleRadialWeight`.
* `TauCeti.Yamabe.conformalCoefficient_mul_integral_norm_fderiv_bubble_sq_eq_roundSphereVolume`:
  `aₙ ∫ ‖dU‖² = n (n - 1) |Sⁿ|`.
* `TauCeti.Yamabe.integral_norm_fderiv_bubble_sq_eq_roundSphereVolume`:
  `∫ ‖dU‖² = (n (n - 2) / 4) |Sⁿ|`.
* `TauCeti.Yamabe.conformalCoefficient_mul_integral_norm_fderiv_bubble_sq_eq_sphereYamabeConstant`:
  `aₙ ∫ ‖dU‖² = Y(Sⁿ) (∫ U ^ pₙ) ^ (2 / pₙ)`.
* `TauCeti.Yamabe.sphereYamabeConstant_eq_div`: `Y(Sⁿ) = n (n - 1) |Sⁿ| / |Sⁿ| ^ (2 / pₙ)`.

## References

* J. M. Lee and T. H. Parker, *The Yamabe problem*, Bull. Amer. Math. Soc. 17 (1987), §3.
* T. Aubin, *Problèmes isopérimétriques et espaces de Sobolev*, J. Differential Geom. 11 (1976).
* G. Talenti, *Best constant in Sobolev inequality*, Ann. Mat. Pura Appl. 110 (1976).
-/

public section

noncomputable section

namespace TauCeti.Yamabe

open MeasureTheory Metric Module Set

/-- The Yamabe constant of the round sphere as the quotient of the conformal energy
`n (n - 1) |Sⁿ|` of a bubble by the power `2 / pₙ` of its critical mass `|Sⁿ|`. -/
theorem sphereYamabeConstant_eq_div {n : ℕ} :
    sphereYamabeConstant n =
      (n : ℝ) * (n - 1) * roundSphereVolume n / roundSphereVolume n ^ (2 / criticalExponent n) := by
  rw [eq_div_iff (Real.rpow_pos_of_pos (roundSphereVolume_pos n) _).ne', two_div_criticalExponent]
  exact sphereYamabeConstant_mul_roundSphereVolume_rpow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **The critical norm of a bubble is the area of the round sphere**: in every positive dimension
`n ≠ 2`, for Lebesgue measure, `∫ U_{t,b} ^ pₙ = |Sⁿ|`. -/
theorem integral_bubble_rpow_criticalExponent_eq_roundSphereVolume (hn₀ : 0 < finrank ℝ E)
    (hn : finrank ℝ E ≠ 2) {t : ℝ} (ht : 0 < t) (b : E) :
    ∫ x, bubble t b x ^ criticalExponent (finrank ℝ E) = roundSphereVolume (finrank ℝ E) := by
  rw [integral_bubble_rpow_criticalExponent hn₀ hn ht b,
    roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma]

/-- In every positive dimension `n ≠ 2`, the radial integral of `bubbleRadialWeight n` weighted by
the unit sphere volume `n |B(0, 1)|` equals `roundSphereVolume n`. -/
theorem mul_integral_bubbleRadialWeight_eq_roundSphereVolume (hn₀ : 0 < finrank ℝ E)
    (hn : finrank ℝ E ≠ 2) :
    (finrank ℝ E : ℝ) * (volume.real (ball (0 : E) 1) *
        ∫ s in Ioi (0 : ℝ), bubbleRadialWeight (finrank ℝ E) s) =
      roundSphereVolume (finrank ℝ E) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) hn₀
  obtain ⟨e₀, he₀⟩ := exists_norm_eq (E := E) zero_le_one
  have h := integral_bubble_rpow_criticalExponent_eq_roundSphereVolume (E := E) hn₀ hn one_pos 0
  have hrad : ∀ x y : E, ‖x‖ = ‖y‖ →
      bubble 1 (0 : E) x ^ criticalExponent (finrank ℝ E) =
        bubble 1 (0 : E) y ^ criticalExponent (finrank ℝ E) := fun x y hxy ↦ by
    simp only [bubble_rpow_criticalExponent hn one_pos, sub_zero, hxy]
  rw [integral_eq_mul_integral_Ioi_of_radial volume hrad he₀] at h
  simpa only [bubble_rpow_criticalExponent hn one_pos, sub_zero, norm_smul, Real.norm_eq_abs, he₀,
    mul_one, sq_abs, one_pow, ← bubbleRadialWeight_def] using h

/-- **The energy of a bubble**: in dimension `n > 2`, for Lebesgue measure,
`aₙ ∫ ‖dU_{t,b}‖² = n (n - 1) |Sⁿ|`. -/
theorem conformalCoefficient_mul_integral_norm_fderiv_bubble_sq_eq_roundSphereVolume
    (hn : 2 < finrank ℝ E) {t : ℝ} (ht : 0 < t) (b : E) :
    conformalCoefficient (finrank ℝ E) * ∫ x, ‖fderiv ℝ (bubble t b) x‖ ^ 2 =
      (finrank ℝ E : ℝ) * (finrank ℝ E - 1) * roundSphereVolume (finrank ℝ E) := by
  rw [conformalCoefficient_mul_integral_norm_fderiv_bubble_sq volume ht b,
    integral_bubble_rpow_criticalExponent_eq_roundSphereVolume (by omega) hn.ne' ht b]

/-- **The Dirichlet energy of a bubble**: in dimension `n > 2`, for Lebesgue measure,
`∫ ‖dU_{t,b}‖² = (n (n - 2) / 4) |Sⁿ|`. -/
theorem integral_norm_fderiv_bubble_sq_eq_roundSphereVolume
    (hn : 2 < finrank ℝ E) {t : ℝ} (ht : 0 < t) (b : E) :
    ∫ x, ‖fderiv ℝ (bubble t b) x‖ ^ 2 =
      (finrank ℝ E : ℝ) * (finrank ℝ E - 2) / 4 * roundSphereVolume (finrank ℝ E) := by
  have h := conformalCoefficient_mul_integral_norm_fderiv_bubble_sq_eq_roundSphereVolume hn ht b
  have h2 : (2 : ℝ) < finrank ℝ E := by exact_mod_cast hn
  rw [conformalCoefficient_def] at h
  field_simp [(by linarith : (finrank ℝ E : ℝ) - 2 ≠ 0)] at h ⊢
  apply mul_left_cancel₀ (by linarith : (finrank ℝ E : ℝ) - 1 ≠ 0)
  linear_combination h

/-- **The bubbles attain the Yamabe constant of the sphere**: in dimension `n > 2`, for Lebesgue
measure, `aₙ ∫ ‖dU_{t,b}‖² = Y(Sⁿ) (∫ U_{t,b} ^ pₙ) ^ (2 / pₙ)`. This is the equality case of the
sharp Euclidean Sobolev inequality. -/
theorem conformalCoefficient_mul_integral_norm_fderiv_bubble_sq_eq_sphereYamabeConstant
    (hn : 2 < finrank ℝ E) {t : ℝ} (ht : 0 < t) (b : E) :
    conformalCoefficient (finrank ℝ E) * ∫ x, ‖fderiv ℝ (bubble t b) x‖ ^ 2 =
      sphereYamabeConstant (finrank ℝ E) *
        (∫ x, bubble t b x ^ criticalExponent (finrank ℝ E)) ^
          (2 / criticalExponent (finrank ℝ E)) := by
  rw [conformalCoefficient_mul_integral_norm_fderiv_bubble_sq_eq_roundSphereVolume hn ht b,
    integral_bubble_rpow_criticalExponent_eq_roundSphereVolume (by omega) hn.ne' ht b,
    two_div_criticalExponent,
    sphereYamabeConstant_mul_roundSphereVolume_rpow]

end TauCeti.Yamabe
