/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.MaximalFunction

/-!
# Localizing the maximal function to a ball

Let `μ` be an additive Haar measure on a finite-dimensional real normed space `E` of dimension
`n`, and let `M` be the centred Hardy–Littlewood maximal function (`TauCeti.maximalFunction`). If
`M f` is at most `t` at one point `y` of a ball `B(x, r)`, then at every other point `z` of the ball
the large balls about `z` are already controlled: a ball `B(z, ρ)` with `ρ ≥ r` lies in
`B(z, 2ρ)`, which contains `y`, so its average of `‖f‖ₑ` is at most `4ⁿ t`. Only the balls about
`z` of radius below `r` need a local bound
(`TauCeti.maximalFunction_le_of_forall_setLIntegral_ball_le`).

This is how the value of the maximal function at a single point of a ball is used in the
Caffarelli–Peral and Byun–Wang approach to `W^{1,p}` estimates: on balls about points of `B(x, r)`
of radius below `r` the function is compared with a better one, and the large balls are handled
by the point `y`.

## References

* L. A. Caffarelli, I. Peral, *On W^{1,p} estimates for elliptic equations in divergence form*,
  Comm. Pure Appl. Math. **51** (1998), 1–21.
* S.-S. Byun, L. Wang, *Elliptic equations with BMO coefficients in Reifenberg domains*, Comm.
  Pure Appl. Math. **57** (2004), 1283–1310.
-/

public section

open MeasureTheory Metric Module
open scoped ENNReal

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] [ENorm F]

/-- **Localizing the maximal function to a ball.** Let `y` and `z` lie in the ball `B(x, r)` of a
real normed space of dimension `n`, and let `M f (y) ≤ t`. If the integral of `‖f‖ₑ` over every
ball `B(z, ρ)` with `ρ < r` is at most `c` times its measure, then `M f (z) ≤ 4ⁿ t + c`. -/
theorem maximalFunction_le_of_forall_setLIntegral_ball_le (μ : Measure E) [μ.IsAddHaarMeasure]
    {f : E → F} {x y z : E} {r : ℝ} {t c : ℝ≥0∞} (hy : y ∈ ball x r) (hz : z ∈ ball x r)
    (hf : maximalFunction μ f y ≤ t)
    (hsmall : ∀ ρ, 0 < ρ → ρ < r → ∫⁻ w in ball z ρ, ‖f w‖ₑ ∂μ ≤ μ (ball z ρ) * c) :
    maximalFunction μ f z ≤ 4 ^ finrank ℝ E * t + c := by
  refine maximalFunction_le fun ρ hρ => ?_
  rw [setLAverage_eq, ENNReal.div_le_iff_le_mul (.inl (measure_ball_pos μ z hρ).ne')
    (.inl measure_ball_lt_top.ne), mul_comm]
  rcases lt_or_ge ρ r with hρr | hρr
  · exact (hsmall ρ hρ hρr).trans (by gcongr; exact le_add_self)
  -- A ball of radius `ρ ≥ r` about `z` lies in the ball of radius `2ρ` about `z`, which
  -- contains `y`.
  have hyz : y ∈ ball z (2 * ρ) := by
    rw [mem_ball] at hy hz ⊢
    linarith [dist_triangle y x z, dist_comm x z]
  have hV2 : μ (ball z (2 * ρ)) = 2 ^ finrank ℝ E * μ (ball z ρ) := by
    rw [μ.addHaar_ball_mul_of_pos z two_pos, μ.addHaar_ball_center z,
      ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat, μ.addHaar_ball_center]
  calc ∫⁻ w in ball z ρ, ‖f w‖ₑ ∂μ ≤ ∫⁻ w in ball z (2 * ρ), ‖f w‖ₑ ∂μ :=
        lintegral_mono_set (ball_subset_ball (by linarith))
    _ ≤ 2 ^ finrank ℝ E * μ (ball z (2 * ρ)) * maximalFunction μ f y :=
        setLIntegral_ball_le_two_pow_mul_measure_mul_maximalFunction μ f hyz
    _ ≤ 2 ^ finrank ℝ E * μ (ball z (2 * ρ)) * t := by gcongr
    _ = μ (ball z ρ) * (4 ^ finrank ℝ E * t) := by
        rw [hV2, show (4 : ℝ≥0∞) = 2 * 2 by norm_num, mul_pow]
        ring
    _ ≤ μ (ball z ρ) * (4 ^ finrank ℝ E * t + c) := by gcongr; exact le_self_add

end TauCeti
