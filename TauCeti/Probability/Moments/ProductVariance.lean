/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Probability.Moments.Variance

/-!
# The second moment of a product with a bounded factor

Let `V` be a square-integrable real random variable and `U` a random variable bounded by `M`, with
values in a real inner product space. The second moment `E[V² ‖U‖²]` of their product is at least
the value `(E V)² ‖E U‖²` at the means, up to a multiple of the variance of `V` alone, and the gap
controls the variance of the *bounded* factor `U`, weighted by `(E V)²`:

`(E V)² Var U ≤ 2 (E[V² ‖U‖²] - (E V)² ‖E U‖² + 8 M² Var V)`

(`MeasureTheory.sq_integral_mul_integral_norm_sub_integral_sq_le`). When `E` is one step of an
averaging process that preserves the integral, such as the heat flow, the differences on the right
telescope along the process. This bounds the sum of the weighted variances of a bounded function by
`M²` times the square of the `L²` norm of `V`: an estimate of Carleson type, proved without
maximal functions.
-/

public section

namespace MeasureTheory

/-- The pointwise inequality behind
`MeasureTheory.sq_integral_mul_integral_norm_sub_integral_sq_le`, with `a` and `b` the means of the
two factors `u` and `v`. -/
private theorem le_sq_mul_norm_sq {H : Type*} [NormedAddCommGroup H] {u a : H} {v b M : ℝ}
    (hu : ‖u‖ ≤ M) (ha : ‖a‖ ≤ M) :
    b ^ 2 * ‖u‖ ^ 2 + 2 * b * ‖a‖ ^ 2 * (v - b) -
      (1 / 2 * b ^ 2 * ‖u - a‖ ^ 2 + 8 * M ^ 2 * (v - b) ^ 2) ≤ v ^ 2 * ‖u‖ ^ 2 := by
  have hM : 0 ≤ M := (norm_nonneg u).trans hu
  have h₁ : |‖u‖ ^ 2 - ‖a‖ ^ 2| ≤ 2 * M * ‖u - a‖ := by
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul (by linarith) (abs_norm_sub_norm_le u a) (abs_nonneg _) (by positivity)
  have h₂ : |2 * b * (v - b) * (‖u‖ ^ 2 - ‖a‖ ^ 2)| ≤
      1 / 2 * b ^ 2 * ‖u - a‖ ^ 2 + 8 * M ^ 2 * (v - b) ^ 2 := by
    rw [abs_mul]
    calc |2 * b * (v - b)| * |‖u‖ ^ 2 - ‖a‖ ^ 2|
        ≤ |2 * b * (v - b)| * (2 * M * ‖u - a‖) := by gcongr
      _ = (|b| * ‖u - a‖) * (4 * M * |v - b|) := by
          rw [abs_mul, abs_mul, abs_of_pos two_pos]
          ring
      _ ≤ 1 / 2 * (|b| * ‖u - a‖) ^ 2 + 1 / 2 * (4 * M * |v - b|) ^ 2 := by
          linarith [two_mul_le_add_sq (|b| * ‖u - a‖) (4 * M * |v - b|)]
      _ = _ := by
          rw [mul_pow, mul_pow, sq_abs, sq_abs]
          ring
  nlinarith [(abs_le.1 h₂).1, mul_nonneg (sq_nonneg (v - b)) (sq_nonneg ‖u‖)]

variable {Ω H : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {U : Ω → H} {V : Ω → ℝ} {M : ℝ}

/-- **The second moment of a product controls the variance of a bounded factor.** On a probability
space, let `V` be square-integrable and let `U`, with values in a real inner product space,
satisfy `‖U‖ ≤ M` almost everywhere. Then
`(E V)² Var U ≤ 2 (E[V² ‖U‖²] - (E V)² ‖E U‖² + 8 M² Var V)`, where `Var U = E ‖U - E U‖²` and
`Var V = E[V²] - (E V)²`. -/
theorem sq_integral_mul_integral_norm_sub_integral_sq_le
    (hU : AEStronglyMeasurable U P) (hUM : ∀ᵐ ω ∂P, ‖U ω‖ ≤ M) (hV : MemLp V 2 P) :
    (∫ ω, V ω ∂P) ^ 2 * ∫ ω, ‖U ω - ∫ ω', U ω' ∂P‖ ^ 2 ∂P ≤
      2 * ((∫ ω, V ω ^ 2 * ‖U ω‖ ^ 2 ∂P) - (∫ ω, V ω ∂P) ^ 2 * ‖∫ ω, U ω ∂P‖ ^ 2 +
        8 * M ^ 2 * ((∫ ω, V ω ^ 2 ∂P) - (∫ ω, V ω ∂P) ^ 2)) := by
  set a := ∫ ω, U ω ∂P
  set b := ∫ ω, V ω ∂P
  have ha : ‖a‖ ≤ M := by simpa using norm_integral_le_of_norm_le_const hUM
  have hU2 : MemLp U 2 P := .of_bound hU M hUM
  have hV1 : Integrable V P := hV.integrable one_le_two
  have hUsq : Integrable (fun ω ↦ ‖U ω‖ ^ 2) P := hU2.integrable_norm_pow two_ne_zero
  have hUV : Integrable (fun ω ↦ V ω ^ 2 * ‖U ω‖ ^ 2) P :=
    hV.integrable_sq.mul_bdd (c := M ^ 2) hUsq.aestronglyMeasurable <| hUM.mono fun ω hω ↦ by
      rw [norm_pow, norm_norm]
      gcongr
  have hVb : Integrable (fun ω ↦ V ω - b) P := hV1.sub (integrable_const b)
  have hUa2 : Integrable (fun ω ↦ ‖U ω - a‖ ^ 2) P :=
    (hU2.sub (memLp_const a)).integrable_norm_pow two_ne_zero
  have hVb2 : Integrable (fun ω ↦ (V ω - b) ^ 2) P := (hV.sub (memLp_const b)).integrable_sq
  have hvarU := hU2.integral_norm_sub_integral_sq
  have hvarV : ∫ ω, (V ω - b) ^ 2 ∂P = (∫ ω, V ω ^ 2 ∂P) - b ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using hV.integral_norm_sub_integral_sq
  have key := integral_mono_ae (((hUsq.const_mul (b ^ 2)).add (hVb.const_mul (2 * b * ‖a‖ ^ 2))).sub
    ((hUa2.const_mul (1 / 2 * b ^ 2)).add (hVb2.const_mul (8 * M ^ 2)))) hUV
    (hUM.mono fun ω hω ↦ le_sq_mul_norm_sq hω ha)
  rw [integral_sub' ((hUsq.const_mul _).add (hVb.const_mul _))
      ((hUa2.const_mul _).add (hVb2.const_mul _)),
    integral_add' (hUsq.const_mul _) (hVb.const_mul _),
    integral_add' (hUa2.const_mul _) (hVb2.const_mul _)] at key
  simp only [integral_const_mul, hvarV, integral_sub hV1 (integrable_const b), integral_const,
    probReal_univ, one_smul] at key
  nlinarith [hvarU]

end MeasureTheory
