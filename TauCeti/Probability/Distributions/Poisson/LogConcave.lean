/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Data.Nat.Factorial.Basic
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Distributions.Poisson.SizeBias
import TauCeti.Probability.Reliability.NewBetterThanUsed

/-!
# Log-concavity of the Poisson law and the product of its two tails

The masses `π k = Po(r){k}` of a Poisson law are log-concave:
`π a π (a + d + e) ≤ π (a + d) π (a + e)`. By
`TauCeti.Reliability.measure_Ici_mul_measure_Ici_add_le` and
`TauCeti.Reliability.measure_Iio_mul_measure_Iio_sub_le`, the parts of the law above and below a
threshold are then new better than used, the hypothesis of the moment bound
`TauCeti.Reliability.measure_univ_mul_lintegral_two_mul_add_one_sq_le`.

The main results compare the product of the two tails at a threshold `n` with the mass at `n`:

  `Po(r){x < n} Po(r){x ≥ n} ≤ n π n` and `√r Po(r){x < n} Po(r){x ≥ n} ≤ n π n`.

With `p = Po(r){x ≥ n}` and `q = 1 - p`, both read `E[X | X ≥ n] - E[X | X < n] ≥ max(1, √r)`:
the identity `E[X; X ≥ n] = r Po(r){x ≥ n - 1}` of the Poisson law gives
`E[X | X ≥ n] - E[X | X < n] = n π n / (p q)`. The first bound holds because the two conditional
means are separated by the threshold. For the second, write `Y = X - n + 1/2`. Conditioned on
`X ≥ n`, the count `X - n` is new better than used, so `Y = (X - n) + 1/2` has variance at most
the square of its mean; likewise, conditioned on `X < n`, the count `n - 1 - X` is new better than
used, so the same holds for `-Y = (n - 1 - X) + 1/2`. The decomposition of
`Var X = r` into the variance within and between the two halves then bounds `r` by the square of
the gap between the conditional means. No Stirling estimate is needed.

These bounds control the size of the solution of the Stein equation of the Poisson law,
`TauCeti.Probability.abs_poissonSteinSolution_le`.

## Main statements

* `TauCeti.Probability.poissonMeasure_singleton_mul_le`: the masses are log-concave.
* `TauCeti.Probability.poissonMeasure_real_Iio_mul_Ici_le`: `Po(r){x < n} Po(r){x ≥ n} ≤ n π n`.
* `TauCeti.Probability.sqrt_mul_poissonMeasure_real_Iio_mul_Ici_le`:
  `√r Po(r){x < n} Po(r){x ≥ n} ≤ n π n`.

## References

* A. D. Barbour, L. Holst and S. Janson, *Poisson Approximation*, Oxford University Press, 1992,
  Lemma 1.1.1, where `Po(r){x < n} Po(r){x ≥ n} / (n π n)` is the largest value of the solution of
  the Stein equation at `n`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Nat

namespace TauCeti.Probability

/-! ### Log-concavity of the masses and the two parts of the law -/

/-- **The Poisson masses are log-concave**: `π a π (a + d + e) ≤ π (a + d) π (a + e)`. -/
theorem poissonMeasure_singleton_mul_le (r : ℝ≥0) (a d e : ℕ) :
    poissonMeasure r {a} * poissonMeasure r {a + d + e} ≤
      poissonMeasure r {a + d} * poissonMeasure r {a + e} := by
  simp only [poissonMeasure_singleton]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hf := Nat.factorial_add_mul_factorial_add_le_factorial_mul_factorial_add a d e
  have hf' : ((a + d)! : ℝ) * (a + e)! ≤ (a ! : ℝ) * (a + d + e)! := by exact_mod_cast hf
  have hc : 0 ≤ Real.exp (-(r : ℝ)) ^ 2 * (r : ℝ) ^ (2 * a + d + e) := by positivity
  calc Real.exp (-(r : ℝ)) * (r : ℝ) ^ a / a ! *
        (Real.exp (-(r : ℝ)) * (r : ℝ) ^ (a + d + e) / (a + d + e)!)
      = Real.exp (-(r : ℝ)) ^ 2 * (r : ℝ) ^ (2 * a + d + e) / (a ! * (a + d + e)! : ℝ) := by
        field_simp
        ring
    _ ≤ Real.exp (-(r : ℝ)) ^ 2 * (r : ℝ) ^ (2 * a + d + e) / ((a + d)! * (a + e)! : ℝ) :=
        div_le_div_of_nonneg_left hc (by positivity) hf'
    _ = Real.exp (-(r : ℝ)) * (r : ℝ) ^ (a + d) / (a + d)! *
        (Real.exp (-(r : ℝ)) * (r : ℝ) ^ (a + e) / (a + e)!) := by
        field_simp
        ring

/-- The upper part `X - n` given `X ≥ n` of a Poisson count, as an unnormalized measure. -/
private noncomputable def upperPart (r : ℝ≥0) (n : ℕ) : Measure ℕ :=
  ((poissonMeasure r).restrict (Ici n)).map fun x ↦ x - n

/-- The lower part `n - 1 - X` given `X < n` of a Poisson count, as an unnormalized measure. -/
private noncomputable def lowerPart (r : ℝ≥0) (n : ℕ) : Measure ℕ :=
  ((poissonMeasure r).restrict (Iio n)).map fun x ↦ n - 1 - x

private theorem upperPart_Ici (r : ℝ≥0) (n k : ℕ) :
    upperPart r n (Ici k) = poissonMeasure r (Ici (n + k)) := by
  rw [upperPart, Measure.map_apply (measurable_of_countable _) measurableSet_Ici,
    Measure.restrict_apply .of_discrete]
  congr 1
  ext x
  simp only [mem_inter_iff, mem_preimage, mem_Ici]
  omega

private theorem lowerPart_Ici (r : ℝ≥0) (n k : ℕ) :
    lowerPart r n (Ici k) = poissonMeasure r (Iio (n - k)) := by
  rw [lowerPart, Measure.map_apply (measurable_of_countable _) measurableSet_Ici,
    Measure.restrict_apply .of_discrete]
  congr 1
  ext x
  simp only [mem_inter_iff, mem_preimage, mem_Ici, mem_Iio]
  omega

private theorem upperPart_univ (r : ℝ≥0) (n : ℕ) :
    upperPart r n univ = poissonMeasure r (Ici n) := by
  simpa using upperPart_Ici r n 0

private theorem lowerPart_univ (r : ℝ≥0) (n : ℕ) :
    lowerPart r n univ = poissonMeasure r (Iio n) := by
  simpa using lowerPart_Ici r n 0

/-- The upper part of a Poisson count is new better than used. -/
private theorem upperPart_newBetterThanUsed (r : ℝ≥0) (n i j : ℕ) :
    upperPart r n univ * upperPart r n (Ici (i + j)) ≤
      upperPart r n (Ici i) * upperPart r n (Ici j) := by
  simpa only [upperPart_univ, upperPart_Ici] using
    Reliability.measure_Ici_mul_measure_Ici_add_le (poissonMeasure_singleton_mul_le r) n i j

/-- The lower part of a Poisson count is new better than used. -/
private theorem lowerPart_newBetterThanUsed (r : ℝ≥0) (n i j : ℕ) :
    lowerPart r n univ * lowerPart r n (Ici (i + j)) ≤
      lowerPart r n (Ici i) * lowerPart r n (Ici j) := by
  simpa only [lowerPart_univ, lowerPart_Ici] using
    Reliability.measure_Iio_mul_measure_Iio_sub_le (poissonMeasure_singleton_mul_le r) n i j

/-! ### The product of the two tails -/

/-- The weight `2 (x - n) + 1` of a count `x ≥ n`, and `0` below `n`. -/
private def upperWeight (n x : ℕ) : ℕ := if n ≤ x then 2 * (x - n) + 1 else 0

/-- The weight `2 (n - 1 - x) + 1` of a count `x < n`, and `0` from `n` on. -/
private def lowerWeight (n x : ℕ) : ℕ := if x < n then 2 * (n - 1 - x) + 1 else 0

private theorem lintegral_upperPart (r : ℝ≥0) (n : ℕ) (g : ℕ → ℝ≥0∞) :
    ∫⁻ y, g y ∂upperPart r n = ∫⁻ x, (Ici n).indicator (fun x ↦ g (x - n)) x ∂poissonMeasure r := by
  rw [upperPart, lintegral_map (measurable_of_countable _) (measurable_of_countable _),
    lintegral_indicator measurableSet_Ici]

private theorem lintegral_lowerPart (r : ℝ≥0) (n : ℕ) (g : ℕ → ℝ≥0∞) :
    ∫⁻ y, g y ∂lowerPart r n =
      ∫⁻ x, (Iio n).indicator (fun x ↦ g (n - 1 - x)) x ∂poissonMeasure r := by
  rw [lowerPart, lintegral_map (measurable_of_countable _) (measurable_of_countable _),
    lintegral_indicator measurableSet_Iio]

/-- The moment bound of measures that are new better than used, transported to a weight `w` on
the Poisson law whose first two moments are those of `2 Y + 1` under the measure `ν`. -/
private theorem moment_le_of_newBetterThanUsed {ν : Measure ℕ}
    (hν : ∀ i j, ν univ * ν (Ici (i + j)) ≤ ν (Ici i) * ν (Ici j)) (r : ℝ≥0) (n : ℕ)
    (w : ℕ → ℕ) (hw : ∀ x, w x ≤ 2 * x + (2 * n + 1))
    (h1 : ∫⁻ y, (2 * (y : ℝ≥0∞) + 1) ∂ν = ∫⁻ x, (w x : ℝ≥0∞) ∂poissonMeasure r)
    (h2 : ∫⁻ y, (2 * (y : ℝ≥0∞) + 1) ^ 2 ∂ν = ∫⁻ x, ((w x ^ 2 : ℕ) : ℝ≥0∞) ∂poissonMeasure r) :
    (ν univ).toReal * ∫ x, (w x : ℝ) ^ 2 ∂poissonMeasure r ≤
      2 * (∫ x, (w x : ℝ) ∂poissonMeasure r) ^ 2 := by
  have h := Reliability.measure_univ_mul_lintegral_two_mul_add_one_sq_le hν
  rw [h1, h2] at h
  have hfin : ∫⁻ x, (w x : ℝ≥0∞) ∂poissonMeasure r ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := ∫⁻ x, (2 * (x : ℝ≥0∞) + (2 * n + 1)) ∂poissonMeasure r) ?_
      (lintegral_mono fun x ↦ by exact_mod_cast hw x)
    rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ (measurable_of_countable _),
      lintegral_natCast_poissonMeasure]
    simp [ENNReal.mul_eq_top]
  have hint (f : ℕ → ℕ) : ∫ x, (f x : ℝ) ∂poissonMeasure r =
      (∫⁻ x, (f x : ℝ≥0∞) ∂poissonMeasure r).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ Nat.cast_nonneg _)
      (measurable_of_countable _).aestronglyMeasurable]
    simp
  have hr := ENNReal.toReal_mono (by simp [ENNReal.mul_eq_top, hfin]) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, ← hint, ← hint] at hr
  simpa using hr

/-- The moment bound of measures that are new better than used, for the upper part. -/
private theorem upper_moment_le (r : ℝ≥0) (n : ℕ) :
    (poissonMeasure r).real (Ici n) * ∫ x, ((upperWeight n x : ℕ) : ℝ) ^ 2 ∂poissonMeasure r ≤
      2 * (∫ x, ((upperWeight n x : ℕ) : ℝ) ∂poissonMeasure r) ^ 2 := by
  have h := moment_le_of_newBetterThanUsed (upperPart_newBetterThanUsed r n) r n (upperWeight n)
    (fun x ↦ by unfold upperWeight; split_ifs <;> omega)
    (by rw [lintegral_upperPart]; congr 1; funext x; by_cases hx : n ≤ x <;> simp [upperWeight, hx])
    (by rw [lintegral_upperPart]; congr 1; funext x; by_cases hx : n ≤ x <;> simp [upperWeight, hx])
  rwa [upperPart_univ] at h

/-- The moment bound of measures that are new better than used, for the lower part. -/
private theorem lower_moment_le (r : ℝ≥0) (n : ℕ) :
    (poissonMeasure r).real (Iio n) * ∫ x, ((lowerWeight n x : ℕ) : ℝ) ^ 2 ∂poissonMeasure r ≤
      2 * (∫ x, ((lowerWeight n x : ℕ) : ℝ) ∂poissonMeasure r) ^ 2 := by
  have h := moment_le_of_newBetterThanUsed (lowerPart_newBetterThanUsed r n) r n (lowerWeight n)
    (fun x ↦ by unfold lowerWeight; split_ifs <;> omega)
    (by rw [lintegral_lowerPart]; congr 1; funext x; by_cases hx : x < n <;> simp [lowerWeight, hx])
    (by rw [lintegral_lowerPart]; congr 1; funext x; by_cases hx : x < n <;> simp [lowerWeight, hx])
  rwa [lowerPart_univ] at h

private theorem upperWeight_sub_lowerWeight (n x : ℕ) :
    ((upperWeight n x : ℕ) : ℝ) - lowerWeight n x = 2 * x - 2 * n + 1 := by
  unfold upperWeight lowerWeight
  by_cases hx : n ≤ x
  · simp only [hx, show ¬x < n by omega, ↓reduceIte]
    push_cast [Nat.cast_sub hx]
    ring
  · simp only [hx, show x < n by omega, ↓reduceIte]
    push_cast [Nat.sub_sub, Nat.cast_sub (show 1 + x ≤ n by omega)]
    ring

private theorem upperWeight_sq_add_lowerWeight_sq (n x : ℕ) :
    ((upperWeight n x : ℕ) : ℝ) ^ 2 + ((lowerWeight n x : ℕ) : ℝ) ^ 2 =
      (2 * x - 2 * n + 1) ^ 2 := by
  unfold upperWeight lowerWeight
  by_cases hx : n ≤ x
  · simp only [hx, show ¬x < n by omega, ↓reduceIte]
    push_cast [Nat.cast_sub hx]
    ring
  · simp only [hx, show x < n by omega, ↓reduceIte]
    push_cast [Nat.sub_sub, Nat.cast_sub (show 1 + x ≤ n by omega)]
    ring

/-- The algebra closing the argument. Here `p` and `q` are the masses of the two halves, `U` and
`V` the first moments of the two weights, `P` and `Q` their second moments and `D = n π n`. -/
private theorem tail_product_algebra {p q U V P Q c D r : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : p + q = 1) (hUV : U - V = c) (hU : U = c * p + 2 * D) (hPQ : P + Q = 4 * r + c ^ 2)
    (hP : p * P ≤ 2 * U ^ 2) (hQ : q * Q ≤ 2 * V ^ 2) (hUp : p ≤ U) (hVq : q ≤ V) :
    p * q ≤ D ∧ r * (p * q) ^ 2 ≤ D ^ 2 := by
  have hD : q * U + p * V = 2 * D := by linear_combination U * hpq - p * hUV + hU
  have hU0 : 0 ≤ U := hp.trans hUp
  have hV0 : 0 ≤ V := hq.trans hVq
  refine ⟨by nlinarith [mul_le_mul_of_nonneg_left hUp hq, mul_le_mul_of_nonneg_left hVq hp], ?_⟩
  obtain rfl : q = 1 - p := by linarith
  obtain rfl : c = U - V := hUV.symm
  have e₁ : p ^ 2 * (1 - p) ^ 2 * P ≤ 2 * p * (1 - p) ^ 2 * U ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hP (by positivity : 0 ≤ p * (1 - p) ^ 2)]
  have e₂ : p ^ 2 * (1 - p) ^ 2 * Q ≤ 2 * p ^ 2 * (1 - p) * V ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hQ (by positivity : 0 ≤ p ^ 2 * (1 - p))]
  have hpq' : 0 ≤ 1 - p * (1 - p) := by nlinarith
  have hgap : 2 * p * (1 - p) ^ 2 * U ^ 2 + 2 * p ^ 2 * (1 - p) * V ^ 2 -
      p ^ 2 * (1 - p) ^ 2 * (U - V) ^ 2 ≤ ((1 - p) * U + p * V) ^ 2 := by
    rw [← sub_nonneg]
    convert (by positivity : 0 ≤ (1 - p) ^ 4 * U ^ 2 + p ^ 4 * V ^ 2 +
      2 * p * (1 - p) * U * V * (1 - p * (1 - p))) using 1
    ring
  have h4 : 4 * (r * (p * (1 - p)) ^ 2) = p ^ 2 * (1 - p) ^ 2 * P + p ^ 2 * (1 - p) ^ 2 * Q -
      p ^ 2 * (1 - p) ^ 2 * (U - V) ^ 2 := by
    rw [show 4 * (r * (p * (1 - p)) ^ 2) = (4 * r) * (p ^ 2 * (1 - p) ^ 2) by ring,
      show 4 * r = P + Q - (U - V) ^ 2 by linarith]
    ring
  have h2D : ((1 - p) * U + p * V) ^ 2 = 4 * D ^ 2 := by rw [hD]; ring
  linarith

private theorem upperWeight_le (n x : ℕ) : upperWeight n x ≤ 2 * x + 1 := by
  unfold upperWeight
  split_ifs <;> omega

private theorem lowerWeight_le (n x : ℕ) : lowerWeight n x ≤ 2 * n + 1 := by
  unfold lowerWeight
  split_ifs <;> omega

private theorem integrable_upperWeight (r : ℝ≥0) (n : ℕ) :
    Integrable (fun x ↦ ((upperWeight n x : ℕ) : ℝ)) (poissonMeasure r) :=
  (((integrable_natCast_poissonMeasure r).const_mul 2).add (integrable_const 1)).mono'
    (measurable_of_countable _).aestronglyMeasurable (ae_of_all _ fun x ↦ by
      simpa using (Nat.cast_le (α := ℝ)).2 (upperWeight_le n x))

private theorem integrable_lowerWeight (r : ℝ≥0) (n : ℕ) :
    Integrable (fun x ↦ ((lowerWeight n x : ℕ) : ℝ)) (poissonMeasure r) :=
  (integrable_const (2 * (n : ℝ) + 1)).mono' (measurable_of_countable _).aestronglyMeasurable
    (ae_of_all _ fun x ↦ by simpa using (Nat.cast_le (α := ℝ)).2 (lowerWeight_le n x))

private theorem integrable_upperWeight_sq (r : ℝ≥0) (n : ℕ) :
    Integrable (fun x ↦ ((upperWeight n x : ℕ) : ℝ) ^ 2) (poissonMeasure r) :=
  ((((integrable_natCast_sq_poissonMeasure r).const_mul 4).add
    ((integrable_natCast_poissonMeasure r).const_mul 4)).add (integrable_const 1)).mono'
    (measurable_of_countable _).aestronglyMeasurable (ae_of_all _ fun x ↦ by
      have h : ((upperWeight n x : ℕ) : ℝ) ≤ 2 * x + 1 := by exact_mod_cast upperWeight_le n x
      rw [Real.norm_of_nonneg (by positivity)]
      simp only [Pi.add_apply]
      nlinarith [Nat.cast_nonneg (α := ℝ) (upperWeight n x)])

private theorem integrable_lowerWeight_sq (r : ℝ≥0) (n : ℕ) :
    Integrable (fun x ↦ ((lowerWeight n x : ℕ) : ℝ) ^ 2) (poissonMeasure r) :=
  (integrable_const ((2 * (n : ℝ) + 1) ^ 2)).mono'
    (measurable_of_countable _).aestronglyMeasurable (ae_of_all _ fun x ↦ by
      have h : ((lowerWeight n x : ℕ) : ℝ) ≤ 2 * n + 1 := by exact_mod_cast lowerWeight_le n x
      rw [Real.norm_of_nonneg (by positivity)]
      nlinarith [Nat.cast_nonneg (α := ℝ) (lowerWeight n x)])

/-- The difference of the means of the two weights. -/
private theorem integral_upperWeight_sub_integral_lowerWeight (r : ℝ≥0) (n : ℕ) :
    ∫ x, ((upperWeight n x : ℕ) : ℝ) ∂poissonMeasure r -
        ∫ x, ((lowerWeight n x : ℕ) : ℝ) ∂poissonMeasure r = 2 * r - 2 * n + 1 := by
  have hX := integrable_natCast_poissonMeasure r
  have haff : Integrable (fun x : ℕ ↦ 2 * (x : ℝ) - 2 * n) (poissonMeasure r) :=
    (hX.const_mul 2).sub (integrable_const _)
  rw [← integral_sub (integrable_upperWeight r n) (integrable_lowerWeight r n)]
  simp only [upperWeight_sub_lowerWeight]
  rw [integral_add haff (integrable_const _),
    integral_sub (hX.const_mul 2) (integrable_const _), integral_const_mul,
    integral_natCast_poissonMeasure]
  simp

/-- The sum of the second moments of the two weights. -/
private theorem integral_upperWeight_sq_add_integral_lowerWeight_sq (r : ℝ≥0) (n : ℕ) :
    ∫ x, ((upperWeight n x : ℕ) : ℝ) ^ 2 ∂poissonMeasure r +
        ∫ x, ((lowerWeight n x : ℕ) : ℝ) ^ 2 ∂poissonMeasure r =
      4 * r + (2 * r - 2 * n + 1) ^ 2 := by
  have hX := integrable_natCast_poissonMeasure r
  have hX2 := integrable_natCast_sq_poissonMeasure r
  have hmean := integral_natCast_poissonMeasure r
  have hsq : ∫ x, (x : ℝ) ^ 2 ∂poissonMeasure r = r + r ^ 2 := by
    have h := integral_sq_map_cast_poissonMeasure r
    rw [integral_map (by fun_prop) (by fun_prop)] at h
    rw [h, add_comm]
  rw [← integral_add (integrable_upperWeight_sq r n) (integrable_lowerWeight_sq r n)]
  simp only [upperWeight_sq_add_lowerWeight_sq]
  have hexp : ∀ x : ℕ, (2 * (x : ℝ) - 2 * n + 1) ^ 2 =
      4 * (x : ℝ) ^ 2 + (4 - 8 * n) * x + (2 * n - 1) ^ 2 := fun x ↦ by ring
  simp only [hexp]
  have hquad : Integrable (fun x : ℕ ↦ 4 * (x : ℝ) ^ 2 + (4 - 8 * n) * x) (poissonMeasure r) :=
    (hX2.const_mul 4).add (hX.const_mul _)
  rw [integral_add hquad (integrable_const _),
    integral_add (hX2.const_mul 4) (hX.const_mul _), integral_const_mul, integral_const_mul,
    hsq, hmean]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  ring

/-- The mean of the upper weight, through the mean of the count above `n`. -/
private theorem integral_upperWeight (r : ℝ≥0) (n : ℕ) :
    ∫ x, ((upperWeight n x : ℕ) : ℝ) ∂poissonMeasure r =
      (2 * r - 2 * n + 1) * (poissonMeasure r).real (Ici n) +
        2 * (n * (poissonMeasure r).real {n}) := by
  have hX := integrable_natCast_poissonMeasure r
  have hind : (fun x ↦ ((upperWeight n x : ℕ) : ℝ)) =
      (Ici n).indicator fun x : ℕ ↦ 2 * (x : ℝ) - 2 * n + 1 := by
    funext x
    simp only [upperWeight, Set.indicator, mem_Ici]
    split_ifs with hx
    · push_cast [Nat.cast_sub hx]
      ring
    · simp
  have haff : Integrable (fun x : ℕ ↦ 2 * (x : ℝ) - 2 * n) (poissonMeasure r) :=
    (hX.const_mul 2).sub (integrable_const _)
  rw [hind, integral_indicator measurableSet_Ici,
    integral_add haff.integrableOn (integrable_const _).integrableOn,
    integral_sub (hX.const_mul 2).integrableOn (integrable_const _).integrableOn,
    integral_const_mul, setIntegral_Ici_natCast_poissonMeasure, setIntegral_const,
    setIntegral_const]
  simp only [smul_eq_mul]
  ring

/-- Both comparisons of the tail product with the mass, `p q ≤ n π n` and `r (p q)² ≤ (n π n)²`,
from the moment bounds and the moment identities of the two weights. -/
private theorem tail_product_le (r : ℝ≥0) (n : ℕ) :
    (poissonMeasure r).real (Ici n) * (poissonMeasure r).real (Iio n) ≤
        n * (poissonMeasure r).real {n} ∧
      r * ((poissonMeasure r).real (Ici n) * (poissonMeasure r).real (Iio n)) ^ 2 ≤
        (n * (poissonMeasure r).real {n}) ^ 2 := by
  have hUp : (poissonMeasure r).real (Ici n) ≤
      ∫ x, ((upperWeight n x : ℕ) : ℝ) ∂poissonMeasure r := by
    rw [← integral_indicator_one measurableSet_Ici]
    refine integral_mono (integrable_const _ |>.indicator measurableSet_Ici)
      (integrable_upperWeight r n) fun x ↦ ?_
    simp only [upperWeight, Set.indicator, mem_Ici, Pi.one_apply]
    split_ifs <;> simp
  have hVq : (poissonMeasure r).real (Iio n) ≤
      ∫ x, ((lowerWeight n x : ℕ) : ℝ) ∂poissonMeasure r := by
    rw [← integral_indicator_one measurableSet_Iio]
    refine integral_mono (integrable_const _ |>.indicator measurableSet_Iio)
      (integrable_lowerWeight r n) fun x ↦ ?_
    simp only [lowerWeight, Set.indicator, mem_Iio, Pi.one_apply]
    split_ifs <;> simp
  have hpq : (poissonMeasure r).real (Ici n) + (poissonMeasure r).real (Iio n) = 1 := by
    rw [← compl_Ici]
    exact probReal_add_probReal_compl measurableSet_Ici
  exact tail_product_algebra measureReal_nonneg measureReal_nonneg hpq
    (integral_upperWeight_sub_integral_lowerWeight r n) (integral_upperWeight r n)
    (integral_upperWeight_sq_add_integral_lowerWeight_sq r n) (upper_moment_le r n)
    (lower_moment_le r n) hUp hVq

/-- **The product of the two tails of a Poisson law is at most `n π n`**:
`Po(r){x < n} Po(r){x ≥ n} ≤ n Po(r){n}`. Equivalently, for `0 < Po(r){x ≥ n} < 1`, the
conditional means of the count above and below the threshold `n` differ by at least `1`. -/
theorem poissonMeasure_real_Iio_mul_Ici_le (r : ℝ≥0) (n : ℕ) :
    (poissonMeasure r).real (Iio n) * (poissonMeasure r).real (Ici n) ≤
      n * (poissonMeasure r).real {n} := by
  rw [mul_comm]
  exact (tail_product_le r n).1

/-- **The product of the two tails of a Poisson law is at most `n π n / √r`**:
`√r Po(r){x < n} Po(r){x ≥ n} ≤ n Po(r){n}`. Equivalently, for `0 < Po(r){x ≥ n} < 1`, the
conditional means of the count above and below the threshold `n` differ by at least the standard
deviation `√r`. -/
theorem sqrt_mul_poissonMeasure_real_Iio_mul_Ici_le (r : ℝ≥0) (n : ℕ) :
    √(r : ℝ) * ((poissonMeasure r).real (Iio n) * (poissonMeasure r).real (Ici n)) ≤
      n * (poissonMeasure r).real {n} := by
  have h := (tail_product_le r n).2
  have hD : 0 ≤ (n : ℝ) * (poissonMeasure r).real {n} := by positivity
  have hpq : 0 ≤ (poissonMeasure r).real (Iio n) * (poissonMeasure r).real (Ici n) :=
    mul_nonneg measureReal_nonneg measureReal_nonneg
  rw [mul_comm ((poissonMeasure r).real (Iio n))]
  rw [mul_comm ((poissonMeasure r).real (Iio n))] at hpq
  calc √(r : ℝ) * ((poissonMeasure r).real (Ici n) * (poissonMeasure r).real (Iio n))
      = √((r : ℝ) * ((poissonMeasure r).real (Ici n) * (poissonMeasure r).real (Iio n)) ^ 2) := by
        rw [Real.sqrt_mul r.coe_nonneg, Real.sqrt_sq hpq]
    _ ≤ √((n * (poissonMeasure r).real {n}) ^ 2) := Real.sqrt_le_sqrt h
    _ = n * (poissonMeasure r).real {n} := Real.sqrt_sq hD

end TauCeti.Probability
