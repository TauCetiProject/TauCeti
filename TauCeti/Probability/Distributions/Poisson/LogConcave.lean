/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Moments.Variance
import TauCeti.Data.Nat.Factorial.Basic
import TauCeti.MeasureTheory.Measure.Interval
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Distributions.Poisson.SizeBias
import TauCeti.Probability.Reliability.NewBetterThanUsed

/-!
# Log-concavity of the Poisson law and the product of its two tails

The masses `π k = Po(r){k}` of a Poisson law are log-concave:
`π a π (a + d + e) ≤ π (a + d) π (a + e)`. So are its upper tails `Po(r){x ≥ k}` and its lower
tails `Po(r){x < k}`, in the form used by the moment bound of measures that are new better than
used, `TauCeti.Reliability.measure_univ_mul_lintegral_two_mul_add_one_sq_le`.

The main results compare the product of the two tails at a threshold `n` with the mass at `n`:

  `Po(r){x < n} Po(r){x ≥ n} ≤ n π n` and `√r Po(r){x < n} Po(r){x ≥ n} ≤ n π n`.

With `p = Po(r){x ≥ n}` and `q = 1 - p`, both read `E[X | X ≥ n] - E[X | X < n] ≥ max(1, √r)`:
the identity `E[X; X ≥ n] = r Po(r){x ≥ n - 1}` of the Poisson law gives
`E[X | X ≥ n] - E[X | X < n] = n π n / (p q)`. The first bound holds because the two conditional
means are separated by the threshold. For the second, write `Y = X - n + 1/2`. Conditioned on
`X ≥ n`, `Y` is at least `1/2` and its law is new better than used, so its variance is at most the
square of its mean; the same holds for `-Y` conditioned on `X < n`. The decomposition of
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

/-! ### Log-concavity of the masses and of the tails -/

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

/-- The exchange inequality behind the log-concavity of the upper tails:
`π t Po{x ≥ t + k + 1} ≤ π (t + k) Po{x ≥ t + 1}`. -/
private theorem poissonMeasure_singleton_mul_Ici_le (r : ℝ≥0) (t k : ℕ) :
    poissonMeasure r {t} * poissonMeasure r (Ici (t + k + 1)) ≤
      poissonMeasure r {t + k} * poissonMeasure r (Ici (t + 1)) := by
  rw [Measure.measure_Ici_eq_tsum, Measure.measure_Ici_eq_tsum, ← ENNReal.tsum_mul_left,
    ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun e ↦ ?_
  have h := poissonMeasure_singleton_mul_le r t k (e + 1)
  rwa [show t + k + (e + 1) = t + k + 1 + e by ring, show t + (e + 1) = t + 1 + e by ring] at h

/-- The exchange inequality behind the log-concavity of the lower tails:
`Po{x < s} π (s + c) ≤ Po{x < s + c} π s`. -/
private theorem poissonMeasure_Iio_mul_singleton_le (r : ℝ≥0) (s c : ℕ) :
    poissonMeasure r (Iio s) * poissonMeasure r {s + c} ≤
      poissonMeasure r (Iio (s + c)) * poissonMeasure r {s} := by
  rw [← Finset.coe_range, ← Finset.coe_range, ← sum_measure_singleton, ← sum_measure_singleton,
    Finset.sum_mul, Finset.sum_mul, add_comm s c, Finset.sum_range_add]
  refine (Finset.sum_le_sum fun u hu ↦ ?_).trans le_add_self
  have hu : u < s := Finset.mem_range.1 hu
  have h := poissonMeasure_singleton_mul_le r u (s - u) c
  rwa [show u + (s - u) + c = c + s by omega, show u + (s - u) = s by omega, add_comm u c,
    mul_comm (poissonMeasure r {s})] at h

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

private instance (r : ℝ≥0) (n : ℕ) : IsFiniteMeasure (upperPart r n) := by
  rw [upperPart]; infer_instance

private instance (r : ℝ≥0) (n : ℕ) : IsFiniteMeasure (lowerPart r n) := by
  rw [lowerPart]; infer_instance

/-- The upper part of a Poisson count is new better than used. -/
private theorem upperPart_newBetterThanUsed (r : ℝ≥0) (n i j : ℕ) :
    upperPart r n univ * upperPart r n (Ici (i + j)) ≤
      upperPart r n (Ici i) * upperPart r n (Ici j) := by
  refine Reliability.measure_univ_mul_measure_Ici_add_le (fun i k ↦ ?_) i j
  simp only [upperPart_Ici]
  rw [Measure.measure_Ici_eq_measure_singleton_add _ (n + i),
    Measure.measure_Ici_eq_measure_singleton_add _ (n + (i + k))]
  have h := poissonMeasure_singleton_mul_Ici_le r (n + i) k
  rw [show n + (i + k + 1) = n + i + k + 1 by ring, show n + (i + k) = n + i + k by ring,
    show n + (i + 1) = n + i + 1 by ring]
  calc poissonMeasure r (Ici (n + i + k + 1)) *
        (poissonMeasure r {n + i} + poissonMeasure r (Ici (n + i + 1)))
      = poissonMeasure r {n + i} * poissonMeasure r (Ici (n + i + k + 1)) +
          poissonMeasure r (Ici (n + i + 1)) * poissonMeasure r (Ici (n + i + k + 1)) := by ring
    _ ≤ poissonMeasure r {n + i + k} * poissonMeasure r (Ici (n + i + 1)) +
          poissonMeasure r (Ici (n + i + 1)) * poissonMeasure r (Ici (n + i + k + 1)) := by
        gcongr
    _ = poissonMeasure r (Ici (n + i + 1)) *
          (poissonMeasure r {n + i + k} + poissonMeasure r (Ici (n + i + k + 1))) := by ring

/-- The lower part of a Poisson count is new better than used. -/
private theorem lowerPart_newBetterThanUsed (r : ℝ≥0) (n i j : ℕ) :
    lowerPart r n univ * lowerPart r n (Ici (i + j)) ≤
      lowerPart r n (Ici i) * lowerPart r n (Ici j) := by
  refine Reliability.measure_univ_mul_measure_Ici_add_le (fun i k ↦ ?_) i j
  simp only [lowerPart_Ici]
  rcases le_or_gt (n - i) k with hk | hk
  · simp [show n - (i + k) = 0 by omega, show n - (i + k + 1) = 0 by omega]
  obtain ⟨s, hs⟩ : ∃ s, n - (i + k + 1) = s := ⟨_, rfl⟩
  rw [hs, show n - i = s + k + 1 by omega, show n - (i + 1) = s + k by omega,
    show n - (i + k) = s + 1 by omega, Measure.measure_Iio_add_one _ (s + k),
    Measure.measure_Iio_add_one _ s]
  have h := poissonMeasure_Iio_mul_singleton_le r s k
  calc poissonMeasure r (Iio s) * (poissonMeasure r (Iio (s + k)) + poissonMeasure r {s + k})
      = poissonMeasure r (Iio s) * poissonMeasure r (Iio (s + k)) +
          poissonMeasure r (Iio s) * poissonMeasure r {s + k} := by ring
    _ ≤ poissonMeasure r (Iio s) * poissonMeasure r (Iio (s + k)) +
          poissonMeasure r (Iio (s + k)) * poissonMeasure r {s} := by gcongr
    _ = poissonMeasure r (Iio (s + k)) * (poissonMeasure r (Iio s) + poissonMeasure r {s}) := by
        ring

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
  rwa [show upperPart r n univ = poissonMeasure r (Ici n) by simpa using upperPart_Ici r n 0] at h

/-- The moment bound of measures that are new better than used, for the lower part. -/
private theorem lower_moment_le (r : ℝ≥0) (n : ℕ) :
    (poissonMeasure r).real (Iio n) * ∫ x, ((lowerWeight n x : ℕ) : ℝ) ^ 2 ∂poissonMeasure r ≤
      2 * (∫ x, ((lowerWeight n x : ℕ) : ℝ) ∂poissonMeasure r) ^ 2 := by
  have h := moment_le_of_newBetterThanUsed (lowerPart_newBetterThanUsed r n) r n (lowerWeight n)
    (fun x ↦ by unfold lowerWeight; split_ifs <;> omega)
    (by rw [lintegral_lowerPart]; congr 1; funext x; by_cases hx : x < n <;> simp [lowerWeight, hx])
    (by rw [lintegral_lowerPart]; congr 1; funext x; by_cases hx : x < n <;> simp [lowerWeight, hx])
  rwa [show lowerPart r n univ = poissonMeasure r (Iio n) by simpa using lowerPart_Ici r n 0] at h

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

/-- The size-bias identity on an upper half-line: `E[X; X ≥ n] = r Po{x ≥ n} + n π n`. -/
private theorem setIntegral_Ici_natCast_poissonMeasure (r : ℝ≥0) (n : ℕ) :
    ∫ x in Ici n, (x : ℝ) ∂poissonMeasure r =
      r * (poissonMeasure r).real (Ici n) + n * (poissonMeasure r).real {n} := by
  have h := setLIntegral_natCast_poissonMeasure r (Ici n)
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ Nat.cast_nonneg _)
    (measurable_of_countable _).aestronglyMeasurable]
  simp only [ENNReal.ofReal_natCast, h, ENNReal.toReal_mul, ENNReal.coe_toReal]
  rcases n with _ | m
  · simp
  · rw [show Nat.succ ⁻¹' Ici (m + 1) = Ici m by ext; simp,
      Measure.measure_Ici_eq_measure_singleton_add,
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ← measureReal_def,
      ← measureReal_def, mul_add, ← add_one_mul_poissonMeasure_real_singleton_add_one]
    push_cast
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

private theorem integrable_natCast_poissonMeasure (r : ℝ≥0) :
    Integrable (fun x : ℕ ↦ (x : ℝ)) (poissonMeasure r) := by
  simpa using integrable_natCast_rpow_poissonMeasure r 1

private theorem integrable_natCast_sq_poissonMeasure (r : ℝ≥0) :
    Integrable (fun x : ℕ ↦ (x : ℝ) ^ 2) (poissonMeasure r) := by
  simpa using integrable_natCast_rpow_poissonMeasure r 2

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
    have h := variance_natCast_poissonMeasure r
    rw [variance_eq_sub ((memLp_two_iff_integrable_sq
      (measurable_of_countable _).aestronglyMeasurable).2 hX2)] at h
    simp only [Pi.pow_apply, hmean] at h
    linarith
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
    rw [← compl_Ici, probReal_compl_eq_one_sub measurableSet_Ici]
    ring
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
