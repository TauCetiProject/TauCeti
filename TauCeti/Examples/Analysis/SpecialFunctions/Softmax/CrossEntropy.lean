/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Softmax.CrossEntropy
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Checks for the cross-entropy of softmax scores

This file evaluates the cross-entropy `TauCeti.crossEntropy y z = -∑ i, y i * log (softmax z i)`
for small explicit labels and scores, and checks the sign and positivity hypotheses of the
general theorems about its convexity and its minimizers.

* *The sign condition for convexity.* For the label `y = (-1, 0)`, of negative total mass, the
  cross-entropy along the scores `(t, 0)` is `t - log (e^t + 1)`. Its values at `t = 0, 2, 4`
  violate midpoint convexity, because `2 (e^4 + 1) > (e^2 + 1)^2`, so it is not convex. The label
  `y = (2, -1)` has a negative coordinate and total mass `1`, and the cross-entropy is
  `log (e^{z₀} + e^{z₁}) - 2 z₀ + z₁`, which is convex.
* *Gradients.* For a one-hot label `y = e_k` the gradient is `softmax z - e_k`; for the label
  `y = (1, 1)`, which is not a probability vector, the gradient at `z = 0` is `0`. For a
  probability vector the gradient is `1/2`-Lipschitz for the sup norm.
* *Minimizers.* For the one-hot label `e₀` on three classes the cross-entropy at `(T, 0, 0)` is
  `log (1 + 2 e^{-T})`: it is positive and tends to `0` as `T → ∞`, and there is no minimizer.
  For `y = (1/5, 3/10, 1/2)` the scores `log y_i + 7` have softmax `y`, so they minimize the
  cross-entropy, whose minimum is the entropy `∑ i, -y_i log y_i`. With one class the
  cross-entropy vanishes and every score vector is a minimizer; with no class there is no
  probability vector.

## References

* I. Goodfellow, Y. Bengio and A. Courville, *Deep Learning*, MIT Press, 2016, §3.13 and
  §6.2.2.3, equation (6.30).
-/

public section

open Real Filter Topology
open scoped NNReal

namespace TauCeti.Examples.CrossEntropy

open TauCeti

/-! ### Convexity and the sign of the total label mass -/

/-- For the label `y = (-1, 0)` the cross-entropy at the scores `(t, 0)` is `t - log (e^t + 1)`. -/
theorem crossEntropy_neg_one_zero (t : ℝ) :
    crossEntropy ![-1, 0] ![t, 0] = t - log (exp t + 1) := by
  rw [crossEntropy_eq_sum_mul_log_sum_exp_sub_dotProduct]
  simp [Fin.sum_univ_two, dotProduct]
  ring

/-- For the label `y = (-1, 0)` the cross-entropy at `(2, 0)` lies strictly above the mean of
its values at `(0, 0)` and `(4, 0)`. -/
theorem crossEntropy_neg_one_zero_midpoint :
    (crossEntropy ![-1, 0] ![0, 0] + crossEntropy ![-1, 0] ![4, 0]) / 2 <
      crossEntropy ![-1, 0] ![2, 0] := by
  simp only [crossEntropy_neg_one_zero, exp_zero, one_add_one_eq_two]
  -- after exponentiating, the claim is `(e^2 + 1)^2 < 2 (e^4 + 1)`, that is `0 < (e^2 - 1)^2`
  have h2 : (1 : ℝ) < exp 2 := one_lt_exp_iff.2 (by norm_num)
  have h4 : exp 4 = exp 2 ^ 2 := by rw [← exp_natCast_mul]; norm_num
  have hlt : (exp 2 + 1) ^ 2 < 2 * (exp 4 + 1) := by nlinarith
  have hlog := log_lt_log (by positivity) hlt
  rw [log_pow, log_mul (by norm_num) (by positivity)] at hlog
  push_cast at hlog
  linarith

/-- For the label `y = (-1, 0)`, of negative total mass, the cross-entropy is not convex. -/
example : ¬ ConvexOn ℝ Set.univ (crossEntropy ![-1, 0]) := by
  intro h
  have hmid := h.2 (Set.mem_univ ![0, 0]) (Set.mem_univ ![4, 0]) (by norm_num : (0 : ℝ) ≤ 2⁻¹)
    (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
  have hpt : (2⁻¹ : ℝ) • ![(0 : ℝ), 0] + (2⁻¹ : ℝ) • ![4, 0] = ![2, 0] := by
    ext i
    fin_cases i <;> norm_num
  rw [hpt, smul_eq_mul, smul_eq_mul] at hmid
  linarith [crossEntropy_neg_one_zero_midpoint]

/-- For the label `y = (2, -1)`, which has a negative coordinate and total mass `1`, the
cross-entropy is `log (e^{z₀} + e^{z₁}) - 2 z₀ + z₁`. -/
example (z : Fin 2 → ℝ) :
    crossEntropy ![2, -1] z = log (exp (z 0) + exp (z 1)) - 2 * z 0 + z 1 := by
  rw [crossEntropy_eq_sum_mul_log_sum_exp_sub_dotProduct]
  simp [Fin.sum_univ_two, dotProduct]
  ring

/-- For the label `y = (2, -1)` the cross-entropy is convex. -/
example : ConvexOn ℝ Set.univ (crossEntropy ![2, -1]) :=
  convexOn_crossEntropy (by norm_num [Fin.sum_univ_two])

/-! ### Gradients -/

/-- For a one-hot label `e_k` the gradient of the cross-entropy is `softmax z - e_k`. -/
example {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ι) (z v : ι → ℝ) :
    fderiv ℝ (crossEntropy (Pi.single k 1)) z v = (softmax z - Pi.single k 1) ⬝ᵥ v := by
  simp [fderiv_crossEntropy_apply, Finset.sum_pi_single']

/-- For the label `y = (1, 1)`, which is not a probability vector, the gradient of the
cross-entropy at `z = 0` is `2 (1/2, 1/2) - (1, 1) = 0`. -/
example : fderiv ℝ (crossEntropy ![1, 1]) (fun _ ↦ 0) = 0 := by
  ext v
  rw [fderiv_crossEntropy_apply, softmax_const, Fintype.card_fin]
  simp [Fin.sum_univ_two, dotProduct]
  norm_num

/-- For a probability vector `y` the vector of partial derivatives of the cross-entropy is
`1/2`-Lipschitz for the sup norm. -/
example {ι : Type*} [Fintype ι] [DecidableEq ι] {y : ι → ℝ} (hy : ∑ j, y j = 1) :
    LipschitzWith 2⁻¹ fun z i ↦ fderiv ℝ (crossEntropy y) z (Pi.single i 1) := by
  simpa [hy] using lipschitzWith_fderiv_crossEntropy_single y

/-! ### Minimizers -/

/-- For the one-hot label `e₀` on three classes the cross-entropy at `(T, 0, 0)` is
`log (1 + 2 e^{-T})`. -/
theorem crossEntropy_single_zero_single_zero (T : ℝ) :
    crossEntropy (Pi.single (0 : Fin 3) 1) (Pi.single 0 T) = log (1 + 2 * exp (-T)) := by
  rw [crossEntropy_eq_sum_mul_log_sum_exp_sub_dotProduct]
  have h : 1 + 2 * exp (-T) = (exp T + 1 + 1) / exp T := by
    rw [exp_neg]
    field_simp
    ring
  simp [Fin.sum_univ_three, h, log_div (by positivity : exp T + 1 + 1 ≠ 0) (exp_pos T).ne']

/-- For the one-hot label `e₀` on three classes the cross-entropy at `(T, 0, 0)` is positive. -/
example (T : ℝ) : 0 < crossEntropy (Pi.single (0 : Fin 3) 1) (Pi.single 0 T) := by
  rw [crossEntropy_single_zero_single_zero]
  exact log_pos (by linarith [exp_pos (-T)])

/-- For the one-hot label `e₀` on three classes the cross-entropy at `(T, 0, 0)` tends to `0` as
`T → ∞`. -/
example :
    Tendsto (fun T ↦ crossEntropy (Pi.single (0 : Fin 3) 1) (Pi.single 0 T)) atTop (𝓝 0) := by
  simp only [crossEntropy_single_zero_single_zero]
  have h : Tendsto (fun T : ℝ ↦ 1 + 2 * exp (-T)) atTop (𝓝 (1 + 2 * 0)) :=
    tendsto_const_nhds.add (tendsto_exp_neg_atTop_nhds_zero.const_mul 2)
  rw [mul_zero, add_zero] at h
  exact (log_one ▸ (continuousAt_log one_ne_zero).tendsto).comp h

/-- For the one-hot label `e₀` on three classes the cross-entropy has no minimizer. -/
example : ¬ ∃ z, IsMinOn (crossEntropy (Pi.single (0 : Fin 3) 1)) Set.univ z :=
  not_exists_isMinOn_crossEntropy_single 0

/-- The probability vector `(1/5, 3/10, 1/2)` on three classes. -/
noncomputable abbrev label : Fin 3 → ℝ := ![1 / 5, 3 / 10, 1 / 2]

/-- The coordinates of `label` sum to `1`. -/
theorem sum_label : ∑ i, label i = 1 := by
  norm_num [Fin.sum_univ_three]

/-- The coordinates of `label` are positive. -/
theorem label_pos (i : Fin 3) : 0 < label i := by
  fin_cases i <;> norm_num

/-- The scores `log (label i) + 7` have softmax `label = (1/5, 3/10, 1/2)`. -/
theorem softmax_log_label_add_seven : softmax (fun i ↦ log (label i) + 7) = label := by
  rw [softmax_add_const, softmax_log label_pos, sum_label]
  simp

/-- The scores `log (label i) + 7` minimize the cross-entropy against
`label = (1/5, 3/10, 1/2)`. -/
example : IsMinOn (crossEntropy label) Set.univ fun i ↦ log (label i) + 7 :=
  (isMinOn_crossEntropy_iff sum_label _).2 softmax_log_label_add_seven

/-- The value of the cross-entropy against `label = (1/5, 3/10, 1/2)` at its minimizer
`log (label i) + 7` is the entropy `∑ i, -label i * log (label i)`. -/
example : crossEntropy label (fun i ↦ log (label i) + 7) = ∑ i, negMulLog (label i) := by
  rw [crossEntropy_def, softmax_log_label_add_seven, ← Finset.sum_neg_distrib]
  simp [negMulLog]

/-- With one class the cross-entropy against the probability vector `1` vanishes. -/
example (z : Fin 1 → ℝ) : crossEntropy 1 z = 0 := by
  have h : softmax z 0 = 1 := by simpa using sum_softmax z
  simp [crossEntropy_def, h]

/-- With one class every score vector minimizes the cross-entropy against `1`. -/
example (z : Fin 1 → ℝ) : IsMinOn (crossEntropy 1) Set.univ z := by
  refine (isMinOn_crossEntropy_iff (by simp) z).2 (funext fun i ↦ ?_)
  simpa [Subsingleton.elim i 0] using sum_softmax z

/-- With no class there is no probability vector. -/
example (y : Fin 0 → ℝ) : ∑ i, y i ≠ 1 := by
  simp

end TauCeti.Examples.CrossEntropy
