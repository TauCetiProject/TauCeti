/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import TauCeti.Analysis.SpecialFunctions.Softmax.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import TauCeti.Analysis.SpecialFunctions.Log.SoftMaximum
import TauCeti.Statistics.ExponentialFamily.Basic

/-!
# The cross-entropy of softmax scores: gradient and convexity

For a label vector `y : ι → ℝ` and scores `z : ι → ℝ`, the cross-entropy
`TauCeti.crossEntropy y z = -∑ i, y i * log (softmax z i)` is the loss of a softmax classifier.
Since `log (softmax z i) = z i - log (∑ j, exp (z j))`, it equals
`(∑ j, y j) * log (∑ j, exp (z j)) - y ⬝ᵥ z`: a multiple of the log-sum-exp function minus a
linear function. The log-sum-exp function has gradient `softmax z` and is convex, so the
cross-entropy has gradient `(∑ j, y j) • softmax z - y`, and it is convex whenever
`∑ j, y j ≥ 0`. The label need not be a probability vector, and may have negative coordinates.
The sign condition is sharp: with at least two classes and `∑ j, y j < 0` the cross-entropy is
not convex.

## Main definitions

* `TauCeti.crossEntropy`: the cross-entropy `-∑ i, y i * log (softmax z i)`.

## Main results

* `TauCeti.log_softmax`: `log (softmax z i) = z i - log (∑ j, exp (z j))`.
* `TauCeti.hasFDerivAt_log_sum_exp`, `TauCeti.convexOn_log_sum_exp`: the log-sum-exp function
  has gradient `softmax z` and is convex.
* `TauCeti.hasFDerivAt_crossEntropy`, `TauCeti.fderiv_crossEntropy_apply`: the gradient of the
  cross-entropy in the scores is `(∑ j, y j) • softmax z - y`.
* `TauCeti.convexOn_crossEntropy`: the cross-entropy is convex in the scores when
  `∑ j, y j ≥ 0`.
* `TauCeti.not_convexOn_crossEntropy`: it is not convex when `∑ j, y j < 0` and there are at
  least two classes.

On `ι → ℝ`, log-sum-exp is the soft maximum `TauCeti.softMaximum` at scale one transported
from `EuclideanSpace ℝ ι`, and its gradient is read off from `TauCeti.hasFDerivAt_softMaximum`.
Its convexity is the convexity of the log partition function (`TauCeti.convexOn_logPartition`)
of the counting measure on `ι` with the coordinate vectors as statistic.

## References

* I. Goodfellow, Y. Bengio and A. Courville, *Deep Learning*, MIT Press, 2016, §6.2.2.3,
  equation (6.30).
* B. Gao and L. Pavel, *On the properties of the softmax function with application in game
  theory and reinforcement learning*, arXiv:1704.00805, 2017, Proposition 1 and Lemma 4.
-/

public section

noncomputable section

namespace TauCeti

open Matrix Real

variable {ι : Type*} [Fintype ι]

/-! ### Log-sum-exp -/

/-- The logarithm of a softmax coordinate: `log (softmax z i) = z i - log (∑ j, exp (z j))`. -/
theorem log_softmax (z : ι → ℝ) (i : ι) :
    log (softmax z i) = z i - log (∑ j, exp (z j)) := by
  rw [softmax_apply, log_div (exp_pos _).ne'
    (Finset.univ.sum_exp_pos ⟨i, Finset.mem_univ i⟩ z).ne', log_exp]

/-- **The gradient of log-sum-exp is the softmax.** The derivative of
`z ↦ log (∑ j, exp (z j))` at `z` is `v ↦ ∑ i, softmax z i * v i`. -/
theorem hasFDerivAt_log_sum_exp (z : ι → ℝ) :
    HasFDerivAt (fun z : ι → ℝ ↦ log (∑ j, exp (z j)))
      (∑ i, softmax z i • (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ)) z := by
  have h := (hasFDerivAt_softMaximum one_ne_zero (WithLp.toLp 2 z)).comp z
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).symm.hasFDerivAt
  refine (h.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)).congr_of_eventuallyEq
    (.of_forall fun w ↦ ?_)
  · simp [softWeight_eq_softmax]
  · simp [softMaximum_def, expPartition_def]

/-- **Log-sum-exp is convex.** -/
theorem convexOn_log_sum_exp :
    ConvexOn ℝ Set.univ (fun z : ι → ℝ ↦ log (∑ j, exp (z j))) := by
  classical
  let : MeasurableSpace ι := ⊤
  let T : ι → EuclideanSpace ℝ ι := fun i ↦ EuclideanSpace.single i 1
  have hspace : naturalParameterSpace MeasureTheory.Measure.count T = Set.univ :=
    Set.eq_univ_of_forall fun _ ↦ mem_naturalParameterSpace.2 .of_finite
  have h := (convexOn_logPartition MeasureTheory.Measure.count T).comp_linearMap
    (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm.toLinearMap
  rw [hspace, Set.preimage_univ] at h
  refine h.congr fun z _ ↦ ?_
  simp only [Function.comp_apply, logPartition_def, MeasureTheory.integral_count, T]
  simp_rw [EuclideanSpace.inner_single_right]
  simp

/-! ### Cross-entropy -/

/-- The cross-entropy `-∑ i, y i * log (softmax z i)` of scores `z` against a label vector `y`.
The label is arbitrary; for a probability vector `y` this is the cross-entropy of the
distribution `y` relative to `softmax z`. -/
def crossEntropy (y z : ι → ℝ) : ℝ :=
  -∑ i, y i * log (softmax z i)

/-- `crossEntropy y z` is `-∑ i, y i * log (softmax z i)`. -/
theorem crossEntropy_def (y z : ι → ℝ) :
    crossEntropy y z = -∑ i, y i * log (softmax z i) := by
  rw [crossEntropy.eq_def]

/-- The cross-entropy is the total label mass times log-sum-exp, minus the linear function
`y ⬝ᵥ z`. -/
theorem crossEntropy_eq_sum_mul_log_sum_exp_sub_dotProduct (y z : ι → ℝ) :
    crossEntropy y z = (∑ j, y j) * log (∑ j, exp (z j)) - y ⬝ᵥ z := by
  simp only [crossEntropy_def, log_softmax, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul,
    dotProduct]
  ring

/-- **The gradient of the cross-entropy.** The derivative of `crossEntropy y` at `z` is
`v ↦ ∑ i, ((∑ j, y j) * softmax z i - y i) * v i`, that is, the gradient is
`(∑ j, y j) • softmax z - y`. -/
theorem hasFDerivAt_crossEntropy (y z : ι → ℝ) :
    HasFDerivAt (crossEntropy y)
      (∑ i, ((∑ j, y j) * softmax z i - y i) • (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ))
      z := by
  have hlin : HasFDerivAt (fun z : ι → ℝ ↦ y ⬝ᵥ z)
      (∑ i, y i • (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ)) z :=
    HasFDerivAt.fun_sum fun i _ ↦ (hasFDerivAt_apply i z).const_mul (y i)
  have h := ((hasFDerivAt_log_sum_exp z).const_mul (∑ j, y j)).sub hlin
  rw [funext (crossEntropy_eq_sum_mul_log_sum_exp_sub_dotProduct y)]
  refine h.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [sub_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- The directional derivative of the cross-entropy is the dot product with its gradient
`(∑ j, y j) • softmax z - y`. -/
theorem fderiv_crossEntropy_apply (y z v : ι → ℝ) :
    fderiv ℝ (crossEntropy y) z v = ((∑ j, y j) • softmax z - y) ⬝ᵥ v := by
  simp [(hasFDerivAt_crossEntropy y z).fderiv, dotProduct]

/-- The cross-entropy is differentiable in the scores. -/
theorem differentiable_crossEntropy (y : ι → ℝ) : Differentiable ℝ (crossEntropy y) :=
  fun z ↦ (hasFDerivAt_crossEntropy y z).differentiableAt

/-- **Convexity of the cross-entropy.** If the label has nonnegative total mass, the
cross-entropy is a convex function of the scores. -/
theorem convexOn_crossEntropy {y : ι → ℝ} (hy : 0 ≤ ∑ j, y j) :
    ConvexOn ℝ Set.univ (crossEntropy y) := by
  rw [funext (crossEntropy_eq_sum_mul_log_sum_exp_sub_dotProduct y)]
  exact (convexOn_log_sum_exp.smul hy).sub ((dotProductBilin ℝ ℝ y).concaveOn convex_univ)

/-- The sum of the exponentials of the coordinates of `Pi.single a t`. -/
private theorem sum_exp_single [DecidableEq ι] (a : ι) (t : ℝ) :
    ∑ j, exp ((Pi.single a t : ι → ℝ) j) = exp t + (Fintype.card ι - 1) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), Pi.single_eq_same,
    Finset.sum_congr rfl fun j hj ↦ by rw [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj),
      exp_zero], Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a),
    Finset.card_univ, nsmul_one, Nat.cast_pred (Fintype.card_pos_iff.2 ⟨a⟩)]

/-- **The sign condition is sharp.** With at least two classes, if the label has negative total
mass, the cross-entropy is not a convex function of the scores. -/
theorem not_convexOn_crossEntropy [Nontrivial ι] {y : ι → ℝ} (hy : ∑ j, y j < 0) :
    ¬ ConvexOn ℝ Set.univ (crossEntropy y) := by
  classical
  intro h
  obtain ⟨a⟩ := (inferInstance : Nonempty ι)
  set m : ℝ := Fintype.card ι - 1
  have hm : 1 ≤ m := by
    have : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.one_lt_card (α := ι)
    linarith
  -- The values at `Pi.single a 1`, `Pi.single a (-1)` and their midpoint `0`.
  have hval (t : ℝ) : crossEntropy y (Pi.single a t) =
      (∑ j, y j) * log (exp t + m) - y a * t := by
    rw [crossEntropy_eq_sum_mul_log_sum_exp_sub_dotProduct, sum_exp_single, dotProduct_single]
  have hmid := h.2 (Set.mem_univ (Pi.single a 1)) (Set.mem_univ (Pi.single a (-1)))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have h0 : (1 / 2 : ℝ) • Pi.single a 1 + (1 / 2 : ℝ) • Pi.single a (-1) = Pi.single a 0 := by
    rw [← Pi.single_smul, ← Pi.single_smul, ← Pi.single_add]
    norm_num
  rw [h0, hval, hval, hval, exp_zero, smul_eq_mul, smul_eq_mul] at hmid
  -- Convexity would give `2 log (1 + m) ≥ log (e + m) + log (e⁻¹ + m)`, which fails since
  -- `(e + m) (e⁻¹ + m) = 1 + m (e + e⁻¹) + m² > (1 + m)²`.
  have he : 2 < exp 1 + exp (-1) := by
    have h1 := add_one_lt_exp (one_ne_zero (α := ℝ))
    have h2 := add_one_lt_exp (neg_ne_zero.2 (one_ne_zero (α := ℝ)))
    linarith
  have hprod : (1 + m) ^ 2 < (exp 1 + m) * (exp (-1) + m) := by
    have : exp 1 * exp (-1) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    nlinarith
  have hlog : 2 * log (1 + m) < log (exp 1 + m) + log (exp (-1) + m) := by
    rw [← log_mul (by positivity) (by positivity), ← Nat.cast_ofNat, ← log_pow]
    exact log_lt_log (by positivity) hprod
  nlinarith

end TauCeti
