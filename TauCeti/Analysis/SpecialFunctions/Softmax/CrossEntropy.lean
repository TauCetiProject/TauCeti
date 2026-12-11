/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Softmax.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The softmax cross-entropy: gradient and convexity

The cross-entropy `TauCeti.crossEntropy y z = -∑ i, y i * log (softmax z i)` of a score vector
`z : ι → ℝ` against a label vector `y : ι → ℝ` is the loss of a softmax classifier. Since
`log (softmax z i) = z i - log (∑ j, exp (z j))`, it equals
`(∑ j, y j) * log (∑ j, exp (z j)) - ∑ i, y i * z i`: a multiple of log-sum-exp minus a linear
function of the scores. The softmax map is the gradient of log-sum-exp, so the gradient of the
cross-entropy in the scores is `(∑ j, y j) • softmax z - y`, and log-sum-exp is convex, so the
cross-entropy is convex in the scores whenever `∑ j, y j ≥ 0`. A label may have negative
coordinates; a probability vector `y` gives the familiar gradient `softmax z - y`.

The sign condition is sharp: with at least two classes, a label with negative coordinate sum
gives a cross-entropy that is not convex, because log-sum-exp is not affine along the line
`t ↦ Pi.single a t`.

## Main definitions

* `TauCeti.crossEntropy`: the softmax cross-entropy of scores against a label vector.

## Main results

* `TauCeti.log_softmax`: `log (softmax z i) = z i - log (∑ j, exp (z j))`.
* `TauCeti.crossEntropy_eq_mul_log_sum_exp_sub`: the cross-entropy is
  `(∑ j, y j) * log (∑ j, exp (z j)) - ∑ i, y i * z i`.
* `TauCeti.hasFDerivAt_log_sum_exp`: the softmax map is the gradient of log-sum-exp.
* `TauCeti.hasFDerivAt_crossEntropy`: the gradient of the cross-entropy in the scores is
  `(∑ j, y j) • softmax z - y`.
* `TauCeti.convexOn_crossEntropy`: the cross-entropy is convex in the scores when
  `∑ j, y j ≥ 0`.
* `TauCeti.convexOn_crossEntropy_iff`: with at least two classes, it is convex exactly when
  `∑ j, y j ≥ 0`.

## References

* I. Goodfellow, Y. Bengio and A. Courville, *Deep Learning*, MIT Press, 2016, §6.2.2.3,
  equation (6.30).
* B. Gao and L. Pavel, *On the properties of the softmax function with application in game
  theory and reinforcement learning*, arXiv:1704.00805, 2017, Proposition 1 and Lemma 4.
-/

public section

noncomputable section

namespace TauCeti

variable {ι : Type*} [Fintype ι]

/-- The softmax cross-entropy `-∑ i, y i * log (softmax z i)` of scores `z` against a label
vector `y`. The label need not be a probability vector. -/
def crossEntropy (y z : ι → ℝ) : ℝ :=
  -∑ i, y i * Real.log (softmax z i)

/-- `crossEntropy y z` is `-∑ i, y i * log (softmax z i)`. -/
theorem crossEntropy_def (y z : ι → ℝ) :
    crossEntropy y z = -∑ i, y i * Real.log (softmax z i) := by
  rw [crossEntropy.eq_def]

/-- **The log-softmax.** `log (softmax z i) = z i - log (∑ j, exp (z j))`. -/
theorem log_softmax (z : ι → ℝ) (i : ι) :
    Real.log (softmax z i) = z i - Real.log (∑ j, Real.exp (z j)) := by
  rw [softmax_apply, Real.log_div (Real.exp_pos _).ne'
    (Finset.univ.sum_exp_pos ⟨i, Finset.mem_univ i⟩ z).ne', Real.log_exp]

/-- The cross-entropy is a multiple of log-sum-exp minus a linear function of the scores:
`crossEntropy y z = (∑ j, y j) * log (∑ j, exp (z j)) - ∑ i, y i * z i`. -/
theorem crossEntropy_eq_mul_log_sum_exp_sub (y z : ι → ℝ) :
    crossEntropy y z = (∑ j, y j) * Real.log (∑ j, Real.exp (z j)) - ∑ i, y i * z i := by
  simp only [crossEntropy_def, log_softmax, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
  ring

/-- The cross-entropy does not change when the same constant is added to every score. -/
@[simp]
theorem crossEntropy_add_const (y z : ι → ℝ) (c : ℝ) :
    crossEntropy y (fun i ↦ z i + c) = crossEntropy y z := by
  rw [crossEntropy_def, crossEntropy_def, softmax_add_const]

/-- **Softmax is the gradient of log-sum-exp.** The derivative of
`z ↦ log (∑ j, exp (z j))` at `z` is `v ↦ ∑ i, softmax z i * v i`. -/
theorem hasFDerivAt_log_sum_exp (z : ι → ℝ) :
    HasFDerivAt (fun z : ι → ℝ ↦ Real.log (∑ j, Real.exp (z j)))
      (∑ i, softmax z i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i) z := by
  cases isEmpty_or_nonempty ι
  · simp only [Finset.univ_eq_empty, Finset.sum_empty, Real.log_zero]
    exact hasFDerivAt_const 0 z
  have hden : HasFDerivAt (fun z : ι → ℝ ↦ ∑ j, Real.exp (z j))
      (∑ j, Real.exp (z j) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j) z :=
    HasFDerivAt.fun_sum fun j _ ↦ (hasFDerivAt_apply j z).exp
  refine (hden.log (Finset.univ.sum_exp_pos Finset.univ_nonempty z).ne').congr_fderiv ?_
  simp only [Finset.smul_sum, smul_smul, softmax_apply, div_eq_inv_mul]

/-- **The gradient of the cross-entropy.** The derivative of `crossEntropy y` at the scores `z`
is `v ↦ ∑ i, ((∑ j, y j) * softmax z i - y i) * v i`: the gradient is
`(∑ j, y j) • softmax z - y`. -/
theorem hasFDerivAt_crossEntropy (y z : ι → ℝ) :
    HasFDerivAt (crossEntropy y)
      (∑ i, ((∑ j, y j) * softmax z i - y i) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i) z := by
  have hlin : HasFDerivAt (fun z : ι → ℝ ↦ ∑ i, y i * z i)
      (∑ i, y i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i) z :=
    HasFDerivAt.fun_sum fun i _ ↦ (hasFDerivAt_apply i z).const_mul (y i)
  rw [funext (crossEntropy_eq_mul_log_sum_exp_sub y)]
  refine (((hasFDerivAt_log_sum_exp z).const_mul (∑ j, y j)).sub hlin).congr_fderiv ?_
  simp only [Finset.smul_sum, smul_smul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ (sub_smul _ _ _).symm

/-- The cross-entropy is differentiable in the scores. -/
theorem differentiable_crossEntropy (y : ι → ℝ) : Differentiable ℝ (crossEntropy y) :=
  fun z ↦ (hasFDerivAt_crossEntropy y z).differentiableAt

/-- The derivative of the cross-entropy at `z` in the direction `v` is
`∑ i, ((∑ j, y j) * softmax z i - y i) * v i`. -/
theorem fderiv_crossEntropy_apply (y z v : ι → ℝ) :
    fderiv ℝ (crossEntropy y) z v = ∑ i, ((∑ j, y j) * softmax z i - y i) * v i := by
  rw [(hasFDerivAt_crossEntropy y z).fderiv]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]

/-- **The cross-entropy is convex.** For a label vector `y` with `∑ j, y j ≥ 0`, the
cross-entropy `crossEntropy y` is a convex function of the scores on all of `ι → ℝ`. -/
theorem convexOn_crossEntropy {y : ι → ℝ} (hy : 0 ≤ ∑ j, y j) :
    ConvexOn ℝ Set.univ (crossEntropy y) := by
  have hlin : ConcaveOn ℝ Set.univ fun z : ι → ℝ ↦ ∑ i, y i * z i :=
    (∑ i, y i • LinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).concaveOn convex_univ |>.congr
      fun z _ ↦ by simp
  rw [funext (crossEntropy_eq_mul_log_sum_exp_sub y)]
  exact ((Finset.univ.convexOn_log_sum_exp).smul hy).sub hlin

/-- Along the line `t ↦ Pi.single a t` the sum of exponentials is `exp t + (card ι - 1)`. -/
private theorem sum_exp_single [DecidableEq ι] (a : ι) (t : ℝ) :
    ∑ j, Real.exp ((Pi.single a t : ι → ℝ) j) = Real.exp t + (Fintype.card ι - 1) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), Pi.single_eq_same,
    Finset.sum_congr rfl fun j hj ↦ by
      rw [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj), Real.exp_zero],
    Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
    nsmul_eq_mul, mul_one, Nat.cast_sub (Fintype.card_pos_iff.2 ⟨a⟩), Nat.cast_one]

/-- **The sign condition is sharp.** With at least two classes, the cross-entropy against a
label vector `y` is convex in the scores if and only if `∑ j, y j ≥ 0`. -/
theorem convexOn_crossEntropy_iff [Nontrivial ι] {y : ι → ℝ} :
    ConvexOn ℝ Set.univ (crossEntropy y) ↔ 0 ≤ ∑ j, y j := by
  classical
  refine ⟨fun h ↦ ?_, convexOn_crossEntropy⟩
  by_contra hy
  rw [not_le] at hy
  obtain ⟨a⟩ : Nonempty ι := inferInstance
  -- Midpoint convexity between `0` and `Pi.single a 2` fails: with `m = card ι - 1 ≥ 1` and
  -- `E = exp 1`, `(E + m) ^ 2 < (1 + m) (E ^ 2 + m)` since the difference is `m (E - 1) ^ 2`.
  have hm : (1 : ℝ) ≤ Fintype.card ι - 1 := by
    have : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast (Fintype.one_lt_card : 1 < _)
    linarith
  have hE : 1 < Real.exp 1 := Real.one_lt_exp_iff.2 one_pos
  have hmid := h.2 (Set.mem_univ 0) (Set.mem_univ (Pi.single a 2)) (by norm_num : (0 : ℝ) ≤ 2⁻¹)
    (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
  have hpt : (2⁻¹ : ℝ) • (0 : ι → ℝ) + (2⁻¹ : ℝ) • Pi.single a 2 = Pi.single a 1 := by
    rw [smul_zero, zero_add, ← Pi.single_smul, smul_eq_mul]
    norm_num
  have hval (t : ℝ) : crossEntropy y (Pi.single a t) =
      (∑ j, y j) * Real.log (Real.exp t + (Fintype.card ι - 1)) - y a * t := by
    have hlin : ∑ i, y i * (Pi.single a t : ι → ℝ) i = y a * t := by
      simp [Pi.single_apply]
    rw [crossEntropy_eq_mul_log_sum_exp_sub, sum_exp_single, hlin]
  rw [hpt, ← Pi.single_zero a, hval, hval, hval, Real.exp_zero, smul_eq_mul, smul_eq_mul] at hmid
  have hpos (t : ℝ) : 0 < Real.exp t + (Fintype.card ι - 1) := by positivity
  have hlog : Real.log ((Real.exp 1 + (Fintype.card ι - 1)) ^ 2) <
      Real.log ((1 + (Fintype.card ι - 1)) * (Real.exp 2 + (Fintype.card ι - 1))) := by
    refine Real.log_lt_log (pow_pos (hpos 1) 2) ?_
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [mul_pos (by linarith : (0 : ℝ) < Fintype.card ι - 1)
      (pow_pos (sub_pos.2 hE) 2)]
  rw [Real.log_pow, Real.log_mul (by linarith) (hpos 2).ne'] at hlog
  push_cast at hlog
  nlinarith

end TauCeti
