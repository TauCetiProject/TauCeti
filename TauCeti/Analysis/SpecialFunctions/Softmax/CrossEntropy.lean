/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Softmax.Basic
public import TauCeti.Topology.Algebra.Module.Matrix
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import TauCeti.Analysis.Convex.Function.Basic
import TauCeti.Analysis.Convex.Strong
import TauCeti.Analysis.SpecialFunctions.Log.SoftMaximum
import TauCeti.Analysis.SpecialFunctions.Log.SumExp.Convexity
import TauCeti.Statistics.ExponentialFamily.Basic

/-!
# The cross-entropy of softmax scores: gradient, convexity and minimizers

For a label vector `y : ι → ℝ` and scores `z : ι → ℝ`, the cross-entropy is
`TauCeti.crossEntropy y z = -∑ i, y i * log (softmax z i)`. For a probability vector `y` this is
the standard loss of a softmax classifier; the definition extends the same formula to arbitrary
real labels, which may have negative coordinates. Since
`log (softmax z i) = z i - log (∑ j, exp (z j))` (`TauCeti.log_softmax`), it equals
`(∑ j, y j) * log (∑ j, exp (z j)) - y ⬝ᵥ z`: a multiple of the log-sum-exp function minus a
linear function (for an empty index type both sides are `0`, as `Real.log 0 = 0`). The
log-sum-exp function has gradient `softmax z`
(`Finset.hasFDerivAt_log_sum_exp`) and is convex (`Finset.convexOn_log_sum_exp`), so the
cross-entropy has gradient `(∑ j, y j) • softmax z - y`, and it is convex whenever
`∑ j, y j ≥ 0`. The sign condition is sharp: with at least two classes and `∑ j, y j < 0` the
cross-entropy is not convex.

A convex function differentiable on the whole space has its unconstrained minimizers exactly
where its gradient vanishes, so when `∑ j, y j ≥ 0` the minimizers of the cross-entropy over all
scores are the scores `z` with `(∑ j, y j) • softmax z = y`; for a probability vector `y` these
are the scores with `softmax z = y`. Every coordinate of a softmax is positive, so when
`∑ j, y j > 0` a minimizer exists exactly when every `y i` is positive, and then
`fun i ↦ log (y i)` is one. In particular the cross-entropy against a one-hot label on at least
two classes has no minimizer.

## Main definitions

* `TauCeti.crossEntropy`: the cross-entropy `-∑ i, y i * log (softmax z i)`.

## Main results

* `TauCeti.crossEntropy_add_const`: adding the same constant to every score does not change the
  cross-entropy.
* `TauCeti.hasFDerivAt_crossEntropy`, `TauCeti.fderiv_crossEntropy_apply`: the gradient of the
  cross-entropy in the scores is `(∑ j, y j) • softmax z - y`.
* `TauCeti.convexOn_crossEntropy`: the cross-entropy is convex in the scores when
  `∑ j, y j ≥ 0`.
* `TauCeti.not_convexOn_crossEntropy`: it is not convex when `∑ j, y j < 0` and there are at
  least two classes.
* `TauCeti.isMinOn_crossEntropy_iff_smul_softmax_eq`, `TauCeti.isMinOn_crossEntropy_iff`: when
  `∑ j, y j ≥ 0`, the minimizers of the cross-entropy are the scores `z` with
  `(∑ j, y j) • softmax z = y`, and they are the scores with `softmax z = y` when
  `∑ j, y j = 1`.
* `TauCeti.exists_isMinOn_crossEntropy_iff`: for a label of positive total mass, the
  cross-entropy has a minimizer exactly when every coordinate of the label is positive.
* `TauCeti.not_exists_isMinOn_crossEntropy_single`: with at least two classes, a one-hot label
  has no minimizing scores.

## References

* I. Goodfellow, Y. Bengio and A. Courville, *Deep Learning*, MIT Press, 2016, §6.2.2.3,
  equation (6.30); §3.13, pp. 72–73, equation (3.51), and §6.2.1.1, p. 175, for the minimizers.
* P. Nair, *Softmax is 1/2-Lipschitz: a tight bound across all ℓp norms*, arXiv:2510.23012v1,
  2025, Section 1: softmax values never lie on the boundary of the simplex.
* B. Gao and L. Pavel, *On the properties of the softmax function with application in game
  theory and reinforcement learning*, arXiv:1704.00805v4, 2018, Proposition 1 and Lemma 4.
* Prior formalizations: `Cslib.MachineLearning.LogisticRegression.hasFDerivAt_crossEntropy` and
  `Cslib.MachineLearning.LogisticRegression.convexOn_crossEntropy` in
  `CSLibExt/MachineLearning/Discriminative/LogisticRegression.lean` of
  facebookresearch/atlas-lean (commit f99a5a5dc) prove `TauCeti.hasFDerivAt_crossEntropy` and
  `TauCeti.convexOn_crossEntropy` in the one-hot case, where `y` is the indicator of one class.
  The same development proves the log-sum-exp steps as `Real.hasFDerivAt_logSumExp` and
  `Real.convexOn_logSumExp`, and the gradient through `Real.log_softmax`, the analogue of
  `TauCeti.log_softmax`. `softmaxCE_grad` in `LeanMlir/Proofs/Architectures/Softmax.lean` of
  brettkoonce/lean4-mlir (commit 855ff2a5) proves the one-hot case of
  `TauCeti.hasFDerivAt_crossEntropy`, the gradient `softmax z - y` for the indicator `y` of one
  class, on its own vector type over Mathlib's `fderiv`.
-/

public section

noncomputable section

namespace TauCeti

open Matrix MeasureTheory Real

variable {ι : Type*} [Fintype ι]

/-- The cross-entropy `-∑ i, y i * log (softmax z i)` of scores `z` against a label vector `y`.
The label is arbitrary; for a probability vector `y` this is the cross-entropy of the
distribution `y` relative to `softmax z`. -/
def crossEntropy (y z : ι → ℝ) : ℝ :=
  -∑ i, y i * log (softmax z i)

/-- `crossEntropy y z` is `-∑ i, y i * log (softmax z i)`. -/
theorem crossEntropy_def (y z : ι → ℝ) :
    crossEntropy y z = -∑ i, y i * log (softmax z i) := by
  rw [crossEntropy.eq_def]

/-- The cross-entropy does not change when the same constant is added to every score. -/
@[simp]
theorem crossEntropy_add_const (y z : ι → ℝ) (c : ℝ) :
    crossEntropy y (fun i ↦ z i + c) = crossEntropy y z := by
  rw [crossEntropy_def, crossEntropy_def, softmax_add_const]

/-- The cross-entropy is the total label mass times log-sum-exp, minus the linear function
`y ⬝ᵥ z`. -/
theorem crossEntropy_eq_sum_mul_log_sum_exp_sub_dotProduct (y z : ι → ℝ) :
    crossEntropy y z = (∑ j, y j) * log (∑ j, exp (z j)) - y ⬝ᵥ z := by
  simp only [crossEntropy_def, log_softmax, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul,
    dotProduct]
  ring

/-- **The gradient of the cross-entropy.** The derivative of `crossEntropy y` at `z` is the dot
product with `(∑ j, y j) • softmax z - y`. -/
theorem hasFDerivAt_crossEntropy (y z : ι → ℝ) :
    HasFDerivAt (crossEntropy y) (dotProductCLM ((∑ j, y j) • softmax z - y)) z := by
  -- The `univ` projection sum in the log-sum-exp derivative is the dot product with `softmax z`.
  have hlse : HasFDerivAt (fun z : ι → ℝ ↦ log (∑ j, exp (z j))) (dotProductCLM (softmax z)) z :=
    (Finset.univ.hasFDerivAt_log_sum_exp z).congr_fderiv (ContinuousLinearMap.ext fun v ↦ by
      simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, ContinuousLinearMap.proj_apply,
        smul_eq_mul, ← softmax_apply, dotProductCLM_apply, dotProduct])
  have h := (hlse.const_mul (∑ j, y j)).sub (dotProductCLM y).hasFDerivAt
  rw [funext (crossEntropy_eq_sum_mul_log_sum_exp_sub_dotProduct y)]
  refine (h.congr_of_eventuallyEq (.of_forall fun w ↦ by
    rw [Pi.sub_apply, dotProductCLM_apply])).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  rw [sub_apply, smul_apply, dotProductCLM_apply, dotProductCLM_apply, dotProductCLM_apply,
    sub_dotProduct, smul_dotProduct]

/-- The directional derivative of the cross-entropy is the dot product with its gradient
`(∑ j, y j) • softmax z - y`. -/
theorem fderiv_crossEntropy_apply (y z v : ι → ℝ) :
    fderiv ℝ (crossEntropy y) z v = ((∑ j, y j) • softmax z - y) ⬝ᵥ v := by
  rw [(hasFDerivAt_crossEntropy y z).fderiv, dotProductCLM_apply]

/-- The cross-entropy is differentiable in the scores. -/
theorem differentiable_crossEntropy (y : ι → ℝ) : Differentiable ℝ (crossEntropy y) :=
  fun z ↦ (hasFDerivAt_crossEntropy y z).differentiableAt

/-- **Convexity of the cross-entropy.** If the label has nonnegative total mass, the
cross-entropy is a convex function of the scores. -/
theorem convexOn_crossEntropy {y : ι → ℝ} (hy : 0 ≤ ∑ j, y j) :
    ConvexOn ℝ Set.univ (crossEntropy y) := by
  have hlin : ConcaveOn ℝ Set.univ fun z : ι → ℝ ↦ y ⬝ᵥ z :=
    ((dotProductBilin ℝ ℝ y).concaveOn convex_univ).congr fun z _ ↦
      dotProductBilin_apply_apply ℝ ℝ y z
  rw [funext (crossEntropy_eq_sum_mul_log_sum_exp_sub_dotProduct y)]
  exact (Finset.univ.convexOn_log_sum_exp.smul hy).sub hlin

/-- **The sign condition is sharp.** With at least two classes, if the label has negative total
mass, the cross-entropy is not a convex function of the scores. -/
theorem not_convexOn_crossEntropy [Nontrivial ι] {y : ι → ℝ} (hy : ∑ j, y j < 0) :
    ¬ ConvexOn ℝ Set.univ (crossEntropy y) := by
  classical
  intro h
  obtain ⟨a⟩ := (inferInstance : Nonempty ι)
  obtain ⟨b, hba⟩ := exists_ne a
  -- Along the scores `Pi.single a t`, log-sum-exp is the log partition function of the counting
  -- measure on `ι` with the indicator of `a` as statistic, which is strictly midpoint convex.
  let : MeasurableSpace ι := ⊤
  let T : ι → ℝ := Pi.single a 1
  have hval (t : ℝ) : crossEntropy y (Pi.single a t) =
      (∑ j, y j) * logPartition Measure.count T t - y a * t := by
    have hsum : ∑ j, exp ((Pi.single a t : ι → ℝ) j) =
        ∫ j, exp (inner ℝ t (T j)) ∂Measure.count := by
      rw [integral_count]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rcases eq_or_ne j a with rfl | hj <;> simp [T, *]
    rw [crossEntropy_eq_sum_mul_log_sum_exp_sub_dotProduct, hsum, dotProduct_single,
      logPartition_def]
  have hmin : IsMinimalExponentialFamily Measure.count T := by
    refine isMinimalExponentialFamily_iff.2 fun u hu c hc ↦ ?_
    rw [Measure.ae_count_iff] at hc
    have ha := hc a
    have hb := hc b
    simp [T, hba] at ha hb
    exact hu (ha.trans hb.symm)
  have hspace (t : ℝ) : t ∈ naturalParameterSpace Measure.count T :=
    mem_naturalParameterSpace.2 .of_finite
  have hlt := hmin.logPartition_midpoint_lt (hspace 1) (hspace (-1)) (by norm_num)
  rw [midpoint_self_neg] at hlt
  have hmid := h.map_midpoint_le (Set.mem_univ (Pi.single a (1 : ℝ)))
    (Set.mem_univ (Pi.single a (-1 : ℝ)))
  rw [Pi.single_neg, midpoint_self_neg, ← Pi.single_zero a, ← Pi.single_neg, hval, hval,
    hval] at hmid
  simp only [midpoint_eq_smul_add, smul_eq_mul, invOf_eq_inv] at hmid hlt
  linarith [mul_lt_mul_of_neg_left hlt hy]

/-! ### Minimizers -/

/-- **Minimizers of the cross-entropy.** If the label has nonnegative total mass, a score vector
`z` minimizes `crossEntropy y` exactly when the gradient vanishes there, that is when
`(∑ j, y j) • softmax z = y`. -/
theorem isMinOn_crossEntropy_iff_smul_softmax_eq {y : ι → ℝ} (hy : 0 ≤ ∑ j, y j) (z : ι → ℝ) :
    IsMinOn (crossEntropy y) Set.univ z ↔ (∑ j, y j) • softmax z = y := by
  have hd := hasFDerivAt_crossEntropy y z
  refine ⟨fun h ↦ ?_, fun h ↦ fun w _ ↦ ?_⟩
  · have h0 := DFunLike.congr_fun ((h.isLocalMin Filter.univ_mem).hasFDerivAt_eq_zero hd)
      ((∑ j, y j) • softmax z - y)
    rw [dotProductCLM_apply, zero_apply, dotProduct_self_eq_zero] at h0
    exact sub_eq_zero.1 h0
  · have hle := (convexOn_crossEntropy hy).add_le_of_hasFDerivWithinAt (Set.mem_univ z)
      (Set.mem_univ w) hd.hasFDerivWithinAt
    rwa [dotProductCLM_apply, h, sub_self, zero_dotProduct, add_zero] at hle

/-- **Minimizers of the cross-entropy against a probability vector.** If the label has total
mass one, a score vector `z` minimizes `crossEntropy y` exactly when `softmax z = y`. -/
theorem isMinOn_crossEntropy_iff {y : ι → ℝ} (hy : ∑ j, y j = 1) (z : ι → ℝ) :
    IsMinOn (crossEntropy y) Set.univ z ↔ softmax z = y := by
  rw [isMinOn_crossEntropy_iff_smul_softmax_eq (zero_le_one.trans hy.ge), hy, one_smul]

/-- **Existence of a minimizer.** If the label has positive total mass, the cross-entropy
`crossEntropy y` has a global minimizer on the whole score space exactly when every coordinate of
`y` is positive. In particular, for a probability vector `y` with some `y i = 0` the
cross-entropy has no minimizer. -/
theorem exists_isMinOn_crossEntropy_iff {y : ι → ℝ} (hy : 0 < ∑ j, y j) :
    (∃ z, IsMinOn (crossEntropy y) Set.univ z) ↔ ∀ i, 0 < y i := by
  simp_rw [isMinOn_crossEntropy_iff_smul_softmax_eq hy.le]
  refine ⟨fun ⟨z, hz⟩ i ↦ ?_, fun h ↦ ⟨fun i ↦ log (y i), ?_⟩⟩
  · rw [← hz, Pi.smul_apply, smul_eq_mul]
    exact mul_pos hy (softmax_pos z i)
  · rw [softmax_log h]
    funext i
    rw [Pi.smul_apply, smul_eq_mul, mul_div_cancel₀ _ hy.ne']

/-- **A one-hot label has no minimizing scores.** With at least two classes, the cross-entropy
against the indicator of one class has no minimizer. -/
theorem not_exists_isMinOn_crossEntropy_single [DecidableEq ι] [Nontrivial ι] (a : ι) :
    ¬ ∃ z, IsMinOn (crossEntropy (Pi.single a 1)) Set.univ z := by
  obtain ⟨b, hba⟩ := exists_ne a
  rw [exists_isMinOn_crossEntropy_iff (by simp)]
  intro h
  simpa [hba] using h b

end TauCeti
