/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Softmax.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Matrix.Normed

/-!
# The softmax map is `1/2`-Lipschitz for the sup norm

On `ι → ℝ` with Mathlib's sup norm, the operator norm of a linear map `v ↦ A v` is the largest
absolute row sum of `A`. Row `i` of the softmax Jacobian `diagonal p - vecMulVec p p` has absolute
sum `2 p_i (1 - p_i)` when `p` is a probability vector, so the derivative of the softmax map at `z`
has operator norm `max_i 2 p_i (1 - p_i)` with `p = softmax z`. Since `4 t (1 - t) ≤ 1` for
every real `t`, this is at most `1/2`.

By the mean value inequality the softmax map is therefore `1/2`-Lipschitz for the sup norm. The
constant is sharp as soon as there are at least two coordinates: at the point whose `i`-th score
is `log (card ι - 1)` and whose other scores are `0`, the `i`-th softmax coordinate is `1/2`, so
the derivative has norm `1/2` there, and a `K`-Lipschitz map has derivatives of norm at most `K`.

## Main results

* `TauCeti.sum_abs_softmaxJacobian_apply`: for a probability vector `p`, row `i` of
  `softmaxJacobian p` has absolute sum `2 p_i (1 - p_i)`.
* `TauCeti.norm_fderiv_softmax`: the sup-norm operator norm of the derivative of `softmax` at `z`
  is the sup norm of `i ↦ 2 p_i (1 - p_i)` with `p = softmax z`.
* `TauCeti.norm_fderiv_softmax_le`: that operator norm is at most `1/2`.
* `TauCeti.norm_fderiv_softmax_single_log`: with at least two coordinates, the bound is attained
  at `Pi.single i (log (card ι - 1))`.
* `TauCeti.lipschitzWith_softmax`: `softmax` is `1/2`-Lipschitz for the sup norm.
* `TauCeti.inv_two_le_of_lipschitzWith_softmax`: with at least two coordinates, no smaller
  Lipschitz constant works.

## References

* P. Nair, *Softmax is 1/2-Lipschitz: a tight bound across all ℓp norms*, arXiv:2510.23012,
  2025, Theorem 1 and Proposition 2 (the constant `1/2`, attained for the sup norm at
  `(log (n - 1), 0, …, 0)`).
* B. Gao and L. Pavel, *On the properties of the softmax function with application in game
  theory and reinforcement learning*, arXiv:1704.00805, 2017, Proposition 4 (the weaker
  constant `1`).
-/

public section

noncomputable section

namespace TauCeti

open Matrix

variable {ι : Type*} [Fintype ι]

/-- For a probability vector `p`, the absolute values of the entries in row `i` of the softmax
Jacobian `diagonal p - vecMulVec p p` sum to `2 p_i (1 - p_i)`. -/
theorem sum_abs_softmaxJacobian_apply [DecidableEq ι] {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hp1 : ∑ i, p i = 1) (i : ι) :
    ∑ j, |softmaxJacobian p i j| = 2 * p i * (1 - p i) := by
  have hpi : p i ≤ 1 := hp1 ▸ Finset.single_le_sum (fun j _ ↦ hp j) (Finset.mem_univ i)
  -- `|δ_ij - p_j| = p_j + δ_ij (1 - 2 p_j)` in both cases `j = i` and `j ≠ i`.
  have hrow (j : ι) : |softmaxJacobian p i j| =
      p i * (p j + if i = j then 1 - 2 * p j else 0) := by
    rw [softmaxJacobian_apply, abs_mul, abs_of_nonneg (hp i)]
    split_ifs with h
    · subst h
      rw [abs_of_nonneg (sub_nonneg.2 hpi)]
      ring
    · rw [zero_sub, abs_neg, abs_of_nonneg (hp j), add_zero]
  simp only [hrow, ← Finset.mul_sum, Finset.sum_add_distrib, hp1, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  ring

/-- **The norm of the softmax Jacobian.** For the sup norm on `ι → ℝ`, the derivative of the
softmax map at `z` has operator norm equal to the largest of the numbers `2 p_i (1 - p_i)`, where
`p = softmax z`. -/
theorem norm_fderiv_softmax (z : ι → ℝ) :
    ‖fderiv ℝ (softmax : (ι → ℝ) → ι → ℝ) z‖ =
      ‖fun i ↦ 2 * softmax z i * (1 - softmax z i)‖ := by
  classical
  cases isEmpty_or_nonempty ι
  · simp only [norm_of_subsingleton]
  open scoped Matrix.Norms.Operator in
  -- The operator norm of `v ↦ A v` is the largest absolute row sum of `A`, the sup norm of
  -- `|A| *ᵥ 1`.
  rw [← linfty_opNorm_toMatrix, fderiv_softmax, LinearMap.coe_toContinuousLinearMap,
    toLin'_apply', toMatrix'_mulVecLin, linfty_opNorm_eq_norm_map_abs_mulVec_one]
  congr 1
  funext i
  simp only [mulVec, dotProduct, map_apply, Pi.one_apply, mul_one]
  exact sum_abs_softmaxJacobian_apply (fun j ↦ (softmax_pos z j).le) (sum_softmax z) i

/-- For the sup norm on `ι → ℝ`, the derivative of the softmax map has operator norm at most
`1/2` everywhere. -/
theorem norm_fderiv_softmax_le (z : ι → ℝ) :
    ‖fderiv ℝ (softmax : (ι → ℝ) → ι → ℝ) z‖ ≤ 2⁻¹ := by
  rw [norm_fderiv_softmax, pi_norm_le_iff_of_nonneg (by norm_num)]
  intro i
  -- `2 p_i (1 - p_i)` is a sum of absolute values, hence nonnegative.
  have h0 : 0 ≤ 2 * softmax z i * (1 - softmax z i) := by
    classical
    have : Nonempty ι := ⟨i⟩
    rw [← sum_abs_softmaxJacobian_apply (fun j ↦ (softmax_pos z j).le) (sum_softmax z) i]
    exact Finset.sum_nonneg fun j _ ↦ abs_nonneg _
  rw [Real.norm_of_nonneg h0]
  nlinarith [sq_nonneg (2 * softmax z i - 1)]

/-- With at least two coordinates, the `i`-th softmax coordinate at the point whose `i`-th score
is `log (card ι - 1)` and whose other scores are `0` is `1/2`. -/
private theorem softmax_single_log_self (hι : 2 ≤ Fintype.card ι) [DecidableEq ι] (i : ι) :
    softmax (Pi.single i (Real.log (Fintype.card ι - 1))) i = 2⁻¹ := by
  have hn : (0 : ℝ) < Fintype.card ι - 1 := by
    rw [sub_pos, Nat.one_lt_cast]
    omega
  -- `exp (Pi.single i a j) - 1 = Pi.single i (exp a - 1) j`, so the denominator is
  -- `(exp a - 1) + card ι = 2 (card ι - 1)`.
  have hsum : ∑ j, Real.exp ((Pi.single i (Real.log (Fintype.card ι - 1)) : ι → ℝ) j) =
      2 * (Fintype.card ι - 1) := by
    have h (j : ι) : Real.exp ((Pi.single i (Real.log (Fintype.card ι - 1)) : ι → ℝ) j) =
        (Pi.single i (Real.exp (Real.log (Fintype.card ι - 1)) - 1) : ι → ℝ) j + 1 := by
      by_cases hj : j = i
      · subst hj
        simp
      · simp [Pi.single_eq_of_ne hj]
    simp only [h, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ, ite_true,
      Real.exp_log hn, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    ring
  rw [softmax_apply, hsum, Pi.single_eq_same, Real.exp_log hn]
  field_simp

/-- **The constant `1/2` is attained.** With at least two coordinates, the derivative of the
softmax map has sup-norm operator norm exactly `1/2` at the point whose `i`-th score is
`log (card ι - 1)` and whose other scores are `0`. -/
theorem norm_fderiv_softmax_single_log (hι : 2 ≤ Fintype.card ι) [DecidableEq ι] (i : ι) :
    ‖fderiv ℝ (softmax : (ι → ℝ) → ι → ℝ) (Pi.single i (Real.log (Fintype.card ι - 1)))‖ =
      2⁻¹ := by
  refine (norm_fderiv_softmax_le _).antisymm ?_
  rw [norm_fderiv_softmax]
  refine le_trans ?_ (norm_le_pi_norm _ i)
  rw [softmax_single_log_self hι i]
  norm_num

/-- **Softmax is `1/2`-Lipschitz** for the sup norm on `ι → ℝ`. -/
theorem lipschitzWith_softmax : LipschitzWith 2⁻¹ (softmax : (ι → ℝ) → ι → ℝ) := by
  refine lipschitzWith_of_nnNorm_fderiv_le differentiable_softmax fun z ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_inv, NNReal.coe_ofNat]
  exact norm_fderiv_softmax_le z

/-- **The constant `1/2` is sharp.** With at least two coordinates, every Lipschitz constant of
the softmax map for the sup norm on `ι → ℝ` is at least `1/2`. -/
theorem inv_two_le_of_lipschitzWith_softmax (hι : 2 ≤ Fintype.card ι) {K : NNReal}
    (hK : LipschitzWith K (softmax : (ι → ℝ) → ι → ℝ)) : 2⁻¹ ≤ K := by
  classical
  obtain ⟨i⟩ : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  rw [← NNReal.coe_le_coe, NNReal.coe_inv, NNReal.coe_ofNat,
    ← norm_fderiv_softmax_single_log hι i]
  exact norm_fderiv_le_of_lipschitz ℝ hK

end TauCeti
