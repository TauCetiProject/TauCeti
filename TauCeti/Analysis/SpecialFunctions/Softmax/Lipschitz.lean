/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import TauCeti.Analysis.SpecialFunctions.Softmax.Basic
public import TauCeti.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Matrix.Normed

/-!
# Lipschitz bounds for softmax

This file bounds how much softmax outputs change when their inputs change.

Normalized exponential weights define probabilities on a nonempty finite type. The first result
bounds how much the probability of an event changes when the log weights change, as used to
control the dependence of finite Gibbs distributions on their energies.

On `ι → ℝ` with Mathlib's sup norm, the operator norm of a linear map `v ↦ A v` is the sup norm
of the vector of absolute row sums of `A`. Row `i` of the softmax Jacobian
`diagonal p - vecMulVec p p` has absolute sum `2 p_i (1 - p_i)` when `p` is a probability vector
(`TauCeti.sum_abs_softmaxJacobian_apply`), so the Jacobian has operator norm the sup norm of
`i ↦ 2 p_i (1 - p_i)`; for nonempty `ι` this is `max_i 2 p_i (1 - p_i)`. Since
`4 t (1 - t) ≤ 1` for every real `t`, this is at most `1/2`. Taking `p = softmax z` gives the
same statements for the derivative of the softmax map at `z`; for empty `ι` that derivative has
norm `0`.

By the mean value inequality the softmax map is therefore `1/2`-Lipschitz for the sup norm. The
constant is sharp as soon as there are at least two coordinates: at the point whose `i`-th score
is `log (card ι - 1)` and whose other scores are `0`, the `i`-th softmax coordinate is `1/2`, so
the derivative has norm `1/2` there, and a `K`-Lipschitz map has derivatives of norm at most `K`.

## Main results

* `TauCeti.abs_sum_exp_div_sub_sum_exp_div_le` — finite Boltzmann event probabilities change
  by at most one quarter of the width of the changes in their log weights.
* `TauCeti.norm_toContinuousLinearMap_toLin'_softmaxJacobian`: for a probability vector `p`, the
  sup-norm operator norm of `softmaxJacobian p` is the sup norm of `i ↦ 2 p_i (1 - p_i)`.
* `TauCeti.norm_toContinuousLinearMap_toLin'_softmaxJacobian_le`: that operator norm is at most
  `1/2`.
* `TauCeti.norm_fderiv_softmax`, `TauCeti.norm_fderiv_softmax_le`: the same statements for the
  derivative of `softmax` at `z`, with `p = softmax z`.
* `TauCeti.norm_fderiv_softmax_single_log`: with at least two coordinates, the bound is attained
  at `Pi.single i (log (card ι - 1))`.
* `TauCeti.lipschitzWith_softmax`: `softmax` is `1/2`-Lipschitz for the sup norm.
* `TauCeti.inv_two_le_of_lipschitzWith_softmax`: with at least two coordinates, no smaller
  Lipschitz constant works.

## Implementation notes

For a nonempty event with nonempty complement, its Boltzmann probability is the sigmoid of
its log-odds. Log-sum-exp stability and the sigmoid's Lipschitz bound therefore control changes
of these probabilities. The empty and full events are handled directly.

## References

* P. Nair, *Softmax is 1/2-Lipschitz: a tight bound across all ℓp norms*, arXiv:2510.23012,
  2025, Theorem 1 and Proposition 2 (the constant `1/2`, attained for the sup norm at
  `(log (n - 1), 0, …, 0)`).
* B. Gao and L. Pavel, *On the properties of the softmax function with application in game
  theory and reinforcement learning*, arXiv:1704.00805v4, 2018, Proposition 4 (the weaker
  Lipschitz constant `1` for the Euclidean norm, at unit inverse temperature).
-/

public section

noncomputable section

namespace TauCeti

/-- **Boltzmann probabilities under a change of energies.** If the changes `f s - g s` of
log weights lie in `[l, u]`, the normalized exponential probabilities of every event differ
by at most `(u - l) / 4`. In particular a symmetric bound `δ` gives `δ / 2`, while a common
shift has no effect on the probabilities. -/
theorem abs_sum_exp_div_sub_sum_exp_div_le {ι : Type*} [Fintype ι] [Nonempty ι] {f g : ι → ℝ}
    {l u : ℝ} (h : ∀ s, l ≤ f s - g s ∧ f s - g s ≤ u) (A : Finset ι) :
    |(∑ s ∈ A, Real.exp (f s)) / ∑ s, Real.exp (f s) -
        (∑ s ∈ A, Real.exp (g s)) / ∑ s, Real.exp (g s)| ≤ (u - l) / 4 := by
  classical
  have hlu : l ≤ u := (h (Classical.arbitrary ι)).1.trans (h (Classical.arbitrary ι)).2
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simpa using (by linarith : (0 : ℝ) ≤ (u - l) / 4)
  rcases Aᶜ.eq_empty_or_nonempty with hAc | hAc
  · rw [(Finset.compl_eq_empty_iff A).1 hAc,
      div_self (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne',
      div_self (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne']
    simpa using (by linarith : (0 : ℝ) ≤ (u - l) / 4)
  -- The Boltzmann probability of `A` is the sigmoid of the log-odds of `A`.
  have hσ (F : ι → ℝ) : (∑ s ∈ A, Real.exp (F s)) / ∑ s, Real.exp (F s) =
      Real.sigmoid (Real.log (∑ s ∈ A, Real.exp (F s)) - Real.log (∑ s ∈ Aᶜ, Real.exp (F s))) := by
    have hX := Finset.sum_pos (fun s _ ↦ Real.exp_pos (F s)) hA
    have hY := Finset.sum_pos (fun s _ ↦ Real.exp_pos (F s)) hAc
    rw [← Real.log_div hX.ne' hY.ne', Real.sigmoid_log (div_pos hX hY),
      ← Finset.sum_add_sum_compl A]
    field_simp
    ring
  rw [hσ f, hσ g]
  have hL := TauCeti.lipschitzWith_sigmoid.dist_le_mul
    (Real.log (∑ s ∈ A, Real.exp (f s)) - Real.log (∑ s ∈ Aᶜ, Real.exp (f s)))
    (Real.log (∑ s ∈ A, Real.exp (g s)) - Real.log (∑ s ∈ Aᶜ, Real.exp (g s)))
  simp only [Real.dist_eq, NNReal.coe_inv, NNReal.coe_ofNat] at hL
  refine hL.trans ?_
  have h₁ := A.log_sum_exp_sub_log_sum_exp_mem_Icc hA (fun s _ ↦ h s)
  have h₂ := Aᶜ.log_sum_exp_sub_log_sum_exp_mem_Icc hAc (fun s _ ↦ h s)
  have hdiff : |(Real.log (∑ s ∈ A, Real.exp (f s)) - Real.log (∑ s ∈ A, Real.exp (g s))) -
      (Real.log (∑ s ∈ Aᶜ, Real.exp (f s)) - Real.log (∑ s ∈ Aᶜ, Real.exp (g s)))| ≤ u - l := by
    rw [abs_le]
    constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
  rw [sub_sub_sub_comm]
  calc
    _ ≤ 4⁻¹ * (u - l) := mul_le_mul_of_nonneg_left hdiff (by norm_num)
    _ = _ := by ring

open Matrix

variable {ι : Type*} [Fintype ι]

/-- **The norm of the softmax Jacobian.** For a probability vector `p` and the sup norm on
`ι → ℝ`, the operator norm of `softmaxJacobian p` is the sup norm of `i ↦ 2 p_i (1 - p_i)`, that
is the largest of the numbers `2 p_i (1 - p_i)`. -/
theorem norm_toContinuousLinearMap_toLin'_softmaxJacobian [DecidableEq ι] {p : ι → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    ‖LinearMap.toContinuousLinearMap (toLin' (softmaxJacobian p))‖ =
      ‖fun i ↦ 2 * p i * (1 - p i)‖ := by
  rw [toLin'_apply']
  -- The operator norm of `v ↦ A v` is the `L∞` operator norm of `A`, its largest absolute row
  -- sum, which is the sup norm of `|A| *ᵥ 1`.
  open scoped Matrix.Norms.Operator in
  refine (linfty_opNorm_eq_opNorm (softmaxJacobian p)).symm.trans
    ((linfty_opNorm_eq_norm_map_abs_mulVec_one _).trans (congrArg norm (funext fun i ↦ ?_)))
  simp only [mulVec_apply, dotProduct_one, row_apply, map_apply]
  exact sum_abs_softmaxJacobian_apply hp hp1 i

/-- For a probability vector `p` and the sup norm on `ι → ℝ`, the operator norm of
`softmaxJacobian p` is at most `1/2`. -/
theorem norm_toContinuousLinearMap_toLin'_softmaxJacobian_le [DecidableEq ι] {p : ι → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    ‖LinearMap.toContinuousLinearMap (toLin' (softmaxJacobian p))‖ ≤ 2⁻¹ := by
  rw [norm_toContinuousLinearMap_toLin'_softmaxJacobian hp hp1,
    pi_norm_le_iff_of_nonneg (by norm_num)]
  intro i
  have hpi : p i ≤ 1 := hp1 ▸ Finset.single_le_sum (fun j _ ↦ hp j) (Finset.mem_univ i)
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg zero_le_two (hp i)) (sub_nonneg.2 hpi))]
  -- Binary AM–GM: `4 p (1 - p) ≤ (p + (1 - p)) ^ 2 = 1`.
  have h := four_mul_le_sq_add (p i) (1 - p i)
  rw [add_sub_cancel, one_pow] at h
  linarith

/-- **The norm of the softmax derivative.** For the sup norm on `ι → ℝ`, the derivative of the
softmax map at `z` has operator norm equal to the sup norm of `i ↦ 2 p_i (1 - p_i)`, where
`p = softmax z`: the largest of these numbers when `ι` is nonempty, and `0` when `ι` is empty. -/
theorem norm_fderiv_softmax (z : ι → ℝ) :
    ‖fderiv ℝ (softmax : (ι → ℝ) → ι → ℝ) z‖ =
      ‖fun i ↦ 2 * softmax z i * (1 - softmax z i)‖ := by
  classical
  cases isEmpty_or_nonempty ι
  · simp only [norm_of_subsingleton]
  rw [fderiv_softmax]
  exact norm_toContinuousLinearMap_toLin'_softmaxJacobian (fun j ↦ (softmax_pos z j).le)
    (sum_softmax z)

/-- For the sup norm on `ι → ℝ`, the derivative of the softmax map has operator norm at most
`1/2` everywhere. -/
theorem norm_fderiv_softmax_le (z : ι → ℝ) :
    ‖fderiv ℝ (softmax : (ι → ℝ) → ι → ℝ) z‖ ≤ 2⁻¹ := by
  classical
  cases isEmpty_or_nonempty ι
  · simp only [norm_of_subsingleton]
    norm_num
  rw [fderiv_softmax]
  exact norm_toContinuousLinearMap_toLin'_softmaxJacobian_le (fun j ↦ (softmax_pos z j).le)
    (sum_softmax z)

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
      rw [← Pi.apply_single (fun _ (x : ℝ) ↦ Real.exp x - 1) (fun _ ↦ by simp), sub_add_cancel]
    simp only [h, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ, ite_true,
      Real.exp_log hn, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    ring
  rw [softmax_apply, hsum, Pi.single_eq_same, Real.exp_log hn]
  field_simp

/-- **The constant `1/2` is attained.** With at least two coordinates, the derivative of the
softmax map has sup-norm operator norm exactly `1/2` at the point whose `i`-th score is
`log (card ι - 1)` and whose other scores are `0`. -/
@[simp]
theorem norm_fderiv_softmax_single_log (hι : 2 ≤ Fintype.card ι) [DecidableEq ι] (i : ι) :
    ‖fderiv ℝ (softmax : (ι → ℝ) → ι → ℝ) (Pi.single i (Real.log (Fintype.card ι - 1)))‖ =
      2⁻¹ := by
  refine (norm_fderiv_softmax_le _).antisymm ?_
  rw [norm_fderiv_softmax]
  refine le_trans ?_ (norm_le_pi_norm _ i)
  rw [softmax_single_log_self hι i]
  norm_num

/-- **Softmax is `1/2`-Lipschitz** for the sup norm on `ι → ℝ`. -/
theorem lipschitzWith_softmax : LipschitzWith 2⁻¹ (softmax : (ι → ℝ) → ι → ℝ) :=
  lipschitzWith_of_nnNorm_fderiv_le differentiable_softmax fun z ↦
    NNReal.coe_le_coe.mp (by exact_mod_cast norm_fderiv_softmax_le z)

/-- **The constant `1/2` is sharp.** With at least two coordinates, every Lipschitz constant of
the softmax map for the sup norm on `ι → ℝ` is at least `1/2`. -/
theorem inv_two_le_of_lipschitzWith_softmax (hι : 2 ≤ Fintype.card ι) {K : NNReal}
    (hK : LipschitzWith K (softmax : (ι → ℝ) → ι → ℝ)) : 2⁻¹ ≤ K := by
  classical
  obtain ⟨i⟩ : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  refine NNReal.coe_le_coe.mp ?_
  push_cast
  exact (norm_fderiv_softmax_single_log hι i).symm.trans_le (norm_fderiv_le_of_lipschitz ℝ hK)

end TauCeti
