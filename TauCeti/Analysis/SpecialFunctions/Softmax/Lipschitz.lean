/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import TauCeti.Analysis.SpecialFunctions.Softmax.Basic
public import TauCeti.Analysis.SpecialFunctions.Softmax.CrossEntropy
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import TauCeti.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Algebra.Spectrum
import TauCeti.Algebra.BigOperators.Ring.Finset
import TauCeti.Analysis.Matrix.EntrywiseOpNorm
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Normed.Group.Pi
import TauCeti.Combinatorics.WeightedGraph.Laplacian.Spectrum
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Lipschitz bounds for softmax and the cross-entropy gradient

This file proves Lipschitz-type bounds for normalized exponential weights: the softmax map is
`1/2`-Lipschitz both for the sup norm on `ι → ℝ` and for the Euclidean norm, where it is the map
`TauCeti.softmaxL2` on `EuclideanSpace ℝ ι`, and finite Boltzmann event probabilities depend
Lipschitz-continuously on the log weights. With at least two coordinates no smaller constant
works for either norm.

The gradient of the cross-entropy `TauCeti.crossEntropy y` in the scores is
`(∑ j, y j) • softmax z - y` (`TauCeti.hasFDerivAt_crossEntropy`), so the gradients at two
score vectors differ by `(∑ j, y j) • (softmax z - softmax w)`. Hence the gradient is
`|∑ j, y j| / 2`-Lipschitz for the sup norm and for the Euclidean norm, which for a probability
vector `y` is the constant `1/2`. When `∑ j, y j ≠ 0`, dividing this difference of gradients by
`∑ j, y j` gives the difference `softmax z - softmax w`, so a `K`-Lipschitz gradient makes softmax
`K / |∑ j, y j|`-Lipschitz; with at least two classes the constant is therefore sharp for both
norms. When `∑ j, y j = 0` the gradient is the constant `-y`, and the constant `0` is optimal.

## The softmax map is `1/2`-Lipschitz for the sup norm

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

## The softmax map is `1/2`-Lipschitz for the Euclidean norm

The Jacobian is symmetric, so the same absolute row sums bound its Euclidean operator norm by
`1/2` (`Matrix.IsHermitian.l2_opNorm_le_of_row_sum_le`). Here the two norms behave differently at
the extremes: for the Euclidean norm the derivative has norm `1/2` only in dimension two, at the
points with equal coordinates. The Jacobian is positive semidefinite, its quadratic form being the
variance `∑ i, p_i v_i ^ 2 - (∑ i, p_i v_i) ^ 2`, so its Euclidean operator norm is its largest
eigenvalue. For the equality case, the identity
`2 ∑ i, p_i (1 - p_i) v_i ^ 2 - Var_p v = (1/2) ∑_{i ≠ j} p_i p_j (v_i + v_j) ^ 2`, the quadratic
form `vᵀ (D + W) v` of the weighted graph `W` of the off-diagonal products `p_i p_j`
(`TauCeti.WeightedGraph.dotProduct_diagonal_degree_add_mulVec_self`), shows that an
eigenvector for the eigenvalue `1/2` forces two coordinates and `p = (1/2, 1/2)`. In dimension at
least three the bound `1/2` is approached but never attained: at the points with two equal large
coordinates `a`, `b`, the vector `Pi.single a 1 - Pi.single b 1` is an eigenvector with eigenvalue
tending to `1/2`, which shows that `1/2` is still the best Lipschitz constant.

## Main definitions

* `TauCeti.softmaxL2`: the softmax map on `EuclideanSpace ℝ ι`.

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
* `TauCeti.norm_toContinuousLinearMap_toEuclideanLin_softmaxJacobian_le`,
  `TauCeti.norm_fderiv_softmaxL2_le`: for the Euclidean norm the softmax Jacobian and the
  derivative of `softmaxL2` have operator norm at most `1/2`.
* `TauCeti.norm_toContinuousLinearMap_toEuclideanLin_softmaxJacobian_eq_inv_two_iff`,
  `TauCeti.norm_fderiv_softmaxL2_eq_inv_two_iff`: for the Euclidean norm the value `1/2` is
  attained exactly when `card ι = 2` and the two coordinates of the point are equal.
* `TauCeti.lipschitzWith_softmaxL2`: `softmaxL2` is `1/2`-Lipschitz for the Euclidean norm.
* `TauCeti.inv_two_le_of_lipschitzWith_softmaxL2`: with at least two coordinates, no smaller
  Lipschitz constant works for the Euclidean norm.
* `TauCeti.lipschitzWith_fderiv_crossEntropy_single`,
  `TauCeti.nnNorm_sum_div_two_le_of_lipschitzWith_fderiv_crossEntropy_single`: the vector of
  partial derivatives of `crossEntropy y` is `|∑ j, y j| / 2`-Lipschitz for the sup norm, and with
  at least two classes no smaller constant works.
* `TauCeti.hasGradientAt_crossEntropy_ofLp`, `TauCeti.gradient_crossEntropy_ofLp`: the gradient of
  the cross-entropy as a function on `EuclideanSpace ℝ ι`.
* `TauCeti.lipschitzWith_gradient_crossEntropy_ofLp`,
  `TauCeti.nnNorm_sum_div_two_le_of_lipschitzWith_gradient_crossEntropy_ofLp`: that gradient is
  `|∑ j, y j| / 2`-Lipschitz for the Euclidean norm, and with at least two classes no smaller
  constant works.

## Implementation notes

For a nonempty event with nonempty complement, its Boltzmann probability is the sigmoid of
its log-odds. Log-sum-exp stability and the sigmoid's Lipschitz bound therefore control changes
of these probabilities. The empty and full events are handled directly.

## References

* P. Nair, *Softmax is 1/2-Lipschitz: a tight bound across all ℓp norms*, arXiv:2510.23012,
  2025, Theorem 1 and Proposition 2 (the constant `1/2`, attained for the sup norm at
  `(log (n - 1), 0, …, 0)`). The proof of the Euclidean bound and of its equality case given
  here is different.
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
  -- the denominator is `card ι + (exp a - 1) = 2 (card ι - 1)`
  rw [softmax_apply, Fintype.sum_eq_card_add_sum_sub_one {i}
      fun j hj ↦ by rw [Pi.single_eq_of_ne (Finset.notMem_singleton.1 hj), Real.exp_zero],
    Finset.sum_singleton, Pi.single_eq_same, Real.exp_log hn,
    show (Fintype.card ι : ℝ) + (Fintype.card ι - 1 - 1) = 2 * (Fintype.card ι - 1) by ring]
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

/-! ### The Euclidean norm -/

/-- The softmax map on `EuclideanSpace ℝ ι`: the map `TauCeti.softmax` transported along
`WithLp.toLp 2` and `WithLp.ofLp`. -/
def softmaxL2 (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (softmax (WithLp.ofLp x))

/-- The coordinates of `softmaxL2 x` are those of the softmax of the coordinates of `x`. -/
@[simp]
theorem ofLp_softmaxL2 (x : EuclideanSpace ℝ ι) :
    WithLp.ofLp (softmaxL2 x) = softmax (WithLp.ofLp x) := by
  rw [softmaxL2, WithLp.ofLp_toLp]

section Euclidean

variable [DecidableEq ι]

open scoped Matrix.Norms.L2Operator

/-- For a probability vector `p` the matrix `softmaxJacobian p` is positive semidefinite: by the
Cauchy–Schwarz inequality its quadratic form, the variance, is nonnegative. -/
private theorem posSemidef_softmaxJacobian {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hp1 : ∑ i, p i = 1) : (softmaxJacobian p).PosSemidef := by
  refine posSemidef_iff_dotProduct_mulVec.2 ⟨isHermitian_softmaxJacobian p, fun v ↦ ?_⟩
  rw [star_trivial, dotProduct_comm, softmaxJacobian_mulVec_dotProduct, sub_nonneg]
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ (r := fun i ↦ p i * v i)
    (f := p) (g := fun i ↦ p i * v i ^ 2) (fun i _ ↦ hp i)
    (fun i _ ↦ mul_nonneg (hp i) (sq_nonneg _)) (fun i _ ↦ le_of_eq (by ring))
  rwa [hp1, one_mul] at h

/-- For a probability vector `p`, the gap between `2 ∑ i, p_i (1 - p_i) v_i ^ 2` and the quadratic
form of `softmaxJacobian p` is the quadratic form of `D + W`, where
`W = WeightedGraph.offDiagVecMulVec p` is the weighted graph of the off-diagonal products
`p_i p_j` and `D` is the diagonal matrix of its degrees `p_i (1 - p_i)`. -/
private theorem two_mul_sum_sub_softmaxJacobian_mulVec_dotProduct {p : ι → ℝ}
    (hp1 : ∑ i, p i = 1) (v : ι → ℝ) :
    2 * ∑ i, p i * (1 - p i) * v i ^ 2 - softmaxJacobian p *ᵥ v ⬝ᵥ v =
      v ⬝ᵥ ((diagonal (WeightedGraph.degree (WeightedGraph.offDiagVecMulVec p)) +
        WeightedGraph.offDiagVecMulVec p) *ᵥ v) := by
  have hM : diagonal (WeightedGraph.degree (WeightedGraph.offDiagVecMulVec p)) +
      WeightedGraph.offDiagVecMulVec p =
      diagonal (fun i ↦ 2 * (p i * (1 - p i))) - softmaxJacobian p := by
    ext i j
    rw [Matrix.add_apply, diagonal_apply, WeightedGraph.degree_offDiagVecMulVec, hp1,
      WeightedGraph.offDiagVecMulVec_apply]
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.sub_apply, diagonal_apply_eq, softmaxJacobian_apply, ↓reduceIte]
      ring
    · simp [softmaxJacobian_apply, hij]
  rw [hM, sub_mulVec, dotProduct_sub, dotProduct_comm v (softmaxJacobian p *ᵥ v)]
  congr 1
  simp only [dotProduct, mulVec_diagonal, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- If the quadratic form of `softmaxJacobian p` equals `‖v‖ ^ 2 / 2` for a probability vector
`p` with positive coordinates, then `v_i + v_j = 0` whenever `i ≠ j`, and `p_i = 1/2` wherever
`v_i ≠ 0`: both nonnegative parts of the gap
`‖v‖ ^ 2 / 2 - 2 ∑ i, p_i (1 - p_i) v_i ^ 2 + vᵀ (D + W) v` vanish, where `D + W` is the
positive semidefinite matrix of `two_mul_sum_sub_softmaxJacobian_mulVec_dotProduct`. -/
private theorem add_eq_zero_and_eq_half_of_softmaxJacobian_mulVec_dotProduct_eq {p : ι → ℝ}
    (hp : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1) {v : ι → ℝ}
    (h : softmaxJacobian p *ᵥ v ⬝ᵥ v = (∑ i, v i ^ 2) / 2) :
    (∀ i j, i ≠ j → v i + v j = 0) ∧ ∀ i, v i ≠ 0 → p i = 2⁻¹ := by
  have hgap := two_mul_sum_sub_softmaxJacobian_mulVec_dotProduct hp1 v
  have hW := WeightedGraph.isWeightedGraph_offDiagVecMulVec fun i ↦ (hp i).le
  have hPSD := WeightedGraph.posSemidef_diagonal_degree_add hW
  have hdiag : (∑ i, v i ^ 2) / 2 - 2 * ∑ i, p i * (1 - p i) * v i ^ 2 =
      ∑ i, (2 * p i - 1) ^ 2 * v i ^ 2 / 2 := by
    rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hoff_nonneg := hPSD.dotProduct_mulVec_nonneg v
  rw [star_trivial] at hoff_nonneg
  have hdiag_nonneg : ∀ i, 0 ≤ (2 * p i - 1) ^ 2 * v i ^ 2 / 2 := fun i ↦ by positivity
  have hdiag_sum := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ hdiag_nonneg i
  have hoff0 : v ⬝ᵥ ((diagonal (WeightedGraph.degree (WeightedGraph.offDiagVecMulVec p)) +
      WeightedGraph.offDiagVecMulVec p) *ᵥ v) = 0 := by linarith
  have hdiag0 : ∑ i, (2 * p i - 1) ^ 2 * v i ^ 2 / 2 = 0 := by linarith
  refine ⟨fun i j hij ↦ ?_, fun i hi ↦ ?_⟩
  · -- `(D + W) v = 0`, so `v` adds to zero along every edge of the complete graph `W`
    have hker := (WeightedGraph.diagonal_degree_add_mulVec_eq_zero_iff hW
      (fun i ↦ by simp [WeightedGraph.offDiagVecMulVec_apply]) v).1
      (hPSD.dotProduct_mulVec_zero_iff.1 (by rwa [star_trivial]))
    refine hker ((WeightedGraph.positiveGraph_adj_of_isSymm hW.symm).2 ⟨hij, ?_⟩)
    simpa [WeightedGraph.offDiagVecMulVec_apply, hij] using mul_pos (hp i) (hp j)
  · have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hdiag_nonneg i).1 hdiag0 i
      (Finset.mem_univ i)
    have h0' : (2 * p i - 1) ^ 2 * v i ^ 2 = 0 := by linarith
    have := (mul_eq_zero.1 h0').resolve_right (pow_ne_zero 2 hi)
    linarith [pow_eq_zero_iff two_ne_zero |>.1 this]

/-- If the quadratic form of `softmaxJacobian p` reaches `‖v‖ ^ 2 / 2` at some `v ≠ 0` for a
probability vector `p` with positive coordinates, then there are exactly two coordinates and
`p = (1/2, 1/2)`. -/
private theorem card_eq_two_of_softmaxJacobian_mulVec_dotProduct_eq {p : ι → ℝ}
    (hp : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1) {v : ι → ℝ} (hv : v ≠ 0)
    (h : softmaxJacobian p *ᵥ v ⬝ᵥ v = (∑ i, v i ^ 2) / 2) :
    Fintype.card ι = 2 ∧ ∀ i, p i = 2⁻¹ := by
  obtain ⟨hpair, hhalf⟩ :=
    add_eq_zero_and_eq_half_of_softmaxJacobian_mulVec_dotProduct_eq hp hp1 h
  -- a coordinate `a` with `v a ≠ 0`; then `p a = 1/2`, so there is a second coordinate `b`
  obtain ⟨a, ha⟩ : ∃ a, v a ≠ 0 := by
    by_contra! hc
    exact hv (funext hc)
  obtain ⟨b, hba⟩ : ∃ b, b ≠ a := by
    by_contra! hc
    have : ∑ i, p i = p a :=
      Finset.sum_eq_single a (fun j _ hj ↦ absurd (hc j) hj) (by simp)
    linarith [hhalf a ha]
  have hvb : v b = -v a := by linarith [hpair b a hba]
  -- a third coordinate `c` would have `v c = -v a` and `v c = -v b = v a`
  have hall : ∀ c, c = a ∨ c = b := fun c ↦ by
    by_contra! hc
    have h1 := hpair c a hc.1
    have h2 := hpair c b hc.2
    exact ha (by linarith)
  have hp_half : ∀ i, p i = 2⁻¹ := fun i ↦ by
    rcases hall i with rfl | rfl
    · exact hhalf i ha
    · exact hhalf i (by rw [hvb]; exact neg_ne_zero.2 ha)
  refine ⟨?_, hp_half⟩
  have huniv : (Finset.univ : Finset ι) = {a, b} :=
    Finset.ext fun c ↦ by simp [hall c]
  rw [← Finset.card_univ, huniv, Finset.card_pair hba.symm]

/-- If `p a = p b` with `a ≠ b`, then `Pi.single a 1 - Pi.single b 1` is an eigenvector of
`softmaxJacobian p` with eigenvalue `p a`. -/
private theorem softmaxJacobian_mulVec_single_sub_single {p : ι → ℝ} {a b : ι} (hab : a ≠ b)
    (h : p a = p b) :
    softmaxJacobian p *ᵥ (Pi.single a 1 - Pi.single b 1) =
      p a • (Pi.single a 1 - Pi.single b 1 : ι → ℝ) := by
  have hdot : p ⬝ᵥ (Pi.single a 1 - Pi.single b 1) = 0 := by
    rw [dotProduct_sub, dotProduct_single, dotProduct_single, h, sub_self]
  rw [softmaxJacobian_mulVec, hdot]
  funext i
  by_cases hia : i = a
  · subst hia
    simp [hab]
  · by_cases hib : i = b
    · subst hib
      simp [hia, h]
    · simp [hia, hib]

/-- For a probability vector `p`, the matrix `softmaxJacobian p` has operator norm at most `1/2`
for the Euclidean norm: it is symmetric, with absolute row sums `2 p_i (1 - p_i) ≤ 1/2`. -/
theorem norm_toContinuousLinearMap_toEuclideanLin_softmaxJacobian_le {p : ι → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    ‖LinearMap.toContinuousLinearMap (toEuclideanLin (softmaxJacobian p))‖ ≤ 2⁻¹ := by
  have h := (isHermitian_softmaxJacobian p).l2_opNorm_le_of_row_sum_le (r := 2⁻¹)
    (by norm_num) fun i ↦ by
      simp only [Real.norm_eq_abs]
      rw [sum_abs_softmaxJacobian_apply hp hp1 i]
      nlinarith [sq_nonneg (2 * p i - 1)]
  rwa [l2_opNorm_def] at h

/-- If `p a = p b` with `a ≠ b` and `p a ≥ 0`, then `softmaxJacobian p` has Euclidean operator
norm at least `p a`: the eigenvalue `p a` lies in its spectrum. -/
private theorem le_norm_toContinuousLinearMap_toEuclideanLin_softmaxJacobian {p : ι → ℝ}
    {a b : ι} (hab : a ≠ b) (h : p a = p b) (hpa : 0 ≤ p a) :
    p a ≤ ‖LinearMap.toContinuousLinearMap (toEuclideanLin (softmaxJacobian p))‖ := by
  have hmem : p a ∈ spectrum ℝ (softmaxJacobian p) :=
    mem_spectrum_iff_exists_mulVec_eq_smul.2 ⟨Pi.single a 1 - Pi.single b 1,
      fun h0 ↦ by simpa [hab] using congrFun h0 a, softmaxJacobian_mulVec_single_sub_single hab h⟩
  have hle := spectrum.norm_le_norm_of_mem hmem
  rwa [Real.norm_of_nonneg hpa, l2_opNorm_def] at hle

/-- For a probability vector `p` with positive coordinates, the matrix `softmaxJacobian p` has
Euclidean operator norm `1/2` exactly when there are two coordinates and `p = (1/2, 1/2)`. -/
theorem norm_toContinuousLinearMap_toEuclideanLin_softmaxJacobian_eq_inv_two_iff {p : ι → ℝ}
    (hp : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1) :
    ‖LinearMap.toContinuousLinearMap (toEuclideanLin (softmaxJacobian p))‖ = 2⁻¹ ↔
      Fintype.card ι = 2 ∧ ∀ i, p i = 2⁻¹ := by
  constructor
  · intro hT
    have : Nonempty ι := by
      by_contra! h
      simp at hp1
    -- an eigenvector for the largest eigenvalue, which is the operator norm `1/2`
    have hJ := posSemidef_softmaxJacobian (fun i ↦ (hp i).le) hp1
    obtain ⟨j, hj⟩ := Pi.exists_norm_apply_eq_norm hJ.isHermitian.eigenvalues
    have hval : hJ.isHermitian.eigenvalues j = 2⁻¹ := by
      rw [← Real.norm_of_nonneg (hJ.eigenvalues_nonneg j), hj,
        ← hJ.isHermitian.l2_opNorm_eq_norm_eigenvalues, l2_opNorm_def]
      exact hT
    have hv : (hJ.isHermitian.eigenvectorBasis j : ι → ℝ) ≠ 0 := fun h0 ↦
      hJ.isHermitian.eigenvectorBasis.orthonormal.ne_zero j (by ext i; simpa using congrFun h0 i)
    refine card_eq_two_of_softmaxJacobian_mulVec_dotProduct_eq hp hp1 hv ?_
    rw [hJ.isHermitian.mulVec_eigenvectorBasis j, hval, smul_dotProduct, smul_eq_mul]
    simp only [dotProduct, ← sq]
    ring
  · rintro ⟨hcard, hhalf⟩
    obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card ι)
    refine le_antisymm (norm_toContinuousLinearMap_toEuclideanLin_softmaxJacobian_le
      (fun i ↦ (hp i).le) hp1) ?_
    rw [← hhalf a]
    exact le_norm_toContinuousLinearMap_toEuclideanLin_softmaxJacobian hab
      ((hhalf a).trans (hhalf b).symm) (hp a).le

/-- The derivative of the Euclidean softmax at `x` is the matrix `softmaxJacobian (softmax x)`
acting on `EuclideanSpace ℝ ι`. -/
theorem hasFDerivAt_softmaxL2 (x : EuclideanSpace ℝ ι) :
    HasFDerivAt softmaxL2 (LinearMap.toContinuousLinearMap
      (toEuclideanLin (softmaxJacobian (softmax (WithLp.ofLp x))))) x := by
  have h := ((EuclideanSpace.equiv ι ℝ).symm : (ι → ℝ) →L[ℝ] EuclideanSpace ℝ ι).hasFDerivAt.comp
    x ((hasFDerivAt_softmax (WithLp.ofLp x)).comp x
      ((EuclideanSpace.equiv ι ℝ : EuclideanSpace ℝ ι →L[ℝ] (ι → ℝ)).hasFDerivAt))
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)).congr_fderiv ?_
  · simp [softmaxL2]
  · ext v i
    simp [PiLp.coe_continuousLinearEquiv]

/-- The derivative of the Euclidean softmax at `x` is the matrix `softmaxJacobian (softmax x)`
acting on `EuclideanSpace ℝ ι`. -/
theorem fderiv_softmaxL2 (x : EuclideanSpace ℝ ι) :
    fderiv ℝ softmaxL2 x = LinearMap.toContinuousLinearMap
      (toEuclideanLin (softmaxJacobian (softmax (WithLp.ofLp x)))) :=
  (hasFDerivAt_softmaxL2 x).fderiv

end Euclidean

/-- The Euclidean softmax map is differentiable. -/
theorem differentiable_softmaxL2 : Differentiable ℝ (softmaxL2 (ι := ι)) := by
  classical
  exact fun x ↦ (hasFDerivAt_softmaxL2 x).differentiableAt

/-- **The softmax Jacobian has Euclidean operator norm at most `1/2`.** -/
theorem norm_fderiv_softmaxL2_le (x : EuclideanSpace ℝ ι) :
    ‖fderiv ℝ softmaxL2 x‖ ≤ 2⁻¹ := by
  classical
  cases isEmpty_or_nonempty ι
  · simp only [norm_of_subsingleton]
    norm_num
  rw [fderiv_softmaxL2]
  exact norm_toContinuousLinearMap_toEuclideanLin_softmaxJacobian_le
    (fun i ↦ (softmax_pos _ i).le) (sum_softmax _)

/-- **Equality in the Euclidean bound.** The softmax Jacobian at `x` has Euclidean operator norm
`1/2` exactly when there are two coordinates and the two coordinates of `x` are equal. -/
theorem norm_fderiv_softmaxL2_eq_inv_two_iff (x : EuclideanSpace ℝ ι) :
    ‖fderiv ℝ softmaxL2 x‖ = 2⁻¹ ↔ Fintype.card ι = 2 ∧ ∃ i j, i ≠ j ∧ x i = x j := by
  classical
  cases isEmpty_or_nonempty ι
  · rw [norm_of_subsingleton, Fintype.card_eq_zero]
    norm_num
  rw [fderiv_softmaxL2, norm_toContinuousLinearMap_toEuclideanLin_softmaxJacobian_eq_inv_two_iff
    (softmax_pos _) (sum_softmax _)]
  refine and_congr_right fun hcard ↦ ?_
  have hsoftmax (i j : ι) : softmax (WithLp.ofLp x) i = softmax (WithLp.ofLp x) j ↔ x i = x j :=
    softmax_apply_eq_softmax_apply_iff _ i j
  constructor
  · intro hhalf
    obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card ι)
    exact ⟨a, b, hab, (hsoftmax a b).1 ((hhalf a).trans (hhalf b).symm)⟩
  · rintro ⟨a, b, hab, hx⟩
    have huniv : ({a, b} : Finset ι) = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
        (by rw [Finset.card_univ, hcard, Finset.card_pair hab])
    have hsum := sum_softmax (WithLp.ofLp x)
    rw [← huniv, Finset.sum_pair hab, (hsoftmax a b).2 hx] at hsum
    intro i
    have hi : i ∈ ({a, b} : Finset ι) := huniv ▸ Finset.mem_univ i
    rcases Finset.mem_insert.1 hi with rfl | hi
    · rw [(hsoftmax i b).2 hx]
      linarith
    · rw [Finset.mem_singleton.1 hi]
      linarith

/-- **Softmax is `1/2`-Lipschitz for the Euclidean norm.** -/
theorem lipschitzWith_softmaxL2 : LipschitzWith 2⁻¹ (softmaxL2 (ι := ι)) :=
  lipschitzWith_of_nnNorm_fderiv_le differentiable_softmaxL2 fun x ↦
    NNReal.coe_le_coe.mp (by exact_mod_cast norm_fderiv_softmaxL2_le x)

/-- The softmax of the point equal to `T` at two coordinates `a ≠ b` and to `0` elsewhere has
`a`-th coordinate `(2 + (card ι - 2) e^{-T})⁻¹`. -/
private theorem softmax_single_add_single [DecidableEq ι] {a b : ι} (hab : a ≠ b) (T : ℝ) :
    softmax (Pi.single a T + Pi.single b T) a =
      (2 + ((Fintype.card ι : ℝ) - 2) * Real.exp (-T))⁻¹ := by
  have ha : (Pi.single a T + Pi.single b T : ι → ℝ) a = T := by simp [hab]
  have hb : (Pi.single a T + Pi.single b T : ι → ℝ) b = T := by simp [hab.symm]
  rw [softmax_apply, Fintype.sum_eq_card_add_sum_sub_one {a, b} fun j hj ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      simp [hj.1, hj.2],
    Finset.sum_pair hab, ha, hb, Real.exp_neg]
  have := Real.exp_pos T
  field_simp
  ring

/-- **The constant `1/2` is sharp for the Euclidean norm.** With at least two coordinates, every
Lipschitz constant of the softmax map for the Euclidean norm on `EuclideanSpace ℝ ι` is at least
`1/2`. -/
theorem inv_two_le_of_lipschitzWith_softmaxL2 (hι : 2 ≤ Fintype.card ι) {K : NNReal}
    (hK : LipschitzWith K (softmaxL2 (ι := ι))) : 2⁻¹ ≤ K := by
  classical
  obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card ι)
  -- at the point equal to `T` at `a` and `b` and to `0` elsewhere, the derivative has norm at
  -- least `(2 + (card ι - 2) e^{-T})⁻¹`, which tends to `1/2`
  have hle : ∀ T : ℝ, (2 + ((Fintype.card ι : ℝ) - 2) * Real.exp (-T))⁻¹ ≤ K := fun T ↦ by
    obtain ⟨x, hofLp⟩ : ∃ x : EuclideanSpace ℝ ι,
        WithLp.ofLp x = Pi.single a T + Pi.single b T :=
      ⟨WithLp.toLp 2 _, WithLp.ofLp_toLp _ _⟩
    have hx : softmax (WithLp.ofLp x) a = softmax (WithLp.ofLp x) b := by
      rw [softmax_apply_eq_softmax_apply_iff, hofLp]
      simp [hab, hab.symm]
    rw [← softmax_single_add_single hab T, ← hofLp]
    calc softmax (WithLp.ofLp x) a
        ≤ ‖fderiv ℝ softmaxL2 x‖ := by
          rw [fderiv_softmaxL2]
          exact le_norm_toContinuousLinearMap_toEuclideanLin_softmaxJacobian hab hx
            (softmax_pos _ a).le
      _ ≤ K := norm_fderiv_le_of_lipschitz ℝ hK
  have hlim : Filter.Tendsto (fun T : ℝ ↦ (2 + ((Fintype.card ι : ℝ) - 2) * Real.exp (-T))⁻¹)
      Filter.atTop (nhds (2 + ((Fintype.card ι : ℝ) - 2) * 0)⁻¹) :=
    ((Real.tendsto_exp_neg_atTop_nhds_zero.const_mul _).const_add 2).inv₀ (by norm_num)
  rw [mul_zero, add_zero] at hlim
  refine NNReal.coe_le_coe.mp ?_
  push_cast
  exact le_of_tendsto' hlim hle

/-! ### The gradient of the cross-entropy -/

/-- The vector of partial derivatives of the cross-entropy is `(∑ j, y j) • softmax z - y`. -/
private theorem fderiv_crossEntropy_single_eq [DecidableEq ι] (y : ι → ℝ) :
    (fun z i ↦ fderiv ℝ (crossEntropy y) z (Pi.single i 1)) =
      fun z ↦ (∑ j, y j) • softmax z - y := by
  ext z i
  simp

/-- **The cross-entropy has a Lipschitz gradient for the sup norm.** The vector of partial
derivatives of `crossEntropy y`, which is `(∑ j, y j) • softmax z - y`, is
`|∑ j, y j| / 2`-Lipschitz in the scores for the sup norm on `ι → ℝ`. For a probability vector
`y` the constant is `1/2`. -/
theorem lipschitzWith_fderiv_crossEntropy_single [DecidableEq ι] (y : ι → ℝ) :
    LipschitzWith (‖∑ j, y j‖₊ / 2) fun z i ↦ fderiv ℝ (crossEntropy y) z (Pi.single i 1) := by
  rw [fderiv_crossEntropy_single_eq]
  refine LipschitzWith.of_dist_le_mul fun z w ↦ ?_
  rw [dist_sub_right, dist_smul₀, NNReal.coe_div, coe_nnNorm, div_eq_mul_inv, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mod_cast lipschitzWith_softmax.dist_le_mul z w)
    (norm_nonneg _)

/-- **The constant `|∑ j, y j| / 2` is sharp for the sup norm.** With at least two classes, every
Lipschitz constant of the vector of partial derivatives of `crossEntropy y` for the sup norm on
`ι → ℝ` is at least `|∑ j, y j| / 2`. -/
theorem nnNorm_sum_div_two_le_of_lipschitzWith_fderiv_crossEntropy_single [DecidableEq ι]
    (hι : 2 ≤ Fintype.card ι) {y : ι → ℝ} {K : NNReal}
    (hK : LipschitzWith K fun z i ↦ fderiv ℝ (crossEntropy y) z (Pi.single i 1)) :
    ‖∑ j, y j‖₊ / 2 ≤ K := by
  rw [fderiv_crossEntropy_single_eq] at hK
  rcases eq_or_ne (∑ j, y j) 0 with h0 | h0
  · simp [h0]
  have hc : 0 < ‖∑ j, y j‖ := norm_pos_iff.2 h0
  -- dividing the gradient by `∑ j, y j` recovers `softmax` up to a constant
  have hs : LipschitzWith (K / ‖∑ j, y j‖₊) (softmax : (ι → ℝ) → ι → ℝ) :=
    LipschitzWith.of_dist_le_mul fun z w ↦ by
      rw [NNReal.coe_div, coe_nnNorm, div_mul_eq_mul_div, le_div_iff₀ hc, mul_comm,
        ← dist_smul₀, ← dist_sub_right _ _ y]
      exact hK.dist_le_mul z w
  rw [div_eq_inv_mul]
  exact (le_div_iff₀ (nnNorm_pos.2 h0)).1 (inv_two_le_of_lipschitzWith_softmax hι hs)

/-- The gradient of the cross-entropy, as a function on `EuclideanSpace ℝ ι`, is
`(∑ j, y j) • softmaxL2 x - y`. -/
theorem hasGradientAt_crossEntropy_ofLp (y : ι → ℝ) (x : EuclideanSpace ℝ ι) :
    HasGradientAt (fun x : EuclideanSpace ℝ ι ↦ crossEntropy y (WithLp.ofLp x))
      ((∑ j, y j) • softmaxL2 x - WithLp.toLp 2 y) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine ((hasFDerivAt_crossEntropy y (WithLp.ofLp x)).comp x
    (EuclideanSpace.equiv ι ℝ : EuclideanSpace ℝ ι →L[ℝ] (ι → ℝ)).hasFDerivAt).congr_fderiv ?_
  ext v
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProductCLM_apply,
    PiLp.coe_continuousLinearEquiv, dotProduct_comm (WithLp.ofLp v)]

/-- The gradient of the cross-entropy, as a function on `EuclideanSpace ℝ ι`, is
`(∑ j, y j) • softmaxL2 x - y`. -/
theorem gradient_crossEntropy_ofLp (y : ι → ℝ) :
    gradient (fun x : EuclideanSpace ℝ ι ↦ crossEntropy y (WithLp.ofLp x)) =
      fun x ↦ (∑ j, y j) • softmaxL2 x - WithLp.toLp 2 y :=
  gradient_eq (hasGradientAt_crossEntropy_ofLp y)

/-- **The cross-entropy has a Lipschitz gradient for the Euclidean norm.** As a function on
`EuclideanSpace ℝ ι`, the cross-entropy `crossEntropy y` has `|∑ j, y j| / 2`-Lipschitz gradient.
For a probability vector `y` the constant is `1/2`. -/
theorem lipschitzWith_gradient_crossEntropy_ofLp (y : ι → ℝ) :
    LipschitzWith (‖∑ j, y j‖₊ / 2)
      (gradient fun x : EuclideanSpace ℝ ι ↦ crossEntropy y (WithLp.ofLp x)) := by
  rw [gradient_crossEntropy_ofLp]
  refine LipschitzWith.of_dist_le_mul fun z w ↦ ?_
  rw [dist_sub_right, dist_smul₀, NNReal.coe_div, coe_nnNorm, div_eq_mul_inv, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mod_cast lipschitzWith_softmaxL2.dist_le_mul z w)
    (norm_nonneg _)

/-- **The constant `|∑ j, y j| / 2` is sharp for the Euclidean norm.** With at least two classes,
every Lipschitz constant of the gradient of the cross-entropy `crossEntropy y` as a function on
`EuclideanSpace ℝ ι` is at least `|∑ j, y j| / 2`. -/
theorem nnNorm_sum_div_two_le_of_lipschitzWith_gradient_crossEntropy_ofLp
    (hι : 2 ≤ Fintype.card ι) {y : ι → ℝ} {K : NNReal}
    (hK : LipschitzWith K
      (gradient fun x : EuclideanSpace ℝ ι ↦ crossEntropy y (WithLp.ofLp x))) :
    ‖∑ j, y j‖₊ / 2 ≤ K := by
  rw [gradient_crossEntropy_ofLp] at hK
  rcases eq_or_ne (∑ j, y j) 0 with h0 | h0
  · simp [h0]
  have hc : 0 < ‖∑ j, y j‖ := norm_pos_iff.2 h0
  -- dividing the gradient by `∑ j, y j` recovers `softmaxL2` up to a constant
  have hs : LipschitzWith (K / ‖∑ j, y j‖₊) (softmaxL2 (ι := ι)) :=
    LipschitzWith.of_dist_le_mul fun z w ↦ by
      rw [NNReal.coe_div, coe_nnNorm, div_mul_eq_mul_div, le_div_iff₀ hc, mul_comm,
        ← dist_smul₀, ← dist_sub_right _ _ (WithLp.toLp 2 y)]
      exact hK.dist_le_mul z w
  rw [div_eq_inv_mul]
  exact (le_div_iff₀ (nnNorm_pos.2 h0)).1 (inv_two_le_of_lipschitzWith_softmaxL2 hι hs)

end TauCeti
