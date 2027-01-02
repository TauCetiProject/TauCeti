/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Exp
public import TauCeti.Algebra.BigOperators.Finset.NormalizeWeights
public import TauCeti.Analysis.SpecialFunctions.Log.SumExp.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.LinearAlgebra.Matrix.Symmetric

/-!
# The softmax map and its Jacobian

The softmax map `TauCeti.softmax` sends a score vector `z : ι → ℝ` to the probability vector
with coordinates `exp (z i) / ∑ j, exp (z j)`. It is the output layer of a classifier and the
weighting inside attention layers. This file computes its derivative and describes the
structure of that derivative.

## Main definitions

* `TauCeti.softmax`: the softmax map on `ι → ℝ`.
* `TauCeti.softmaxJacobian`: the matrix `diagonal p - vecMulVec p p`.

## Main results

* `TauCeti.softmax_const`: the softmax of a constant score vector is uniform.
* `TauCeti.softmax_eq_one_of_subsingleton`: on an index type with at most one point the
  softmax is `1`.
* `TauCeti.log_softmax`: `log (softmax z i) = z i - log (∑ j, exp (z j))`.
* `TauCeti.softmax_le_exp_sub`: `softmax z j ≤ exp (z j - z i)` for all indices `i` and `j`.
* `TauCeti.hasFDerivAt_softmax`: the derivative of `softmax` at `z` is the matrix
  `softmaxJacobian (softmax z)`, that is `∂ softmax(z)_i / ∂ z_j = p_i (δ_ij - p_j)` with
  `p = softmax z`.
* `TauCeti.sum_softmaxJacobian_mulVec_smul`: weighting vectors by the coordinates of
  `softmaxJacobian p *ᵥ w` centres them at their `p`-weighted sum.
* `TauCeti.hasFDerivAt_sum_softmax_smul`: the derivative of the softmax-weighted mean
  `z ↦ ∑ j, softmax z j • x j` of vectors of a normed space.
* `TauCeti.sum_mul_ite_sub_mul_ite_sub_eq_softmaxJacobian`: for `∑ a, p a = 1`, the `p`-weighted
  second moment of the centred coordinate indicators is `softmaxJacobian p`.
* `TauCeti.sum_abs_softmaxJacobian_apply`: for a probability vector `p`, row `i` of
  `softmaxJacobian p` has absolute sum `2 p_i (1 - p_i)`.
* `TauCeti.softmaxJacobian_mulVec_dotProduct`: the quadratic form of `softmaxJacobian p` is
  `∑ i, p_i v_i ^ 2 - (p ⬝ᵥ v) ^ 2`, the variance of `v` under a probability vector `p`.
* `TauCeti.ker_toLin'_softmaxJacobian_softmax`,
  `TauCeti.mem_range_toLin'_softmaxJacobian_softmax_iff`,
  `TauCeti.rank_softmaxJacobian_softmax`: the Jacobian has kernel the constant vectors, range the
  vectors with coordinate sum zero, and rank `card ι - 1`.

The kernel, range and rank statements hold for `softmaxJacobian p` whenever `p` is a probability
vector with no zero coordinate (`TauCeti.ker_toLin'_softmaxJacobian` and its neighbours); the
softmax versions also cover the empty index type.

## References

* I. Goodfellow, Y. Bengio and A. Courville, *Deep Learning*, MIT Press, 2016, §6.2.2.3,
  equation (6.30) (`TauCeti.log_softmax`).
* B. Gao and L. Pavel, *On the properties of the softmax function with application in game
  theory and reinforcement learning*, arXiv:1704.00805v4, 2018, Proposition 2.
* H. Kim, G. Papamakarios and A. Mnih, *The Lipschitz constant of self-attention*, ICML 2021,
  Appendix A and Appendix C, equation (13).
* The quotient-rule computation of `TauCeti.hasFDerivAt_softmax` follows
  `TauCeti.Probability.hasFDerivAt_logisticNormalChart_coords`, the same Jacobian for the
  logistic chart in coordinates away from a reference category.
* Prior formalization: `Real.log_softmax` in
  `MathlibExt/Analysis/SpecialFunctions/LogSumExp.lean` of facebookresearch/atlas-lean (commit
  f99a5a5dc) proves `TauCeti.log_softmax` for a nonempty index type.
-/

public section

noncomputable section

namespace TauCeti

open Matrix

variable {ι : Type*} [Fintype ι]

/-! ### The softmax map -/

/-- The softmax map `softmax z i = exp (z i) / ∑ j, exp (z j)`. -/
def softmax (z : ι → ℝ) : ι → ℝ :=
  fun i ↦ Real.exp (z i) / ∑ j, Real.exp (z j)

/-- The coordinates of `softmax`. -/
theorem softmax_apply (z : ι → ℝ) (i : ι) :
    softmax z i = Real.exp (z i) / ∑ j, Real.exp (z j) := by
  rw [softmax.eq_def]

/-- Every coordinate of the softmax is positive. -/
theorem softmax_pos (z : ι → ℝ) (i : ι) : 0 < softmax z i := by
  rw [softmax_apply]
  exact div_pos (Real.exp_pos _) (Finset.univ.sum_exp_pos ⟨i, Finset.mem_univ i⟩ z)

/-- Two coordinates of the softmax are equal exactly when the corresponding scores are equal. -/
@[simp]
theorem softmax_apply_eq_softmax_apply_iff (z : ι → ℝ) (i j : ι) :
    softmax z i = softmax z j ↔ z i = z j := by
  rw [softmax_apply, softmax_apply,
    div_left_inj₀ (Finset.univ.sum_exp_pos ⟨i, Finset.mem_univ i⟩ z).ne', Real.exp_eq_exp]

/-- The coordinates of the softmax on a nonempty index type sum to one. -/
@[simp]
theorem sum_softmax [Nonempty ι] (z : ι → ℝ) : ∑ i, softmax z i = 1 := by
  simp_rw [softmax_apply]
  rw [← Finset.sum_div]
  exact div_self (Finset.univ.sum_exp_pos Finset.univ_nonempty z).ne'

/-- On an index type with at most one point the softmax is the constant `1`. -/
theorem softmax_eq_one_of_subsingleton [Subsingleton ι] (z : ι → ℝ) : softmax z = 1 := by
  funext i
  have : Nonempty ι := ⟨i⟩
  rw [Pi.one_apply, ← sum_softmax z, Fintype.sum_subsingleton _ i]

/-- The softmax does not change when the same constant is added to every score. -/
@[simp]
theorem softmax_add_const (z : ι → ℝ) (c : ℝ) : softmax (fun i ↦ z i + c) = softmax z := by
  funext i
  simp_rw [softmax_apply, Real.exp_add, ← Finset.sum_mul]
  exact mul_div_mul_right _ _ (Real.exp_pos c).ne'

/-- The softmax of the logarithms of positive weights is the normalized weight vector. -/
theorem softmax_log {p : ι → ℝ} (hp : ∀ i, 0 < p i) :
    softmax (fun i ↦ Real.log (p i)) = fun i ↦ p i / ∑ j, p j := by
  funext i
  simp_rw [softmax_apply, Real.exp_log (hp _)]

/-- The softmax of a constant score vector is the uniform probability vector. -/
@[simp]
theorem softmax_const (c : ℝ) : softmax (fun _ : ι ↦ c) = fun _ ↦ (Fintype.card ι : ℝ)⁻¹ := by
  funext i
  have := (Real.exp_pos c).ne'
  simp only [softmax_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

/-- Reweighting a softmax vector by exponentials and normalizing adds the exponents to the
scores: `normalizeWeights (fun i ↦ softmax z i * exp (v i)) = softmax (z + v)`. -/
theorem normalizeWeights_softmax_mul_exp (z v : ι → ℝ) :
    normalizeWeights (fun i ↦ softmax z i * Real.exp (v i)) = softmax (fun i ↦ z i + v i) := by
  cases isEmpty_or_nonempty ι
  · exact funext fun i ↦ isEmptyElim i
  have hZ : (∑ j, Real.exp (z j))⁻¹ ≠ 0 :=
    inv_ne_zero (Finset.univ.sum_exp_pos Finset.univ_nonempty z).ne'
  simp_rw [softmax_apply, div_mul_eq_mul_div, div_eq_inv_mul _ (∑ j, Real.exp (z j)),
    ← Real.exp_add, normalizeWeights_const_mul hZ]
  exact funext fun i ↦ by rw [normalizeWeights_apply, softmax_apply]

/-- The logarithm of a softmax coordinate: `log (softmax z i) = z i - log (∑ j, exp (z j))`. -/
theorem log_softmax (z : ι → ℝ) (i : ι) :
    Real.log (softmax z i) = z i - Real.log (∑ j, Real.exp (z j)) := by
  rw [softmax_apply, Real.log_div (Real.exp_pos _).ne'
    (Finset.univ.sum_exp_pos ⟨i, Finset.mem_univ i⟩ z).ne', Real.log_exp]

/-- A softmax weight is at most the exponential of the gap between its score and any other
score: `softmax z j ≤ exp (z j - z i)`. -/
theorem softmax_le_exp_sub (z : ι → ℝ) (i j : ι) : softmax z j ≤ Real.exp (z j - z i) := by
  rw [softmax_apply, Real.exp_sub]
  exact div_le_div_of_nonneg_left (Real.exp_nonneg _) (Real.exp_pos _)
    (Finset.single_le_sum (fun k _ ↦ (Real.exp_pos (z k)).le) (Finset.mem_univ i))

/-! ### The softmax Jacobian -/

section Jacobian

variable [DecidableEq ι]

/-- The matrix `diagonal p - vecMulVec p p`; at `p = softmax z` it is the Jacobian of the softmax
map (`TauCeti.hasFDerivAt_softmax`). -/
def softmaxJacobian (p : ι → ℝ) : Matrix ι ι ℝ :=
  diagonal p - vecMulVec p p

omit [Fintype ι] in
/-- `softmaxJacobian p` is `diagonal p - vecMulVec p p`. -/
theorem softmaxJacobian_def (p : ι → ℝ) : softmaxJacobian p = diagonal p - vecMulVec p p := by
  rw [softmaxJacobian.eq_def]

omit [Fintype ι] in
/-- The entries of the softmax Jacobian: `softmaxJacobian p i j = p i * (δ i j - p j)`. -/
@[simp]
theorem softmaxJacobian_apply (p : ι → ℝ) (i j : ι) :
    softmaxJacobian p i j = p i * ((if i = j then 1 else 0) - p j) := by
  rw [softmaxJacobian_def, Matrix.sub_apply, diagonal_apply, vecMulVec_apply, mul_sub, mul_ite,
    mul_one, mul_zero]

omit [Fintype ι] in
/-- The softmax Jacobian is a symmetric matrix. -/
theorem isHermitian_softmaxJacobian (p : ι → ℝ) : (softmaxJacobian p).IsHermitian := by
  rw [softmaxJacobian_def, isHermitian_iff_isSymm]
  exact (isSymm_diagonal p).sub (isSymm_vecMulVec_self p)

/-- For a probability vector `p`, the absolute values of the entries in row `i` of the softmax
Jacobian `diagonal p - vecMulVec p p` sum to `2 p_i (1 - p_i)`. -/
theorem sum_abs_softmaxJacobian_apply {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (i : ι) : ∑ j, |softmaxJacobian p i j| = 2 * p i * (1 - p i) := by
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

/-- The softmax Jacobian acts by `(J v)_i = p_i (v_i - p ⬝ᵥ v)`. -/
theorem softmaxJacobian_mulVec (p v : ι → ℝ) :
    softmaxJacobian p *ᵥ v = fun i ↦ p i * (v i - p ⬝ᵥ v) := by
  funext i
  simp only [softmaxJacobian_def, sub_mulVec, mulVec_diagonal, vecMulVec_mulVec, Pi.sub_apply,
    Pi.smul_apply, op_smul_eq_mul]
  ring

/-- The quadratic form of the softmax Jacobian is `∑ i, p_i v_i ^ 2 - (p ⬝ᵥ v) ^ 2`; when `p` is
a probability vector, this is the variance of `v` under `p`. -/
theorem softmaxJacobian_mulVec_dotProduct (p v : ι → ℝ) :
    softmaxJacobian p *ᵥ v ⬝ᵥ v = ∑ i, p i * v i ^ 2 - (p ⬝ᵥ v) ^ 2 := by
  rw [softmaxJacobian_mulVec]
  simp only [dotProduct]
  rw [pow_two (∑ i, p i * v i), Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Weighting vectors by the coordinates of `J w`, with `J = softmaxJacobian p`, centres them:
`∑ j, (J w)_j • x_j = ∑ j, (p_j w_j) • (x_j - ∑ l, p_l • x_l)`. This is the form the chain rule
through the softmax takes for maps that average vectors with softmax weights. -/
theorem sum_softmaxJacobian_mulVec_smul {M : Type*} [AddCommGroup M] [Module ℝ M]
    (p w : ι → ℝ) (x : ι → M) :
    ∑ j, (softmaxJacobian p *ᵥ w) j • x j = ∑ j, (p j * w j) • (x j - ∑ l, p l • x l) := by
  simp only [softmaxJacobian_mulVec, dotProduct, mul_sub, sub_smul, smul_sub,
    Finset.sum_sub_distrib]
  congr 1
  rw [← Finset.sum_smul, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, mul_comm (p j)]

/-- For weights `p` with sum one, the `p`-weighted second moment of the centred coordinate
indicators `a ↦ 1[a = i] - p i` is the softmax Jacobian of `p`. -/
theorem sum_mul_ite_sub_mul_ite_sub_eq_softmaxJacobian {p : ι → ℝ} (hp : ∑ a, p a = 1) (i j : ι) :
    ∑ a, p a * (((if a = i then 1 else 0) - p i) * ((if a = j then 1 else 0) - p j)) =
      softmaxJacobian p i j := by
  have h := sum_softmaxJacobian_mulVec_smul p (fun a ↦ (if a = j then 1 else 0) - p j)
    (fun a ↦ if a = i then (1 : ℝ) else 0)
  have h0 : p ⬝ᵥ (fun a ↦ (if a = j then 1 else 0) - p j) = 0 := by
    simp [dotProduct, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp]
  simp only [softmaxJacobian_mulVec, h0, sub_zero, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  rw [softmaxJacobian_apply, h]
  exact Finset.sum_congr rfl fun a _ ↦ by ring

/-- **The softmax Jacobian.** The derivative of the softmax map at `z` is the matrix
`diagonal p - vecMulVec p p` with `p = softmax z`. -/
theorem hasFDerivAt_softmax (z : ι → ℝ) :
    HasFDerivAt (softmax : (ι → ℝ) → ι → ℝ)
      (LinearMap.toContinuousLinearMap (toLin' (softmaxJacobian (softmax z)))) z := by
  refine hasFDerivAt_pi'' fun i ↦ ?_
  have hS : ∑ j, Real.exp (z j) ≠ 0 :=
    (Finset.univ.sum_exp_pos ⟨i, Finset.mem_univ i⟩ z).ne'
  have hnum : HasFDerivAt (fun z : ι → ℝ ↦ Real.exp (z i))
      (Real.exp (z i) • ContinuousLinearMap.proj i) z :=
    (hasFDerivAt_apply i z).exp
  have hden : HasFDerivAt (fun z : ι → ℝ ↦ ∑ j, Real.exp (z j))
      (∑ j, Real.exp (z j) • ContinuousLinearMap.proj j) z :=
    HasFDerivAt.fun_sum fun j _ ↦ (hasFDerivAt_apply j z).exp
  simp only [softmax_apply, div_eq_mul_inv]
  refine (hnum.mul ((hasDerivAt_inv hS).comp_hasFDerivAt z hden)).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    LinearMap.coe_toContinuousLinearMap', toLin'_apply', mulVecLin_apply, softmaxJacobian_mulVec,
    add_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply, Function.comp_apply, smul_eq_mul,
    dotProduct, softmax_apply, div_mul_eq_mul_div, ← Finset.sum_div]
  field_simp
  ring

/-- The derivative of the softmax map at `z` is the matrix `softmaxJacobian (softmax z)`. -/
theorem fderiv_softmax (z : ι → ℝ) :
    fderiv ℝ (softmax : (ι → ℝ) → ι → ℝ) z =
      LinearMap.toContinuousLinearMap (toLin' (softmaxJacobian (softmax z))) :=
  (hasFDerivAt_softmax z).fderiv

/-- The derivative of the softmax map at `z` acts on `v` by the Jacobian:
`fderiv ℝ softmax z v = softmaxJacobian (softmax z) *ᵥ v`. -/
theorem fderiv_softmax_apply (z v : ι → ℝ) :
    fderiv ℝ (softmax : (ι → ℝ) → ι → ℝ) z v = softmaxJacobian (softmax z) *ᵥ v := by
  rw [fderiv_softmax, LinearMap.coe_toContinuousLinearMap', toLin'_apply', mulVecLin_apply]

/-! ### Kernel, range and rank -/

/-- For a probability vector `p` with no zero coordinate, the kernel of `softmaxJacobian p` is
the line of constant vectors. -/
theorem ker_toLin'_softmaxJacobian {p : ι → ℝ} (hp : ∀ i, p i ≠ 0) (hp1 : ∑ i, p i = 1) :
    LinearMap.ker (toLin' (softmaxJacobian p)) = Submodule.span ℝ {fun _ : ι ↦ (1 : ℝ)} := by
  ext v
  simp only [LinearMap.mem_ker, toLin'_apply', mulVecLin_apply, softmaxJacobian_mulVec,
    Submodule.mem_span_singleton, funext_iff, Pi.zero_apply, mul_eq_zero, sub_eq_zero, hp,
    false_or, Pi.smul_apply, smul_eq_mul, mul_one]
  constructor
  · exact fun h ↦ ⟨p ⬝ᵥ v, fun i ↦ (h i).symm⟩
  · rintro ⟨c, hc⟩ i
    obtain rfl : v = fun _ ↦ c := funext fun j ↦ (hc j).symm
    simp [dotProduct, ← Finset.sum_mul, hp1]

/-- For a probability vector `p` with no zero coordinate, a vector is in the range of
`softmaxJacobian p` if and only if its coordinates sum to zero. -/
theorem mem_range_toLin'_softmaxJacobian_iff {p : ι → ℝ} (hp : ∀ i, p i ≠ 0)
    (hp1 : ∑ i, p i = 1) (v : ι → ℝ) :
    v ∈ LinearMap.range (toLin' (softmaxJacobian p)) ↔ ∑ i, v i = 0 := by
  simp only [LinearMap.mem_range, toLin'_apply', mulVecLin_apply, softmaxJacobian_mulVec]
  constructor
  · rintro ⟨w, rfl⟩
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp1, one_mul, dotProduct,
      sub_self]
  · intro hv
    refine ⟨fun i ↦ v i / p i, funext fun i ↦ ?_⟩
    simp only [dotProduct, mul_div_cancel₀ _ (hp _), hv, sub_zero]

/-- For a probability vector `p` with no zero coordinate, `softmaxJacobian p` has rank
`card ι - 1`. -/
theorem rank_softmaxJacobian {p : ι → ℝ} (hp : ∀ i, p i ≠ 0) (hp1 : ∑ i, p i = 1) :
    (softmaxJacobian p).rank = Fintype.card ι - 1 := by
  have hι : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hp1
  have h := (toLin' (softmaxJacobian p)).finrank_range_add_finrank_ker
  rw [ker_toLin'_softmaxJacobian hp hp1,
    finrank_span_singleton (fun h ↦ one_ne_zero (congrFun h (Classical.arbitrary ι))),
    Module.finrank_fintype_fun_eq_card, toLin'_apply', finrank_range_mulVecLin] at h
  omega

/-- The kernel of the softmax Jacobian at `z` is the line of constant vectors. -/
theorem ker_toLin'_softmaxJacobian_softmax (z : ι → ℝ) :
    LinearMap.ker (toLin' (softmaxJacobian (softmax z))) =
      Submodule.span ℝ {fun _ : ι ↦ (1 : ℝ)} := by
  cases isEmpty_or_nonempty ι
  · exact Subsingleton.elim _ _
  exact ker_toLin'_softmaxJacobian (fun i ↦ (softmax_pos z i).ne') (sum_softmax z)

/-- A vector is in the range of the softmax Jacobian at `z` if and only if its coordinates sum to
zero. -/
theorem mem_range_toLin'_softmaxJacobian_softmax_iff (z v : ι → ℝ) :
    v ∈ LinearMap.range (toLin' (softmaxJacobian (softmax z))) ↔ ∑ i, v i = 0 := by
  cases isEmpty_or_nonempty ι
  · simp only [Finset.univ_eq_empty, Finset.sum_empty, iff_true]
    exact ⟨0, Subsingleton.elim _ _⟩
  exact mem_range_toLin'_softmaxJacobian_iff (fun i ↦ (softmax_pos z i).ne') (sum_softmax z) v

/-- The softmax Jacobian has rank `card ι - 1`. -/
theorem rank_softmaxJacobian_softmax (z : ι → ℝ) :
    (softmaxJacobian (softmax z)).rank = Fintype.card ι - 1 := by
  cases isEmpty_or_nonempty ι
  · have := (softmaxJacobian (softmax z)).rank_le_card_width
    rw [Fintype.card_eq_zero] at this ⊢
    omega
  exact rank_softmaxJacobian (fun i ↦ (softmax_pos z i).ne') (sum_softmax z)

end Jacobian

/-- The softmax map is differentiable. -/
theorem differentiable_softmax : Differentiable ℝ (softmax : (ι → ℝ) → ι → ℝ) := by
  classical
  exact fun z ↦ (hasFDerivAt_softmax z).differentiableAt

/-- **The derivative of a softmax-weighted mean.** For vectors `x j` of a real normed space, the
map `z ↦ ∑ j, softmax z j • x j` has derivative `v ↦ ∑ j, (p_j v_j) • (x j - m)` at `z`, where
`p = softmax z` and `m = ∑ l, p_l • x l` is the weighted mean. -/
theorem hasFDerivAt_sum_softmax_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : ι → E) (z : ι → ℝ) :
    HasFDerivAt (fun z ↦ ∑ j, softmax z j • x j)
      (∑ j, (softmax z j • ContinuousLinearMap.proj j : (ι → ℝ) →L[ℝ] ℝ).smulRight
        (x j - ∑ l, softmax z l • x l)) z := by
  classical
  refine (HasFDerivAt.fun_sum fun j _ ↦
    ((hasFDerivAt_apply j (softmax z)).comp z (hasFDerivAt_softmax z)).smul_const
      (x j)).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simpa only [sum_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    LinearMap.coe_toContinuousLinearMap', toLin'_apply', mulVecBilin_apply,
    ContinuousLinearMap.proj_apply, smul_apply, smul_eq_mul] using
    sum_softmaxJacobian_mulVec_smul (softmax z) v x

end TauCeti
