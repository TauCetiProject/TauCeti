/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Softmax.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# The Lipschitz constant of the softmax map

The softmax map `TauCeti.softmax` is `1/2`-Lipschitz, both for the sup norm on `ι → ℝ` and for
the Euclidean norm, where it is the map `TauCeti.softmaxL2` on `EuclideanSpace ℝ ι`. With at
least two coordinates no smaller constant works for either norm. The two norms behave
differently at the extremes: for the sup norm the Jacobian has norm exactly `1/2` at an explicit
point, while for the Euclidean norm it has norm `1/2` only in dimension two, at the points with
equal coordinates; in dimension at least three the Euclidean bound `1/2` is approached but never
attained.

## Main definitions

* `TauCeti.softmaxL2`: the softmax map on `EuclideanSpace ℝ ι`.

## Main results

* `TauCeti.norm_fderiv_softmax_le`: for the sup norm the softmax Jacobian has operator norm at
  most `1/2`.
* `TauCeti.norm_fderiv_softmax_single_log`: for `card ι ≥ 2` the bound is attained at
  `Pi.single i (log (card ι - 1))`.
* `TauCeti.norm_fderiv_softmaxL2_le`: for the Euclidean norm the Jacobian has operator norm at
  most `1/2`.
* `TauCeti.norm_fderiv_softmaxL2_eq_half_iff`: for the Euclidean norm the value `1/2` is
  attained exactly when `card ι = 2` and the two coordinates of the point are equal.
* `TauCeti.lipschitzWith_softmax`, `TauCeti.lipschitzWith_softmaxL2`: both maps are
  `1/2`-Lipschitz.
* `TauCeti.lipschitzWith_softmax_iff`, `TauCeti.lipschitzWith_softmaxL2_iff`: for `card ι ≥ 2`,
  either map is `K`-Lipschitz exactly when `1/2 ≤ K`.

## Implementation notes

For the sup norm, row `i` of the Jacobian `diagonal p - vecMulVec p p` has absolute sum
`2 p_i (1 - p_i) ≤ 1/2`. For the Euclidean norm the Jacobian is symmetric, so its operator norm
is the largest value of its Rayleigh quotient. The quadratic form is the variance
`∑ i, p_i v_i ^ 2 - (∑ i, p_i v_i) ^ 2`, and the identity
`2 ∑ i, p_i (1 - p_i) v_i ^ 2 - Var_p v = (1/2) ∑_{i ≠ j} p_i p_j (v_i + v_j) ^ 2` bounds it by
`2 ∑ i, p_i (1 - p_i) v_i ^ 2 ≤ ‖v‖ ^ 2 / 2`, and describes the equality case. The lower bound in
dimension at least three comes from the points with two equal large coordinates, where
`Pi.single a 1 - Pi.single b 1` is an eigenvector with eigenvalue tending to `1/2`.

## References

* P. Nair, *Softmax is 1/2-Lipschitz: a tight bound across all ℓp norms*, arXiv:2510.23012,
  2025, Theorem 1 and Proposition 2: the constant `1/2`, attained for the sup norm at
  `(log (n - 1), 0, …, 0)`. The proof of the Euclidean bound and of its equality case given here
  is different.
* B. Gao and L. Pavel, *On the properties of the softmax function with application in game
  theory and reinforcement learning*, arXiv:1704.00805, 2018, Proposition 4 (the constant `1`).
-/

public section

noncomputable section

namespace TauCeti

open Matrix Filter Topology
open scoped NNReal

variable {ι : Type*} [Fintype ι]

/-! ### The sup norm -/

section SupNorm

variable [DecidableEq ι]

/-- A sum over all indices but one. -/
private theorem sum_ite_eq_zero_else (i : ι) (f : ι → ℝ) :
    ∑ j, (if i = j then 0 else f j) = ∑ j, f j - f i := by
  have h : ∀ j, (if i = j then 0 else f j) = f j - if i = j then f j else 0 := fun j ↦ by
    split_ifs <;> simp
  simp only [h, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- Row `i` of the softmax Jacobian of a probability vector `p`, applied to `v`, is at most
`2 p_i (1 - p_i) ‖v‖` in absolute value. -/
private theorem abs_softmaxJacobian_mulVec_le {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hp1 : ∑ i, p i = 1) (v : ι → ℝ) (i : ι) :
    |(softmaxJacobian p *ᵥ v) i| ≤ 2 * p i * (1 - p i) * ‖v‖ := by
  have hμ : v i - p ⬝ᵥ v = ∑ j, p j * (v i - v j) := by
    simp only [dotProduct, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp1, one_mul]
  have hterm : ∀ j, |p j * (v i - v j)| ≤ if i = j then 0 else 2 * ‖v‖ * p j := fun j ↦ by
    split_ifs with hj
    · simp [← hj]
    · rw [abs_mul, abs_of_nonneg (hp j), mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (hp j)
      calc |v i - v j| ≤ |v i| + |v j| := abs_sub _ _
        _ ≤ ‖v‖ + ‖v‖ := by
          rw [← Real.norm_eq_abs, ← Real.norm_eq_abs]
          exact add_le_add (norm_le_pi_norm v i) (norm_le_pi_norm v j)
        _ = 2 * ‖v‖ := by ring
  have hsum : |v i - p ⬝ᵥ v| ≤ 2 * ‖v‖ * (1 - p i) := by
    rw [hμ]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ ↦ hterm j).trans ?_)
    rw [sum_ite_eq_zero_else, ← Finset.mul_sum, hp1, mul_sub, mul_one]
  rw [softmaxJacobian_mulVec, abs_mul, abs_of_nonneg (hp i)]
  calc p i * |v i - p ⬝ᵥ v| ≤ p i * (2 * ‖v‖ * (1 - p i)) := by gcongr; exact hp i
    _ = 2 * p i * (1 - p i) * ‖v‖ := by ring

/-- For a probability vector `p`, the matrix `softmaxJacobian p` has operator norm at most `1/2`
for the sup norm. -/
theorem norm_toContinuousLinearMap_toLin'_softmaxJacobian_le {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hp1 : ∑ i, p i = 1) :
    ‖LinearMap.toContinuousLinearMap (toLin' (softmaxJacobian p))‖ ≤ 1 / 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
  rw [LinearMap.coe_toContinuousLinearMap', toLin'_apply', mulVecLin_apply, Real.norm_eq_abs]
  refine (abs_softmaxJacobian_mulVec_le hp hp1 v i).trans ?_
  nlinarith [mul_nonneg (sq_nonneg (2 * p i - 1)) (norm_nonneg v)]

/-- For a probability vector `p` with a coordinate equal to `1/2`, the matrix `softmaxJacobian p`
has operator norm exactly `1/2` for the sup norm. -/
theorem norm_toContinuousLinearMap_toLin'_softmaxJacobian_eq_half {p : ι → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) {i : ι} (hpi : p i = 1 / 2) :
    ‖LinearMap.toContinuousLinearMap (toLin' (softmaxJacobian p))‖ = 1 / 2 := by
  refine le_antisymm (norm_toContinuousLinearMap_toLin'_softmaxJacobian_le hp hp1) ?_
  -- the vector equal to `1` at `i` and to `-1` elsewhere
  set v : ι → ℝ := fun j ↦ 2 * (if j = i then 1 else 0) - 1
  have hv : ‖v‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j ↦ by
    by_cases hj : j = i <;> norm_num [v, hj]
  have hdot : p ⬝ᵥ v = 2 * p i - 1 := by
    simp only [dotProduct, v, mul_sub, mul_one, Finset.sum_sub_distrib, hp1, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  set T := LinearMap.toContinuousLinearMap (toLin' (softmaxJacobian p))
  calc (1 / 2 : ℝ) = |(softmaxJacobian p *ᵥ v) i| := by
        rw [softmaxJacobian_mulVec]
        simp only [hdot, v, ite_true]
        rw [hpi]
        norm_num
    _ ≤ ‖T v‖ := by
        rw [← Real.norm_eq_abs]
        exact norm_le_pi_norm (T v) i
    _ ≤ ‖T‖ * ‖v‖ := T.le_opNorm v
    _ ≤ ‖T‖ := mul_le_of_le_one_right (norm_nonneg T) hv

/-- The sum of the exponentials of `Pi.single i c`. -/
private theorem sum_exp_single (i : ι) (c : ℝ) :
    ∑ j, Real.exp ((Pi.single i c : ι → ℝ) j) = Real.exp c + (Fintype.card ι - 1) := by
  have h : ∀ j, Real.exp ((Pi.single i c : ι → ℝ) j) =
      (Pi.single i (Real.exp c - 1) : ι → ℝ) j + 1 := fun j ↦ by
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  simp only [h, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ, ite_true,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  ring

/-- With `n = card ι ≥ 2`, the softmax of the point `Pi.single i (log (n - 1))` has `i`-th
coordinate `1/2`. -/
theorem softmax_single_log (h : 2 ≤ Fintype.card ι) (i : ι) :
    softmax (Pi.single i (Real.log ((Fintype.card ι : ℝ) - 1))) i = 1 / 2 := by
  have hn : (0 : ℝ) < (Fintype.card ι : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast h
    linarith
  rw [softmax_apply, sum_exp_single, Pi.single_eq_same, Real.exp_log hn]
  field_simp
  ring

/-- **The sup-norm bound `1/2` is attained.** With `n = card ι ≥ 2`, the softmax Jacobian at
`Pi.single i (log (n - 1))` has sup-norm operator norm `1/2`. -/
theorem norm_fderiv_softmax_single_log (h : 2 ≤ Fintype.card ι) (i : ι) :
    ‖fderiv ℝ (softmax : (ι → ℝ) → ι → ℝ)
      (Pi.single i (Real.log ((Fintype.card ι : ℝ) - 1)))‖ = 1 / 2 := by
  have : Nonempty ι := ⟨i⟩
  rw [fderiv_softmax]
  exact norm_toContinuousLinearMap_toLin'_softmaxJacobian_eq_half
    (fun j ↦ (softmax_pos _ j).le) (sum_softmax _) (softmax_single_log h i)

end SupNorm

/-- **The softmax Jacobian has sup-norm operator norm at most `1/2`.** -/
theorem norm_fderiv_softmax_le (z : ι → ℝ) :
    ‖fderiv ℝ (softmax : (ι → ℝ) → ι → ℝ) z‖ ≤ 1 / 2 := by
  classical
  cases isEmpty_or_nonempty ι
  · rw [Subsingleton.elim (fderiv ℝ (softmax : (ι → ℝ) → ι → ℝ) z) 0, norm_zero]
    norm_num
  rw [fderiv_softmax]
  exact norm_toContinuousLinearMap_toLin'_softmaxJacobian_le (fun i ↦ (softmax_pos z i).le)
    (sum_softmax z)

/-- **The softmax map is `1/2`-Lipschitz for the sup norm.** -/
theorem lipschitzWith_softmax : LipschitzWith (1 / 2) (softmax : (ι → ℝ) → ι → ℝ) := by
  classical
  refine lipschitzWith_of_nnNorm_fderiv_le differentiable_softmax fun z ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm]
  push_cast
  exact norm_fderiv_softmax_le z

/-- **The constant `1/2` is sharp for the sup norm.** With at least two coordinates, the softmax
map is `K`-Lipschitz for the sup norm exactly when `1/2 ≤ K`. -/
theorem lipschitzWith_softmax_iff (h : 2 ≤ Fintype.card ι) {K : ℝ≥0} :
    LipschitzWith K (softmax : (ι → ℝ) → ι → ℝ) ↔ 1 / 2 ≤ K := by
  classical
  refine ⟨fun hK ↦ ?_, fun hK ↦ lipschitzWith_softmax.weaken hK⟩
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  let i := Classical.arbitrary ι
  have hle := norm_fderiv_le_of_lipschitz ℝ hK
    (x₀ := Pi.single i (Real.log ((Fintype.card ι : ℝ) - 1)))
  rw [norm_fderiv_softmax_single_log h i] at hle
  rw [← NNReal.coe_le_coe]
  push_cast
  exact hle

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

/-- The quadratic form of `softmaxJacobian p` is the variance `∑ i, p_i v_i ^ 2 - (p ⬝ᵥ v) ^ 2`. -/
private theorem softmaxJacobian_mulVec_dotProduct (p v : ι → ℝ) :
    softmaxJacobian p *ᵥ v ⬝ᵥ v = ∑ i, p i * v i ^ 2 - (p ⬝ᵥ v) ^ 2 := by
  rw [softmaxJacobian_mulVec]
  simp only [dotProduct]
  rw [pow_two (∑ i, p i * v i), Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- For a probability vector `p` the quadratic form of `softmaxJacobian p` is nonnegative. -/
private theorem softmaxJacobian_mulVec_dotProduct_nonneg {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hp1 : ∑ i, p i = 1) (v : ι → ℝ) : 0 ≤ softmaxJacobian p *ᵥ v ⬝ᵥ v := by
  have h : softmaxJacobian p *ᵥ v ⬝ᵥ v = ∑ i, p i * (v i - p ⬝ᵥ v) ^ 2 := by
    have h' : ∀ i, p i * (v i - p ⬝ᵥ v) ^ 2 =
        p i * v i ^ 2 - 2 * (p ⬝ᵥ v) * (p i * v i) + (p ⬝ᵥ v) ^ 2 * p i := fun i ↦ by ring
    rw [softmaxJacobian_mulVec_dotProduct]
    simp only [h', Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hp1]
    simp only [dotProduct]
    ring
  rw [h]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hp i) (sq_nonneg _)

omit [Fintype ι] in
/-- The off-diagonal terms `p_i p_j (v_i + v_j) ^ 2` are nonnegative. -/
private theorem offDiag_term_nonneg {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (v : ι → ℝ) (i j : ι) :
    0 ≤ if i = j then 0 else p i * p j * (v i + v j) ^ 2 := by
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (mul_nonneg (hp i) (hp j)) (sq_nonneg _)

/-- The gap between `2 ∑ i, p_i (1 - p_i) v_i ^ 2` and the quadratic form of `softmaxJacobian p`
is `(1/2) ∑_{i ≠ j} p_i p_j (v_i + v_j) ^ 2`. -/
private theorem two_mul_sum_sub_softmaxJacobian_mulVec_dotProduct {p : ι → ℝ}
    (hp1 : ∑ i, p i = 1) (v : ι → ℝ) :
    2 * ∑ i, p i * (1 - p i) * v i ^ 2 - softmaxJacobian p *ᵥ v ⬝ᵥ v =
      (∑ i, ∑ j, if i = j then 0 else p i * p j * (v i + v j) ^ 2) / 2 := by
  have hS : ∑ i, ∑ j, p i * p j * (v i + v j) ^ 2 =
      2 * (∑ i, p i * v i ^ 2) * ∑ j, p j + 2 * (p ⬝ᵥ v) ^ 2 := by
    have h : ∀ i j, p i * p j * (v i + v j) ^ 2 =
        p i * v i ^ 2 * p j + 2 * (p i * v i) * (p j * v j) + p i * (p j * v j ^ 2) :=
      fun i j ↦ by ring
    simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, dotProduct]
    ring
  have h1 : ∑ i, p i * (1 - p i) * v i ^ 2 = ∑ i, p i * v i ^ 2 - ∑ i, p i ^ 2 * v i ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have h2 : ∑ i, p i * p i * (v i + v i) ^ 2 = 4 * ∑ i, p i ^ 2 * v i ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  simp only [sum_ite_eq_zero_else, Finset.sum_sub_distrib, hS, h1, h2, hp1,
    softmaxJacobian_mulVec_dotProduct]
  ring

/-- For a probability vector `p` the quadratic form of `softmaxJacobian p` is at most
`‖v‖ ^ 2 / 2`. -/
private theorem softmaxJacobian_mulVec_dotProduct_le {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hp1 : ∑ i, p i = 1) (v : ι → ℝ) :
    softmaxJacobian p *ᵥ v ⬝ᵥ v ≤ (∑ i, v i ^ 2) / 2 := by
  have hgap := two_mul_sum_sub_softmaxJacobian_mulVec_dotProduct hp1 v
  have hoff : 0 ≤ ∑ i, ∑ j, if i = j then 0 else p i * p j * (v i + v j) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ offDiag_term_nonneg hp v i j
  have hdiag : 2 * ∑ i, p i * (1 - p i) * v i ^ 2 ≤ (∑ i, v i ^ 2) / 2 := by
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    nlinarith [mul_nonneg (sq_nonneg (2 * p i - 1)) (sq_nonneg (v i))]
  linarith

/-- If the quadratic form of `softmaxJacobian p` equals `‖v‖ ^ 2 / 2` for a probability vector
`p` with positive coordinates, then `v_i + v_j = 0` whenever `i ≠ j`, and `p_i = 1/2` wherever
`v_i ≠ 0`: both nonnegative parts of the gap in `softmaxJacobian_mulVec_dotProduct_le` vanish. -/
private theorem add_eq_zero_and_eq_half_of_softmaxJacobian_mulVec_dotProduct_eq {p : ι → ℝ}
    (hp : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1) {v : ι → ℝ}
    (h : softmaxJacobian p *ᵥ v ⬝ᵥ v = (∑ i, v i ^ 2) / 2) :
    (∀ i j, i ≠ j → v i + v j = 0) ∧ ∀ i, v i ≠ 0 → p i = 1 / 2 := by
  have hgap := two_mul_sum_sub_softmaxJacobian_mulVec_dotProduct hp1 v
  have hdiag : (∑ i, v i ^ 2) / 2 - 2 * ∑ i, p i * (1 - p i) * v i ^ 2 =
      ∑ i, (2 * p i - 1) ^ 2 * v i ^ 2 / 2 := by
    rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hoff_nonneg : ∀ i, 0 ≤ ∑ j, if i = j then 0 else p i * p j * (v i + v j) ^ 2 :=
    fun i ↦ Finset.sum_nonneg fun j _ ↦ offDiag_term_nonneg (fun i ↦ (hp i).le) v i j
  have hdiag_nonneg : ∀ i, 0 ≤ (2 * p i - 1) ^ 2 * v i ^ 2 / 2 := fun i ↦ by positivity
  have hoff_sum := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ hoff_nonneg i
  have hdiag_sum := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ hdiag_nonneg i
  have hoff0 : ∑ i, ∑ j, (if i = j then 0 else p i * p j * (v i + v j) ^ 2) = 0 := by linarith
  have hdiag0 : ∑ i, (2 * p i - 1) ^ 2 * v i ^ 2 / 2 = 0 := by linarith
  refine ⟨fun i j hij ↦ ?_, fun i hi ↦ ?_⟩
  · have hi := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hoff_nonneg i).1 hoff0 i
      (Finset.mem_univ i)
    have hij' := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      offDiag_term_nonneg (fun i ↦ (hp i).le) v i j).1 hi j (Finset.mem_univ j)
    simp only [hij, ↓reduceIte] at hij'
    exact pow_eq_zero_iff two_ne_zero |>.1 <|
      (mul_eq_zero.1 hij').resolve_left (mul_pos (hp i) (hp j)).ne'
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
    Fintype.card ι = 2 ∧ ∀ i, p i = 1 / 2 := by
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
  have hp_half : ∀ i, p i = 1 / 2 := fun i ↦ by
    rcases hall i with rfl | rfl
    · exact hhalf i ha
    · exact hhalf i (by rw [hvb]; exact neg_ne_zero.2 ha)
  refine ⟨?_, hp_half⟩
  have huniv : (Finset.univ : Finset ι) = {a, b} :=
    Finset.ext fun c ↦ by simp [hall c]
  rw [← Finset.card_univ, huniv, Finset.card_pair hba.symm]

/-- The quadratic form of `softmaxJacobian p` on `EuclideanSpace ℝ ι`. -/
private theorem inner_toEuclideanLin_softmaxJacobian (p : ι → ℝ) (v : EuclideanSpace ℝ ι) :
    inner ℝ (toEuclideanLin (softmaxJacobian p) v) v =
      softmaxJacobian p *ᵥ WithLp.ofLp v ⬝ᵥ WithLp.ofLp v := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, ofLp_toLpLin, dotProduct_comm]

/-- For a probability vector `p`, the quadratic form of `softmaxJacobian p` on
`EuclideanSpace ℝ ι` lies between `0` and `‖v‖ ^ 2 / 2`. -/
private theorem inner_toEuclideanLin_softmaxJacobian_mem_Icc {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hp1 : ∑ i, p i = 1) (v : EuclideanSpace ℝ ι) :
    0 ≤ inner ℝ (toEuclideanLin (softmaxJacobian p) v) v ∧
      inner ℝ (toEuclideanLin (softmaxJacobian p) v) v ≤ ‖v‖ ^ 2 / 2 := by
  rw [inner_toEuclideanLin_softmaxJacobian, EuclideanSpace.real_norm_sq_eq]
  exact ⟨softmaxJacobian_mulVec_dotProduct_nonneg hp hp1 _,
    softmaxJacobian_mulVec_dotProduct_le hp hp1 _⟩

/-- The linear map `toEuclideanLin (softmaxJacobian p)` is symmetric. -/
private theorem isSymmetric_toContinuousLinearMap_toEuclideanLin_softmaxJacobian (p : ι → ℝ) :
    ((LinearMap.toContinuousLinearMap (toEuclideanLin (softmaxJacobian p)) :
      EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι →ₗ[ℝ] _).IsSymmetric := by
  rw [LinearMap.coe_toContinuousLinearMap]
  exact isSymmetric_toEuclideanLin_iff.2 (isHermitian_softmaxJacobian p)

/-- For a probability vector `p`, the matrix `softmaxJacobian p` has operator norm at most `1/2`
for the Euclidean norm. -/
theorem norm_toContinuousLinearMap_toEuclideanLin_softmaxJacobian_le {p : ι → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    ‖LinearMap.toContinuousLinearMap (toEuclideanLin (softmaxJacobian p))‖ ≤ 1 / 2 := by
  set T := LinearMap.toContinuousLinearMap (toEuclideanLin (softmaxJacobian p))
  rw [T.norm_eq_iSup_rayleighQuotient
    (isSymmetric_toContinuousLinearMap_toEuclideanLin_softmaxJacobian p)]
  refine ciSup_le fun v ↦ ?_
  obtain ⟨h0, h1⟩ := inner_toEuclideanLin_softmaxJacobian_mem_Icc hp hp1 v
  rw [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
    RCLike.re_to_real, LinearMap.coe_toContinuousLinearMap', abs_div, abs_of_nonneg h0,
    abs_of_nonneg (sq_nonneg _)]
  exact div_le_of_le_mul₀ (sq_nonneg _) (by norm_num) (by linarith)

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

/-- If `p a = p b` with `a ≠ b` and `p a ≥ 0`, then `softmaxJacobian p` has Euclidean operator
norm at least `p a`. -/
private theorem le_norm_toContinuousLinearMap_toEuclideanLin_softmaxJacobian {p : ι → ℝ}
    {a b : ι} (hab : a ≠ b) (h : p a = p b) (hpa : 0 ≤ p a) :
    p a ≤ ‖LinearMap.toContinuousLinearMap (toEuclideanLin (softmaxJacobian p))‖ := by
  set T := LinearMap.toContinuousLinearMap (toEuclideanLin (softmaxJacobian p))
  set w : EuclideanSpace ℝ ι := WithLp.toLp 2 (Pi.single a 1 - Pi.single b 1)
  have hTw : T w = p a • w := by
    rw [LinearMap.coe_toContinuousLinearMap', toLpLin_apply, WithLp.ofLp_toLp,
      softmaxJacobian_mulVec_single_sub_single hab h, WithLp.toLp_smul]
  have hw : 0 < ‖w‖ := by
    refine norm_pos_iff.2 fun hw0 ↦ ?_
    have := congrArg (fun x : EuclideanSpace ℝ ι ↦ x a) hw0
    simp [w, hab] at this
  have hle := T.le_opNorm w
  rw [hTw, norm_smul, Real.norm_eq_abs, abs_of_nonneg hpa] at hle
  exact le_of_mul_le_mul_right hle hw

/-- For a probability vector `p`, some `v ≠ 0` has `⟪J v, v⟫ = ‖J‖ ‖v‖ ^ 2` for the matrix
`J = softmaxJacobian p` on `EuclideanSpace ℝ ι`: the largest value of the Rayleigh quotient of
the symmetric matrix `J` is an eigenvalue, and it is the operator norm since the quadratic form
of `J` is nonnegative. -/
private theorem exists_inner_toEuclideanLin_softmaxJacobian_eq [Nonempty ι] {p : ι → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    ∃ v : EuclideanSpace ℝ ι, v ≠ 0 ∧ inner ℝ (toEuclideanLin (softmaxJacobian p) v) v =
      ‖LinearMap.toContinuousLinearMap (toEuclideanLin (softmaxJacobian p))‖ * ‖v‖ ^ 2 := by
  set T := LinearMap.toContinuousLinearMap (toEuclideanLin (softmaxJacobian p))
  have hTs := isSymmetric_toContinuousLinearMap_toEuclideanLin_softmaxJacobian p
  have hbound := inner_toEuclideanLin_softmaxJacobian_mem_Icc hp hp1
  have hTv : ∀ x, T x = toEuclideanLin (softmaxJacobian p) x := fun x ↦
    congrFun (LinearMap.coe_toContinuousLinearMap' _) x
  obtain ⟨v, hv⟩ := hTs.hasEigenvalue_iSup_of_finiteDimensional.exists_hasEigenvector
  set μ := ⨆ x : { x : EuclideanSpace ℝ ι // x ≠ 0 },
    RCLike.re (inner ℝ ((T : EuclideanSpace ℝ ι →ₗ[ℝ] _) x) (x : EuclideanSpace ℝ ι)) /
      ‖(x : EuclideanSpace ℝ ι)‖ ^ 2
  have hv0 : v ≠ 0 := (Module.End.hasEigenvector_iff.1 hv).2
  have hvpos : 0 < ‖v‖ ^ 2 := by positivity
  have hinner : inner ℝ (T v) v = μ * ‖v‖ ^ 2 := by
    have := hv.apply_eq_smul
    rw [ContinuousLinearMap.coe_coe] at this
    rw [this, real_inner_smul_left, real_inner_self_eq_norm_sq, RCLike.ofReal_real_eq_id, id]
  refine ⟨v, hv0, ?_⟩
  rw [← hTv, hinner]
  congr 1
  refine le_antisymm ?_ ?_
  · -- `μ ‖v‖ ^ 2 = ⟪T v, v⟫ ≤ ‖T‖ ‖v‖ ^ 2`
    refine le_of_mul_le_mul_right ?_ hvpos
    calc μ * ‖v‖ ^ 2 = inner ℝ (T v) v := hinner.symm
      _ ≤ ‖T v‖ * ‖v‖ := real_inner_le_norm _ _
      _ ≤ ‖T‖ * ‖v‖ * ‖v‖ := by gcongr; exact T.le_opNorm v
      _ = ‖T‖ * ‖v‖ ^ 2 := by ring
  · -- every value of the Rayleigh quotient is at most `μ`
    have hv0' := (hbound v).1
    rw [← hTv, hinner] at hv0'
    have hμ0 : 0 ≤ μ := nonneg_of_mul_nonneg_left hv0' hvpos
    rw [T.norm_eq_iSup_rayleighQuotient hTs]
    refine ciSup_le fun x ↦ ?_
    have hx0 := (hbound x).1
    rw [← hTv] at hx0
    rw [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
      abs_of_nonneg (div_nonneg (by simpa using hx0) (sq_nonneg _))]
    by_cases hx : x = 0
    · simpa [hx] using hμ0
    refine le_ciSup (f := fun x : { x : EuclideanSpace ℝ ι // x ≠ 0 } ↦
      RCLike.re (inner ℝ ((T : EuclideanSpace ℝ ι →ₗ[ℝ] _) x) (x : EuclideanSpace ℝ ι)) /
        ‖(x : EuclideanSpace ℝ ι)‖ ^ 2) ⟨1 / 2, ?_⟩ ⟨x, hx⟩
    rintro _ ⟨y, rfl⟩
    have hy1 := (hbound y).2
    rw [← hTv] at hy1
    refine div_le_of_le_mul₀ (sq_nonneg _) (by norm_num) ?_
    rw [RCLike.re_to_real, ContinuousLinearMap.coe_coe]
    linarith

/-- For a probability vector `p` with positive coordinates, the matrix `softmaxJacobian p` has
Euclidean operator norm `1/2` exactly when there are two coordinates and `p = (1/2, 1/2)`. -/
theorem norm_toContinuousLinearMap_toEuclideanLin_softmaxJacobian_eq_half_iff {p : ι → ℝ}
    (hp : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1) :
    ‖LinearMap.toContinuousLinearMap (toEuclideanLin (softmaxJacobian p))‖ = 1 / 2 ↔
      Fintype.card ι = 2 ∧ ∀ i, p i = 1 / 2 := by
  constructor
  · intro hT
    have : Nonempty ι := by
      by_contra! h
      simp at hp1
    obtain ⟨v, hv0, hv⟩ := exists_inner_toEuclideanLin_softmaxJacobian_eq (fun i ↦ (hp i).le) hp1
    refine card_eq_two_of_softmaxJacobian_mulVec_dotProduct_eq hp hp1
      (v := WithLp.ofLp v) (fun h ↦ hv0 (by simpa using congrArg (WithLp.toLp 2) h)) ?_
    rw [← inner_toEuclideanLin_softmaxJacobian, hv, hT, EuclideanSpace.real_norm_sq_eq]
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
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)).congr_fderiv ?_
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
    ‖fderiv ℝ softmaxL2 x‖ ≤ 1 / 2 := by
  classical
  cases isEmpty_or_nonempty ι
  · rw [Subsingleton.elim (fderiv ℝ softmaxL2 x) 0, norm_zero]
    norm_num
  rw [fderiv_softmaxL2]
  exact norm_toContinuousLinearMap_toEuclideanLin_softmaxJacobian_le
    (fun i ↦ (softmax_pos _ i).le) (sum_softmax _)

/-- **Equality in the Euclidean bound.** The softmax Jacobian at `x` has Euclidean operator norm
`1/2` exactly when there are two coordinates and the two coordinates of `x` are equal. -/
theorem norm_fderiv_softmaxL2_eq_half_iff (x : EuclideanSpace ℝ ι) :
    ‖fderiv ℝ softmaxL2 x‖ = 1 / 2 ↔ Fintype.card ι = 2 ∧ ∃ i j, i ≠ j ∧ x i = x j := by
  classical
  cases isEmpty_or_nonempty ι
  · rw [Subsingleton.elim (fderiv ℝ softmaxL2 x) 0, norm_zero, Fintype.card_eq_zero]
    norm_num
  rw [fderiv_softmaxL2, norm_toContinuousLinearMap_toEuclideanLin_softmaxJacobian_eq_half_iff
    (softmax_pos _) (sum_softmax _)]
  refine and_congr_right fun hcard ↦ ?_
  have hsoftmax : ∀ i j, softmax (WithLp.ofLp x) i = softmax (WithLp.ofLp x) j ↔ x i = x j :=
    fun i j ↦ by
      rw [softmax_apply, softmax_apply,
        div_left_inj₀ (Finset.univ.sum_exp_pos Finset.univ_nonempty _).ne', Real.exp_eq_exp]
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

/-- **The softmax map is `1/2`-Lipschitz for the Euclidean norm.** -/
theorem lipschitzWith_softmaxL2 : LipschitzWith (1 / 2) (softmaxL2 (ι := ι)) := by
  refine lipschitzWith_of_nnNorm_fderiv_le differentiable_softmaxL2 fun x ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm]
  push_cast
  exact norm_fderiv_softmaxL2_le x

/-- The softmax of the point equal to `T` at two coordinates `a ≠ b` and to `0` elsewhere has
`a`-th coordinate `(2 + (card ι - 2) e^{-T})⁻¹`. -/
private theorem softmax_single_add_single [DecidableEq ι] {a b : ι} (hab : a ≠ b) (T : ℝ) :
    softmax (Pi.single a T + Pi.single b T) a =
      (2 + ((Fintype.card ι : ℝ) - 2) * Real.exp (-T))⁻¹ := by
  have h : ∀ j, Real.exp ((Pi.single a T : ι → ℝ) j + (Pi.single b T : ι → ℝ) j) =
      1 + (Pi.single a (Real.exp T - 1) : ι → ℝ) j + (Pi.single b (Real.exp T - 1) : ι → ℝ) j :=
    fun j ↦ by
      by_cases hja : j = a
      · subst hja
        simp [hab]
      · by_cases hjb : j = b
        · subst hjb
          simp [hja]
        · simp [hja, hjb]
  have hsum : ∑ j, Real.exp ((Pi.single a T + Pi.single b T : ι → ℝ) j) =
      Fintype.card ι + 2 * (Real.exp T - 1) := by
    simp only [Pi.add_apply, h, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ,
      ite_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    ring
  have hnum : Real.exp ((Pi.single a T + Pi.single b T : ι → ℝ) a) = Real.exp T := by
    simp [hab]
  rw [softmax_apply, hsum, hnum, Real.exp_neg]
  have := Real.exp_pos T
  field_simp
  ring

/-- **The constant `1/2` is sharp for the Euclidean norm.** With at least two coordinates, the
Euclidean softmax map is `K`-Lipschitz exactly when `1/2 ≤ K`. -/
theorem lipschitzWith_softmaxL2_iff (h : 2 ≤ Fintype.card ι) {K : ℝ≥0} :
    LipschitzWith K (softmaxL2 (ι := ι)) ↔ 1 / 2 ≤ K := by
  classical
  refine ⟨fun hK ↦ ?_, fun hK ↦ lipschitzWith_softmaxL2.weaken hK⟩
  obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card ι)
  -- at the point equal to `T` at `a` and `b` and to `0` elsewhere, the derivative has norm at
  -- least `(2 + (card ι - 2) e^{-T})⁻¹`, which tends to `1/2`
  have hle : ∀ T : ℝ, (2 + ((Fintype.card ι : ℝ) - 2) * Real.exp (-T))⁻¹ ≤ K := fun T ↦ by
    set x : EuclideanSpace ℝ ι := WithLp.toLp 2 (Pi.single a T + Pi.single b T)
    have hx : softmax (WithLp.ofLp x) a = softmax (WithLp.ofLp x) b := by
      simp only [x, softmax_apply, Pi.add_apply, Pi.single_eq_same,
        Pi.single_eq_of_ne' hab, Pi.single_eq_of_ne hab, add_zero, zero_add]
    rw [← softmax_single_add_single hab T]
    calc softmax (Pi.single a T + Pi.single b T) a
        ≤ ‖fderiv ℝ softmaxL2 x‖ := by
          rw [fderiv_softmaxL2]
          exact le_norm_toContinuousLinearMap_toEuclideanLin_softmaxJacobian hab hx
            (softmax_pos _ a).le
      _ ≤ K := norm_fderiv_le_of_lipschitz ℝ hK
  have hlim : Tendsto (fun T : ℝ ↦ (2 + ((Fintype.card ι : ℝ) - 2) * Real.exp (-T))⁻¹) atTop
      (𝓝 (2 + ((Fintype.card ι : ℝ) - 2) * 0)⁻¹) :=
    ((Real.tendsto_exp_neg_atTop_nhds_zero.const_mul _).const_add 2).inv₀ (by norm_num)
  rw [mul_zero, add_zero] at hlim
  rw [← NNReal.coe_le_coe]
  push_cast
  rw [one_div]
  exact le_of_tendsto' hlim hle

end TauCeti
