/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Lp.Matrix
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Analysis.Real.Sqrt
public import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.Algebra.BigOperators.Finset.WeightedCauchySchwarz
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Data.Matrix.DotProduct

/-!
# The largest absolute row sum of a matrix

The largest absolute row sum `maxAbsRowSum A = max_i ∑_j ‖A i j‖` of a finite matrix with
entries in a seminormed additive group is the norm `‖A‖₊` of Mathlib's scoped matrix norm
instance `Matrix.linftyOpNormedAddCommGroup` (`Matrix.linfty_opNNNorm_def`). When the entries lie
in a nontrivially normed field that is a normed `ℝ`-algebra, such as `ℝ` or `ℂ`, Mathlib's
`Matrix.linfty_opNNNorm_eq_opNNNorm` identifies that norm with the operator norm of `v ↦ A v` for
the sup norm on vectors. The definition here names the matrix norm without a scoped instance, so
that it can appear in statements, and `Matrix.maxAbsRowSum_eq_linfty_opNNNorm` transports
Mathlib's lemmas for that norm to it.

Besides that API, the file proves the sup-norm estimates on weighted covariance matrices of points
`y j` of `ℝ^k` with weights `p j` (nonnegative, summing to `1`), with squared Euclidean lengths
written as dot products:

* the covariance `∑_j p_j (y_j - μ)(y_j - μ)ᵀ` about the mean `μ = ∑_j p_j y_j` has largest
  absolute row sum at most `√k ∑_j p_j ‖y_j - a‖²`, for every point `a`;
* `∑_j p_j ‖(y_j - μ)(a - y_j)ᵀ‖∞ ≤ √k ∑_j p_j ‖y_j - a‖²`.

These are the estimates by which the second moment of attention weights about a token bounds the
sup-norm Jacobian of L2 self-attention (Kim–Papamakarios–Mnih). The first comes from a bound for
positive-semidefinite matrices, `‖A‖∞ ≤ √n tr A`
(`Matrix.PosSemidef.maxAbsRowSum_le_sqrt_card_mul_re_trace`), and from the decomposition of a
second moment about a point into the variance and the squared distance of the mean
(`TauCeti.sum_mul_dotProduct_sub_eq`, in `TauCeti.Data.Matrix.DotProduct`).

## Main declarations

* `Matrix.maxAbsRowSum`: the largest absolute row sum, valued in `ℝ≥0`.
* `Matrix.maxAbsRowSum_eq_linfty_opNNNorm`: it is the norm of Mathlib's scoped instance
  `Matrix.linftyOpNormedAddCommGroup`.
* `Matrix.maxAbsRowSum_le_iff`, `Matrix.sum_nnNorm_le_maxAbsRowSum`: its characterization.
* `Matrix.norm_toLpLin_top_top`, `Matrix.norm_toLpLin_one_one`: the operator norm of `v ↦ A v`
  for the `ℓ^∞` norm on vectors is the largest absolute row sum of `A`, and for the `ℓ¹` norm the
  largest absolute column sum.
* `Matrix.maxAbsRowSum_mul_le`, `Matrix.nnNorm_mulVec_le`, `Matrix.nnNorm_vecMul_le`:
  submultiplicativity and the bounds on matrix-vector products.
* `Matrix.maxAbsRowSum_vecMulVec`: `‖u vᵀ‖∞ = ‖u‖∞ ∑_j ‖v_j‖`, hence
  `‖u vᵀ‖∞ ≤ √k ‖u‖₂ ‖v‖₂` for real `v` of length `k` (`Matrix.maxAbsRowSum_vecMulVec_le`).
* `Matrix.PosSemidef.maxAbsRowSum_le_sqrt_card_mul_re_trace`: `‖A‖∞ ≤ √n tr A` for a
  positive-semidefinite `A`.
* `TauCeti.maxAbsRowSum_sum_smul_vecMulVec_sub_sum_smul_le`: the covariance bound above.
* `TauCeti.sum_mul_maxAbsRowSum_vecMulVec_sub_sum_smul_le`: the cross-term bound above.

## References

* H. Kim, G. Papamakarios and A. Mnih, *The Lipschitz constant of self-attention*, ICML 2021,
  arXiv:2006.04710, Appendix F, Lemmas F.3 and F.4.
-/

public section

open Finset
open scoped NNReal Matrix ComplexOrder

namespace Matrix

variable {l m n α : Type*} [Fintype m] [Fintype n]

section SeminormedAddCommGroup

variable [SeminormedAddCommGroup α]

/-- The largest absolute row sum `max_i ∑_j ‖A i j‖` of a matrix. It is Mathlib's norm `‖A‖₊`
for the scoped instance `Matrix.linftyOpNormedAddCommGroup`
(`Matrix.maxAbsRowSum_eq_linfty_opNNNorm`). When the entries lie in a nontrivially normed field
that is a normed `ℝ`-algebra, `Matrix.linfty_opNNNorm_eq_opNNNorm` further identifies that norm
with the operator norm of `v ↦ A v` for the sup norm on vectors. -/
noncomputable def maxAbsRowSum (A : Matrix m n α) : ℝ≥0 :=
  univ.sup fun i ↦ ∑ j, ‖A i j‖₊

/-- The largest absolute row sum is the supremum over the rows of `∑_j ‖A i j‖₊`. -/
theorem maxAbsRowSum_def (A : Matrix m n α) :
    maxAbsRowSum A = univ.sup fun i ↦ ∑ j, ‖A i j‖₊ := by
  rw [maxAbsRowSum]

open scoped Matrix.Norms.Operator in
/-- The largest absolute row sum is the norm `‖A‖₊` of Mathlib's scoped matrix norm instance
`Matrix.linftyOpNormedAddCommGroup`. -/
theorem maxAbsRowSum_eq_linfty_opNNNorm (A : Matrix m n α) : maxAbsRowSum A = ‖A‖₊ := by
  rw [maxAbsRowSum_def, linfty_opNNNorm_def]

open scoped Matrix.Norms.Operator in
/-- The largest absolute row sum, as a real number, is the norm `‖A‖` of Mathlib's scoped matrix
norm instance `Matrix.linftyOpNormedAddCommGroup`. -/
theorem coe_maxAbsRowSum_eq_linfty_opNorm (A : Matrix m n α) : (maxAbsRowSum A : ℝ) = ‖A‖ := by
  rw [maxAbsRowSum_eq_linfty_opNNNorm, coe_nnNorm]

/-- The largest absolute row sum is at most `c` exactly when every absolute row sum is. -/
theorem maxAbsRowSum_le_iff {A : Matrix m n α} {c : ℝ≥0} :
    maxAbsRowSum A ≤ c ↔ ∀ i, ∑ j, ‖A i j‖₊ ≤ c := by
  simp [maxAbsRowSum_def]

/-- Each absolute row sum is at most the largest one. -/
theorem sum_nnNorm_le_maxAbsRowSum (A : Matrix m n α) (i : m) :
    ∑ j, ‖A i j‖₊ ≤ maxAbsRowSum A :=
  maxAbsRowSum_le_iff.1 le_rfl i

open scoped Matrix.Norms.Operator in
/-- Each absolute row sum is at most the largest one. -/
theorem sum_norm_le_maxAbsRowSum (A : Matrix m n α) (i : m) :
    ∑ j, ‖A i j‖ ≤ maxAbsRowSum A := by
  rw [coe_maxAbsRowSum_eq_linfty_opNorm]
  exact sum_norm_le_linfty_opNorm A i

open scoped Matrix.Norms.Operator in
/-- A nonnegative real bound on every absolute row sum bounds the largest one. -/
theorem coe_maxAbsRowSum_le {A : Matrix m n α} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i, ∑ j, ‖A i j‖ ≤ c) : (maxAbsRowSum A : ℝ) ≤ c :=
  (coe_maxAbsRowSum_eq_linfty_opNorm A).trans_le (linfty_opNorm_le_of_sum_norm_le hc h)

/-- The zero matrix has largest absolute row sum `0`. -/
@[simp]
theorem maxAbsRowSum_zero : maxAbsRowSum (0 : Matrix m n α) = 0 := by
  simp [maxAbsRowSum_def]

open scoped Matrix.Norms.Operator in
/-- Negation does not change the largest absolute row sum. -/
@[simp]
theorem maxAbsRowSum_neg (A : Matrix m n α) : maxAbsRowSum (-A) = maxAbsRowSum A := by
  simp only [maxAbsRowSum_eq_linfty_opNNNorm, nnNorm_neg]

open scoped Matrix.Norms.Operator in
/-- The triangle inequality for the largest absolute row sum. -/
theorem maxAbsRowSum_add_le (A B : Matrix m n α) :
    maxAbsRowSum (A + B) ≤ maxAbsRowSum A + maxAbsRowSum B := by
  simp only [maxAbsRowSum_eq_linfty_opNNNorm]
  exact nnNorm_add_le A B

open scoped Matrix.Norms.Operator in
/-- The triangle inequality for finite sums of matrices. -/
theorem maxAbsRowSum_sum_le {ι : Type*} (s : Finset ι) (A : ι → Matrix m n α) :
    maxAbsRowSum (∑ i ∈ s, A i) ≤ ∑ i ∈ s, maxAbsRowSum (A i) := by
  simp only [maxAbsRowSum_eq_linfty_opNNNorm]
  exact nnNorm_sum_le s A

open scoped Matrix.Norms.Operator in
/-- Scaling a matrix by `r` scales its largest absolute row sum by `‖r‖`. -/
@[simp]
theorem maxAbsRowSum_smul {R : Type*} [SeminormedRing R] [Module R α] [NormSMulClass R α]
    (r : R) (A : Matrix m n α) : maxAbsRowSum (r • A) = ‖r‖₊ * maxAbsRowSum A := by
  simp only [maxAbsRowSum_eq_linfty_opNNNorm]
  exact nnNorm_smul r A

end SeminormedAddCommGroup

section NonUnitalSeminormedRing

variable [NonUnitalSeminormedRing α]

open scoped Matrix.Norms.Operator in
/-- The largest absolute row sum is submultiplicative. -/
theorem maxAbsRowSum_mul_le [Fintype l] (A : Matrix l m α) (B : Matrix m n α) :
    maxAbsRowSum (A * B) ≤ maxAbsRowSum A * maxAbsRowSum B := by
  simp only [maxAbsRowSum_eq_linfty_opNNNorm]
  exact linfty_opNNNorm_mul A B

open scoped Matrix.Norms.Operator in
/-- For the sup norm, `‖A v‖ ≤ ‖A‖∞ ‖v‖`. -/
theorem nnNorm_mulVec_le (A : Matrix m n α) (v : n → α) :
    ‖A *ᵥ v‖₊ ≤ maxAbsRowSum A * ‖v‖₊ := by
  rw [maxAbsRowSum_eq_linfty_opNNNorm]
  exact linfty_opNNNorm_mulVec A v

/-- For the sup norm, `‖A v‖ ≤ ‖A‖∞ ‖v‖`. -/
theorem norm_mulVec_le (A : Matrix m n α) (v : n → α) :
    ‖A *ᵥ v‖ ≤ maxAbsRowSum A * ‖v‖ :=
  NNReal.coe_le_coe.2 (nnNorm_mulVec_le A v)

/-- The rank-one matrix `u vᵀ` has largest absolute row sum `‖u‖ ∑_j ‖v j‖`, for the sup norm
of `u`. -/
@[simp]
theorem maxAbsRowSum_vecMulVec [NormMulClass α] (u : m → α) (v : n → α) :
    maxAbsRowSum (vecMulVec u v) = ‖u‖₊ * ∑ j, ‖v j‖₊ := by
  simp only [maxAbsRowSum_def, vecMulVec_apply, nnNorm_mul, ← mul_sum, Pi.nnNorm_def]
  exact (NNReal.finset_sup_mul _ _ _).symm

/-- For the sup norm, `‖vᵀ A‖ ≤ ‖Aᵀ‖∞ ‖v‖`. -/
theorem nnNorm_vecMul_le (v : m → α) (A : Matrix m n α) :
    ‖v ᵥ* A‖₊ ≤ maxAbsRowSum Aᵀ * ‖v‖₊ := by
  refine pi_nnNorm_le_iff.2 fun j ↦ ?_
  calc ‖∑ i, v i * A i j‖₊ ≤ ∑ i, ‖v i‖₊ * ‖A i j‖₊ :=
        (nnNorm_sum_le _ _).trans (sum_le_sum fun i _ ↦ nnNorm_mul_le _ _)
    _ ≤ ∑ i, ‖v‖₊ * ‖A i j‖₊ := by gcongr with i; exact nnNorm_le_pi_nnNorm v i
    _ ≤ ‖v‖₊ * maxAbsRowSum Aᵀ := by
        rw [← mul_sum]
        gcongr
        exact sum_nnNorm_le_maxAbsRowSum Aᵀ j
    _ = maxAbsRowSum Aᵀ * ‖v‖₊ := mul_comm _ _

/-- For the sup norm, `‖vᵀ A‖ ≤ ‖Aᵀ‖∞ ‖v‖`. -/
theorem norm_vecMul_le (v : m → α) (A : Matrix m n α) :
    ‖v ᵥ* A‖ ≤ maxAbsRowSum Aᵀ * ‖v‖ :=
  NNReal.coe_le_coe.2 (nnNorm_vecMul_le v A)

end NonUnitalSeminormedRing

/-! ### Operator norms for the `ℓ^∞` and `ℓ¹` norms on vectors -/

section LpOperatorNorm

variable [DecidableEq n] {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]

open scoped Matrix.Norms.Operator in
/-- For the sup norm `ℓ^∞` on vectors, the operator norm of `v ↦ A v` is the largest absolute row
sum of `A`. -/
theorem norm_toLpLin_top_top [NormedAlgebra ℝ 𝕜] (A : Matrix m n 𝕜) :
    ‖LinearMap.toContinuousLinearMap (toLpLin ⊤ ⊤ A)‖ = maxAbsRowSum A := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (NNReal.coe_nonneg _) fun v ↦ ?_) ?_
  · simpa [toLpLin_apply] using norm_mulVec_le A v.ofLp
  · rw [coe_maxAbsRowSum_eq_linfty_opNorm, linfty_opNorm_eq_opNorm]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
    simpa [toLpLin_apply] using
      (LinearMap.toContinuousLinearMap (toLpLin ⊤ ⊤ A)).le_opNorm (WithLp.toLp ⊤ v)

/-- For the `ℓ¹` norm on vectors, the operator norm of `v ↦ A v` is the largest absolute column
sum of `A`, the largest absolute row sum of `Aᵀ`. -/
theorem norm_toLpLin_one_one (A : Matrix m n 𝕜) :
    ‖LinearMap.toContinuousLinearMap (toLpLin 1 1 A)‖ = maxAbsRowSum Aᵀ := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (NNReal.coe_nonneg _) fun v ↦ ?_)
    (coe_maxAbsRowSum_le (norm_nonneg _) fun j ↦ ?_)
  · rw [LinearMap.coe_toContinuousLinearMap', toLpLin_apply, PiLp.norm_eq_of_L1,
      PiLp.norm_eq_of_L1, mul_sum]
    calc ∑ i, ‖(A *ᵥ v.ofLp) i‖ ≤ ∑ i, ∑ j, ‖A i j‖ * ‖v j‖ :=
          sum_le_sum fun i _ ↦ (norm_sum_le _ _).trans (sum_le_sum fun j _ ↦ norm_mul_le _ _)
      _ = ∑ j, (∑ i, ‖A i j‖) * ‖v j‖ := by rw [sum_comm]; simp only [sum_mul]
      _ ≤ ∑ j, (maxAbsRowSum Aᵀ : ℝ) * ‖v j‖ := by
          gcongr with j
          exact sum_norm_le_maxAbsRowSum Aᵀ j
  · have h := (LinearMap.toContinuousLinearMap (toLpLin 1 1 A)).le_opNorm
      (WithLp.toLp 1 (Pi.single j 1))
    simpa [toLpLin_apply, PiLp.norm_eq_of_L1, mulVec_single] using h

end LpOperatorNorm

/-! ### Positive-semidefinite matrices -/

/-- A positive-semidefinite matrix `A` of size `n` has largest absolute row sum at most
`√n tr A`. -/
theorem PosSemidef.maxAbsRowSum_le_sqrt_card_mul_re_trace {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix n n 𝕜} (hA : A.PosSemidef) :
    (maxAbsRowSum A : ℝ) ≤ √(Fintype.card n) * RCLike.re A.trace := by
  set d : n → ℝ := fun i ↦ RCLike.re (A i i)
  have hd (i : n) : 0 ≤ d i := hA.re_apply_self_nonneg i
  have htr : RCLike.re A.trace = ∑ i, d i := by simp [trace, d]
  have htr0 : 0 ≤ RCLike.re A.trace := by
    rw [htr]
    exact sum_nonneg fun i _ ↦ hd i
  -- Cauchy–Schwarz for the entries, `‖A i j‖ ≤ √(A i i) √(A j j)`.
  have hentry (i j : n) : ‖A i j‖ ≤ √(d i) * √(d j) := by
    rw [← Real.sqrt_mul (hd i)]
    refine Real.le_sqrt_of_sq_le ?_
    rw [← RCLike.normSq_eq_def']
    exact hA.normSq_le i j
  -- Cauchy–Schwarz for the sum, `∑ j, √(A j j) ≤ √n √(tr A)`.
  have hsum : ∑ j, √(d j) ≤ √(Fintype.card n) * √(RCLike.re A.trace) := by
    simpa [htr] using sum_sqrt_le_sqrt_card_mul_sqrt_sum univ fun j _ ↦ hd j
  refine coe_maxAbsRowSum_le (by positivity) fun i ↦ ?_
  calc ∑ j, ‖A i j‖ ≤ ∑ j, √(d i) * √(d j) := sum_le_sum fun j _ ↦ hentry i j
    _ = √(d i) * ∑ j, √(d j) := (mul_sum _ _ _).symm
    _ ≤ √(RCLike.re A.trace) * (√(Fintype.card n) * √(RCLike.re A.trace)) := by
      gcongr
      rw [htr]
      exact single_le_sum (fun j _ ↦ hd j) (mem_univ i)
    _ = √(Fintype.card n) * RCLike.re A.trace := by
      rw [mul_left_comm, Real.mul_self_sqrt htr0]

/-! ### Real rank-one matrices -/

/-- **Rank-one matrices in Euclidean lengths.** For real vectors `u : m → ℝ` and `v : n → ℝ`, the
rank-one matrix `u vᵀ` has largest absolute row sum at most `√(card n) ‖u‖₂ ‖v‖₂`, the Euclidean
lengths written as `√(u ⬝ᵥ u)` and `√(v ⬝ᵥ v)`. -/
theorem maxAbsRowSum_vecMulVec_le (u : m → ℝ) (v : n → ℝ) :
    (maxAbsRowSum (vecMulVec u v) : ℝ) ≤ √(Fintype.card n) * (√(u ⬝ᵥ u) * √(v ⬝ᵥ v)) := by
  -- The sup norm of `u` is at most its Euclidean length.
  have hu : ‖u‖ ≤ √(u ⬝ᵥ u) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i ↦ ?_
    rw [Real.norm_eq_abs, ← Real.sqrt_mul_self_eq_abs, dotProduct]
    exact Real.sqrt_le_sqrt
      (single_le_sum (f := fun j ↦ u j * u j) (fun j _ ↦ mul_self_nonneg (u j)) (mem_univ i))
  -- Cauchy–Schwarz: the `ℓ¹` norm of `v` is at most `√k` times its Euclidean length.
  have hv : ∑ j, |v j| ≤ √(Fintype.card n) * √(v ⬝ᵥ v) := by
    simpa only [dotProduct, pow_two, card_univ] using univ.sum_abs_le_sqrt_card_mul_sqrt_sum_sq v
  rw [maxAbsRowSum_vecMulVec, NNReal.coe_mul, coe_nnNorm, NNReal.coe_sum]
  simp only [coe_nnNorm, Real.norm_eq_abs]
  calc ‖u‖ * ∑ j, |v j| ≤ √(u ⬝ᵥ u) * (√(Fintype.card n) * √(v ⬝ᵥ v)) := by gcongr
    _ = _ := by ring

end Matrix

/-! ### Weighted covariance of points -/

namespace TauCeti

open Matrix

section Covariance

variable {ι k : Type*} [Fintype ι] [Fintype k] (p : ι → ℝ) (y : ι → k → ℝ)

/-- For nonnegative weights `p`, the second-moment matrix `∑_j p_j (y_j - b)(y_j - b)ᵀ` of points
`y_j ∈ ℝ^k` about a point `b` has largest absolute row sum at most `√k ∑_j p_j ‖y_j - b‖²`. -/
theorem maxAbsRowSum_sum_smul_vecMulVec_sub_le (hp : ∀ j, 0 ≤ p j) (b : k → ℝ) :
    (maxAbsRowSum (∑ j, p j • vecMulVec (y j - b) (y j - b)) : ℝ) ≤
      √(Fintype.card k) * ∑ j, p j * ((y j - b) ⬝ᵥ (y j - b)) := by
  have hrank (j : ι) : (vecMulVec (y j - b) (y j - b)).PosSemidef := by
    simpa using posSemidef_vecMulVec_self_star (y j - b)
  have hpsd : (∑ j, p j • vecMulVec (y j - b) (y j - b)).PosSemidef :=
    posSemidef_sum _ fun j _ ↦ (hrank j).smul (hp j)
  have htr : RCLike.re (∑ j, p j • vecMulVec (y j - b) (y j - b)).trace =
      ∑ j, p j * ((y j - b) ⬝ᵥ (y j - b)) := by
    rw [RCLike.re_to_real, trace_sum]
    simp only [trace_smul, trace_vecMulVec, smul_eq_mul]
  rw [← htr]
  exact PosSemidef.maxAbsRowSum_le_sqrt_card_mul_re_trace hpsd

/-- **The sup-norm covariance bound.** For weights `p ≥ 0` summing to `1`, the covariance matrix
`∑_j p_j (y_j - μ)(y_j - μ)ᵀ` of points `y_j ∈ ℝ^k` about their mean `μ = ∑_j p_j y_j` has
largest absolute row sum at most `√k ∑_j p_j ‖y_j - a‖²`, for every point `a`. -/
theorem maxAbsRowSum_sum_smul_vecMulVec_sub_sum_smul_le (hp : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j = 1)
    (a : k → ℝ) :
    (maxAbsRowSum (∑ j, p j • vecMulVec (y j - ∑ l, p l • y l) (y j - ∑ l, p l • y l)) : ℝ) ≤
      √(Fintype.card k) * ∑ j, p j * ((y j - a) ⬝ᵥ (y j - a)) :=
  (maxAbsRowSum_sum_smul_vecMulVec_sub_le p y hp _).trans <|
    mul_le_mul_of_nonneg_left (sum_mul_dotProduct_sub_sum_smul_le p y hp1 a) (by positivity)

/-- **The sup-norm cross-term bound.** For weights `p ≥ 0` summing to `1`, points `y_j ∈ ℝ^k`
with mean `μ = ∑_j p_j y_j` and a point `a`,
`∑_j p_j ‖(y_j - μ)(a - y_j)ᵀ‖∞ ≤ √k ∑_j p_j ‖y_j - a‖²`. -/
theorem sum_mul_maxAbsRowSum_vecMulVec_sub_sum_smul_le (hp : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j = 1)
    (a : k → ℝ) :
    ∑ j, p j * (maxAbsRowSum (vecMulVec (y j - ∑ l, p l • y l) (a - y j)) : ℝ) ≤
      √(Fintype.card k) * ∑ j, p j * ((y j - a) ⬝ᵥ (y j - a)) := by
  set μ := ∑ l, p l • y l
  set V := ∑ j, p j * ((y j - a) ⬝ᵥ (y j - a))
  have hV : 0 ≤ V := sum_nonneg fun j _ ↦ mul_nonneg (hp j) (dotProduct_self_star_nonneg _)
  have hneg (j : ι) : (a - y j) ⬝ᵥ (a - y j) = (y j - a) ⬝ᵥ (y j - a) := by
    rw [← neg_sub, neg_dotProduct_neg]
  -- Each rank-one term is at most `√k ‖y_j - μ‖ ‖y_j - a‖` in Euclidean lengths.
  have hterm (j : ι) : (maxAbsRowSum (vecMulVec (y j - μ) (a - y j)) : ℝ) ≤
      √(Fintype.card k) * (√((y j - μ) ⬝ᵥ (y j - μ)) * √((y j - a) ⬝ᵥ (y j - a))) := by
    simpa only [hneg] using maxAbsRowSum_vecMulVec_le (y j - μ) (a - y j)
  -- Weighted Cauchy–Schwarz, then the variance is at most the second moment about `a`.
  calc ∑ j, p j * (maxAbsRowSum (vecMulVec (y j - μ) (a - y j)) : ℝ)
      ≤ ∑ j, p j * (√(Fintype.card k) *
          (√((y j - μ) ⬝ᵥ (y j - μ)) * √((y j - a) ⬝ᵥ (y j - a)))) :=
        sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hterm j) (hp j)
    _ = √(Fintype.card k) *
          ∑ j, p j * (√((y j - μ) ⬝ᵥ (y j - μ)) * √((y j - a) ⬝ᵥ (y j - a))) := by
        rw [mul_sum]
        exact sum_congr rfl fun j _ ↦ mul_left_comm _ _ _
    _ ≤ √(Fintype.card k) * (√(∑ j, p j * ((y j - μ) ⬝ᵥ (y j - μ))) * √V) := by
        gcongr
        exact sum_mul_sqrt_mul_sqrt_le univ (fun j _ ↦ hp j)
          (fun j _ ↦ dotProduct_self_star_nonneg _) (fun j _ ↦ dotProduct_self_star_nonneg _)
    _ ≤ √(Fintype.card k) * (√V * √V) := by
        gcongr
        exact sum_mul_dotProduct_sub_sum_smul_le p y hp1 a
    _ = √(Fintype.card k) * V := by rw [Real.mul_self_sqrt hV]

end Covariance

end TauCeti
