/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Algebra.Order.Chebyshev
import TauCeti.Analysis.Convex.Sequence.Basic
import TauCeti.Analysis.InnerProductSpace.Symmetric.Basic
import TauCeti.LinearAlgebra.End.Basic
import TauCeti.Topology.MetricSpace.Equicontinuity

/-!
# The Landweber iteration

For a bounded operator `K : X →L[𝕜] Y` between Hilbert spaces and a step size `a`, the
*Landweber operators* are `R_m = a ∑_{k=0}^{m} (I - a K* K)^k K*`, and the *Landweber iterates*
for data `y` are `x₀ = a K* y`, `x_k = (I - a K* K) x_{k-1} + a K* y`, the gradient steps for
`‖K x - y‖² / 2` started from `0`. The index `m` counts `m + 1` gradient steps, and `x_m = R_m y`.

For `0 ≤ a` and `a ‖K‖² ≤ 1` the noise amplification is at most `‖R_m‖ ≤ √(a (m + 1))`. The
proof is elementary: by the energy estimate below, the squared image norms of the powers of the
step `T = I - a K* K` satisfy `a ∑_{j ≤ m} ‖K T^j x‖² ≤ ‖x‖²`, and the Cauchy–Schwarz inequality
bounds the adjoint `R_m* x = a ∑_{j ≤ m} K T^j x`.

The operator `K` intertwines `T` with the step `S = I - a K K*` of its adjoint, the residual is
`K R_m y - y = -S^(m+1) y`, and on exact data `R_m K x = x - T^(m+1) x`.

For every real `a` the step satisfies `‖T x‖² + a (2 - a ‖K‖²) ‖K x‖² ≤ ‖x‖²`, and summing over
the steps gives `‖T^m x‖² + a (2 - a ‖K‖²) ∑_{j < m} ‖K T^j x‖² ≤ ‖x‖²`. For `0 < a` and
`a ‖K‖² < 2` this gives `K T^n x → 0` for every `x`, and `T^n x → 0` for `x` orthogonal to the
kernel of `K`. For `0 ≤ a` and `a ‖K‖² ≤ 2` the powers of `T` are contractions, and the noise
amplification is at most `‖R_m‖ ≤ √(2 a (m + 1))`. If `K* K x = t x`, then
`T^n x = (1 - a t)^n x`, so for `a t > 2` and `x ≠ 0` the powers are unbounded.

## Main definitions

* `TauCeti.landweberStep K a`: one Landweber step `T = I - a K* K`.
* `TauCeti.landweberFilter K a m`: the Landweber operator `R_m`.
* `TauCeti.landweberIterate K a y m`: the Landweber iterate `x_m`.

## Main results

* `TauCeti.landweberFilter_succ`: the recursion `R_{m+1} = (I - a K* K) R_m + a K*`.
* `TauCeti.landweberIterate_eq`: `x_m = R_m y`.
* `TauCeti.adjoint_landweberStep`, `TauCeti.adjoint_landweberFilter_apply`: `T* = T` and
  `R_m* x = a ∑_{j ≤ m} K T^j x`.
* `TauCeti.norm_landweberStep_apply_sq_add_two_sub_mul_le`,
  `TauCeti.norm_landweberStep_pow_apply_sq_add_two_sub_mul_sum_le`,
  `TauCeti.norm_landweberStep_pow_apply_sq_add_mul_le`: the energy estimate for one step, its
  accumulated form and its tail form, for every real `a`.
* `TauCeti.norm_landweberStep_pow_apply_sq_add_sum_le`: the accumulated energy descent of the
  steps for `0 ≤ a` and `a ‖K‖² ≤ 1`.
* `TauCeti.norm_landweberFilter_le`: `‖R_m‖ ≤ √(a (m + 1))` for `0 ≤ a` and `a ‖K‖² ≤ 1`.
* `TauCeti.map_landweberStep_pow_apply`, `TauCeti.landweberFilter_apply_map`,
  `TauCeti.map_landweberFilter_apply_sub`: `K T^n = S^n K`, `R_m K x = x - T^(m+1) x` and
  `K R_m y - y = -S^(m+1) y`.
* `TauCeti.norm_landweberStep_pow_le_one`, `TauCeti.norm_landweberStep_pow_apply_le`,
  `TauCeti.norm_map_landweberFilter_apply_sub_le_add`: for `0 ≤ a` and `a ‖K‖² ≤ 2`, the bounds
  `‖T^n‖ ≤ 1` and `‖T^n x‖ ≤ ‖x‖`, and the stability of the residual in the data.
* `TauCeti.tendsto_map_landweberStep_pow_apply`, `TauCeti.tendsto_landweberStep_pow_apply`: for
  `0 < a` and `a ‖K‖² < 2`, `K T^n x → 0`, and `T^n x → 0` for `x` orthogonal to the kernel of
  `K`.
* `TauCeti.exists_pos_forall_norm_landweberStep_pow_apply_lt`: for `0 < a`, `a ‖K‖² < 2` and `x`
  orthogonal to the kernel of `K`, a small image `‖K T^n x‖` forces a small `‖T^n x‖`, uniformly
  in `n`.
* `TauCeti.landweberStep_pow_apply_of_adjoint_apply_eq_smul`,
  `TauCeti.norm_landweberFilter_apply_map_sub_of_adjoint_apply_eq_smul`: if `K* K x = t x`, then
  `T^n x = (1 - a t)^n x` and `‖R_m K x - x‖ = |1 - a t|^(m+1) ‖x‖`.
* `TauCeti.norm_landweberFilter_le_of_le_two`: `‖R_m‖ ≤ √(2 a (m + 1))` for `0 ≤ a` and
  `a ‖K‖² ≤ 2`.

## References

* R. Kress, *Linear Integral Equations*, 3rd ed., Springer, 2014, Theorem 15.27 and (15.45),
  p. 319.
* H. W. Engl, M. Hanke and A. Neubauer, *Regularization of Inverse Problems*, Kluwer, 1996,
  Lemma 6.2, p. 156.
* The noise bound is adapted from `landweberFilter`, `landweber_step_norm_sq_le`,
  `landweber_step_sum_norm_sq_le` and `norm_landweberFilter_le` in
  `NASC/Regularization/LinearInverseProblems.lean` of https://github.com/bjbraams/lean-NASC,
  stated there over `ℝ`.
* The residual identities, the tail estimate and the strong convergence of the steps are adapted
  from `landweberFilter_apply_exact`, `landweberFilter_residual`,
  `landweber_step_tail_norm_sq_le`, `norm_landweberFilter_residual_le_add` and
  `tendsto_pow_landweber_step_apply` in the same file of B. Braams, `lean-NASC`,
  <https://github.com/bjbraams/lean-NASC>, stated there for an injective `K`.
* The strong convergence is stated here for `a ‖K‖² < 2`. It follows the same argument, with the
  constant `a (2 - a ‖K‖²)` in place of `a` in the energy estimate. The tail estimate has the same
  constant and is proved here for every real `a`, from the convexity of `n ↦ ‖T^n x‖²`. The bound
  `√(2 a (m + 1))` is proved here from `‖R_m‖² = ‖R_m R_m*‖` and is not taken from these sources.
-/

public section

open ContinuousLinearMap (adjoint)
open RCLike
open Filter Topology

namespace TauCeti

variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [CompleteSpace Y]

/-- One **Landweber step** `T = I - a K* K` with step size `a`, the linear part of a gradient step
for `‖K x - y‖² / 2`. -/
noncomputable def landweberStep (K : X →L[𝕜] Y) (a : ℝ) : X →L[𝕜] X :=
  1 - (a : 𝕜) • (adjoint K ∘L K)

/-- The **Landweber operator** `R_m = a ∑_{k=0}^{m} (I - a K* K)^k K*` with step size `a`; the
index `m` counts `m + 1` gradient steps. -/
noncomputable def landweberFilter (K : X →L[𝕜] Y) (a : ℝ) (m : ℕ) : Y →L[𝕜] X :=
  (a : 𝕜) • ∑ k ∈ Finset.range (m + 1), (landweberStep K a ^ k) ∘L adjoint K

/-- The **Landweber iterates** `x₀ = a K* y`, `x_k = (I - a K* K) x_{k-1} + a K* y` with step
size `a` and data `y`. -/
noncomputable def landweberIterate (K : X →L[𝕜] Y) (a : ℝ) (y : Y) : ℕ → X
  | 0 => (a : 𝕜) • adjoint K y
  | k + 1 => landweberStep K a (landweberIterate K a y k) + (a : 𝕜) • adjoint K y

variable (K : X →L[𝕜] Y)

/-- The defining formula of the Landweber step, `T = I - a K* K`. -/
theorem landweberStep_def (a : ℝ) : landweberStep K a = 1 - (a : 𝕜) • (adjoint K ∘L K) :=
  (rfl)

/-- The Landweber step applied to a vector: `T x = x - a K* K x`. -/
theorem landweberStep_apply (a : ℝ) (x : X) :
    landweberStep K a x = x - (a : 𝕜) • adjoint K (K x) :=
  (rfl)

/-- The Landweber step is self-adjoint: `T* = T`. -/
@[simp]
theorem adjoint_landweberStep (a : ℝ) : adjoint (landweberStep K a) = landweberStep K a := by
  simp [landweberStep_def, map_smulₛₗ, ContinuousLinearMap.adjoint_comp]

/-- The powers of the Landweber step are self-adjoint: `(T^k)* = T^k`. -/
@[simp]
theorem adjoint_landweberStep_pow (a : ℝ) (k : ℕ) :
    adjoint (landweberStep K a ^ k) = landweberStep K a ^ k := by
  rw [← ContinuousLinearMap.star_eq_adjoint, star_pow, ContinuousLinearMap.star_eq_adjoint,
    adjoint_landweberStep]

/-- The defining formula of the Landweber operator. -/
theorem landweberFilter_def (a : ℝ) (m : ℕ) :
    landweberFilter K a m =
      (a : 𝕜) • ∑ k ∈ Finset.range (m + 1), (landweberStep K a ^ k) ∘L adjoint K :=
  (rfl)

/-- The first Landweber operator is `R_0 = a K*`. -/
@[simp]
theorem landweberFilter_zero (a : ℝ) : landweberFilter K a 0 = (a : 𝕜) • adjoint K := by
  ext y
  simp [landweberFilter_def]

/-- The Landweber operators satisfy the recursion `R_{m+1} = (I - a K* K) R_m + a K*`. -/
theorem landweberFilter_succ (a : ℝ) (m : ℕ) :
    landweberFilter K a (m + 1) =
      landweberStep K a ∘L landweberFilter K a m + (a : 𝕜) • adjoint K := by
  ext y
  simp only [landweberFilter_def, Finset.sum_range_succ' _ (m + 1), pow_succ', pow_zero,
    add_apply, smul_apply, sum_apply, ContinuousLinearMap.comp_apply, mul_apply_eq_comp,
    one_apply_eq_self, map_smul, map_sum, smul_add]

/-- The adjoint of the Landweber operator: `R_m* x = a ∑_{j ≤ m} K T^j x` with
`T = I - a K* K`. -/
theorem adjoint_landweberFilter_apply (a : ℝ) (m : ℕ) (x : X) :
    adjoint (landweberFilter K a m) x =
      (a : 𝕜) • ∑ j ∈ Finset.range (m + 1), K ((landweberStep K a ^ j) x) := by
  simp [landweberFilter_def, map_smulₛₗ, map_sum, ContinuousLinearMap.adjoint_comp]

/-- The first Landweber iterate is `x₀ = a K* y`. -/
@[simp]
theorem landweberIterate_zero (a : ℝ) (y : Y) :
    landweberIterate K a y 0 = (a : 𝕜) • adjoint K y :=
  (rfl)

/-- The Landweber iterates satisfy `x_{k+1} = (I - a K* K) x_k + a K* y`. -/
theorem landweberIterate_succ (a : ℝ) (y : Y) (k : ℕ) :
    landweberIterate K a y (k + 1) =
      landweberStep K a (landweberIterate K a y k) + (a : 𝕜) • adjoint K y :=
  (rfl)

/-- The Landweber iterates are the Landweber operators applied to the data: `x_m = R_m y`. -/
theorem landweberIterate_eq (a : ℝ) (y : Y) (m : ℕ) :
    landweberIterate K a y m = landweberFilter K a m y := by
  induction m with
  | zero => simp
  | succ m ih => simp [landweberIterate_succ, ih, landweberFilter_succ]

/-- **Energy estimate for one Landweber step.** For every real `a`, the step `T = I - a K* K`
satisfies `‖T x‖² + a (2 - a ‖K‖²) ‖K x‖² ≤ ‖x‖²`. For `0 ≤ a` and `a ‖K‖² ≤ 2` the coefficient
`a (2 - a ‖K‖²)` is nonnegative, so the norm does not increase. -/
theorem norm_landweberStep_apply_sq_add_two_sub_mul_le (a : ℝ) (x : X) :
    ‖landweberStep K a x‖ ^ 2 + a * (2 - a * ‖K‖ ^ 2) * ‖K x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  have hre := K.apply_norm_sq_eq_inner_adjoint_right x
  have hop : ‖adjoint K (K x)‖ ≤ ‖K‖ * ‖K x‖ := by
    simpa only [LinearIsometryEquiv.norm_map] using (adjoint K).le_opNorm (K x)
  have hsq : a ^ 2 * ‖adjoint K (K x)‖ ^ 2 ≤ a ^ 2 * (‖K‖ * ‖K x‖) ^ 2 := by gcongr
  rw [ContinuousLinearMap.comp_apply] at hre
  rw [landweberStep_apply, @norm_sub_sq 𝕜]
  simp only [inner_smul_right, re_ofReal_mul, ← hre, norm_smul, norm_ofReal, mul_pow, sq_abs]
  linarith

/-- **Accumulated energy estimate for the Landweber steps.** For every real `a`, the step
`T = I - a K* K` satisfies `‖T^m x‖² + a (2 - a ‖K‖²) ∑_{j < m} ‖K T^j x‖² ≤ ‖x‖²`. -/
theorem norm_landweberStep_pow_apply_sq_add_two_sub_mul_sum_le (a : ℝ) (m : ℕ) (x : X) :
    ‖(landweberStep K a ^ m) x‖ ^ 2 + a * (2 - a * ‖K‖ ^ 2) *
        ∑ j ∈ Finset.range m, ‖K ((landweberStep K a ^ j) x)‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ' (landweberStep K a) m, mul_apply_eq_comp, mul_add]
    have h := norm_landweberStep_apply_sq_add_two_sub_mul_le K a ((landweberStep K a ^ m) x)
    linarith

/-- **Accumulated energy of the Landweber steps.** For `0 ≤ a` and `a ‖K‖² ≤ 1`, the step
`T = I - a K* K` satisfies `‖T^m x‖² + a ∑_{j < m} ‖K T^j x‖² ≤ ‖x‖²`. -/
theorem norm_landweberStep_pow_apply_sq_add_sum_le {a : ℝ} (ha : 0 ≤ a)
    (haK : a * ‖K‖ ^ 2 ≤ 1) (m : ℕ) (x : X) :
    ‖(landweberStep K a ^ m) x‖ ^ 2 +
        a * ∑ j ∈ Finset.range m, ‖K ((landweberStep K a ^ j) x)‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  refine le_trans ?_ (norm_landweberStep_pow_apply_sq_add_two_sub_mul_sum_le K a m x)
  gcongr
  exact le_mul_of_one_le_right ha (by linarith)

/-- **Noise amplification of the Landweber iteration.** For `0 ≤ a` and `a ‖K‖² ≤ 1`, the
Landweber operators satisfy `‖R_m‖ ≤ √(a (m + 1))`. -/
theorem norm_landweberFilter_le {a : ℝ} (ha : 0 ≤ a) (haK : a * ‖K‖ ^ 2 ≤ 1) (m : ℕ) :
    ‖landweberFilter K a m‖ ≤ Real.sqrt (a * (m + 1)) := by
  rw [← LinearIsometryEquiv.norm_map adjoint (landweberFilter K a m)]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
  rw [adjoint_landweberFilter_apply, norm_smul, norm_ofReal, abs_of_nonneg ha]
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  set Q : ℕ → ℝ := fun j ↦ ‖K ((landweberStep K a ^ j) x)‖
  have hCS := sq_sum_le_card_mul_sum_sq (s := Finset.range (m + 1)) (f := Q)
  rw [Finset.card_range, Nat.cast_succ] at hCS
  have henergy : a * ∑ j ∈ Finset.range (m + 1), Q j ^ 2 ≤ ‖x‖ ^ 2 :=
    (le_add_of_nonneg_left (sq_nonneg _)).trans
      (norm_landweberStep_pow_apply_sq_add_sum_le K ha haK (m + 1) x)
  calc a ^ 2 * ‖∑ j ∈ Finset.range (m + 1), K ((landweberStep K a ^ j) x)‖ ^ 2
      ≤ a ^ 2 * (∑ j ∈ Finset.range (m + 1), Q j) ^ 2 := by
        gcongr
        exact norm_sum_le _ _
    _ ≤ a ^ 2 * ((m + 1) * ∑ j ∈ Finset.range (m + 1), Q j ^ 2) := by gcongr
    _ = (a * (m + 1)) * (a * ∑ j ∈ Finset.range (m + 1), Q j ^ 2) := by ring
    _ ≤ a * (m + 1) * ‖x‖ ^ 2 := by gcongr

/-! ### The step in the data space, exact data and strong convergence -/

/-- The operator `K` intertwines its Landweber step with that of its adjoint:
`K (I - a K* K) = (I - a K K*) K`. -/
theorem map_landweberStep_apply (a : ℝ) (x : X) :
    K (landweberStep K a x) = landweberStep (adjoint K) a (K x) := by
  simp only [landweberStep_apply, map_sub, map_smul, ContinuousLinearMap.adjoint_adjoint]

/-- The operator `K` intertwines the powers of its Landweber step with those of the step of its
adjoint: `K (I - a K* K)^n = (I - a K K*)^n K`. -/
theorem map_landweberStep_pow_apply (a : ℝ) (n : ℕ) (x : X) :
    K ((landweberStep K a ^ n) x) = (landweberStep (adjoint K) a ^ n) (K x) := by
  induction n generalizing x with
  | zero => simp only [pow_zero, one_apply_eq_self]
  | succ n ih =>
    simp only [pow_succ, mul_apply_eq_comp, ih,
      map_landweberStep_apply]

/-- A vector in the kernel of `K` is fixed by the Landweber step. -/
theorem landweberStep_apply_of_map_eq_zero (a : ℝ) {x : X} (hx : K x = 0) :
    landweberStep K a x = x := by
  simp only [landweberStep_apply, hx, map_zero, smul_zero, sub_zero]

/-- A vector in the kernel of `K` is fixed by the powers of the Landweber step. -/
theorem landweberStep_pow_apply_of_map_eq_zero (a : ℝ) (n : ℕ) {x : X} (hx : K x = 0) :
    (landweberStep K a ^ n) x = x := by
  induction n with
  | zero => simp only [pow_zero, one_apply_eq_self]
  | succ n ih =>
    rw [pow_succ, mul_apply_eq_comp,
      landweberStep_apply_of_map_eq_zero K a hx, ih]

/-- The Landweber operator on exact data: `R_m K x = x - (I - a K* K)^(m+1) x`. -/
theorem landweberFilter_apply_map (a : ℝ) (m : ℕ) (x : X) :
    landweberFilter K a m (K x) = x - (landweberStep K a ^ (m + 1)) x := by
  induction m with
  | zero => simp only [landweberFilter_zero, smul_apply, zero_add, pow_one, landweberStep_apply,
      sub_sub_cancel]
  | succ m ih =>
    simp only [landweberFilter_succ, add_apply, ContinuousLinearMap.comp_apply, ih, smul_apply,
      pow_succ', mul_apply_eq_comp, map_sub, landweberStep_apply]
    abel

/-- The residual of the Landweber operator: `K R_m y - y = -(I - a K K*)^(m+1) y`. -/
theorem map_landweberFilter_apply_sub (a : ℝ) (m : ℕ) (y : Y) :
    K (landweberFilter K a m y) - y = -(landweberStep (adjoint K) a ^ (m + 1)) y := by
  induction m with
  | zero => simp only [landweberFilter_zero, smul_apply, map_smul, zero_add, pow_one,
      landweberStep_apply, ContinuousLinearMap.adjoint_adjoint, neg_sub]
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, ← map_neg, ← ih]
    simp only [landweberFilter_succ, add_apply, ContinuousLinearMap.comp_apply, smul_apply,
      map_add, map_sub, map_smul, landweberStep_apply,
      ContinuousLinearMap.adjoint_adjoint]
    abel

/-- The residual of the Landweber operator on exact data:
`K R_m K x - K x = -K (I - a K* K)^(m+1) x`. -/
theorem map_landweberFilter_apply_map_sub (a : ℝ) (m : ℕ) (x : X) :
    K (landweberFilter K a m (K x)) - K x = -K ((landweberStep K a ^ (m + 1)) x) := by
  rw [landweberFilter_apply_map, map_sub, sub_sub_cancel_left]

/-- For `0 ≤ a` and `a ‖K‖² ≤ 2` the powers of the Landweber step have operator norm at most `1`:
`‖(I - a K* K)^n‖ ≤ 1`. -/
theorem norm_landweberStep_pow_le_one {a : ℝ} (ha : 0 ≤ a) (haK : a * ‖K‖ ^ 2 ≤ 2) (n : ℕ) :
    ‖landweberStep K a ^ n‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  have h := norm_landweberStep_pow_apply_sq_add_two_sub_mul_sum_le K a n x
  have h0 : 0 ≤ a * (2 - a * ‖K‖ ^ 2) *
      ∑ j ∈ Finset.range n, ‖K ((landweberStep K a ^ j) x)‖ ^ 2 :=
    mul_nonneg (mul_nonneg ha (sub_nonneg.mpr haK)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rw [one_mul]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)

/-- For `0 ≤ a` and `a ‖K‖² ≤ 2` the powers of the Landweber step are contractions:
`‖(I - a K* K)^m x‖ ≤ ‖x‖`. -/
theorem norm_landweberStep_pow_apply_le {a : ℝ} (ha : 0 ≤ a) (haK : a * ‖K‖ ^ 2 ≤ 2) (m : ℕ)
    (x : X) : ‖(landweberStep K a ^ m) x‖ ≤ ‖x‖ := by
  simpa only [one_mul] using
    (landweberStep K a ^ m).le_of_opNorm_le (norm_landweberStep_pow_le_one K ha haK m) x

/-- For `0 ≤ a` and `a ‖K‖² ≤ 2` the norms `‖(I - a K* K)^n x‖` decrease in `n`. -/
theorem antitone_norm_landweberStep_pow_apply {a : ℝ} (ha : 0 ≤ a) (haK : a * ‖K‖ ^ 2 ≤ 2)
    (x : X) : Antitone fun n : ℕ ↦ ‖(landweberStep K a ^ n) x‖ := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  rw [pow_succ', mul_apply_eq_comp]
  simpa only [pow_one] using
    norm_landweberStep_pow_apply_le K ha haK 1 ((landweberStep K a ^ n) x)

/-- For `0 ≤ a` and `a ‖K‖² ≤ 2` the image norms `‖K (I - a K* K)^n x‖` decrease in `n`. -/
theorem antitone_norm_map_landweberStep_pow_apply {a : ℝ} (ha : 0 ≤ a)
    (haK : a * ‖K‖ ^ 2 ≤ 2) (x : X) :
    Antitone fun n : ℕ ↦ ‖K ((landweberStep K a ^ n) x)‖ := by
  simpa only [map_landweberStep_pow_apply] using
    antitone_norm_landweberStep_pow_apply (adjoint K) ha
      (by simpa only [LinearIsometryEquiv.norm_map] using haK) (K x)

/-- **Tail form of the energy estimate.** For every real `a`, the step `T = I - a K* K` satisfies
`‖T^(j+N) x‖² + a (2 - a ‖K‖²) j ‖K T^(j+N) x‖² ≤ ‖T^N x‖²`. -/
theorem norm_landweberStep_pow_apply_sq_add_mul_le (a : ℝ) (x : X) (N j : ℕ) :
    ‖(landweberStep K a ^ (j + N)) x‖ ^ 2 +
        a * (2 - a * ‖K‖ ^ 2) * j * ‖K ((landweberStep K a ^ (j + N)) x)‖ ^ 2 ≤
      ‖(landweberStep K a ^ N) x‖ ^ 2 := by
  -- `T` is self-adjoint, so the squared norms `‖T^n x‖²` are convex in `n`
  have hconv (n : ℕ) : 2 * ‖(landweberStep K a ^ (n + 1)) x‖ ^ 2 ≤
      ‖(landweberStep K a ^ n) x‖ ^ 2 + ‖(landweberStep K a ^ (n + 1 + 1)) x‖ ^ 2 := by
    simpa only [← ContinuousLinearMap.toLinearMap_pow, ContinuousLinearMap.coe_coe] using
      (ContinuousLinearMap.isSelfAdjoint_iff'.mpr
        (adjoint_landweberStep K a)).isSymmetric.two_mul_norm_pow_succ_apply_sq_le n x
  have hchord := natCast_mul_le_of_two_mul_le_add
    (d := fun i ↦ ‖(landweberStep K a ^ (i + N)) x‖ ^ 2) (k := j + 1)
    (fun
      | 0, hi, _ => absurd hi (lt_irrefl 0)
      | i + 1, _, _ => by
        simpa only [Nat.add_right_comm _ 1 N, Nat.add_sub_cancel] using hconv (i + N))
    (Nat.le_succ j)
  simp only [Nat.add_right_comm j 1 N, zero_add, Nat.cast_add_one] at hchord
  have h := norm_landweberStep_apply_sq_add_two_sub_mul_le K a ((landweberStep K a ^ (j + N)) x)
  rw [← mul_apply_eq_comp, ← pow_succ'] at h
  linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) j)]

/-- For `0 < a` and `a ‖K‖² < 2` the images `K (I - a K* K)^n x` tend to `0` for every `x`. -/
theorem tendsto_map_landweberStep_pow_apply {a : ℝ} (ha : 0 < a) (haK : a * ‖K‖ ^ 2 < 2)
    (x : X) : Tendsto (fun n : ℕ ↦ K ((landweberStep K a ^ n) x)) atTop (𝓝 0) := by
  have hc : 0 < a * (2 - a * ‖K‖ ^ 2) := mul_pos ha (sub_pos.mpr haK)
  have hsum : Summable fun n : ℕ ↦ ‖K ((landweberStep K a ^ n) x)‖ ^ 2 :=
    summable_of_sum_range_le (c := ‖x‖ ^ 2 / (a * (2 - a * ‖K‖ ^ 2))) (fun n ↦ sq_nonneg _)
      fun n ↦ by
        rw [le_div_iff₀' hc]
        exact (le_add_of_nonneg_left (sq_nonneg _)).trans
          (norm_landweberStep_pow_apply_sq_add_two_sub_mul_sum_le K a n x)
  have hsqrt := hsum.tendsto_atTop_zero.sqrt
  simp only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] at hsqrt
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hsqrt

/-- **Strong convergence of the Landweber steps.** For `0 < a` and `a ‖K‖² < 2`, the powers
`(I - a K* K)^n x` tend to `0` for every `x` orthogonal to the kernel of `K`. -/
theorem tendsto_landweberStep_pow_apply {a : ℝ} (ha : 0 < a) (haK : a * ‖K‖ ^ 2 < 2) {x : X}
    (hx : x ∈ K.kerᗮ) :
    Tendsto (fun n : ℕ ↦ (landweberStep K a ^ n) x) atTop (𝓝 0) := by
  rw [K.orthogonal_ker, ← SetLike.mem_coe, Submodule.topologicalClosure_coe,
    LinearMap.coe_range, ContinuousLinearMap.range_toLinearMap] at hx
  -- the powers are `1`-Lipschitz, so it suffices to treat the dense range of `K*`
  refine tendsto_of_mem_closure_of_lipschitzWith (K := 1) (f := fun _ ↦ 0)
    (.of_forall fun n ↦ ContinuousLinearMap.lipschitzWith_of_opNorm_le
      (norm_landweberStep_pow_le_one K ha.le haK.le n)) tendsto_const_nhds ?_ hx
  rintro _ ⟨y, rfl⟩
  simpa only [map_landweberStep_pow_apply, ContinuousLinearMap.adjoint_adjoint] using
    tendsto_map_landweberStep_pow_apply (adjoint K) ha
      (by simpa only [LinearIsometryEquiv.norm_map] using haK) y

/-- The powers of the Landweber step map the orthogonal complement of the kernel of `K` to
itself. -/
theorem landweberStep_pow_apply_mem_orthogonal_ker (a : ℝ) (n : ℕ) {x : X} (hx : x ∈ K.kerᗮ) :
    (landweberStep K a ^ n) x ∈ K.kerᗮ := by
  refine (Submodule.mem_orthogonal _ _).mpr fun u hu ↦ ?_
  rw [← ContinuousLinearMap.adjoint_inner_left, adjoint_landweberStep_pow,
    landweberStep_pow_apply_of_map_eq_zero K a n (LinearMap.mem_ker.mp hu)]
  exact Submodule.inner_right_of_mem_orthogonal hu hx

/-- If `x` is orthogonal to the kernel of `K` and `K (I - a K* K)^n x = 0`, then
`(I - a K* K)^n x = 0`. -/
theorem landweberStep_pow_apply_eq_zero_of_map_eq_zero (a : ℝ) {x : X} (hx : x ∈ K.kerᗮ) {n : ℕ}
    (hn : K ((landweberStep K a ^ n) x) = 0) : (landweberStep K a ^ n) x = 0 :=
  inner_self_eq_zero (𝕜 := 𝕜).mp (Submodule.inner_right_of_mem_orthogonal
    (LinearMap.mem_ker.mpr hn) (landweberStep_pow_apply_mem_orthogonal_ker K a n hx))

/-- **The image norm controls the Landweber steps.** For `0 < a`, `a ‖K‖² < 2` and `x`
orthogonal to the kernel of `K`, every `ε > 0` has an `η > 0` such that
`‖K (I - a K* K)^n x‖ < η` implies `‖(I - a K* K)^n x‖ < ε`, for all `n`. -/
theorem exists_pos_forall_norm_landweberStep_pow_apply_lt {a : ℝ} (ha : 0 < a)
    (haK : a * ‖K‖ ^ 2 < 2) {x : X} (hx : x ∈ K.kerᗮ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ n : ℕ, ‖K ((landweberStep K a ^ n) x)‖ < η →
      ‖(landweberStep K a ^ n) x‖ < ε := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tendsto_landweberStep_pow_apply K ha haK hx) ε hε
  have hfin : ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ n ∈ Finset.range N,
      ‖K ((landweberStep K a ^ n) x)‖ < η → (landweberStep K a ^ n) x = 0 := by
    refine (Finset.eventually_all (Finset.range N)).mpr fun n _ ↦ ?_
    by_cases hn : K ((landweberStep K a ^ n) x) = 0
    · exact Eventually.of_forall fun _ _ ↦
        landweberStep_pow_apply_eq_zero_of_map_eq_zero K a hx hn
    · have hlt : ∀ᶠ η : ℝ in 𝓝[>] 0, η < ‖K ((landweberStep K a ^ n) x)‖ :=
        (tendsto_id.mono_left nhdsWithin_le_nhds).eventually_lt_const (norm_pos_iff.mpr hn)
      exact hlt.mono fun η hη h ↦ absurd h (not_lt_of_gt hη)
  obtain ⟨η, hη, hpos⟩ := (hfin.and self_mem_nhdsWithin).exists
  refine ⟨η, hpos, fun n hlt ↦ ?_⟩
  by_cases hnN : N ≤ n
  · simpa only [dist_zero_right] using hN n hnN
  · rw [hη n (Finset.mem_range.mpr (lt_of_not_ge hnN)) hlt, norm_zero]
    exact hε

/-- The residuals of the Landweber operator for two data differ by at most the distance of the
data, for `0 ≤ a` and `a ‖K‖² ≤ 2`: `‖K R_m y - y‖ ≤ ‖K R_m z - z‖ + ‖y - z‖`. -/
theorem norm_map_landweberFilter_apply_sub_le_add {a : ℝ} (ha : 0 ≤ a)
    (haK : a * ‖K‖ ^ 2 ≤ 2) (m : ℕ) (y z : Y) :
    ‖K (landweberFilter K a m y) - y‖ ≤ ‖K (landweberFilter K a m z) - z‖ + ‖y - z‖ := by
  have h := norm_landweberStep_pow_apply_le (adjoint K) ha
    (by simpa only [LinearIsometryEquiv.norm_map] using haK) (m + 1) (y - z)
  rw [map_sub] at h
  simp only [map_landweberFilter_apply_sub, norm_neg]
  exact (norm_le_insert' _ _).trans (by gcongr)

/-! ### Eigenvectors of `K* K` and the noise bound for `a ‖K‖² ≤ 2` -/

/-- If `K* K x = t x` with `t` real, then `(I - a K* K)^n x = (1 - a t)^n x`. -/
theorem landweberStep_pow_apply_of_adjoint_apply_eq_smul (a : ℝ) (n : ℕ) {t : ℝ} {x : X}
    (hx : adjoint K (K x) = (t : 𝕜) • x) :
    (landweberStep K a ^ n) x = (((1 - a * t) ^ n : ℝ) : 𝕜) • x := by
  have h : landweberStep K a x = ((1 - a * t : ℝ) : 𝕜) • x := by
    rw [landweberStep_apply, hx, smul_smul, ofReal_sub, ofReal_one, ofReal_mul, sub_smul, one_smul]
  exact mod_cast Module.End.pow_apply_of_eq_smul (S := (landweberStep K a).toLinearMap) h n

/-- If `K* K x = t x` with `t` real, then the error of the Landweber operator on the exact data
`K x` is `‖R_m K x - x‖ = |1 - a t|^(m+1) ‖x‖`. -/
theorem norm_landweberFilter_apply_map_sub_of_adjoint_apply_eq_smul (a : ℝ) (m : ℕ) {t : ℝ}
    {x : X} (hx : adjoint K (K x) = (t : 𝕜) • x) :
    ‖landweberFilter K a m (K x) - x‖ = |1 - a * t| ^ (m + 1) * ‖x‖ := by
  rw [landweberFilter_apply_map, sub_sub_cancel_left, norm_neg,
    landweberStep_pow_apply_of_adjoint_apply_eq_smul K a _ hx, norm_smul, norm_ofReal, abs_pow]

/-- **Noise amplification up to `2 / ‖K‖²`.** For `0 ≤ a` and `a ‖K‖² ≤ 2`, the Landweber
operators satisfy `‖R_m‖ ≤ √(2 a (m + 1))`. -/
theorem norm_landweberFilter_le_of_le_two {a : ℝ} (ha : 0 ≤ a) (haK : a * ‖K‖ ^ 2 ≤ 2) (m : ℕ) :
    ‖landweberFilter K a m‖ ≤ Real.sqrt (2 * a * (m + 1)) := by
  -- `‖R_m‖² = ‖R_m R_m*‖` and `R_m R_m* x = a ∑_{j ≤ m} (T^j x - T^(m+1) T^j x)`
  have hsq := ContinuousLinearMap.norm_adjoint_comp_self (adjoint (landweberFilter K a m))
  rw [ContinuousLinearMap.adjoint_adjoint, LinearIsometryEquiv.norm_map, ← sq] at hsq
  apply Real.le_sqrt_of_sq_le
  rw [← hsq]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  have hterm (j : ℕ) :
      ‖landweberFilter K a m (K ((landweberStep K a ^ j) x))‖ ≤ 2 * ‖x‖ := by
    have hT := norm_landweberStep_pow_apply_le K ha haK j x
    rw [landweberFilter_apply_map, two_mul]
    exact (norm_sub_le _ _).trans
      (add_le_add hT ((norm_landweberStep_pow_apply_le K ha haK _ _).trans hT))
  rw [ContinuousLinearMap.comp_apply, adjoint_landweberFilter_apply, map_smul, map_sum,
    norm_smul, norm_ofReal, abs_of_nonneg ha]
  calc a * ‖∑ j ∈ Finset.range (m + 1), landweberFilter K a m (K ((landweberStep K a ^ j) x))‖
      ≤ a * ∑ _j ∈ Finset.range (m + 1), 2 * ‖x‖ := by
        gcongr
        exact norm_sum_le_of_le _ fun j _ ↦ hterm j
    _ = 2 * a * (m + 1) * ‖x‖ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_succ]
        ring

end TauCeti
