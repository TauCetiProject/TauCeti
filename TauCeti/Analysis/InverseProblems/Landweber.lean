/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Algebra.Order.Chebyshev

/-!
# The Landweber iteration

For a bounded operator `K : X →L[𝕜] Y` between Hilbert spaces and a step size `a`, the
*Landweber operators* are `R_m = a ∑_{k=0}^{m} (I - a K* K)^k K*`, and the *Landweber iterates*
for data `y` are `x₀ = a K* y`, `x_k = (I - a K* K) x_{k-1} + a K* y`, the gradient steps for
`‖K x - y‖² / 2` started from `0`. The index `m` counts `m + 1` gradient steps, and `x_m = R_m y`.

For `0 ≤ a` and `a ‖K‖² ≤ 1` the noise amplification is at most `‖R_m‖ ≤ √(a (m + 1))`. The
proof is elementary: one step `T = I - a K* K` satisfies `‖T x‖² + a ‖K x‖² ≤ ‖x‖²`, so the
squared image norms satisfy `a ∑_{j ≤ m} ‖K T^j x‖² ≤ ‖x‖²`, and the Cauchy–Schwarz inequality
bounds the adjoint `R_m* x = a ∑_{j ≤ m} K T^j x`.

The operator `K` intertwines `T` with the step `S = I - a K K*` of its adjoint, the residual is
`K R_m y - y = -S^(m+1) y`, and on exact data `R_m K x = x - T^(m+1) x`. For `0 < a` and
`a ‖K‖² ≤ 1` the energy descent gives `K T^n x → 0` for every `x`, and `T^n x → 0` for `x`
orthogonal to the kernel of `K`.

## Main definitions

* `TauCeti.landweberStep K a`: one Landweber step `T = I - a K* K`.
* `TauCeti.landweberFilter K a m`: the Landweber operator `R_m`.
* `TauCeti.landweberIterate K a y m`: the Landweber iterate `x_m`.

## Main results

* `TauCeti.landweberFilter_succ`: the recursion `R_{m+1} = (I - a K* K) R_m + a K*`.
* `TauCeti.landweberIterate_eq`: `x_m = R_m y`.
* `TauCeti.adjoint_landweberStep`, `TauCeti.adjoint_landweberFilter_apply`: `T* = T` and
  `R_m* x = a ∑_{j ≤ m} K T^j x`.
* `TauCeti.norm_landweberStep_apply_sq_add_le`,
  `TauCeti.norm_landweberStep_pow_apply_sq_add_sum_le`: the energy descent of the steps.
* `TauCeti.norm_landweberFilter_le`: `‖R_m‖ ≤ √(a (m + 1))` for `0 ≤ a` and `a ‖K‖² ≤ 1`.
* `TauCeti.map_landweberStep_pow_apply`, `TauCeti.landweberFilter_apply_map`,
  `TauCeti.map_landweberFilter_apply_sub`: `K T^n = S^n K`, `R_m K x = x - T^(m+1) x` and
  `K R_m y - y = -S^(m+1) y`.
* `TauCeti.norm_landweberStep_pow_apply_le`, `TauCeti.norm_landweberStep_pow_apply_sq_add_mul_le`,
  `TauCeti.norm_map_landweberFilter_apply_sub_le_add`: the powers of the step are contractions,
  the tail form of the energy estimate, and the stability of the residual in the data.
* `TauCeti.tendsto_map_landweberStep_pow_apply`, `TauCeti.tendsto_landweberStep_pow_apply`:
  `K T^n x → 0`, and `T^n x → 0` for `x` orthogonal to the kernel of `K`.
* `TauCeti.exists_pos_forall_norm_landweberStep_pow_apply_lt`: for `x` orthogonal to the kernel
  of `K`, a small image `‖K T^n x‖` forces a small `‖T^n x‖`, uniformly in `n`.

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

/-- **Energy descent of one Landweber step.** For `0 ≤ a` and `a ‖K‖² ≤ 1`, the step
`T = I - a K* K` satisfies `‖T x‖² + a ‖K x‖² ≤ ‖x‖²`. -/
theorem norm_landweberStep_apply_sq_add_le {a : ℝ} (ha : 0 ≤ a) (haK : a * ‖K‖ ^ 2 ≤ 1)
    (x : X) :
    ‖landweberStep K a x‖ ^ 2 + a * ‖K x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  have hre : re (inner 𝕜 x (adjoint K (K x))) = ‖K x‖ ^ 2 := by
    rw [ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq]
  have hop : ‖adjoint K (K x)‖ ≤ ‖K‖ * ‖K x‖ := by
    simpa only [LinearIsometryEquiv.norm_map] using (adjoint K).le_opNorm (K x)
  have hsq : a ^ 2 * ‖adjoint K (K x)‖ ^ 2 ≤ a * ‖K x‖ ^ 2 := by
    calc a ^ 2 * ‖adjoint K (K x)‖ ^ 2 ≤ a ^ 2 * (‖K‖ * ‖K x‖) ^ 2 := by gcongr
      _ = (a * ‖K‖ ^ 2) * (a * ‖K x‖ ^ 2) := by ring
      _ ≤ a * ‖K x‖ ^ 2 := mul_le_of_le_one_left (by positivity) haK
  rw [landweberStep_apply, @norm_sub_sq 𝕜]
  simp only [inner_smul_right, re_ofReal_mul, hre, norm_smul, norm_ofReal, abs_of_nonneg ha,
    mul_pow]
  linarith

/-- **Accumulated energy of the Landweber steps.** For `0 ≤ a` and `a ‖K‖² ≤ 1`, the step
`T = I - a K* K` satisfies `‖T^m x‖² + a ∑_{j < m} ‖K T^j x‖² ≤ ‖x‖²`. -/
theorem norm_landweberStep_pow_apply_sq_add_sum_le {a : ℝ} (ha : 0 ≤ a)
    (haK : a * ‖K‖ ^ 2 ≤ 1) (m : ℕ) (x : X) :
    ‖(landweberStep K a ^ m) x‖ ^ 2 +
        a * ∑ j ∈ Finset.range m, ‖K ((landweberStep K a ^ j) x)‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ' (landweberStep K a) m, mul_apply_eq_comp, mul_add]
    have h := norm_landweberStep_apply_sq_add_le K ha haK ((landweberStep K a ^ m) x)
    linarith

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
    rw [landweberFilter_succ, add_apply, ContinuousLinearMap.comp_apply, ih, smul_apply,
      pow_succ' _ (m + 1), mul_apply_eq_comp, map_sub,
      landweberStep_apply K a x]
    abel

/-- The residual of the Landweber operator: `K R_m y - y = -(I - a K K*)^(m+1) y`. -/
theorem map_landweberFilter_apply_sub (a : ℝ) (m : ℕ) (y : Y) :
    K (landweberFilter K a m y) - y = -(landweberStep (adjoint K) a ^ (m + 1)) y := by
  induction m with
  | zero => simp only [landweberFilter_zero, smul_apply, map_smul, zero_add, pow_one,
      landweberStep_apply, ContinuousLinearMap.adjoint_adjoint, neg_sub]
  | succ m ih =>
    rw [pow_succ' _ (m + 1), mul_apply_eq_comp, ← map_neg, ← ih,
      landweberFilter_succ, add_apply, ContinuousLinearMap.comp_apply, smul_apply, map_add,
      map_landweberStep_apply, map_sub, map_smul, landweberStep_apply (adjoint K) a y,
      ContinuousLinearMap.adjoint_adjoint]
    abel

/-- The residual of the Landweber operator on exact data:
`K R_m K x - K x = -K (I - a K* K)^(m+1) x`. -/
theorem map_landweberFilter_apply_map_sub (a : ℝ) (m : ℕ) (x : X) :
    K (landweberFilter K a m (K x)) - K x = -K ((landweberStep K a ^ (m + 1)) x) := by
  rw [landweberFilter_apply_map, map_sub, sub_sub_cancel_left]

/-- For `0 ≤ a` and `a ‖K‖² ≤ 1` the powers of the Landweber step are contractions:
`‖(I - a K* K)^m x‖ ≤ ‖x‖`. -/
theorem norm_landweberStep_pow_apply_le {a : ℝ} (ha : 0 ≤ a) (haK : a * ‖K‖ ^ 2 ≤ 1) (m : ℕ)
    (x : X) : ‖(landweberStep K a ^ m) x‖ ≤ ‖x‖ := by
  have h := norm_landweberStep_pow_apply_sq_add_sum_le K ha haK m x
  have hsum : 0 ≤ a * ∑ j ∈ Finset.range m, ‖K ((landweberStep K a ^ j) x)‖ ^ 2 := by positivity
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)

/-- For `0 ≤ a` and `a ‖K‖² ≤ 1` the norms `‖(I - a K* K)^n x‖` decrease in `n`. -/
theorem antitone_norm_landweberStep_pow_apply {a : ℝ} (ha : 0 ≤ a) (haK : a * ‖K‖ ^ 2 ≤ 1)
    (x : X) : Antitone fun n : ℕ ↦ ‖(landweberStep K a ^ n) x‖ := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  rw [pow_succ', mul_apply_eq_comp]
  simpa only [pow_one] using
    norm_landweberStep_pow_apply_le K ha haK 1 ((landweberStep K a ^ n) x)

/-- For `0 ≤ a` and `a ‖K‖² ≤ 1` the image norms `‖K (I - a K* K)^n x‖` decrease in `n`. -/
theorem antitone_norm_map_landweberStep_pow_apply {a : ℝ} (ha : 0 ≤ a)
    (haK : a * ‖K‖ ^ 2 ≤ 1) (x : X) :
    Antitone fun n : ℕ ↦ ‖K ((landweberStep K a ^ n) x)‖ := by
  have haK' : a * ‖adjoint K‖ ^ 2 ≤ 1 := by rwa [LinearIsometryEquiv.norm_map]
  simpa only [map_landweberStep_pow_apply] using
    antitone_norm_landweberStep_pow_apply (adjoint K) ha haK' (K x)

/-- **Tail form of the energy estimate.** For `0 ≤ a` and `a ‖K‖² ≤ 1`, the step
`T = I - a K* K` satisfies `‖T^(j+N) x‖² + a j ‖K T^(j+N) x‖² ≤ ‖T^N x‖²`. -/
theorem norm_landweberStep_pow_apply_sq_add_mul_le {a : ℝ} (ha : 0 ≤ a)
    (haK : a * ‖K‖ ^ 2 ≤ 1) (x : X) (N j : ℕ) :
    ‖(landweberStep K a ^ (j + N)) x‖ ^ 2 + a * j * ‖K ((landweberStep K a ^ (j + N)) x)‖ ^ 2 ≤
      ‖(landweberStep K a ^ N) x‖ ^ 2 := by
  have h := norm_landweberStep_pow_apply_sq_add_sum_le K ha haK j ((landweberStep K a ^ N) x)
  have hsum : ∑ _k ∈ Finset.range j, ‖K ((landweberStep K a ^ (j + N)) x)‖ ^ 2 ≤
      ∑ k ∈ Finset.range j, ‖K ((landweberStep K a ^ k) ((landweberStep K a ^ N) x))‖ ^ 2 := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [← mul_apply_eq_comp, ← pow_add]
    gcongr
    exact antitone_norm_map_landweberStep_pow_apply K ha haK x
      (Nat.add_le_add_right (Finset.mem_range.mp hk).le N)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum ha
  rw [← mul_apply_eq_comp, ← pow_add] at h
  linarith

/-- For `0 < a` and `a ‖K‖² ≤ 1` the images `K (I - a K* K)^n x` tend to `0` for every `x`. -/
theorem tendsto_map_landweberStep_pow_apply {a : ℝ} (ha : 0 < a) (haK : a * ‖K‖ ^ 2 ≤ 1)
    (x : X) : Tendsto (fun n : ℕ ↦ K ((landweberStep K a ^ n) x)) atTop (𝓝 0) := by
  have hsum : Summable fun n : ℕ ↦ ‖K ((landweberStep K a ^ n) x)‖ ^ 2 :=
    summable_of_sum_range_le (c := ‖x‖ ^ 2 / a) (fun n ↦ sq_nonneg _) fun n ↦ by
      rw [le_div_iff₀' ha]
      exact (le_add_of_nonneg_left (sq_nonneg _)).trans
        (norm_landweberStep_pow_apply_sq_add_sum_le K ha.le haK n x)
  have hsqrt := hsum.tendsto_atTop_zero.sqrt
  simp only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] at hsqrt
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hsqrt

/-- **Strong convergence of the Landweber steps.** For `0 < a` and `a ‖K‖² ≤ 1`, the powers
`(I - a K* K)^n x` tend to `0` for every `x` orthogonal to the kernel of `K`. -/
theorem tendsto_landweberStep_pow_apply {a : ℝ} (ha : 0 < a) (haK : a * ‖K‖ ^ 2 ≤ 1) {x : X}
    (hx : x ∈ K.kerᗮ) :
    Tendsto (fun n : ℕ ↦ (landweberStep K a ^ n) x) atTop (𝓝 0) := by
  have hcl : x ∈ closure (Set.range (adjoint K)) := by
    rw [K.orthogonal_ker] at hx
    exact hx
  have haK' : a * ‖adjoint K‖ ^ 2 ≤ 1 := by rwa [LinearIsometryEquiv.norm_map]
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  obtain ⟨_, ⟨y, rfl⟩, hy⟩ := Metric.mem_closure_iff.mp hcl (ε / 2) (by positivity)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
    (tendsto_map_landweberStep_pow_apply (adjoint K) ha haK' y) (ε / 2) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  have h1 := norm_landweberStep_pow_apply_le K ha.le haK n (x - adjoint K y)
  have h2 := hN n hn
  rw [dist_zero_right, map_landweberStep_pow_apply,
    ContinuousLinearMap.adjoint_adjoint] at h2
  rw [dist_eq_norm] at hy
  rw [dist_zero_right]
  calc ‖(landweberStep K a ^ n) x‖
      = ‖(landweberStep K a ^ n) (x - adjoint K y) + (landweberStep K a ^ n) (adjoint K y)‖ := by
        rw [← map_add, sub_add_cancel]
    _ ≤ ‖(landweberStep K a ^ n) (x - adjoint K y)‖ +
        ‖(landweberStep K a ^ n) (adjoint K y)‖ := norm_add_le _ _
    _ < ε := by linarith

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

/-- **The image norm controls the Landweber steps.** For `0 < a`, `a ‖K‖² ≤ 1` and `x`
orthogonal to the kernel of `K`, every `ε > 0` has an `η > 0` such that
`‖K (I - a K* K)^n x‖ < η` implies `‖(I - a K* K)^n x‖ < ε`, for all `n`. -/
theorem exists_pos_forall_norm_landweberStep_pow_apply_lt {a : ℝ} (ha : 0 < a)
    (haK : a * ‖K‖ ^ 2 ≤ 1) {x : X} (hx : x ∈ K.kerᗮ) {ε : ℝ} (hε : 0 < ε) :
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
data, for `0 ≤ a` and `a ‖K‖² ≤ 1`: `‖K R_m y - y‖ ≤ ‖K R_m z - z‖ + ‖y - z‖`. -/
theorem norm_map_landweberFilter_apply_sub_le_add {a : ℝ} (ha : 0 ≤ a)
    (haK : a * ‖K‖ ^ 2 ≤ 1) (m : ℕ) (y z : Y) :
    ‖K (landweberFilter K a m y) - y‖ ≤ ‖K (landweberFilter K a m z) - z‖ + ‖y - z‖ := by
  have haK' : a * ‖adjoint K‖ ^ 2 ≤ 1 := by rwa [LinearIsometryEquiv.norm_map]
  have h := norm_landweberStep_pow_apply_le (adjoint K) ha haK' (m + 1) (y - z)
  rw [map_sub] at h
  simp only [map_landweberFilter_apply_sub, norm_neg]
  exact (norm_le_insert' _ _).trans (by gcongr)

end TauCeti
