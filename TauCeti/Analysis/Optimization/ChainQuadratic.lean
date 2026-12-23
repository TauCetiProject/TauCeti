/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.EMetricSpace.Lipschitz

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.Analysis.Calculus.Gradient.Affine
import TauCeti.Analysis.Convex.StrictConvexSpace
import TauCeti.Analysis.Optimization.LeastSquares

/-!
# Span methods and Nesterov's chain quadratic

A first-order method is a *span method* (`IsSpanFirstOrder f x`) if each iterate `x k` lies in
`x 0` plus the span of the gradients `∇f(x 0), …, ∇f(x (k - 1))` (Nesterov, Assumption 2.1.4).

Nesterov's chain quadratic on `ℝⁿ` (`chainQuadratic n k L`), with coordinates numbered from `0`,
is `L/4 (½ [x₀² + ∑_{i < k-1} (xᵢ - xᵢ₊₁)² + x_{k-1}²] - x₀)`; coordinates are read by
`chainCoord`, which returns `0` past the dimension. For `1 ≤ k ≤ n` and `L ≥ 0` it is smooth and
convex with `L`-Lipschitz gradient, and it is minimized at `chainMinimizer n k`, whose
coordinates decrease linearly from `k/(k + 1)` to `1/(k + 1)` and vanish from index `k` on. For
`k ≤ p`, the chain quadratics of levels `p` and `k` agree on a vector that vanishes from coordinate
`k` on. Its gradient at a vector supported in the first `i` coordinates is supported in the first
`i + 1` coordinates, so a span method started at `0` reaches at most one
new coordinate per step. For `L ≥ 0`, on a vector supported in the first `k` coordinates every
chain quadratic is at least `L/8 (-1 + 1/(k + 1))`, which for `1 ≤ k ≤ n` is the minimum of the
one of level `k`; for the level `2k + 1` this gives an optimality gap of at least
`L / (16 (k + 1))` and a squared distance to the minimizer of at least `1/8` of its squared norm.
These are the ingredients of the lower complexity bounds for smooth convex optimization. A span
method for a rescaled function `y ↦ c f (a • (y - b))` gives, after the same affine change of
variable, a span method for `f`, which moves a lower bound proved at the origin to any starting
point.

The proofs write the chain quadratic as the least-squares objective
`L/4 (½ ‖D x - b‖² - ½)` of the difference map `D : ℝⁿ → ℝᵏ⁺¹`,
`(D x)_j = x_{j-1} - x_j` with `x_{-1} = x_k = 0`, and `b = -e₀`. The gradient is
`L/4 Dᵀ (D x - b)`, the bound `‖D‖ ≤ 2` makes it `L`-Lipschitz, and the entries of
`D (chainMinimizer n k) - b` are all equal, so this residual is orthogonal to the range of `D`.

## Main definitions

* `TauCeti.IsSpanFirstOrder f x`: `x k - x 0` lies in the span of the gradients of `f` at
  `x 0, …, x (k - 1)`.
* `TauCeti.chainCoord x i`: the `i`-th coordinate of `x`, and `0` past the dimension.
* `TauCeti.chainQuadratic n k L`: Nesterov's chain quadratic.
* `TauCeti.chainMinimizer n k`: the vector with coordinates `1 - (i + 1)/(k + 1)` for `i < k`
  and `0` after, a minimizer of `chainQuadratic n k L` for `1 ≤ k ≤ n` and `L ≥ 0`.

## Main results

* `TauCeti.IsSpanFirstOrder.mem_of_gradient_mem`: a span method whose gradients advance by at
  most one step along an increasing chain of subspaces stays in the chain.
* `TauCeti.IsSpanFirstOrder.smul_sub`: a span method `x` for `y ↦ c f (a • (y - b))` gives the
  span method `k ↦ a • (x k - b)` for `f`.
* `TauCeti.exists_pos_rescale_minimizer_norm_sub_eq`: a function with a nonzero minimizer can be
  rescaled around any point `x₀` so that its minimizer is at a given distance `R > 0` from `x₀`.
* `TauCeti.norm_chainMinimizer_sq`: for `k ≤ n`,
  `‖chainMinimizer n k‖² = k (2k + 1)/(6 (k + 1))`.
* `TauCeti.chainQuadratic_eq_of_chainCoord_eq_zero`: for `k ≤ p`, the chain quadratics of levels
  `p` and `k` agree on vectors that vanish from coordinate `k` on.
* `TauCeti.chainQuadratic_spec`: for `1 ≤ k ≤ n` the chain quadratic is smooth and convex with
  `L`-Lipschitz gradient, `chainMinimizer n k` minimizes it with value `L/8 (-1 + 1/(k + 1))`,
  and `‖chainMinimizer n k‖² ≤ (k + 1)/3`.
* `TauCeti.chainCoord_eq_zero_of_isSpanFirstOrder`: a span method started at `0` on a chain
  quadratic has `x k` supported in the first `k` coordinates.
* `TauCeti.le_chainQuadratic_of_chainCoord_eq_zero`: for `L ≥ 0`, on a vector supported in the
  first `k` coordinates every chain quadratic is at least `L/8 (-1 + 1/(k + 1))`.
* `TauCeti.div_le_chainQuadratic_sub_chainQuadratic_chainMinimizer` and
  `TauCeti.norm_chainMinimizer_sq_le_eight_mul_norm_sub_sq`: for `2k + 1 ≤ n` and `y` supported
  in the first `k` coordinates, the chain quadratic of level `2k + 1` exceeds its minimum by at
  least `L / (16 (k + 1))` at `y` if `L ≥ 0`, and `‖x⋆‖² ≤ 8 ‖y - x⋆‖²` for its minimizer `x⋆`.

## References

* Yu. Nesterov, *Lectures on Convex Optimization*, 2nd ed., Springer Optimization and Its
  Applications 137, Springer, 2018, Assumption 2.1.4, p. 69, §2.1.2, pp. 69–70,
  Lemma 2.1.5, p. 71, and the proof of Theorem 2.1.7, pp. 71–72.
-/

public section

noncomputable section

open Finset Set
open scoped Gradient RealInnerProductSpace NNReal ContDiff

namespace TauCeti

section SpanMethod

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Nesterov's span condition (Assumption 2.1.4): `x k - x 0` lies in the span of the gradients
of `f` at `x 0, …, x (k - 1)`. -/
def IsSpanFirstOrder (f : E → ℝ) (x : ℕ → E) : Prop :=
  ∀ k, x k - x 0 ∈ Submodule.span ℝ ((fun i ↦ ∇ f (x i)) '' Set.Iio k)

/-- Unfolding lemma for `IsSpanFirstOrder`. -/
theorem isSpanFirstOrder_iff {f : E → ℝ} {x : ℕ → E} :
    IsSpanFirstOrder f x ↔
      ∀ k, x k - x 0 ∈ Submodule.span ℝ ((fun i ↦ ∇ f (x i)) '' Set.Iio k) :=
  Iff.rfl

/-- If the gradient of `f` maps the `i`-th subspace `W i` of an increasing chain into `W (i + 1)`,
then a span method for `f` started in `W 0` has `x k ∈ W k` for every `k`. -/
theorem IsSpanFirstOrder.mem_of_gradient_mem {f : E → ℝ} {x : ℕ → E}
    (hx : IsSpanFirstOrder f x) {W : ℕ → Submodule ℝ E} (hW : Monotone W) (h0 : x 0 ∈ W 0)
    (hgrad : ∀ i y, y ∈ W i → ∇ f y ∈ W (i + 1)) (k : ℕ) : x k ∈ W k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have hspan : Submodule.span ℝ ((fun i ↦ ∇ f (x i)) '' Set.Iio k) ≤ W k := by
      rw [Submodule.span_le]
      rintro _ ⟨i, hi, rfl⟩
      exact hW (Nat.succ_le_of_lt hi) (hgrad i (x i) (ih i hi))
    simpa using add_mem (hW (Nat.zero_le k) h0) (hspan (hx k))

/-- **Rescaling a span method.** If `x` is a span method for the rescaled function
`y ↦ c f (a • (y - b))`, then `k ↦ a • (x k - b)` is a span method for `f`. -/
theorem IsSpanFirstOrder.smul_sub {f : E → ℝ} {c a : ℝ} {b : E} {x : ℕ → E}
    (hx : IsSpanFirstOrder (fun y ↦ c * f (a • (y - b))) x) :
    IsSpanFirstOrder f fun k ↦ a • (x k - b) := by
  intro k
  have hspan : Submodule.span ℝ ((fun i ↦ ∇ (fun y ↦ c * f (a • (y - b))) (x i)) '' Set.Iio k) ≤
      Submodule.span ℝ ((fun i ↦ ∇ f (a • (x i - b))) '' Set.Iio k) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩
    rw [SetLike.mem_coe]
    beta_reduce
    rw [gradient_mul_comp_smul_sub]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
  rw [← _root_.smul_sub, sub_sub_sub_cancel_right]
  exact Submodule.smul_mem _ _ (hspan (hx k))

/-- **Rescaling to a minimizer at a given distance.** If `z ≠ 0` minimizes `φ`, then for every
`x₀` and `R > 0` some scale `s > 0` puts the minimizer `x₀ + s • z` of
`y ↦ s² φ (s⁻¹ • (y - x₀))` at distance `R` from `x₀`. Moreover `R² = s² ‖z‖²`, and the squared
distance from any `w` to `x₀ + s • z` is `s²` times the squared distance from `s⁻¹ • (w - x₀)`
to `z`. -/
theorem exists_pos_rescale_minimizer_norm_sub_eq {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {φ : F → ℝ} {z : F} (hz : z ≠ 0) (hmin : ∀ y, φ z ≤ φ y) (x₀ : F) {R : ℝ}
    (hR : 0 < R) :
    ∃ s : ℝ, 0 < s ∧ ‖x₀ - (x₀ + s • z)‖ = R ∧ R ^ 2 = s ^ 2 * ‖z‖ ^ 2 ∧
      (∀ y, s ^ 2 * φ (s⁻¹ • (x₀ + s • z - x₀)) ≤ s ^ 2 * φ (s⁻¹ • (y - x₀))) ∧
      ∀ w, ‖w - (x₀ + s • z)‖ ^ 2 = s ^ 2 * ‖s⁻¹ • (w - x₀) - z‖ ^ 2 := by
  have hz0 : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hs : 0 < R / ‖z‖ := div_pos hR hz0
  have hsR : R / ‖z‖ * ‖z‖ = R := div_mul_cancel₀ R hz0.ne'
  refine ⟨R / ‖z‖, hs, ?_, by rw [← mul_pow, hsR], fun y ↦ ?_, fun w ↦ ?_⟩
  · rw [sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hs.le, hsR]
  · rw [add_sub_cancel_left, inv_smul_smul₀ hs.ne']
    exact mul_le_mul_of_nonneg_left (hmin _) (sq_nonneg _)
  · rw [← sub_sub, ← smul_inv_smul₀ hs.ne' (w - x₀), ← _root_.smul_sub, norm_smul,
      Real.norm_of_nonneg hs.le, mul_pow, inv_smul_smul₀ hs.ne']

end SpanMethod

section Chain

variable {n : ℕ}

/-- The `i`-th coordinate of `x`, and `0` past the dimension. -/
def chainCoord (x : EuclideanSpace ℝ (Fin n)) (i : ℕ) : ℝ :=
  if h : i < n then x.ofLp ⟨i, h⟩ else 0

theorem chainCoord_def (x : EuclideanSpace ℝ (Fin n)) (i : ℕ) :
    chainCoord x i = if h : i < n then x.ofLp ⟨i, h⟩ else 0 :=
  (rfl)

/-- Nesterov's chain quadratic (§2.1.2), with coordinates numbered from `0`:
`L/4 (½ [x₀² + ∑_{i < k-1} (xᵢ - xᵢ₊₁)² + x_{k-1}²] - x₀)`. For `k = 0` it is the chain
quadratic for `k = 1`. -/
def chainQuadratic (n k : ℕ) (L : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  L / 4 * ((chainCoord x 0 ^ 2 + ∑ i ∈ Finset.range (k - 1),
      (chainCoord x i - chainCoord x (i + 1)) ^ 2 + chainCoord x (k - 1) ^ 2) / 2 -
    chainCoord x 0)

theorem chainQuadratic_def (n k : ℕ) (L : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    chainQuadratic n k L x = L / 4 * ((chainCoord x 0 ^ 2 + ∑ i ∈ Finset.range (k - 1),
      (chainCoord x i - chainCoord x (i + 1)) ^ 2 + chainCoord x (k - 1) ^ 2) / 2 -
    chainCoord x 0) :=
  (rfl)

/-- The vector with coordinates `1 - (i + 1)/(k + 1)` for `i < k` and `0` after; for `1 ≤ k ≤ n`
it minimizes `chainQuadratic n k L` when `0 ≤ L` (`isMinOn_chainQuadratic_chainMinimizer`). -/
def chainMinimizer (n k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ if (i : ℕ) < k then 1 - ((i : ℕ) + 1 : ℝ) / (k + 1) else 0

theorem chainMinimizer_def (n k : ℕ) : chainMinimizer n k =
    (WithLp.toLp 2 fun i : Fin n ↦ if (i : ℕ) < k then 1 - ((i : ℕ) + 1 : ℝ) / (k + 1) else 0 :
      EuclideanSpace ℝ (Fin n)) :=
  (rfl)

/-- The coordinates of the chain minimizer, for every index `i : Fin n`. -/
@[simp]
theorem chainMinimizer_apply (n k : ℕ) (i : Fin n) :
    chainMinimizer n k i = if (i : ℕ) < k then 1 - ((i : ℝ) + 1) / (k + 1) else 0 := by
  rw [chainMinimizer_def, PiLp.toLp_apply]

/-- The coordinate of `x` at `i : Fin n` is `x i`. -/
@[simp]
theorem chainCoord_coe (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) : chainCoord x i = x i := by
  simp [chainCoord_def]

/-- The coordinates past the dimension are `0`. -/
theorem chainCoord_of_le (x : EuclideanSpace ℝ (Fin n)) {i : ℕ} (hi : n ≤ i) :
    chainCoord x i = 0 := by
  simp [chainCoord_def, hi.not_gt]

@[simp]
theorem chainCoord_zero (i : ℕ) : chainCoord (0 : EuclideanSpace ℝ (Fin n)) i = 0 := by
  simp [chainCoord_def]

@[simp]
theorem chainCoord_add (x y : EuclideanSpace ℝ (Fin n)) (i : ℕ) :
    chainCoord (x + y) i = chainCoord x i + chainCoord y i := by
  unfold chainCoord
  split_ifs <;> simp

@[simp]
theorem chainCoord_smul (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) (i : ℕ) :
    chainCoord (c • x) i = c * chainCoord x i := by
  unfold chainCoord
  split_ifs <;> simp

@[simp]
theorem chainCoord_sub (x y : EuclideanSpace ℝ (Fin n)) (i : ℕ) :
    chainCoord (x - y) i = chainCoord x i - chainCoord y i := by
  unfold chainCoord
  split_ifs <;> simp

/-- The squared norm is the sum of the squared coordinates. -/
theorem norm_sq_eq_sum_chainCoord (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ ^ 2 = ∑ i ∈ range n, chainCoord x i ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, ← Fin.sum_univ_eq_sum_range (fun i ↦ chainCoord x i ^ 2)]
  simp

/-- The coordinates of the chain minimizer. -/
theorem chainCoord_chainMinimizer {k : ℕ} (hkn : k ≤ n) (i : ℕ) :
    chainCoord (chainMinimizer n k) i = if i < k then 1 - ((i : ℝ) + 1) / (k + 1) else 0 := by
  by_cases hi : i < n
  · rw [chainCoord_def, dite_eq_left hi, chainMinimizer_apply]
  · rw [chainCoord_of_le _ (not_lt.1 hi), ite_eq_right (by omega)]

/-- At `k = 0` the chain quadratic is the one for `k = 1`, since `0 - 1 = 0` in `ℕ`. -/
theorem chainQuadratic_zero (n : ℕ) (L : ℝ) : chainQuadratic n 0 L = chainQuadratic n 1 L :=
  (rfl)

/-- **Restricting the level.** For `k ≤ p`, the chain quadratics of levels `p` and `k` agree on
a vector that vanishes from coordinate `k` on. -/
theorem chainQuadratic_eq_of_chainCoord_eq_zero {k p : ℕ} (hkp : k ≤ p) (L : ℝ)
    {y : EuclideanSpace ℝ (Fin n)} (hy : ∀ j, k ≤ j → chainCoord y j = 0) :
    chainQuadratic n p L y = chainQuadratic n k L y := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · -- For `k = 0` the vector is `0`, where every chain quadratic vanishes.
    simp [chainQuadratic_def, hy]
  induction p, hkp using Nat.le_induction with
  | base => rfl
  | succ q hkq ih =>
    rw [← ih]
    -- Raising the level from `q` to `q + 1` adds the terms `(y_{q-1} - y_q)²` and `y_q²` and
    -- removes `y_{q-1}²`, and `y_q = 0`.
    obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
    simp only [chainQuadratic_def, Nat.add_sub_cancel, sum_range_succ, hy (r + 1) hkq]
    ring

/-- The sum of the first `k` squared coordinates is at most the squared norm. -/
private theorem sum_range_chainCoord_sq_le (x : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ∑ i ∈ range k, chainCoord x i ^ 2 ≤ ‖x‖ ^ 2 := by
  calc ∑ i ∈ range k, chainCoord x i ^ 2 ≤ ∑ i ∈ range (n + k), chainCoord x i ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega))
          fun _ _ _ ↦ sq_nonneg _
    _ = ‖x‖ ^ 2 := by
        rw [sum_range_add, norm_sq_eq_sum_chainCoord, add_eq_left]
        exact sum_eq_zero fun i _ ↦ by rw [chainCoord_of_le _ (by omega), sq, mul_zero]

/-- The vector `eᵢ`, and `0` past the dimension, so that `⟪x, eᵢ⟫ = chainCoord x i`. -/
private def chainBasis (n i : ℕ) : EuclideanSpace ℝ (Fin n) :=
  if h : i < n then EuclideanSpace.single ⟨i, h⟩ 1 else 0

private theorem inner_chainBasis (x : EuclideanSpace ℝ (Fin n)) (i : ℕ) :
    ⟪x, chainBasis n i⟫ = chainCoord x i := by
  unfold chainBasis chainCoord
  split_ifs <;> simp [EuclideanSpace.inner_single_right]

private theorem chainCoord_chainBasis {i j : ℕ} (hij : i ≠ j) :
    chainCoord (chainBasis n i) j = 0 := by
  unfold chainBasis chainCoord
  split_ifs <;> simp [Fin.ext_iff, Ne.symm hij]

/-- The `j`-th entry `x_{j-1} - x_j` of the difference map, with `x_{-1} = x_k = 0`. -/
private def chainDiffCoord (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) (j : ℕ) : ℝ :=
  (if j = 0 then 0 else chainCoord x (j - 1)) - (if j < k then chainCoord x j else 0)

/-- The difference map `D : ℝⁿ → ℝᵏ⁺¹`, `(D x)_j = x_{j-1} - x_j` with `x_{-1} = x_k = 0`. -/
private def chainDiff (n k : ℕ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (k + 1)) :=
  LinearMap.toContinuousLinearMap
    { toFun x := WithLp.toLp 2 fun j ↦ chainDiffCoord k x j
      map_add' x y := by
        ext j
        simp only [chainDiffCoord, chainCoord_add, PiLp.add_apply]
        split_ifs <;> ring
      map_smul' c x := by
        ext j
        simp only [chainDiffCoord, chainCoord_smul, PiLp.smul_apply, smul_eq_mul,
          RingHom.id_apply]
        split_ifs <;> ring }

private theorem chainDiff_apply (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) (j : Fin (k + 1)) :
    chainDiff n k x j = chainDiffCoord k x j :=
  (rfl)

/-- Summing over the first terms `x_{j-1}` of the difference map. -/
private theorem sum_chainDiff_fst (k : ℕ) (g : ℝ → ℝ) (hg : g 0 = 0)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∑ j : Fin (k + 1), g (if (j : ℕ) = 0 then 0 else chainCoord x (j - 1)) =
      ∑ i ∈ range k, g (chainCoord x i) := by
  rw [Fin.sum_univ_succ, ← Fin.sum_univ_eq_sum_range (fun i ↦ g (chainCoord x i))]
  simp [hg]

/-- Summing over the second terms `x_j` of the difference map. -/
private theorem sum_chainDiff_snd (k : ℕ) (g : ℝ → ℝ) (hg : g 0 = 0)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∑ j : Fin (k + 1), g (if (j : ℕ) < k then chainCoord x j else 0) =
      ∑ i ∈ range k, g (chainCoord x i) := by
  rw [Fin.sum_univ_castSucc, ← Fin.sum_univ_eq_sum_range (fun i ↦ g (chainCoord x i))]
  simp [hg]

/-- `‖D x‖² = ∑_j ((D x)_j)²`, with the entries of the difference map. -/
private theorem norm_chainDiff_sq (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖chainDiff n k x‖ ^ 2 = ∑ j : Fin (k + 1), chainDiffCoord k x j ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [chainDiff_apply]

/-- `‖D x‖ ≤ 2 ‖x‖`, from `(a - b)² ≤ 2 a² + 2 b²`. -/
private theorem norm_chainDiff_le (k : ℕ) : ‖chainDiff n k‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_two fun x ↦ ?_
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero, mul_pow,
    norm_chainDiff_sq]
  have h1 := sum_chainDiff_fst k (· ^ 2) (by simp) x
  have h2 := sum_chainDiff_snd k (· ^ 2) (by simp) x
  have h3 := sum_range_chainCoord_sq_le x k
  calc ∑ j : Fin (k + 1), chainDiffCoord k x j ^ 2 ≤
        ∑ j : Fin (k + 1), (2 * (if (j : ℕ) = 0 then 0 else chainCoord x (j - 1)) ^ 2 +
          2 * (if (j : ℕ) < k then chainCoord x j else 0) ^ 2) :=
        sum_le_sum fun j _ ↦ by
          rw [chainDiffCoord]
          nlinarith [sq_nonneg ((if (j : ℕ) = 0 then 0 else chainCoord x (j - 1)) +
            (if (j : ℕ) < k then chainCoord x j else 0))]
    _ ≤ 2 ^ 2 * ‖x‖ ^ 2 := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum]
        rw [h1, h2]
        nlinarith

/-- The shift `b = -e₀` of the least-squares form of the chain quadratic. -/
private def chainShift (k : ℕ) : EuclideanSpace ℝ (Fin (k + 1)) :=
  -EuclideanSpace.single 0 1

/-- **The least-squares form.** For `1 ≤ k`, the chain quadratic is
`L/4 · ½ ‖D x - b‖² - L/8`. -/
private theorem chainQuadratic_eq {k : ℕ} (hk : 1 ≤ k) (L : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    chainQuadratic n k L x = L / 4 * (‖chainDiff n k x - chainShift k‖ ^ 2 / 2) - L / 8 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ, Fin.sum_univ_castSucc,
    chainQuadratic_def, Nat.add_sub_cancel,
    ← Fin.sum_univ_eq_sum_range (fun i ↦ (chainCoord x i - chainCoord x (i + 1)) ^ 2)]
  simp [chainShift, chainDiff_apply, chainDiffCoord, Fin.ext_iff]
  ring

/-- For `1 ≤ k`, the gradient of the chain quadratic is `L/4 · Dᵀ (D x - b)`. -/
private theorem hasGradientAt_chainQuadratic {k : ℕ} (hk : 1 ≤ k) (L : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (chainQuadratic n k L)
      ((L / 4) • (chainDiff n k).adjoint (chainDiff n k x - chainShift k)) x := by
  have h := ((chainDiff n k).hasGradientAt_leastSquares (chainShift k) x).hasFDerivAt
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (((h.const_mul (L / 4)).sub_const (L / 8)).congr_of_eventuallyEq
    (.of_forall (chainQuadratic_eq hk L))).congr_fderiv ?_
  ext v
  simp

private theorem gradient_chainQuadratic {k : ℕ} (hk : 1 ≤ k) (L : ℝ) :
    ∇ (chainQuadratic n k L) =
      fun x ↦ (L / 4) • (chainDiff n k).adjoint (chainDiff n k x - chainShift k) :=
  funext fun x ↦ (hasGradientAt_chainQuadratic hk L x).gradient

/-- The entries of `D z` sum to `0`: the sum telescopes. -/
private theorem sum_chainDiff_eq_zero (k : ℕ) (z : EuclideanSpace ℝ (Fin n)) :
    ∑ j : Fin (k + 1), chainDiff n k z j = 0 := by
  simp only [chainDiff_apply, chainDiffCoord, sum_sub_distrib]
  exact sub_eq_zero.2 ((sum_chainDiff_fst k id rfl z).trans (sum_chainDiff_snd k id rfl z).symm)

/-- At the chain minimizer every entry of `D x⋆ - b` is `1 / (k + 1)`. -/
private theorem chainDiff_chainMinimizer_sub {k : ℕ} (hkn : k ≤ n) (j : Fin (k + 1)) :
    (chainDiff n k (chainMinimizer n k) - chainShift k) j = 1 / (k + 1) := by
  obtain ⟨j, hj⟩ := j
  simp only [PiLp.sub_apply, chainDiff_apply, chainDiffCoord, chainShift, PiLp.neg_apply,
    PiLp.single_apply, Fin.ext_iff, chainCoord_chainMinimizer hkn, Fin.val_zero]
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rcases Nat.eq_zero_or_pos k with rfl | hk0
    · norm_num
    · simp only [↓reduceIte, hk0]
      field_simp
      ring
  · have hj1 : ((j - 1 : ℕ) : ℝ) = j - 1 := by rw [Nat.cast_sub hj0, Nat.cast_one]
    rcases (Nat.lt_succ_iff.1 hj).lt_or_eq with hjk | rfl
    · simp only [hj0.ne', ↓reduceIte, hjk, show j - 1 < k by omega, hj1]
      field_simp
      ring
    · simp only [hj0.ne', ↓reduceIte, lt_irrefl, show j - 1 < j by omega, hj1]
      field_simp
      ring

/-- The chain quadratic is smooth. -/
theorem contDiff_chainQuadratic (n k : ℕ) (L : ℝ) : ContDiff ℝ ∞ (chainQuadratic n k L) := by
  wlog hk : 1 ≤ k generalizing k
  · obtain rfl : k = 0 := by omega
    exact chainQuadratic_zero n L ▸ this 1 le_rfl
  rw [funext (chainQuadratic_eq hk L)]
  exact (contDiff_const.mul (((contDiff_norm_sq ℝ).comp
    ((chainDiff n k).contDiff.sub contDiff_const)).div_const _)).sub contDiff_const

/-- For `L ≥ 0` the chain quadratic is convex. -/
theorem convexOn_chainQuadratic (n k : ℕ) {L : ℝ} (hL : 0 ≤ L) :
    ConvexOn ℝ univ (chainQuadratic n k L) := by
  wlog hk : 1 ≤ k generalizing k
  · obtain rfl : k = 0 := by omega
    exact chainQuadratic_zero n L ▸ this 1 le_rfl
  have h := (convexOn_mul_norm_sq_add convex_univ (by positivity : 0 ≤ L / 4)
    (-(L / 8))).comp_affineMap
      ((chainDiff n k : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (k + 1))).toAffineMap -
        AffineMap.const ℝ _ (chainShift k))
  rw [preimage_univ] at h
  refine h.congr fun x _ ↦ ?_
  simp only [Function.comp_apply, FunLike.coe_sub, Pi.sub_apply, LinearMap.coe_toAffineMap,
    ContinuousLinearMap.coe_coe, AffineMap.const_apply, chainQuadratic_eq hk]
  ring

/-- For `L ≥ 0` the gradient of the chain quadratic is `L`-Lipschitz. -/
theorem lipschitzWith_gradient_chainQuadratic (n k : ℕ) (L : ℝ≥0) :
    LipschitzWith L (∇ (chainQuadratic n k L)) := by
  wlog hk : 1 ≤ k generalizing k
  · obtain rfl : k = 0 := by omega
    exact chainQuadratic_zero n L ▸ this 1 le_rfl
  rw [gradient_chainQuadratic hk]
  set D := chainDiff n k
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have h : (L / 4 : ℝ) • D.adjoint (D x - chainShift k) -
      (L / 4 : ℝ) • D.adjoint (D y - chainShift k) = (L / 4 : ℝ) • (D.adjoint ∘L D) (x - y) := by
    simp only [ContinuousLinearMap.comp_apply, map_sub, smul_sub]
    abel
  have hD := norm_chainDiff_le (n := n) k
  rw [dist_eq_norm, dist_eq_norm, h, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc (L / 4 : ℝ) * ‖(D.adjoint ∘L D) (x - y)‖ ≤ (L / 4 : ℝ) * (‖D.adjoint ∘L D‖ * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left ((D.adjoint ∘L D).le_opNorm _) (by positivity)
    _ = (L / 4 : ℝ) * (‖D‖ * ‖D‖) * ‖x - y‖ := by rw [D.norm_adjoint_comp_self]; ring
    _ ≤ L * ‖x - y‖ := by
        gcongr
        nlinarith [mul_le_mul hD hD (norm_nonneg _) zero_le_two, L.coe_nonneg]

/-- The residual `D x⋆ - b` at the chain minimizer is orthogonal to the range of `D`. -/
private theorem inner_chainDiff_chainMinimizer_sub {k : ℕ} (hkn : k ≤ n)
    (z : EuclideanSpace ℝ (Fin n)) :
    ⟪chainDiff n k z, chainDiff n k (chainMinimizer n k) - chainShift k⟫ = 0 := by
  simp only [PiLp.inner_apply, chainDiff_chainMinimizer_sub hkn, RCLike.inner_apply, conj_trivial]
  rw [← mul_sum, sum_chainDiff_eq_zero, mul_zero]

/-- `‖D x⋆ - b‖² = 1 / (k + 1)`. -/
private theorem norm_chainDiff_chainMinimizer_sub_sq {k : ℕ} (hkn : k ≤ n) :
    ‖chainDiff n k (chainMinimizer n k) - chainShift k‖ ^ 2 = 1 / (k + 1) := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [chainDiff_chainMinimizer_sub hkn, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  field_simp

/-- For `1 ≤ k ≤ n` and `L ≥ 0`, `chainMinimizer n k` minimizes the chain quadratic. -/
theorem isMinOn_chainQuadratic_chainMinimizer {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) {L : ℝ}
    (hL : 0 ≤ L) : IsMinOn (chainQuadratic n k L) univ (chainMinimizer n k) := by
  refine isMinOn_univ_iff.2 fun y ↦ ?_
  set D := chainDiff n k
  have hy : D y - chainShift k = D (y - chainMinimizer n k) +
      (D (chainMinimizer n k) - chainShift k) := by
    rw [map_sub]
    abel
  have h := norm_add_sq_real (D (y - chainMinimizer n k)) (D (chainMinimizer n k) - chainShift k)
  rw [inner_chainDiff_chainMinimizer_sub hkn, ← hy] at h
  simp only [chainQuadratic_eq hk]
  have := sq_nonneg ‖D (y - chainMinimizer n k)‖
  nlinarith

/-- For `k ≤ n`, the value of the chain quadratic at `chainMinimizer n k` is
`L/8 (-1 + 1/(k + 1))`; for `1 ≤ k` and `0 ≤ L` this is its minimum
(`isMinOn_chainQuadratic_chainMinimizer`). -/
theorem chainQuadratic_chainMinimizer {k : ℕ} (hkn : k ≤ n) (L : ℝ) :
    chainQuadratic n k L (chainMinimizer n k) = L / 8 * (-1 + 1 / (k + 1)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [chainQuadratic_def, chainCoord_chainMinimizer hkn]
  rw [chainQuadratic_eq hk, norm_chainDiff_chainMinimizer_sub_sq hkn]
  ring

/-- `∑_{i < k} (1 - (i + 1)/(k + 1))² = k (2k + 1) / (6 (k + 1))`. -/
private theorem sum_range_one_sub_div_sq (k : ℕ) :
    ∑ i ∈ range k, (1 - ((i : ℝ) + 1) / (k + 1)) ^ 2 =
      (k : ℝ) * (2 * k + 1) / (6 * (k + 1)) := by
  have hsq : ∑ j ∈ range k, ((j : ℝ) + 1) ^ 2 = (k : ℝ) * (k + 1) * (2 * k + 1) / 6 := by
    linear_combination sum_range_natCast_add_one_sq_mul_six (R := ℝ) k / 6
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  calc ∑ i ∈ range k, (1 - ((i : ℝ) + 1) / (k + 1)) ^ 2 =
        ∑ j ∈ range k, ((j : ℝ) + 1) ^ 2 / (k + 1) ^ 2 := by
        -- Reflecting `i ↦ k - 1 - i` turns `1 - (i + 1)/(k + 1)` into `(j + 1)/(k + 1)`.
        rw [← sum_range_reflect]
        refine sum_congr rfl fun j hj ↦ ?_
        rw [Nat.sub_sub, Nat.cast_sub (by have := mem_range.1 hj; omega), Nat.cast_add,
          Nat.cast_one]
        field_simp
        ring
    _ = (k : ℝ) * (2 * k + 1) / (6 * (k + 1)) := by
        rw [← sum_div, hsq]
        field_simp

/-- **The squared norm of the chain minimizer.** For `k ≤ n`,
`‖chainMinimizer n k‖² = k (2k + 1)/(6 (k + 1))`. -/
theorem norm_chainMinimizer_sq {k : ℕ} (hkn : k ≤ n) :
    ‖chainMinimizer n k‖ ^ 2 = k * (2 * k + 1) / (6 * (k + 1)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkn
  rw [norm_sq_eq_sum_chainCoord, sum_range_add, ← sum_range_one_sub_div_sq, add_eq_left.2]
  · exact sum_congr rfl fun i hi ↦ by
      rw [chainCoord_chainMinimizer hkn, ite_eq_left (mem_range.1 hi)]
  · exact sum_eq_zero fun i _ ↦ by
      rw [chainCoord_chainMinimizer hkn, ite_eq_right (by omega), sq, mul_zero]

/-- The squared norm of the chain minimizer is at most `(k + 1)/3`, for all `n` and `k`. -/
theorem norm_chainMinimizer_sq_le (n k : ℕ) : ‖chainMinimizer n k‖ ^ 2 ≤ (k + 1) / 3 := by
  set g : ℕ → ℝ := fun i ↦ (if i < k then 1 - ((i : ℝ) + 1) / (k + 1) else 0) ^ 2
  have hg : ∀ i, 0 ≤ g i := fun i ↦ sq_nonneg _
  -- The squared entries of `chainMinimizer n k` are the first `n` terms of `g`, also for `n < k`.
  have hnorm : ‖chainMinimizer n k‖ ^ 2 = ∑ i ∈ range n, g i := by
    rw [norm_sq_eq_sum_chainCoord]
    exact sum_congr rfl fun i hi ↦ by
      rw [chainCoord_def, dite_eq_left (mem_range.1 hi), chainMinimizer_apply]
  calc ‖chainMinimizer n k‖ ^ 2 ≤ ∑ i ∈ range (k + n), g i := by
        rw [hnorm]
        exact sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega)) fun i _ _ ↦ hg i
    _ = (k : ℝ) * (2 * k + 1) / (6 * (k + 1)) := by
        rw [sum_range_add, ← sum_range_one_sub_div_sq, add_eq_left.2]
        · exact sum_congr rfl fun i hi ↦ by simp [g, mem_range.1 hi]
        · exact sum_eq_zero fun i _ ↦ by simp [g]
    _ ≤ (k + 1) / 3 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith

/-- **The chain quadratic** (Nesterov, §2.1.2): for `1 ≤ k ≤ n` it is smooth and convex with
`L`-Lipschitz gradient, `chainMinimizer n k` minimizes it with value `L/8 (-1 + 1/(k + 1))`, and
`‖chainMinimizer n k‖² ≤ (k + 1)/3`. -/
theorem chainQuadratic_spec {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (L : ℝ≥0) :
    ContDiff ℝ ∞ (chainQuadratic n k L) ∧ ConvexOn ℝ univ (chainQuadratic n k L) ∧
      LipschitzWith L (∇ (chainQuadratic n k L)) ∧
      IsMinOn (chainQuadratic n k L) univ (chainMinimizer n k) ∧
      chainQuadratic n k L (chainMinimizer n k) = L / 8 * (-1 + 1 / (k + 1)) ∧
      ‖chainMinimizer n k‖ ^ 2 ≤ (k + 1) / 3 :=
  ⟨contDiff_chainQuadratic n k L, convexOn_chainQuadratic n k L.coe_nonneg,
    lipschitzWith_gradient_chainQuadratic n k L,
    isMinOn_chainQuadratic_chainMinimizer hk hkn L.coe_nonneg,
    chainQuadratic_chainMinimizer hkn L, norm_chainMinimizer_sq_le n k⟩

/-- The vectors supported in the first `m` coordinates. -/
private def chainSupport (n m : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin n)) where
  carrier := {y | ∀ j, m ≤ j → chainCoord y j = 0}
  add_mem' hx hy j hj := by rw [chainCoord_add, hx j hj, hy j hj, add_zero]
  zero_mem' j _ := chainCoord_zero j
  smul_mem' c x hx j hj := by rw [chainCoord_smul, hx j hj, mul_zero]

/-- Membership in `chainSupport n m`: the coordinates from `m` on vanish. -/
private theorem mem_chainSupport {m : ℕ} {y : EuclideanSpace ℝ (Fin n)} :
    y ∈ chainSupport n m ↔ ∀ j, m ≤ j → chainCoord y j = 0 :=
  Iff.rfl

/-- The gradient of a chain quadratic at a vector supported in the first `m` coordinates is
supported in the first `m + 1` coordinates. -/
private theorem gradient_chainQuadratic_mem_chainSupport (p : ℕ) (L : ℝ) {m : ℕ}
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ chainSupport n m) :
    ∇ (chainQuadratic n p L) y ∈ chainSupport n (m + 1) := by
  wlog hp : 1 ≤ p generalizing p
  · obtain rfl : p = 0 := by omega
    exact chainQuadratic_zero n L ▸ this 1 le_rfl
  rw [mem_chainSupport] at hy ⊢
  intro j hj
  rw [gradient_chainQuadratic hp, ← inner_chainBasis, real_inner_smul_left,
    ContinuousLinearMap.adjoint_inner_left, mul_eq_zero]
  refine .inr (sum_eq_zero fun t _ ↦ ?_)
  simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply, chainDiff_apply, chainDiffCoord,
    chainShift, PiLp.neg_apply, PiLp.single_apply]
  by_cases ht : (t : ℕ) ≤ m
  · -- The difference map of `e_j` vanishes at the entries `t ≤ m < j`.
    refine mul_eq_zero_of_left ?_ _
    rw [chainCoord_chainBasis (by omega : j ≠ (t : ℕ) - 1),
      chainCoord_chainBasis (by omega : j ≠ (t : ℕ)), ite_self, ite_self, sub_zero]
  · -- The residual vanishes at the entries `t > m`, where `y` vanishes.
    refine mul_eq_zero_of_right _ ?_
    have ht0 : t ≠ 0 := fun h ↦ ht (by simp [h])
    rw [ite_eq_right (Fin.val_ne_zero_iff.2 ht0), hy _ (by omega), hy _ (by omega),
      ite_eq_right ht0]
    simp

/-- **The span lemma** (Nesterov, Lemma 2.1.5): a span method started at `0` on a chain
quadratic has `x k` supported in the first `k` coordinates. -/
theorem chainCoord_eq_zero_of_isSpanFirstOrder {p : ℕ} {L : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} (hx0 : x 0 = 0)
    (hx : IsSpanFirstOrder (chainQuadratic n p L) x) {k i : ℕ} (hki : k ≤ i) :
    chainCoord (x k) i = 0 := by
  refine mem_chainSupport.1 (hx.mem_of_gradient_mem (W := chainSupport n)
    (fun a b hab y hy ↦ mem_chainSupport.2 fun j hj ↦ mem_chainSupport.1 hy j (hab.trans hj))
    (mem_chainSupport.2 fun j _ ↦ by rw [hx0, chainCoord_zero])
    (fun _ _ ↦ gradient_chainQuadratic_mem_chainSupport p L) k) i hki

/-- **The chain quadratic on vectors of short support.** For `0 ≤ L` and `y` supported in the
first `k` coordinates, every chain quadratic is at least `L/8 (-1 + 1/(k + 1))` at `y`, which
for `1 ≤ k ≤ n` is the minimum of the chain quadratic of level `k`. -/
theorem le_chainQuadratic_of_chainCoord_eq_zero {k : ℕ} (p : ℕ) {L : ℝ} (hL : 0 ≤ L)
    {y : EuclideanSpace ℝ (Fin n)} (hy : ∀ j, k ≤ j → chainCoord y j = 0) :
    L / 8 * (-1 + 1 / (k + 1)) ≤ chainQuadratic n p L y := by
  -- It suffices to bound the chain quadratic below by the minimum of a level `q ≤ min k n`.
  suffices h : ∃ q ≤ min k n, L / 8 * (-1 + 1 / (q + 1)) ≤ chainQuadratic n p L y by
    obtain ⟨q, hq, h⟩ := h
    refine le_trans ?_ h
    gcongr
    exact_mod_cast hq.trans (min_le_left k n)
  -- Coordinates past the dimension vanish anyway, so `y` is supported in the first `m` of them.
  set m := min k n
  have hym : ∀ j, m ≤ j → chainCoord y j = 0 := fun j hj ↦ by
    rcases min_le_iff.1 hj with h | h
    · exact hy j h
    · exact chainCoord_of_le y h
  rcases le_or_gt m p with hmp | hpm
  · -- For `m ≤ p` the chain quadratic of level `p` agrees at `y` with that of level `m`.
    refine ⟨m, le_rfl, ?_⟩
    rw [chainQuadratic_eq_of_chainCoord_eq_zero hmp L hym]
    rcases Nat.eq_zero_or_pos m with hm | hm
    · -- For `m = 0` the vector `y` is `0`, where every chain quadratic vanishes.
      simp [chainQuadratic_def, hm, fun j ↦ hym j (by omega)]
    · rw [← chainQuadratic_chainMinimizer (min_le_right k n)]
      exact isMinOn_univ_iff.1 (isMinOn_chainQuadratic_chainMinimizer hm (min_le_right k n) hL) y
  · -- For `p < m` the minimum of the chain quadratic of level `max p 1 ≤ m` bounds it below.
    have hq : max p 1 ≤ m := max_le hpm.le (by omega)
    have hqn : max p 1 ≤ n := hq.trans (min_le_right k n)
    have hφ : chainQuadratic n p L = chainQuadratic n (max p 1) L := by
      rcases Nat.eq_zero_or_pos p with rfl | hp
      · exact chainQuadratic_zero n L
      · rw [max_eq_left hp]
    refine ⟨max p 1, hq, ?_⟩
    rw [hφ, ← chainQuadratic_chainMinimizer hqn]
    exact isMinOn_univ_iff.1
      (isMinOn_chainQuadratic_chainMinimizer (le_max_right p 1) hqn hL) y

/-- **The distance to the chain minimizer** (Nesterov, proof of Theorem 2.1.7). For
`2k + 1 ≤ n` and `y` supported in the first `k` coordinates,
`‖chainMinimizer n (2k + 1)‖² ≤ 8 ‖y - chainMinimizer n (2k + 1)‖²`. -/
theorem norm_chainMinimizer_sq_le_eight_mul_norm_sub_sq {k : ℕ} (hkn : 2 * k + 1 ≤ n)
    {y : EuclideanSpace ℝ (Fin n)} (hy : ∀ j, k ≤ j → chainCoord y j = 0) :
    ‖chainMinimizer n (2 * k + 1)‖ ^ 2 ≤ 8 * ‖y - chainMinimizer n (2 * k + 1)‖ ^ 2 := by
  set g : ℕ → ℝ := fun i ↦ chainCoord (y - chainMinimizer n (2 * k + 1)) i ^ 2
  -- The coordinates `k, …, 2k` of `y - x⋆` are those of `-x⋆`, namely `-(k + 1 - j)/(2k + 2)`.
  have htail : ∑ j ∈ range (k + 1), g (k + j) =
      ∑ j ∈ range (k + 1), ((j : ℝ) + 1) ^ 2 / (2 * k + 2) ^ 2 := by
    rw [← sum_range_reflect]
    refine sum_congr rfl fun j hj ↦ ?_
    have hj : j ≤ k := Nat.lt_succ_iff.1 (mem_range.1 hj)
    have hlt : k + (k - j) < 2 * k + 1 := by omega
    simp only [g, Nat.add_sub_cancel, chainCoord_sub, hy (k + (k - j)) (by omega),
      chainCoord_chainMinimizer hkn, hlt, ↓reduceIte]
    rw [Nat.cast_add, Nat.cast_sub hj]
    push_cast
    field_simp
    ring
  have hsum : ∑ j ∈ range (k + 1), g (k + j) ≤ ‖y - chainMinimizer n (2 * k + 1)‖ ^ 2 := by
    refine le_trans ?_ (sum_range_chainCoord_sq_le _ (k + (k + 1)))
    rw [sum_range_add g k (k + 1)]
    exact le_add_of_nonneg_left (sum_nonneg fun i _ ↦ sq_nonneg _)
  have hsq := sum_range_natCast_add_one_sq_mul_six (R := ℝ) (k + 1)
  rw [htail, ← sum_div] at hsum
  have hnorm := norm_chainMinimizer_sq_le n (2 * k + 1)
  have hpos : (0 : ℝ) < (2 * k + 2) ^ 2 := by positivity
  rw [div_le_iff₀ hpos] at hsum
  push_cast at hnorm hsq
  nlinarith [k.cast_nonneg (α := ℝ)]

/-- **The optimality gap on vectors of short support** (Nesterov, proof of Theorem 2.1.7). For
`2k + 1 ≤ n`, `0 ≤ L` and `y` supported in the first `k` coordinates, the chain quadratic of
level `2k + 1` exceeds its minimum by at least `L / (16 (k + 1))` at `y`. -/
theorem div_le_chainQuadratic_sub_chainQuadratic_chainMinimizer {k : ℕ} (hkn : 2 * k + 1 ≤ n)
    {L : ℝ} (hL : 0 ≤ L) {y : EuclideanSpace ℝ (Fin n)} (hy : ∀ j, k ≤ j → chainCoord y j = 0) :
    L / (16 * (k + 1)) ≤ chainQuadratic n (2 * k + 1) L y -
      chainQuadratic n (2 * k + 1) L (chainMinimizer n (2 * k + 1)) := by
  have h := le_chainQuadratic_of_chainCoord_eq_zero (2 * k + 1) hL hy
  rw [chainQuadratic_chainMinimizer hkn]
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  calc L / (16 * (k + 1)) = L / 8 * (-1 + 1 / (k + 1)) -
        L / 8 * (-1 + 1 / ((2 * k + 1 : ℕ) + 1)) := by
        push_cast
        field_simp
        ring
    _ ≤ _ := by gcongr

end Chain

end TauCeti
