/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Strong.Basic
public import TauCeti.Analysis.Normed.Lp.Shift
public import TauCeti.Analysis.Optimization.ChainQuadratic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.BumpFunction.Translates
import TauCeti.Analysis.Calculus.Gradient.Affine
import TauCeti.Analysis.Convex.Function.Uniform
import TauCeti.Analysis.Convex.Strong
import TauCeti.Analysis.Convex.StrictConvexSpace
import TauCeti.Analysis.Optimization.LeastSquares

/-!
# The lower complexity bound for strongly convex minimization on `ℓ²`

Nesterov's Theorem 2.1.13 says that no first-order *span method* (`TauCeti.IsSpanFirstOrder`)
can beat a linear rate on smooth strongly convex functions: for `0 < μ ≤ L`, every starting point
`x₀` of `ℓ²` and every distance `R ≥ 0`, there is one function `f`, `μ`-strongly convex with
`L`-Lipschitz gradient and minimized at a point `x⋆` at distance `R` from `x₀`, such that every
span method started at `x₀` has, for every `k`,

* `‖x k - x⋆‖² ≥ q ^ (2k) R²`, and
* `f (x k) - f x⋆ ≥ μ/2 q ^ (2k) R²`,

where `q = (√κ - 1)/(√κ + 1)` for the condition number `κ = L/μ`. Unlike the smooth convex bound,
a single function works for every `k`, which needs infinitely many coordinates.

The witness is Nesterov's chain function on `ℓ²` (`TauCeti.strongChainQuadratic μ L`),
`(L - μ)/8 (x₀² + ∑ (xᵢ - xᵢ₊₁)² - 2 x₀) + μ/2 ‖x‖²` with coordinates numbered from `0`, moved to
`x₀` and rescaled. With the unilateral right shift `T` of `ℓ²`, the quadratic part is
`‖x - T x‖²`, and the gradient is `(L - μ)/4 (2x - T x - S x - e₀) + μ x` for the left shift
`S`, the adjoint of `T`. This gradient is `L`-Lipschitz because `T` and `S` are contractions, and
its value at a vector supported in the first `m` coordinates is supported in the first `m + 1`.
The geometric vector with coordinates `q, q², q³, …` is a zero of the gradient, so it minimizes
the function, which exceeds its minimum by at least `μ/2 ‖y - x⋆‖²` at `y`. Its tail from
coordinate `k` on is `q ^ k` times its `k`-fold right shift, so every vector supported in the
first `k` coordinates is at squared distance at least `q ^ (2k) ‖x⋆‖²` from it.

## Main definitions

* `TauCeti.strongChainQuadratic μ L`: Nesterov's chain function on `ℓ²`.

## Main results

* `TauCeti.strongChainQuadratic_eq_tsum`: its coordinate formula.
* `TauCeti.gradient_strongChainQuadratic`: its gradient.
* `TauCeti.strongChainQuadratic_add`: its exact second-order expansion.
* `TauCeti.strongConvexOn_strongChainQuadratic`,
  `TauCeti.lipschitzWith_gradient_strongChainQuadratic`: for `μ ≤ L` it is `μ`-strongly convex,
  and for `0 ≤ μ ≤ L` its gradient is `L`-Lipschitz.
* `TauCeti.apply_eq_zero_of_isSpanFirstOrder_strongChainQuadratic`: the span lemma on `ℓ²`.
* `TauCeti.exists_lowerBound_strongChainQuadratic`: the bound for span methods started at `0` on the
  chain function itself.
* `TauCeti.exists_lowerBound_strongConvex`: Nesterov's lower bound for span methods on smooth
  strongly convex functions.

## References

* Yu. Nesterov, *Lectures on Convex Optimization*, 2nd ed., Springer Optimization and Its
  Applications 137, Springer, 2018, §2.1.4, pp. 77–79, Theorem 2.1.13, p. 79.
-/

public section

noncomputable section

open Set
open scoped Gradient NNReal ContDiff RealInnerProductSpace lp

namespace TauCeti

/-- Nesterov's chain function on `ℓ²` (§2.1.4), with coordinates numbered from `0`:
`(L - μ)/8 (x₀² + ∑ (xᵢ - xᵢ₊₁)² - 2 x₀) + μ/2 ‖x‖²`, written with the unilateral right shift as
`(L - μ)/8 (‖x - T x‖² - 2 x₀) + μ/2 ‖x‖²`. -/
def strongChainQuadratic (μ L : ℝ) (x : ℓ²(ℕ, ℝ)) : ℝ :=
  (L - μ) / 8 * (‖x - lp.rightShift ℝ ℝ 2 x‖ ^ 2 - 2 * x 0) + μ / 2 * ‖x‖ ^ 2

/-- Unfolding lemma for `TauCeti.strongChainQuadratic`. -/
theorem strongChainQuadratic_def (μ L : ℝ) (x : ℓ²(ℕ, ℝ)) :
    strongChainQuadratic μ L x =
      (L - μ) / 8 * (‖x - lp.rightShift ℝ ℝ 2 x‖ ^ 2 - 2 * x 0) + μ / 2 * ‖x‖ ^ 2 :=
  (rfl)

/-- **Nesterov's coordinate formula** for the chain function:
`(L - μ)/8 (x₀² + ∑ (xᵢ - xᵢ₊₁)² - 2 x₀) + μ/2 ‖x‖²`. -/
theorem strongChainQuadratic_eq_tsum (μ L : ℝ) (x : ℓ²(ℕ, ℝ)) :
    strongChainQuadratic μ L x =
      (L - μ) / 8 * (x 0 ^ 2 + ∑' i, (x i - x (i + 1)) ^ 2 - 2 * x 0) + μ / 2 * ‖x‖ ^ 2 := by
  set v := x - lp.rightShift ℝ ℝ 2 x
  have hs : Summable fun i ↦ v i ^ 2 := by
    simpa only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs] using
      lp.summable_inner (𝕜 := ℝ) v v
  have h : ‖v‖ ^ 2 = x 0 ^ 2 + ∑' i, (x i - x (i + 1)) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, lp.inner_eq_tsum]
    simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    rw [hs.tsum_eq_zero_add]
    simp only [v, FunLike.coe_sub, Pi.sub_apply, lp.rightShift_apply_zero, sub_zero,
      lp.rightShift_apply_succ]
    congr 1
    exact tsum_congr fun i ↦ by ring
  rw [strongChainQuadratic_def, h]

/-- The difference map `D = 1 - T` of the chain function. -/
private abbrev chainDiffL2 : ℓ²(ℕ, ℝ) →L[ℝ] ℓ²(ℕ, ℝ) :=
  ContinuousLinearMap.id ℝ _ - lp.rightShift ℝ ℝ 2

/-- The first basis vector `e₀` of `ℓ²`. -/
private abbrev basisZero : ℓ²(ℕ, ℝ) :=
  lp.single 2 0 1

private theorem inner_basisZero (x : ℓ²(ℕ, ℝ)) : ⟪basisZero, x⟫ = x 0 := by
  simp [basisZero, lp.inner_single_left]

private theorem norm_basisZero : ‖basisZero‖ = 1 := by
  simp [basisZero, lp.norm_single]

/-- **The least-squares form** `(L - μ)/4 · ½ ‖D x - e₀‖² - (L - μ)/8 + μ · ½ ‖x‖²` of the chain
function. -/
private theorem strongChainQuadratic_eq (μ L : ℝ) (x : ℓ²(ℕ, ℝ)) :
    strongChainQuadratic μ L x =
      (L - μ) / 4 * (‖chainDiffL2 x - basisZero‖ ^ 2 / 2) - (L - μ) / 8 +
        μ * (‖ContinuousLinearMap.id ℝ _ x - 0‖ ^ 2 / 2) := by
  have hD : chainDiffL2 x = x - lp.rightShift ℝ ℝ 2 x := by simp [chainDiffL2]
  have h : ⟪x - lp.rightShift ℝ ℝ 2 x, basisZero⟫ = x 0 := by
    rw [real_inner_comm, inner_basisZero]
    simp
  rw [strongChainQuadratic_def, hD, norm_sub_sq_real (x - _) basisZero, h, norm_basisZero]
  simp only [ContinuousLinearMap.id_apply, sub_zero]
  ring

/-- The gradient of the chain function at `x` is `(L - μ)/4 (2x - T x - S x - e₀) + μ x`. -/
theorem hasGradientAt_strongChainQuadratic (μ L : ℝ) (x : ℓ²(ℕ, ℝ)) :
    HasGradientAt (strongChainQuadratic μ L)
      (((L - μ) / 4) • ((2 : ℝ) • x - lp.rightShift ℝ ℝ 2 x - lp.leftShift ℝ ℝ 2 x -
        lp.single 2 0 1) + μ • x) x := by
  have h1 := (chainDiffL2.hasGradientAt_leastSquares basisZero x).hasFDerivAt
  have h2 := ((ContinuousLinearMap.id ℝ (ℓ²(ℕ, ℝ))).hasGradientAt_leastSquares 0 x).hasFDerivAt
  rw [hasGradientAt_iff_hasFDerivAt]
  refine ((((h1.const_mul ((L - μ) / 4)).sub_const ((L - μ) / 8)).add
    (h2.const_mul μ)).congr_of_eventuallyEq
      (.of_forall (strongChainQuadratic_eq μ L))).congr_fderiv ?_
  have hadj : ContinuousLinearMap.adjoint chainDiffL2 =
      ContinuousLinearMap.id ℝ _ - lp.leftShift ℝ ℝ 2 := by
    rw [map_sub, ContinuousLinearMap.adjoint_id, lp.adjoint_rightShift]
  have hv : ContinuousLinearMap.adjoint chainDiffL2 (chainDiffL2 x - basisZero) =
      (2 : ℝ) • x - lp.rightShift ℝ ℝ 2 x - lp.leftShift ℝ ℝ 2 x - lp.single 2 0 1 := by
    rw [hadj]
    simp only [chainDiffL2, basisZero, sub_apply, ContinuousLinearMap.id_apply, map_sub,
      lp.leftShift_rightShift, lp.leftShift_single_zero]
    module
  ext v
  rw [hv]
  simp

/-- The gradient of the chain function, `(L - μ)/4 (2x - T x - S x - e₀) + μ x`. -/
theorem gradient_strongChainQuadratic (μ L : ℝ) (x : ℓ²(ℕ, ℝ)) :
    ∇ (strongChainQuadratic μ L) x =
      ((L - μ) / 4) • ((2 : ℝ) • x - lp.rightShift ℝ ℝ 2 x - lp.leftShift ℝ ℝ 2 x -
        lp.single 2 0 1) + μ • x :=
  (hasGradientAt_strongChainQuadratic μ L x).gradient

/-- The chain function is smooth. -/
theorem contDiff_strongChainQuadratic (μ L : ℝ) : ContDiff ℝ ∞ (strongChainQuadratic μ L) := by
  rw [funext (strongChainQuadratic_eq μ L)]
  exact ((contDiff_const.mul (((contDiff_norm_sq ℝ).comp
    (chainDiffL2.contDiff.sub contDiff_const)).div_const _)).sub contDiff_const).add
      (contDiff_const.mul (((contDiff_norm_sq ℝ).comp
        ((ContinuousLinearMap.id ℝ _).contDiff.sub contDiff_const)).div_const _))

/-- **The second-order expansion** of the chain function:
`f (x + h) = f x + ⟪∇f x, h⟫ + (L - μ)/8 ‖h - T h‖² + μ/2 ‖h‖²`. -/
theorem strongChainQuadratic_add (μ L : ℝ) (x h : ℓ²(ℕ, ℝ)) :
    strongChainQuadratic μ L (x + h) = strongChainQuadratic μ L x +
      ⟪∇ (strongChainQuadratic μ L) x, h⟫ +
        (L - μ) / 8 * ‖h - lp.rightShift ℝ ℝ 2 h‖ ^ 2 + μ / 2 * ‖h‖ ^ 2 := by
  have e1 : x + h - lp.rightShift ℝ ℝ 2 (x + h) =
      (x - lp.rightShift ℝ ℝ 2 x) + (h - lp.rightShift ℝ ℝ 2 h) := by
    rw [map_add]
    abel
  have e2 : ⟪x - lp.rightShift ℝ ℝ 2 x, h - lp.rightShift ℝ ℝ 2 h⟫ =
      2 * ⟪x, h⟫ - ⟪lp.rightShift ℝ ℝ 2 x, h⟫ - ⟪lp.leftShift ℝ ℝ 2 x, h⟫ := by
    have hT : ⟪lp.rightShift ℝ ℝ 2 x, lp.rightShift ℝ ℝ 2 h⟫ = ⟪x, h⟫ := by
      simpa only [lp.rightShiftₗᵢ_apply] using (lp.rightShiftₗᵢ ℝ ℝ 2).inner_map_map x h
    rw [inner_sub_left, inner_sub_right, inner_sub_right, hT, lp.inner_leftShift_left]
    ring
  rw [gradient_strongChainQuadratic, strongChainQuadratic_def, strongChainQuadratic_def, e1,
    norm_add_sq_real, norm_add_sq_real, e2]
  simp [inner_add_left, inner_smul_left, inner_sub_left, lp.inner_single_left]
  ring

/-- For `μ ≤ L` the chain function is `μ`-strongly convex. -/
theorem strongConvexOn_strongChainQuadratic {μ L : ℝ} (hμL : μ ≤ L) :
    StrongConvexOn univ μ (strongChainQuadratic μ L) := by
  rw [strongConvexOn_iff_convex]
  have h := (convexOn_mul_norm_sq_add convex_univ (by linarith : 0 ≤ (L - μ) / 4)
    (-((L - μ) / 8))).comp_affineMap
      ((chainDiffL2 : ℓ²(ℕ, ℝ) →ₗ[ℝ] ℓ²(ℕ, ℝ)).toAffineMap - AffineMap.const ℝ _ basisZero)
  rw [preimage_univ] at h
  refine h.congr fun y _ ↦ ?_
  simp only [Function.comp_apply, FunLike.coe_sub, Pi.sub_apply, LinearMap.coe_toAffineMap,
    ContinuousLinearMap.coe_coe, AffineMap.const_apply, strongChainQuadratic_eq,
    ContinuousLinearMap.id_apply, sub_zero]
  ring

/-- For `0 ≤ μ ≤ L` the gradient of the chain function is `L`-Lipschitz: the shifts are
contractions. -/
theorem lipschitzWith_gradient_strongChainQuadratic {μ : ℝ} {L : ℝ≥0} (hμ : 0 ≤ μ)
    (hμL : μ ≤ L) : LipschitzWith L (∇ (strongChainQuadratic μ L)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have hsub : ∇ (strongChainQuadratic μ L) x - ∇ (strongChainQuadratic μ L) y =
      ((L - μ) / 4) • ((2 : ℝ) • (x - y) - lp.rightShift ℝ ℝ 2 (x - y) -
        lp.leftShift ℝ ℝ 2 (x - y)) + μ • (x - y) := by
    rw [gradient_strongChainQuadratic, gradient_strongChainQuadratic, map_sub, map_sub]
    module
  rw [dist_eq_norm, dist_eq_norm, hsub]
  have hT := lp.norm_rightShift_apply ℝ ℝ 2 (x - y)
  have hS := lp.norm_leftShift_apply_le ℝ ℝ 2 (x - y)
  have hA : ‖(2 : ℝ) • (x - y) - lp.rightShift ℝ ℝ 2 (x - y) - lp.leftShift ℝ ℝ 2 (x - y)‖ ≤
      4 * ‖x - y‖ := by
    refine (norm_sub_le _ _).trans ((add_le_add_left (norm_sub_le _ _) _).trans ?_)
    rw [norm_smul, Real.norm_two, hT]
    linarith
  calc _ ≤ (L - μ) / 4 * ‖(2 : ℝ) • (x - y) - lp.rightShift ℝ ℝ 2 (x - y) -
          lp.leftShift ℝ ℝ 2 (x - y)‖ + μ * ‖x - y‖ := by
        refine (norm_add_le _ _).trans_eq ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
          Real.norm_of_nonneg hμ]
    _ ≤ (L - μ) / 4 * (4 * ‖x - y‖) + μ * ‖x - y‖ := by
        gcongr
    _ = L * ‖x - y‖ := by ring

/-- The kernel of the `m`-th power of the left shift consists of the vectors that vanish from
coordinate `m` on. -/
private theorem mem_iterateKer_leftShift {m : ℕ} {y : ℓ²(ℕ, ℝ)} :
    y ∈ LinearMap.iterateKer (lp.leftShift ℝ ℝ 2).toLinearMap m ↔ ∀ j, m ≤ j → y j = 0 := by
  rw [LinearMap.iterateKer_coe, LinearMap.mem_ker, ← ContinuousLinearMap.toLinearMap_pow,
    ContinuousLinearMap.coe_coe]
  refine ⟨fun h j hj ↦ ?_, fun h ↦ lp.ext <| funext fun n ↦ ?_⟩
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hj
    rw [← lp.leftShift_pow_apply ℝ ℝ 2, h, FunLike.coe_zero, Pi.zero_apply]
  · rw [lp.leftShift_pow_apply, h (n + m) (Nat.le_add_left m n), FunLike.coe_zero, Pi.zero_apply]

/-- The gradient of the chain function at a vector supported in the first `m` coordinates is
supported in the first `m + 1` coordinates. -/
private theorem gradient_strongChainQuadratic_mem_iterateKer (μ L : ℝ) {m : ℕ}
    {y : ℓ²(ℕ, ℝ)} (hy : y ∈ LinearMap.iterateKer (lp.leftShift ℝ ℝ 2).toLinearMap m) :
    ∇ (strongChainQuadratic μ L) y ∈
      LinearMap.iterateKer (lp.leftShift ℝ ℝ 2).toLinearMap (m + 1) := by
  rw [mem_iterateKer_leftShift] at hy ⊢
  intro j hj
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  simp [gradient_strongChainQuadratic, lp.single_apply, hy n (by omega), hy (n + 1) (by omega),
    hy (n + 1 + 1) (by omega)]

/-- **The span lemma on `ℓ²`**: a span method started at `0` on the chain function has `x k`
supported in the first `k` coordinates. -/
theorem apply_eq_zero_of_isSpanFirstOrder_strongChainQuadratic {μ L : ℝ}
    {x : ℕ → ℓ²(ℕ, ℝ)} (hx0 : x 0 = 0) (hx : IsSpanFirstOrder (strongChainQuadratic μ L) x)
    {k j : ℕ} (hkj : k ≤ j) : x k j = 0 :=
  mem_iterateKer_leftShift.1 (hx.mem_of_gradient_mem (LinearMap.iterateKer _).monotone
    (hx0 ▸ zero_mem _) (fun _ _ ↦ gradient_strongChainQuadratic_mem_iterateKer μ L) k) j hkj

/-- The ratio `q = (√(L/μ) - 1)/(√(L/μ) + 1)` lies in `[0, 1)` and satisfies
`(L - μ) (1 - q)² = 4 μ q`, the equation that makes `(q, q², q³, …)` a zero of the gradient. -/
private theorem strongChainRatio_spec {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) :
    0 ≤ (√(L / μ) - 1) / (√(L / μ) + 1) ∧ (√(L / μ) - 1) / (√(L / μ) + 1) < 1 ∧
      (L - μ) * (1 - (√(L / μ) - 1) / (√(L / μ) + 1)) ^ 2 =
        4 * μ * ((√(L / μ) - 1) / (√(L / μ) + 1)) := by
  have hs1 : 1 ≤ √(L / μ) := Real.one_le_sqrt.2 ((one_le_div hμ).2 hμL)
  have hs2 : √(L / μ) ^ 2 = L / μ := Real.sq_sqrt (div_nonneg (hμ.le.trans hμL) hμ.le)
  generalize √(L / μ) = s at *
  have hpos : 0 < s + 1 := by linarith
  refine ⟨div_nonneg (by linarith) hpos.le, (div_lt_one hpos).2 (by linarith), ?_⟩
  obtain rfl : L = μ * s ^ 2 := by
    rw [hs2]
    field_simp
  field_simp
  ring

/-- If `x⋆ - q ^ k • Tᵏ x⋆` vanishes from coordinate `k` on, then every vector `y` that vanishes
from coordinate `k` on is at squared distance at least `q ^ (2k) ‖x⋆‖²` from `x⋆`. -/
private theorem pow_mul_norm_sq_le_norm_sub_sq {q : ℝ} {k : ℕ} {z y : ℓ²(ℕ, ℝ)}
    (hz : z - q ^ k • (lp.rightShift ℝ ℝ 2 ^ k) z ∈
      LinearMap.iterateKer (lp.leftShift ℝ ℝ 2).toLinearMap k)
    (hy : y ∈ LinearMap.iterateKer (lp.leftShift ℝ ℝ 2).toLinearMap k) :
    q ^ (2 * k) * ‖z‖ ^ 2 ≤ ‖y - z‖ ^ 2 := by
  set u := q ^ k • (lp.rightShift ℝ ℝ 2 ^ k) z
  have hu : ‖u‖ ^ 2 = q ^ (2 * k) * ‖z‖ ^ 2 := by
    rw [norm_smul, lp.norm_rightShift_pow_apply, mul_pow, Real.norm_eq_abs, sq_abs, pow_mul']
  -- `w = y - (z - u)` vanishes from coordinate `k` on, and `u` before it, so they are orthogonal.
  have hw : y - (z - u) ∈ LinearMap.iterateKer (lp.leftShift ℝ ℝ 2).toLinearMap k :=
    sub_mem hy hz
  have horth : ⟪y - (z - u), u⟫ = 0 := by
    rw [lp.inner_eq_tsum]
    refine (tsum_congr fun j ↦ ?_).trans tsum_zero
    rcases lt_or_ge j k with hj | hj
    · simp [u, lp.rightShift_pow_apply_of_lt ℝ ℝ 2 hj]
    · simp [mem_iterateKer_leftShift.1 hw j hj]
  have hyz : y - z = (y - (z - u)) - u := by abel
  rw [hyz, norm_sub_sq_real, horth, hu]
  linarith [sq_nonneg ‖y - (z - u)‖]

/-- **The lower bound at the origin** (Nesterov, proof of Theorem 2.1.13). For `0 < μ ≤ L` and
`q = (√(L/μ) - 1)/(√(L/μ) + 1)`, the vector `x⋆ = (q, q², q³, …)` of `ℓ²` minimizes the chain
function `f`, with `f y - f x⋆ ≥ μ/2 ‖y - x⋆‖²` for every `y`, and every span method started at
`0` has `‖x k - x⋆‖² ≥ q ^ (2k) ‖x⋆‖²` for every `k`. -/
theorem exists_lowerBound_strongChainQuadratic {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) :
    ∃ xs : ℓ²(ℕ, ℝ), (∀ i, xs i = ((√(L / μ) - 1) / (√(L / μ) + 1)) ^ (i + 1)) ∧
      (∀ y, μ / 2 * ‖y - xs‖ ^ 2 ≤ strongChainQuadratic μ L y - strongChainQuadratic μ L xs) ∧
      ∀ x : ℕ → ℓ²(ℕ, ℝ), x 0 = 0 → IsSpanFirstOrder (strongChainQuadratic μ L) x → ∀ k,
        ((√(L / μ) - 1) / (√(L / μ) + 1)) ^ (2 * k) * ‖xs‖ ^ 2 ≤ ‖x k - xs‖ ^ 2 := by
  set q := (√(L / μ) - 1) / (√(L / μ) + 1)
  obtain ⟨hq0, hq1, hq⟩ := strongChainRatio_spec hμ hμL
  let xs : ℓ²(ℕ, ℝ) := q • ⟨fun i ↦ q ^ i,
    (memℓp_pow_iff two_ne_zero).2 (.inl (by rwa [Real.norm_of_nonneg hq0]))⟩
  have hxs (i : ℕ) : xs i = q ^ (i + 1) := by simp [xs, pow_succ']
  -- `x⋆` is a zero of the gradient.
  have hgrad : ∇ (strongChainQuadratic μ L) xs = 0 := by
    ext (_ | n)
    · simp [gradient_strongChainQuadratic, lp.single_apply, hxs]
      linear_combination (-1 / 4 : ℝ) * hq
    · simp [gradient_strongChainQuadratic, lp.single_apply, hxs]
      linear_combination (-q ^ (n + 1) / 4 : ℝ) * hq
  refine ⟨xs, hxs, fun y ↦ ?_, fun x hx0 hx k ↦ ?_⟩
  · -- The first-order condition at `x⋆`, where the gradient vanishes.
    have hd := hasGradientAt_strongChainQuadratic μ L xs
    rw [← gradient_strongChainQuadratic, hgrad, hasGradientAt_iff_hasFDerivAt, map_zero] at hd
    have h := (strongConvexOn_strongChainQuadratic hμL).add_add_le_of_hasFDerivWithinAt
      (mem_univ xs) (mem_univ y) hd.hasFDerivWithinAt
    rw [FunLike.coe_zero, Pi.zero_apply, add_zero] at h
    linarith
  · -- The tail of `x⋆` from coordinate `k` on is `q ^ k • Tᵏ x⋆`.
    refine pow_mul_norm_sq_le_norm_sub_sq (mem_iterateKer_leftShift.2 fun j hj ↦ ?_)
      (mem_iterateKer_leftShift.2 fun j hj ↦
        apply_eq_zero_of_isSpanFirstOrder_strongChainQuadratic hx0 hx hj)
    obtain ⟨n, rfl⟩ : ∃ n, j = n + k := ⟨j - k, by omega⟩
    simp only [FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      lp.rightShift_pow_apply_add, hxs]
    ring

/-- **The witness at every distance.** For `0 < μ ≤ L`, `x₀ ∈ ℓ²` and `R ≥ 0`, some rescaled and
translated chain function `g y = s² f (s⁻¹ • (y - c))`, `s > 0`, is minimized at a point `x⋆` at
distance `R` from `x₀`, and every span method for `g` started at `x₀` has
`‖x k - x⋆‖² ≥ q ^ (2k) R²`. -/
private theorem exists_rescale_lowerBound_strongChainQuadratic {μ L : ℝ} (hμ : 0 < μ)
    (hμL : μ ≤ L) (x₀ : ℓ²(ℕ, ℝ)) {R : ℝ} (hR : 0 ≤ R) :
    ∃ s : ℝ, 0 < s ∧ ∃ c xs : ℓ²(ℕ, ℝ), ‖x₀ - xs‖ = R ∧
      (∀ y, s ^ 2 * strongChainQuadratic μ L (s⁻¹ • (xs - c)) ≤
        s ^ 2 * strongChainQuadratic μ L (s⁻¹ • (y - c))) ∧
      ∀ x : ℕ → ℓ²(ℕ, ℝ), x 0 = x₀ →
        IsSpanFirstOrder (fun y ↦ s ^ 2 * strongChainQuadratic μ L (s⁻¹ • (y - c))) x → ∀ k,
          ((√(L / μ) - 1) / (√(L / μ) + 1)) ^ (2 * k) * R ^ 2 ≤ ‖x k - xs‖ ^ 2 := by
  set q := (√(L / μ) - 1) / (√(L / μ) + 1)
  obtain ⟨z, hz, hgrow, hspan⟩ := exists_lowerBound_strongChainQuadratic hμ hμL
  -- `x⋆` minimizes the chain function, so `c + s • x⋆` minimizes its rescaling.
  have hmin {s : ℝ} (hs : s ≠ 0) (c y : ℓ²(ℕ, ℝ)) :
      s ^ 2 * strongChainQuadratic μ L (s⁻¹ • (c + s • z - c)) ≤
        s ^ 2 * strongChainQuadratic μ L (s⁻¹ • (y - c)) := by
    rw [add_sub_cancel_left, inv_smul_smul₀ hs]
    exact mul_le_mul_of_nonneg_left
      (sub_nonneg.1 ((by positivity : 0 ≤ μ / 2 * ‖s⁻¹ • (y - c) - z‖ ^ 2).trans (hgrow _)))
      (sq_nonneg s)
  by_cases hcase : q = 0 ∨ R = 0
  · -- If `q = 0` or `R = 0`, only `k = 0` has a nonzero bound, and the unscaled chain function
    -- moved to `x₀ + R • e₀` works.
    set e : ℓ²(ℕ, ℝ) := lp.single 2 0 1
    have hdist : ‖x₀ - (x₀ + R • e)‖ = R := by
      rw [sub_add_cancel_left, norm_neg, norm_smul, lp.norm_single (by norm_num), norm_one,
        Real.norm_of_nonneg hR, mul_one]
    have hg := hmin one_ne_zero (x₀ + R • e - z)
    rw [one_smul, sub_add_cancel] at hg
    refine ⟨1, one_pos, x₀ + R • e - z, x₀ + R • e, hdist, hg, fun x hx0 _ k ↦ ?_⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [hx0, hdist, mul_zero, pow_zero, one_mul]
    · have h0 : q ^ (2 * k) * R ^ 2 = 0 := by
        rcases hcase with h | h <;> simp [h, hk.ne']
      rw [h0]
      positivity
  -- Otherwise `x⋆ = (q, q², …)` is nonzero, and the chain function is rescaled by the `s > 0`
  -- that puts its minimizer `x₀ + s • x⋆` at distance `R` from `x₀`.
  obtain ⟨hq, hR0⟩ := not_or.1 hcase
  have h0 : z 0 = q := (hz 0).trans (by rw [zero_add, pow_one])
  have hz0 : 0 < ‖z‖ := norm_pos_iff.2 fun h ↦ hq (by simpa [h] using h0.symm)
  set s := R / ‖z‖
  have hs : 0 < s := div_pos (hR.lt_of_ne' hR0) hz0
  refine ⟨s, hs, x₀, x₀ + s • z, ?_, hmin hs.ne' x₀,
    fun x hx0 hx k ↦ ?_⟩
  · rw [sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hs.le]
    exact div_mul_cancel₀ R hz0.ne'
  -- `k ↦ s⁻¹ • (x k - x₀)` is a span method for the chain function started at `0`, and
  -- distances scale by `s`.
  have hd := hspan _ (by simp [hx0]) hx.smul_sub k
  have hxk : x k - (x₀ + s • z) = s • (s⁻¹ • (x k - x₀) - z) := by
    rw [smul_sub, smul_inv_smul₀ hs.ne', sub_sub]
  have hR2 : R ^ 2 = s ^ 2 * ‖z‖ ^ 2 := by
    rw [← div_mul_cancel₀ R hz0.ne']
    ring
  rw [hxk, norm_smul, Real.norm_of_nonneg hs.le, mul_pow, hR2]
  nlinarith [sq_nonneg s]

/-- **The lower complexity bound for smooth strongly convex functions** (Nesterov,
Theorem 2.1.13). For `0 < μ ≤ L`, every `x₀ ∈ ℓ²` and every `R ≥ 0` there are a smooth
`μ`-strongly convex `f` on `ℓ²` with `L`-Lipschitz gradient and a minimizer `x⋆` with
`‖x₀ - x⋆‖ = R` such that every span method started at `x₀` has, for every `k` and
`q = (√(L/μ) - 1)/(√(L/μ) + 1)`, `‖x k - x⋆‖² ≥ q ^ (2k) R²` and
`f (x k) - f x⋆ ≥ μ/2 q ^ (2k) R²`. -/
theorem exists_lowerBound_strongConvex {μ : ℝ} {L : ℝ≥0} (hμ : 0 < μ) (hμL : μ ≤ L)
    (x₀ : ℓ²(ℕ, ℝ)) {R : ℝ} (hR : 0 ≤ R) :
    ∃ f : ℓ²(ℕ, ℝ) → ℝ, ContDiff ℝ ∞ f ∧ StrongConvexOn univ μ f ∧
      LipschitzWith L (∇ f) ∧ ∃ xs, ‖x₀ - xs‖ = R ∧ (∀ y, f xs ≤ f y) ∧
        ∀ x : ℕ → ℓ²(ℕ, ℝ), x 0 = x₀ → IsSpanFirstOrder f x → ∀ k : ℕ,
          ((√(L / μ) - 1) / (√(L / μ) + 1)) ^ (2 * k) * R ^ 2 ≤ ‖x k - xs‖ ^ 2 ∧
            μ / 2 * ((√(L / μ) - 1) / (√(L / μ) + 1)) ^ (2 * k) * R ^ 2 ≤ f (x k) - f xs := by
  obtain ⟨s, hs, c, xs, hdist, hmin, hd⟩ :=
    exists_rescale_lowerBound_strongChainQuadratic hμ hμL x₀ hR
  have hsc : StrongConvexOn univ μ fun y ↦ s ^ 2 * strongChainQuadratic μ L (s⁻¹ • (y - c)) :=
    (strongConvexOn_strongChainQuadratic hμL).sq_mul_comp_inv_smul_sub hs.ne' c
  refine ⟨_, contDiff_const.mul ((contDiff_strongChainQuadratic μ L).comp_inv_smul_sub s c), hsc,
    (lipschitzWith_gradient_strongChainQuadratic hμ.le hμL).gradient_sq_mul_comp_inv_smul_sub s c,
    xs, hdist, hmin, fun x hx0 hx k ↦ ⟨hd x hx0 hx k, ?_⟩⟩
  -- The quadratic growth around the minimizer `x⋆` turns the distance bound into the value bound.
  have hgrow := hsc.mul_norm_sub_sq_le_sub_of_isMinOn (mem_univ xs) (isMinOn_univ_iff.2 hmin)
    (mem_univ (x k))
  rw [norm_sub_rev] at hgrow
  nlinarith [mul_le_mul_of_nonneg_left (hd x hx0 hx k) (by positivity : 0 ≤ μ / 2)]

end TauCeti
