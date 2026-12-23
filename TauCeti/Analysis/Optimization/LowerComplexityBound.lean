/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Optimization.ChainQuadratic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Analysis.Calculus.Gradient.Affine

/-!
# The lower complexity bound for smooth convex minimization

A first-order *span method* (`TauCeti.IsSpanFirstOrder`) moves only within the span of the
gradients it has seen. Nesterov's Theorem 2.1.7 says that no such method can beat the rate
`L R² / k²` on smooth convex functions in high enough dimension: for every `k` with
`2k + 1 ≤ n`, every starting point `x₀` and every distance `R ≥ 0`, there is a smooth convex
function `f` on `ℝⁿ` with `L`-Lipschitz gradient, minimized at a point `x⋆` at distance `R` from
`x₀`, such that every span method started at `x₀` has

* `f (x k) - f x⋆ ≥ 3 L R² / (32 (k + 1)²)`, and
* `‖x k - x⋆‖² ≥ R² / 8`.

The witness is the chain quadratic `chainQuadratic n (2k + 1) L`, moved to `x₀` and rescaled:
`f y = s² φ((y - x₀)/s)` for the `s > 0` that puts its minimizer at distance `R` from `x₀`. The
rescaling turns a span method for `f` from `x₀` into a span method for `φ` from `0`
(`TauCeti.IsSpanFirstOrder.smul_sub`), whose `k`-th iterate is then supported in the first `k`
coordinates (`TauCeti.chainCoord_eq_zero_of_isSpanFirstOrder`). On such vectors the chain
quadratic of level `2k + 1` exceeds its minimum by at least `L / (16 (k + 1))`
(`TauCeti.div_le_chainQuadratic_sub_chainQuadratic_chainMinimizer`) and is at squared distance
at least `1/8` of `‖x⋆‖²` from its minimizer
(`TauCeti.norm_chainMinimizer_sq_le_eight_mul_norm_sub_sq`). The rescaling multiplies the value
gaps and the squared distances by the same factor `s²`, and keeps convexity and the Lipschitz
constant of the gradient
(`LipschitzWith.gradient_sq_mul_comp_inv_smul_sub`).

The statement quantifies `∀ k, ∃ f`: the witness depends on `k`, and uses `2k + 1` coordinates.
The prescribed distance `R` keeps the statement from being met by a function minimized at `x₀`;
at `R = 0` both bounds are `0` and any function minimized at `x₀` is a witness. The hypothesis
`k ≥ 1` of the source is not needed.

## Main results

* `TauCeti.lowerBound_chainQuadratic_of_isSpanFirstOrder`: the bound for span methods started at
  `0` on the chain quadratic itself.
* `TauCeti.exists_lowerBound_smoothConvex`: Nesterov's lower bound for span methods on smooth
  convex functions.

## References

* Yu. Nesterov, *Lectures on Convex Optimization*, 2nd ed., Springer Optimization and Its
  Applications 137, Springer, 2018, Theorem 2.1.7, p. 71.
-/

public section

noncomputable section

open Set
open scoped Gradient NNReal ContDiff

namespace TauCeti

variable {n : ℕ}

/-- **The lower bound at the origin** (Nesterov, Theorem 2.1.7, for `x₀ = 0`). For `2k + 1 ≤ n`
and `0 ≤ L`, every span method started at `0` on the chain quadratic `φ` of level `2k + 1`, with
minimizer `x⋆ = chainMinimizer n (2k + 1)`, has `φ (x k) - φ x⋆ ≥ 3 L ‖x⋆‖² / (32 (k + 1)²)` and
`‖x k - x⋆‖² ≥ ‖x⋆‖² / 8`. -/
theorem lowerBound_chainQuadratic_of_isSpanFirstOrder {k : ℕ} (hkn : 2 * k + 1 ≤ n) {L : ℝ}
    (hL : 0 ≤ L) {x : ℕ → EuclideanSpace ℝ (Fin n)} (hx0 : x 0 = 0)
    (hx : IsSpanFirstOrder (chainQuadratic n (2 * k + 1) L) x) :
    3 * L * ‖chainMinimizer n (2 * k + 1)‖ ^ 2 / (32 * (k + 1) ^ 2) ≤
        chainQuadratic n (2 * k + 1) L (x k) -
          chainQuadratic n (2 * k + 1) L (chainMinimizer n (2 * k + 1)) ∧
      ‖chainMinimizer n (2 * k + 1)‖ ^ 2 / 8 ≤ ‖x k - chainMinimizer n (2 * k + 1)‖ ^ 2 := by
  -- By the span lemma, `x k` is supported in the first `k` coordinates.
  have hsupp : ∀ j, k ≤ j → chainCoord (x k) j = 0 :=
    fun j hj ↦ chainCoord_eq_zero_of_isSpanFirstOrder hx0 hx hj
  refine ⟨le_trans ?_
      (div_le_chainQuadratic_sub_chainQuadratic_chainMinimizer hkn hL hsupp),
    by linarith [norm_chainMinimizer_sq_le_eight_mul_norm_sub_sq hkn hsupp]⟩
  -- `‖x⋆‖² ≤ (2k + 2)/3` turns `L / (16 (k + 1))` into the bound.
  have hnorm := norm_chainMinimizer_sq_le n (2 * k + 1)
  push_cast at hnorm
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hnorm (by positivity : (0 : ℝ) ≤ 48 * L * (k + 1))]

/-- **The lower complexity bound for smooth convex functions** (Nesterov, Theorem 2.1.7). For
`2k + 1 ≤ n`, every `x₀` and every `R ≥ 0` there are a smooth convex `f` on `ℝⁿ` with
`L`-Lipschitz gradient and a minimizer `x⋆` with `‖x₀ - x⋆‖ = R` such that every span method
started at `x₀` has `f (x k) - f x⋆ ≥ 3 L R² / (32 (k + 1)²)` and `‖x k - x⋆‖² ≥ R² / 8`. -/
theorem exists_lowerBound_smoothConvex {k : ℕ} (hkn : 2 * k + 1 ≤ n) (L : ℝ≥0)
    (x₀ : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 ≤ R) :
    ∃ f : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ f ∧ ConvexOn ℝ univ f ∧
      LipschitzWith L (∇ f) ∧ ∃ xs, ‖x₀ - xs‖ = R ∧ (∀ y, f xs ≤ f y) ∧
        ∀ x : ℕ → EuclideanSpace ℝ (Fin n), x 0 = x₀ → IsSpanFirstOrder f x →
          3 * L * R ^ 2 / (32 * (k + 1) ^ 2) ≤ f (x k) - f xs ∧
            R ^ 2 / 8 ≤ ‖x k - xs‖ ^ 2 := by
  rcases hR.eq_or_lt with rfl | hR
  · -- For `R = 0` both bounds vanish, and `0` is a witness minimized at `x₀`.
    refine ⟨fun _ ↦ 0, contDiff_const, convexOn_const 0 convex_univ, ?_, x₀, by simp,
      fun _ ↦ le_rfl, fun x _ _ ↦ by simp⟩
    rw [gradient_fun_const']
    exact LipschitzWith.const' (X := EuclideanSpace ℝ (Fin n)) 0
  -- The witness is `y ↦ s² φ(s⁻¹ (y - x₀))`, with the scale `s` that puts the minimizer `x₀ + s z`
  -- at distance `R` from `x₀`; the minimizer `z` of `φ` is nonzero.
  set φ := chainQuadratic n (2 * k + 1) L
  set z := chainMinimizer n (2 * k + 1)
  have hz : 0 < ‖z‖ := (norm_nonneg z).lt_of_ne' (sq_pos_iff.1 (by
    rw [norm_chainMinimizer_sq hkn]
    positivity))
  set s := R / ‖z‖
  have hs : 0 < s := div_pos hR hz
  have hR2 : R ^ 2 = s ^ 2 * ‖z‖ ^ 2 := by
    rw [← div_mul_cancel₀ R hz.ne']
    ring
  refine ⟨fun y ↦ s ^ 2 * φ (s⁻¹ • (y - x₀)), ?_, ?_,
    (lipschitzWith_gradient_chainQuadratic n _ L).gradient_sq_mul_comp_inv_smul_sub s x₀,
    x₀ + s • z, ?_, fun y ↦ ?_, fun x hx0 hx ↦ ?_⟩
  · exact contDiff_const.mul
      ((contDiff_chainQuadratic n _ L).comp ((contDiff_id.sub contDiff_const).const_smul s⁻¹))
  · have h := ((convexOn_chainQuadratic n (2 * k + 1) L.coe_nonneg).comp_affineMap
      ((s⁻¹ • LinearMap.id : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).toAffineMap -
        AffineMap.const ℝ _ (s⁻¹ • x₀))).smul (sq_nonneg s)
    rw [preimage_univ] at h
    refine h.congr fun y _ ↦ ?_
    simp [φ, smul_sub]
  · rw [sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hs.le]
    exact div_mul_cancel₀ R hz.ne'
  · simp only [add_sub_cancel_left, inv_smul_smul₀ hs.ne']
    exact mul_le_mul_of_nonneg_left (isMinOn_univ_iff.1
      (isMinOn_chainQuadratic_chainMinimizer (by omega) hkn L.coe_nonneg) _) (sq_nonneg s)
  -- `k ↦ s⁻¹ (x k - x₀)` is a span method for `φ` started at `0`; both bounds scale by `s²`.
  obtain ⟨hgap, hdist⟩ :=
    lowerBound_chainQuadratic_of_isSpanFirstOrder hkn L.coe_nonneg (by simp [hx0]) hx.smul_sub
  have hxk : x k - (x₀ + s • z) = s • (s⁻¹ • (x k - x₀) - z) := by
    rw [smul_sub, smul_inv_smul₀ hs.ne', sub_sub]
  simp only [add_sub_cancel_left, inv_smul_smul₀ hs.ne', hxk, norm_smul,
    Real.norm_of_nonneg hs.le, hR2]
  constructor
  · calc 3 * L * (s ^ 2 * ‖z‖ ^ 2) / (32 * (k + 1) ^ 2) =
          s ^ 2 * (3 * L * ‖z‖ ^ 2 / (32 * (k + 1) ^ 2)) := by ring
      _ ≤ s ^ 2 * φ (s⁻¹ • (x k - x₀)) - s ^ 2 * φ z := by
          rw [← mul_sub]
          gcongr
  · nlinarith [sq_nonneg s]

end TauCeti
