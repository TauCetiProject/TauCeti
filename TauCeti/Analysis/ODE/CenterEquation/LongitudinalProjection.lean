/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import TauCeti.Analysis.InnerProductSpace.Projection.Deriv

/-!
# The longitudinal projection at a degenerate end

Let `u` be a trajectory of a gradient-like flow on a Hilbert space `E` of loops (such as `L²_t`)
converging at `+∞` to a degenerate critical point whose linearization has a one-dimensional
kernel and a nonzero fold coefficient. Its velocity `v = u_s` decays only polynomially: the fold
estimates are `‖v(s)‖ ≍ s⁻²` and `‖v'(s)‖ = O(s⁻³)`. The tangent space along the tail splits
along `v` into the *longitudinal projection* `Π_L(s) = (ℝ ∙ v s).starProjection`,
`Π_L(s) ξ = ‖v(s)‖⁻² ⟪v(s), ξ⟫ v(s)`, and the transverse projection `1 - Π_L(s)`. The weighted
spaces of such an end use the weight `σ(s) = ‖v(s)‖⁻¹ ≍ s²` and measure, besides `σ^{1/2} ξ`, the
longitudinal derivative `σ ∇_s (Π_L ξ)`. By the product rule
(`HasDerivAt.starProjection_span_singleton_apply`) it is `σ Π_L' ξ + σ Π_L ∇_s ξ`, with
`Π_L' = TauCeti.starProjectionSpanSingletonFDeriv v v'`.

This file shows that, under the fold estimates, the term `σ Π_L' ξ` costs nothing beyond
`σ^{1/2} ξ`:

* the line turns at the rate `‖Π_L'(s)‖ = O(s⁻¹)`
  (`TauCeti.isBigO_starProjectionSpanSingletonFDeriv_inv`), using only the lower bound
  `s⁻² = O(‖v‖)` and `v' = O(s⁻³)`;
* hence `σ ‖Π_L'‖ = O(s)` (`TauCeti.isBigO_inv_norm_smul_starProjectionSpanSingletonFDeriv`);
* with the upper bound `‖v‖ = O(s⁻²)` as well, `s = O(σ^{1/2})`, so `σ ‖Π_L'‖ = O(σ^{1/2})`
  (`TauCeti.isBigO_inv_norm_smul_starProjectionSpanSingletonFDeriv_sqrt`), and eventually
  `σ ‖∇_s (Π_L ξ)‖ ≤ σ ‖Π_L ∇_s ξ‖ + C σ^{1/2} ‖ξ‖` uniformly in `ξ`
  (`TauCeti.exists_forall_inv_norm_mul_norm_starProjectionSpanSingletonFDeriv_add_le`).

The statements take `v` and `v'` as arbitrary functions with these growth rates; no
differentiability is needed for the bounds themselves.
-/

public section

noncomputable section

open Filter Asymptotics
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace TauCeti

omit [InnerProductSpace ℝ E] in
/-- The lower bound `s⁻² = O(‖γ s‖)` makes the weight `‖γ s‖⁻¹` grow at most like `s²`. -/
private theorem isBigO_inv_norm_sq_of_isBigO_norm {γ : ℝ → E}
    (hγ : (fun s : ℝ ↦ (s ^ 2)⁻¹) =O[atTop] fun s ↦ ‖γ s‖) :
    (fun s ↦ ‖γ s‖⁻¹) =O[atTop] fun s : ℝ ↦ s ^ 2 := by
  simpa using hγ.inv_rev (by
    filter_upwards [eventually_gt_atTop 0] with s hs h
    exact absurd h (inv_ne_zero (pow_ne_zero 2 hs.ne')))

/-- **The rate of the moving line under fold decay.** If `s⁻² = O(‖γ s‖)` and `γ' = O(s⁻³)` as
`s → ∞`, then the derivative of the projection onto `ℝ ∙ γ s` in the direction `γ' s` is
`O(s⁻¹)`. -/
theorem isBigO_starProjectionSpanSingletonFDeriv_inv {γ γ' : ℝ → E}
    (hγ : (fun s : ℝ ↦ (s ^ 2)⁻¹) =O[atTop] fun s ↦ ‖γ s‖)
    (hγ' : γ' =O[atTop] fun s : ℝ ↦ (s ^ 3)⁻¹) :
    (fun s ↦ starProjectionSpanSingletonFDeriv (γ s) (γ' s)) =O[atTop] fun s : ℝ ↦ s⁻¹ := by
  have hinv := isBigO_inv_norm_sq_of_isBigO_norm hγ
  have hprod : (fun s ↦ ‖γ' s‖ * ‖γ s‖⁻¹) =O[atTop] fun s : ℝ ↦ (s ^ 3)⁻¹ * s ^ 2 :=
    hγ'.norm_left.mul hinv
  have hrate : (fun s : ℝ ↦ (s ^ 3)⁻¹ * s ^ 2) =ᶠ[atTop] fun s ↦ s⁻¹ := by
    filter_upwards [eventually_gt_atTop 0] with s hs
    field_simp
  refine (IsBigO.of_bound 1 (Eventually.of_forall fun s ↦ ?_)).trans
    (hprod.trans_eventuallyEq hrate)
  rw [one_mul, Real.norm_eq_abs, abs_of_nonneg (by positivity), ← div_eq_mul_inv]
  exact norm_starProjectionSpanSingletonFDeriv_apply_le (γ s) (γ' s)

/-- **The weighted rate of the moving line.** If `s⁻² = O(‖γ s‖)` and `γ' = O(s⁻³)`, then with
the weight `σ = ‖γ‖⁻¹` the derivative of the projection onto `ℝ ∙ γ s` in the direction `γ' s`
satisfies `σ ‖Π'‖ = O(s)`. -/
theorem isBigO_inv_norm_smul_starProjectionSpanSingletonFDeriv {γ γ' : ℝ → E}
    (hγ : (fun s : ℝ ↦ (s ^ 2)⁻¹) =O[atTop] fun s ↦ ‖γ s‖)
    (hγ' : γ' =O[atTop] fun s : ℝ ↦ (s ^ 3)⁻¹) :
    (fun s ↦ ‖γ s‖⁻¹ • starProjectionSpanSingletonFDeriv (γ s) (γ' s)) =O[atTop]
      fun s : ℝ ↦ s := by
  have hinv := isBigO_inv_norm_sq_of_isBigO_norm hγ
  have hrate : (fun s : ℝ ↦ s ^ 2 * s⁻¹) =ᶠ[atTop] fun s ↦ s := by
    filter_upwards [eventually_gt_atTop 0] with s hs
    field_simp
  exact (hinv.smul (isBigO_starProjectionSpanSingletonFDeriv_inv hγ hγ')).trans_eventuallyEq
    hrate

/-- **The weighted rate of the moving line is controlled by the square root of the weight.** If
`‖γ s‖ ≍ s⁻²` and `γ' = O(s⁻³)` as `s → ∞`, then with the weight `σ = ‖γ‖⁻¹` the derivative of
the projection onto `ℝ ∙ γ s` in the direction `γ' s` satisfies `σ ‖Π'‖ = O(σ^{1/2})`. For the
longitudinal projection of a trajectory at a degenerate end, with `γ = u_s`, this bounds the
term `σ Π_L' ξ` of `σ ∇_s (Π_L ξ)` by `σ^{1/2} ξ`. -/
theorem isBigO_inv_norm_smul_starProjectionSpanSingletonFDeriv_sqrt {γ γ' : ℝ → E}
    (hγ : (fun s : ℝ ↦ (s ^ 2)⁻¹) =O[atTop] fun s ↦ ‖γ s‖)
    (hγ₂ : (fun s ↦ ‖γ s‖) =O[atTop] fun s : ℝ ↦ (s ^ 2)⁻¹)
    (hγ' : γ' =O[atTop] fun s : ℝ ↦ (s ^ 3)⁻¹) :
    (fun s ↦ ‖γ s‖⁻¹ • starProjectionSpanSingletonFDeriv (γ s) (γ' s)) =O[atTop]
      fun s ↦ √‖γ s‖⁻¹ := by
  refine (isBigO_inv_norm_smul_starProjectionSpanSingletonFDeriv hγ hγ').trans ?_
  have hsq : (fun s : ℝ ↦ s ^ 2) =O[atTop] fun s ↦ ‖γ s‖⁻¹ := by
    simpa using hγ₂.inv_rev hγ.eq_zero_imp
  obtain ⟨c, hc⟩ := hsq.bound
  refine IsBigO.of_bound √c ?_
  filter_upwards [hc, eventually_ge_atTop 0] with s hs hs0
  rw [Real.norm_eq_abs, abs_of_nonneg hs0, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  calc s = √(s * s) := (Real.sqrt_mul_self hs0).symm
    _ ≤ √(c * ‖γ s‖⁻¹) := Real.sqrt_le_sqrt (by
        simpa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg s), sq] using hs)
    _ = √c * √‖γ s‖⁻¹ := Real.sqrt_mul' _ (inv_nonneg.2 (norm_nonneg _))

/-- **The weighted longitudinal derivative, up to `σ Π ξ'`, is controlled by `σ^{1/2}`.** If
`‖γ s‖ ≍ s⁻²` and `γ' = O(s⁻³)` as `s → ∞`, there is a constant `C` such that eventually, for
all `ξ` and `ξ'`, the derivative `Π' ξ + Π ξ'` of the projection `Π ξ` onto `ℝ ∙ γ s`
(`HasDerivAt.starProjection_span_singleton_apply`), with weight `σ = ‖γ s‖⁻¹`, satisfies
`σ ‖Π' ξ + Π ξ'‖ ≤ σ ‖Π ξ'‖ + C σ^{1/2} ‖ξ‖`. -/
theorem exists_forall_inv_norm_mul_norm_starProjectionSpanSingletonFDeriv_add_le {γ γ' : ℝ → E}
    (hγ : (fun s : ℝ ↦ (s ^ 2)⁻¹) =O[atTop] fun s ↦ ‖γ s‖)
    (hγ₂ : (fun s ↦ ‖γ s‖) =O[atTop] fun s : ℝ ↦ (s ^ 2)⁻¹)
    (hγ' : γ' =O[atTop] fun s : ℝ ↦ (s ^ 3)⁻¹) :
    ∃ C, ∀ᶠ s in atTop, ∀ ξ ξ' : E,
      ‖γ s‖⁻¹ * ‖starProjectionSpanSingletonFDeriv (γ s) (γ' s) ξ +
          (ℝ ∙ γ s).starProjection ξ'‖ ≤
        ‖γ s‖⁻¹ * ‖(ℝ ∙ γ s).starProjection ξ'‖ + C * √‖γ s‖⁻¹ * ‖ξ‖ := by
  obtain ⟨C, hC⟩ :=
    (isBigO_inv_norm_smul_starProjectionSpanSingletonFDeriv_sqrt hγ hγ₂ hγ').bound
  refine ⟨C, ?_⟩
  filter_upwards [hC] with s hs ξ ξ'
  have hσ : 0 ≤ ‖γ s‖⁻¹ := inv_nonneg.2 (norm_nonneg _)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hσ, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)] at hs
  calc ‖γ s‖⁻¹ * ‖starProjectionSpanSingletonFDeriv (γ s) (γ' s) ξ +
          (ℝ ∙ γ s).starProjection ξ'‖
      ≤ ‖γ s‖⁻¹ * (‖starProjectionSpanSingletonFDeriv (γ s) (γ' s)‖ * ‖ξ‖ +
          ‖(ℝ ∙ γ s).starProjection ξ'‖) := by
        gcongr
        exact (norm_add_le _ _).trans (add_le_add_left (ContinuousLinearMap.le_opNorm _ _) _)
    _ = ‖γ s‖⁻¹ * ‖starProjectionSpanSingletonFDeriv (γ s) (γ' s)‖ * ‖ξ‖ +
          ‖γ s‖⁻¹ * ‖(ℝ ∙ γ s).starProjection ξ'‖ := by ring
    _ ≤ C * √‖γ s‖⁻¹ * ‖ξ‖ + ‖γ s‖⁻¹ * ‖(ℝ ∙ γ s).starProjection ξ'‖ := by gcongr
    _ = _ := add_comm _ _

end TauCeti
