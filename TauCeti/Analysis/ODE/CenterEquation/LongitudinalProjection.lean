/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import TauCeti.Analysis.InnerProductSpace.Projection.Deriv
public import TauCeti.Analysis.ODE.CenterEquation.TailWeight
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import TauCeti.Analysis.Asymptotics.Lemmas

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
  (`TauCeti.exists_eventually_forall_inv_norm_mul_norm_starProjectionSpanSingletonFDeriv_add_le`).

The statements take `v` and `v'` as arbitrary functions with these growth rates; no
differentiability is needed for the bounds themselves.

For the weight `σ = TauCeti.tailWeight v c a` of the whole line, constant `c` near `-∞`, the bound
`σ ‖Π_L'‖ ≤ K σ^{1/2}` holds everywhere for a `C¹` velocity that never vanishes, once also
`v' = O(v)` at `-∞` (`TauCeti.exists_forall_tailWeight_mul_norm_deriv_starProjection_le`).
-/

public section

noncomputable section

open Filter Asymptotics
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace TauCeti

/-- **The rate of the moving line under fold decay.** If `s⁻² = O(‖γ s‖)` and `γ' = O(s⁻³)` as
`s → ∞`, then the derivative of the projection onto `ℝ ∙ γ s` in the direction `γ' s` is
`O(s⁻¹)`. -/
theorem isBigO_starProjectionSpanSingletonFDeriv_inv {γ γ' : ℝ → E}
    (hγ : (fun s : ℝ ↦ (s ^ 2)⁻¹) =O[atTop] fun s ↦ ‖γ s‖)
    (hγ' : γ' =O[atTop] fun s : ℝ ↦ (s ^ 3)⁻¹) :
    (fun s ↦ starProjectionSpanSingletonFDeriv (γ s) (γ' s)) =O[atTop] fun s : ℝ ↦ s⁻¹ := by
  have hinv := hγ.inv_rev_pow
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
  have hinv := hγ.inv_rev_pow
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
  exact ((isBigO_abs_right.2 (isBigO_refl _ _)).congr_right
    fun s ↦ (Real.sqrt_sq_eq_abs s).symm).trans
      (hsq.sqrt (Eventually.of_forall fun _ ↦ inv_nonneg.2 (norm_nonneg _)))

/-- **The weighted longitudinal derivative, up to `σ Π ξ'`, is controlled by `σ^{1/2}`.** If
`‖γ s‖ ≍ s⁻²` and `γ' = O(s⁻³)` as `s → ∞`, there is a constant `C` such that eventually, for
all `ξ` and `ξ'`, the derivative `Π' ξ + Π ξ'` of the projection `Π ξ` onto `ℝ ∙ γ s`
(`HasDerivAt.starProjection_span_singleton_apply`), with weight `σ = ‖γ s‖⁻¹`, satisfies
`σ ‖Π' ξ + Π ξ'‖ ≤ σ ‖Π ξ'‖ + C σ^{1/2} ‖ξ‖`. -/
theorem exists_eventually_forall_inv_norm_mul_norm_starProjectionSpanSingletonFDeriv_add_le
    {γ γ' : ℝ → E}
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
  simp only [norm_smul, Real.norm_of_nonneg hσ, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hs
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

/-- **The longitudinal projection varies slowly for the tail weight.** Let `γ` be `C¹` and never
vanish, with `‖γ s‖ ≍ s⁻²` and `γ' = O(s⁻³)` as `s → ∞`, and `γ' = O(γ)` as `s → -∞`. Then the
projection `Π(s)` onto `ℝ ∙ γ s` satisfies `σ ‖Π'‖ ≤ K σ^{1/2}` on the whole line for the tail
weight `σ = TauCeti.tailWeight γ c a` and some constant `K`: at `+∞` this is
`TauCeti.isBigO_inv_norm_smul_starProjectionSpanSingletonFDeriv_sqrt`, at `-∞` the weight is
constant and `‖Π'‖ ≤ ‖γ'‖ / ‖γ‖` is bounded, and `σ^{1/2} ‖Π'‖` is continuous in between. -/
theorem exists_forall_tailWeight_mul_norm_deriv_starProjection_le {γ : ℝ → E} {c a : ℝ}
    (hγ : ContDiff ℝ 1 γ) (hne : ∀ s, γ s ≠ 0) (hc : 0 < c)
    (hfold : (fun s ↦ ‖γ s‖) =Θ[atTop] fun s : ℝ ↦ (s ^ 2)⁻¹)
    (hfold' : deriv γ =O[atTop] fun s : ℝ ↦ (s ^ 3)⁻¹) (hbot : deriv γ =O[atBot] γ) :
    ∃ K, ∀ s, tailWeight γ c a s * ‖deriv (fun s ↦ (ℝ ∙ γ s).starProjection) s‖ ≤
      K * √(tailWeight γ c a s) := by
  have hpos (s : ℝ) : 0 < tailWeight γ c a s := tailWeight_pos hc (fun s _ ↦ hne s) s
  have hderiv (s : ℝ) : deriv (fun s ↦ (ℝ ∙ γ s).starProjection) s =
      starProjectionSpanSingletonFDeriv (γ s) (deriv γ s) :=
    ((hγ.differentiable one_ne_zero s).hasDerivAt.starProjection_span_singleton (hne s)).deriv
  -- `σ^{1/2} ‖Π'‖` is continuous and bounded at both ends
  have hcont : Continuous fun s ↦
      √(tailWeight γ c a s) * ‖deriv (fun s ↦ (ℝ ∙ γ s).starProjection) s‖ :=
    (contDiff_tailWeight hγ fun s _ ↦ hne s).continuous.sqrt.mul
      ((hγ.starProjection_span_singleton hne).continuous_deriv le_rfl).norm
  have hbot' : (fun s ↦ √(tailWeight γ c a s) * ‖deriv (fun s ↦ (ℝ ∙ γ s).starProjection) s‖)
      =O[atBot] fun _ ↦ (1 : ℝ) := by
    obtain ⟨C, hC⟩ := hbot.bound
    refine IsBigO.of_bound (√c * C) ?_
    filter_upwards [hC, eventually_le_atBot a] with s hs hsa
    rw [norm_one, mul_one, Real.norm_of_nonneg (by positivity), tailWeight_of_le hsa, hderiv]
    calc √c * ‖starProjectionSpanSingletonFDeriv (γ s) (deriv γ s)‖
        ≤ √c * (‖deriv γ s‖ / ‖γ s‖) := by
          gcongr
          exact norm_starProjectionSpanSingletonFDeriv_apply_le _ _
      _ ≤ √c * C := by
          gcongr
          rw [div_le_iff₀ (norm_pos_iff.2 (hne s))]
          exact hs
  have htop' : (fun s ↦ √(tailWeight γ c a s) * ‖deriv (fun s ↦ (ℝ ∙ γ s).starProjection) s‖)
      =O[atTop] fun _ ↦ (1 : ℝ) := by
    obtain ⟨C, hC⟩ :=
      (isBigO_inv_norm_smul_starProjectionSpanSingletonFDeriv_sqrt hfold.2 hfold.1 hfold').bound
    refine IsBigO.of_bound C ?_
    filter_upwards [hC, eventually_ge_atTop (a + 1)] with s hs hsa
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
      Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hs
    rw [norm_one, mul_one, Real.norm_of_nonneg (by positivity), tailWeight_of_add_one_le hsa,
      hderiv]
    -- divide `σ ‖Π'‖ ≤ C σ^{1/2}` by `σ^{1/2} > 0`
    have hr : 0 < √‖γ s‖⁻¹ := Real.sqrt_pos.2 (inv_pos.2 (norm_pos_iff.2 (hne s)))
    refine le_of_mul_le_mul_left ?_ hr
    rw [← mul_assoc, Real.mul_self_sqrt (inv_nonneg.2 (norm_nonneg _)), mul_comm _ C]
    exact hs
  obtain ⟨K, hK⟩ :=
    isBounded_iff_forall_norm_le.1 (hcont.isBounded_range_iff_isBigO_atTop_atBot.2 ⟨htop', hbot'⟩)
  refine ⟨K, fun s ↦ ?_⟩
  have h := hK _ (Set.mem_range_self s)
  rw [Real.norm_of_nonneg (by positivity)] at h
  calc tailWeight γ c a s * ‖deriv (fun s ↦ (ℝ ∙ γ s).starProjection) s‖
      = √(tailWeight γ c a s) *
          (√(tailWeight γ c a s) * ‖deriv (fun s ↦ (ℝ ∙ γ s).starProjection) s‖) := by
        rw [← mul_assoc, Real.mul_self_sqrt (hpos s).le]
    _ ≤ √(tailWeight γ c a s) * K := by gcongr
    _ = K * √(tailWeight γ c a s) := mul_comm _ _

end TauCeti
