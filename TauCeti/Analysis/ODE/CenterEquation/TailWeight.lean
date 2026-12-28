/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.Asymptotics.Lemmas
import TauCeti.Analysis.Calculus.Deriv.LogGrowth
import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.MeasureTheory.Integral.Asymptotics

/-!
# The weight of a degenerate tail

Let `u` be a trajectory of a gradient-like flow on a Hilbert space `E` of loops (such as `L²_t`),
running from a nondegenerate critical point at `-∞` to a degenerate one at `+∞`, whose
linearization has a one-dimensional kernel and a nonzero fold coefficient. Its velocity
`γ = u_s` decays exponentially at `-∞` but only polynomially at `+∞`: the fold estimates are
`‖γ(s)‖ ≍ s⁻²` and `‖γ'(s)‖ = O(s⁻³)`, as for the model `β(s) = (κ s)⁻¹` of the scalar center
equation (`TauCeti.IsCenterEquationSolution.isTheta_deriv`,
`TauCeti.IsCenterEquationSolution.isTheta_comp_mul`). The weighted Sobolev spaces of such an
end measure a section `ξ` through `σ^{1/2} ξ` and the longitudinal derivative `σ ∇_s (Π_L ξ)`,
for a weight `σ` equal to `‖u_s‖⁻¹` on the degenerate tail.

This file constructs that weight and proves its basic estimates. The **tail weight**
`TauCeti.tailWeight γ c a` interpolates smoothly, by `Real.smoothTransition`, between a constant
`c` on `(-∞, a]` (`TauCeti.tailWeight_of_le`), the nondegenerate end, and `‖γ‖⁻¹` on
`[a + 1, ∞)` (`TauCeti.tailWeight_of_add_one_le`), the degenerate tail.

* For `c > 0`, and `γ` nonvanishing on `(a, ∞)`, it is positive (`TauCeti.tailWeight_pos`).
* It is as smooth as `γ` when `γ` does not vanish on `[a, ∞)` (`TauCeti.contDiff_tailWeight`);
  in particular it is continuous (`TauCeti.continuous_tailWeight`) and, for a `C¹` velocity,
  locally Lipschitz (`TauCeti.locallyLipschitz_tailWeight`). On a tail `(b, ∞)` with
  `a + 1 ≤ b` it is continuous wherever `γ` is continuous and nonzero there
  (`TauCeti.continuousOn_tailWeight`).
* Under the fold estimate `‖γ‖ ≍ s⁻²` it grows like `s²` (`TauCeti.isTheta_tailWeight`), so
  `σ ≍ (1 + s)²` at `+∞`, and its square root grows like `s` (`TauCeti.isTheta_sqrt_tailWeight`);
  the lower bound `s⁻² = O(‖γ‖)` alone gives `σ = O(s²)` and `σ^{1/2} = O(s)`
  (`TauCeti.isBigO_tailWeight`, `TauCeti.isBigO_sqrt_tailWeight`), and the upper bound
  `‖γ‖ = O(s⁻²)` alone gives `s² = O(σ)` and `s = O(σ^{1/2})` (`TauCeti.sq_isBigO_tailWeight`,
  `TauCeti.id_isBigO_sqrt_tailWeight`). Off the two ends the weight is described by
  `TauCeti.tailWeight_def`.
* Its derivative on the tail is `-⟪γ, γ'⟫ / ‖γ‖³` (`TauCeti.eventually_hasDerivAt_tailWeight`),
  which is `O(s)` when moreover `γ' = O(s⁻³)` (`TauCeti.isBigO_inner_div_norm_pow_three`,
  `TauCeti.isBigO_deriv_tailWeight`). The derivative of `σ^{1/2}`
  (`TauCeti.eventually_hasDerivAt_sqrt_tailWeight`) is therefore bounded
  (`TauCeti.isBigO_deriv_sqrt_tailWeight`). These `isBigO` bounds are only asymptotic, so they
  say nothing about `σ` on a finite interval. Pointwise, `|(‖γ‖^{-1/2})'|` is at most
  `(‖γ'‖ / ‖γ‖) ‖γ‖^{-1/2}` (`TauCeti.abs_deriv_sqrt_inv_norm_le`), so eventually
  `|(σ^{1/2})'| ≤ (‖γ'‖ / ‖γ‖) σ^{1/2}` (`TauCeti.eventually_abs_deriv_sqrt_tailWeight_le`), and
  the lower bound
  `s⁻² = O(‖γ‖)` with `γ' = O(s⁻³)` makes `‖γ'‖ / ‖γ‖` of order `s⁻¹`, hence bounded, at `+∞`
  (`TauCeti.isBigO_norm_div_norm_inv`, `TauCeti.isBigO_norm_mul_inv_norm_one`); on a far tail the
  fold estimates give the pointwise bounds `k ≤ s ‖γ‖^{1/2} ≤ K` and `s ‖γ'‖ ≤ K ‖γ‖`
  (`TauCeti.exists_eventually_le_mul_sqrt_norm_and_le_of_fold`). So for a `C¹`
  velocity that does not vanish on `[a, ∞)`, these two fold estimates give
  `|(σ^{1/2})'| ≤ K σ^{1/2}` on the whole line
  (`TauCeti.exists_forall_abs_deriv_sqrt_tailWeight_le`), since `σ` is constant on `(-∞, a]`.
  In fact the logarithmic derivative `(σ^{1/2})' / σ^{1/2}` tends to `0` at both ends
  (`TauCeti.tendsto_deriv_sqrt_tailWeight_div_sqrt_cocompact`), so `σ^{1/2}` grows
  subexponentially: for every `β > 0`, `σ^{1/2}(t) ≤ C exp (β |t - s|) σ^{1/2}(s)`
  (`TauCeti.exists_forall_sqrt_tailWeight_le_mul_exp_mul_abs_sub_mul`).
  On a far tail `(s₀, ∞)`, where `γ` is differentiable
  and nonzero and the bounds hold with `s₀ ≥ 1`, the product rule
  `(σ^{1/2} ξ)' = σ^{1/2} ξ' + (σ^{1/2})' ξ` for a locally absolutely continuous `ξ`, together
  with `‖ξ‖ = O(‖σ^{1/2} ξ‖)` there, makes the `W^{1,q}(s₀, ∞)` norm of `σ^{1/2} ξ` comparable to
  the `L^q(s₀, ∞)` norms of `σ^{1/2} ξ` and `σ^{1/2} ξ'`.

The `L^q` norms of the weighted space separate the two kinds of tangent data on the tail
`(s₀, ∞)`, for `1 < q < ∞`:

* the translation variation `ξ = u_s` has `σ^{1/2} u_s ≍ s⁻¹` and lies in `L^q`
  (`TauCeti.memLp_sqrt_tailWeight_smul`);
* its longitudinal derivative is `σ ∇_s (Π_L u_s) = σ u_s'`, since `Π_L u_s = u_s`, and
  `σ u_s' = O(s⁻¹)` lies in `L^q` as well (`TauCeti.memLp_tailWeight_smul_of_isBigO`);
* a displacement `μ` from the degenerate critical point decaying no faster than `s⁻¹`, as the
  center amplitude of the trajectory does, has `σ^{1/2} μ` bounded below and lies in no `L^q`
  with `q < ∞`
  (`TauCeti.not_memLp_sqrt_tailWeight_smul`). So these weighted norms measure differences from a
  polynomial reference trajectory, not displacements from the degenerate critical point.

The longitudinal part of the weighted norm is compared with `σ Π_L ∇_s ξ` in
`TauCeti.exists_eventually_forall_inv_norm_mul_norm_starProjectionSpanSingletonFDeriv_add_le`.

## Main definitions

* `TauCeti.tailWeight γ c a`: the weight equal to `c` on `(-∞, a]` and to `‖γ‖⁻¹` on
  `[a + 1, ∞)`.

## References

* Y.-J. Lee, *Reidemeister torsion in Floer–Novikov theory and counting pseudo-holomorphic tori,
  I*, arXiv:math/0111313, §§5–6, and *II*, arXiv:math/0505013 (degenerate ends at birth–death
  points).
-/

public section

noncomputable section

open Filter Asymptotics Set MeasureTheory
open scoped RealInnerProductSpace Topology ENNReal

variable {E : Type*} [NormedAddCommGroup E] {γ γ' : ℝ → E} {c a s : ℝ}

namespace TauCeti

/-- **The weight of a degenerate tail.** The function equal to the constant `c` on `(-∞, a]` and to
`‖γ s‖⁻¹` on `[a + 1, ∞)`, interpolated on `[a, a + 1]` by the smooth transition function. For
the velocity `γ = u_s` of a trajectory with a degenerate end at `+∞` it is the weight of that
end, `σ ≍ (1 + s)²`; the constant `c` is the weight at the nondegenerate end. -/
def tailWeight (γ : ℝ → E) (c a : ℝ) (s : ℝ) : ℝ :=
  (1 - Real.smoothTransition (s - a)) * c + Real.smoothTransition (s - a) * ‖γ s‖⁻¹

/-- The tail weight, unfolded: `(1 - χ(s - a)) c + χ(s - a) ‖γ s‖⁻¹` for the smooth transition
function `χ`. This describes it on the interpolation interval `(a, a + 1)` too. -/
theorem tailWeight_def :
    tailWeight γ c a s =
      (1 - Real.smoothTransition (s - a)) * c + Real.smoothTransition (s - a) * ‖γ s‖⁻¹ :=
  (rfl)

/-- The tail weight is the constant `c` on `(-∞, a]`. -/
@[simp] theorem tailWeight_of_le (h : s ≤ a) : tailWeight γ c a s = c := by
  simp [tailWeight, Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 h)]

/-- The tail weight is `‖γ‖⁻¹` on `[a + 1, ∞)`. -/
@[simp] theorem tailWeight_of_add_one_le (h : a + 1 ≤ s) : tailWeight γ c a s = ‖γ s‖⁻¹ := by
  simp [tailWeight, Real.smoothTransition.one_of_one_le (le_sub_iff_add_le'.2 h)]

/-- The tail weight is eventually constant at `-∞`. -/
theorem tailWeight_eventuallyEq_atBot : tailWeight γ c a =ᶠ[atBot] fun _ ↦ c :=
  (eventually_le_atBot a).mono fun _ ↦ tailWeight_of_le

/-- The tail weight is eventually `‖γ‖⁻¹` at `+∞`. -/
theorem tailWeight_eventuallyEq_atTop : tailWeight γ c a =ᶠ[atTop] fun s ↦ ‖γ s‖⁻¹ :=
  (eventually_ge_atTop (a + 1)).mono fun _ ↦ tailWeight_of_add_one_le

/-- The tail weight is positive when `c` is and `γ` does not vanish on `(a, ∞)`. -/
theorem tailWeight_pos (hc : 0 < c) (hγ : ∀ s > a, γ s ≠ 0) (s : ℝ) : 0 < tailWeight γ c a s := by
  rcases le_or_gt s a with h | h
  · rw [tailWeight_of_le h]
    exact hc
  · exact add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.2 (Real.smoothTransition.le_one _)) hc.le)
      (mul_pos (Real.smoothTransition.pos_of_pos (sub_pos.2 h))
        (inv_pos.2 (norm_pos_iff.2 (hγ s h))))

/-- The tail weight is continuous when `γ` is and `γ` does not vanish on `[a, ∞)`. -/
theorem continuous_tailWeight (hγ : Continuous γ) (hne : ∀ s ≥ a, γ s ≠ 0) :
    Continuous (tailWeight γ c a) := by
  refine continuous_iff_continuousAt.2 fun s ↦ ?_
  rcases lt_or_ge s a with h | h
  · exact continuousAt_const.congr
      ((eventually_lt_nhds h).mono fun _ h' ↦ (tailWeight_of_le h'.le).symm)
  · have hχ : Continuous fun s ↦ Real.smoothTransition (s - a) :=
      Real.smoothTransition.continuous.comp (continuous_sub_right a)
    exact ((continuous_const.sub hχ).mul continuous_const).continuousAt.add (hχ.continuousAt.mul
      (hγ.continuousAt.norm.inv₀ (norm_ne_zero_iff.2 (hne s h))))

/-- On a tail `(b, ∞)` with `a + 1 ≤ b`, where `γ` is continuous and does not vanish, the tail
weight `‖γ‖⁻¹` is continuous. -/
theorem continuousOn_tailWeight {b : ℝ} (hab : a + 1 ≤ b) (hγ : ContinuousOn γ (Ioi b))
    (hne : ∀ s ∈ Ioi b, γ s ≠ 0) : ContinuousOn (tailWeight γ c a) (Ioi b) :=
  (hγ.norm.inv₀ fun s hs ↦ norm_ne_zero_iff.2 (hne s hs)).congr fun s (hs : b < s) ↦
    tailWeight_of_add_one_le (hab.trans hs.le)

/-- The tail weight is eventually nonnegative at `+∞`. -/
theorem tailWeight_eventually_nonneg : 0 ≤ᶠ[atTop] tailWeight γ c a := by
  filter_upwards [tailWeight_eventuallyEq_atTop (γ := γ) (c := c) (a := a)] with s hs
  rw [Pi.zero_apply, hs]
  positivity

/-- **The tail weight grows at most quadratically.** If `s⁻² = O(‖γ s‖)` as `s → ∞`, then
`σ = O(s²)`. -/
theorem isBigO_tailWeight (hγ : (fun s : ℝ ↦ (s ^ 2)⁻¹) =O[atTop] fun s ↦ ‖γ s‖) :
    tailWeight γ c a =O[atTop] fun s ↦ s ^ 2 :=
  tailWeight_eventuallyEq_atTop.trans_isBigO hγ.inv_rev_pow

/-- **The square root of the tail weight grows at most linearly.** If `s⁻² = O(‖γ s‖)` as
`s → ∞`, then `σ^{1/2} = O(s)`. -/
theorem isBigO_sqrt_tailWeight (hγ : (fun s : ℝ ↦ (s ^ 2)⁻¹) =O[atTop] fun s ↦ ‖γ s‖) :
    (fun s ↦ √(tailWeight γ c a s)) =O[atTop] fun s ↦ s :=
  ((isBigO_tailWeight hγ).sqrt (Eventually.of_forall fun s ↦ sq_nonneg s)).trans_eventuallyEq
    ((eventually_ge_atTop 0).mono fun _ hs ↦ Real.sqrt_sq hs)

/-- **The relative velocity under fold decay.** If `s⁻² = O(‖γ s‖)` and `γ' = O(s⁻³)` as
`s → ∞`, then `‖γ' s‖ / ‖γ s‖ = O(s⁻¹)`. -/
theorem isBigO_norm_div_norm_inv (hγ : (fun s : ℝ ↦ (s ^ 2)⁻¹) =O[atTop] fun s ↦ ‖γ s‖)
    (hγ' : γ' =O[atTop] fun s : ℝ ↦ (s ^ 3)⁻¹) :
    (fun s ↦ ‖γ' s‖ / ‖γ s‖) =O[atTop] fun s : ℝ ↦ s⁻¹ := by
  have hprod : (fun s ↦ ‖γ' s‖ * ‖γ s‖⁻¹) =O[atTop] fun s : ℝ ↦ (s ^ 3)⁻¹ * s ^ 2 :=
    hγ'.norm_left.mul hγ.inv_rev_pow
  have hrate : (fun s : ℝ ↦ (s ^ 3)⁻¹ * s ^ 2) =ᶠ[atTop] fun s ↦ s⁻¹ := by
    filter_upwards [eventually_gt_atTop 0] with s hs
    field_simp
  simpa only [div_eq_mul_inv] using hprod.trans_eventuallyEq hrate

/-- **The relative rate of change is bounded under fold decay.** If `s⁻² = O(‖γ s‖)` and
`γ' = O(s⁻³)` as `s → ∞`, then `‖γ'‖ / ‖γ‖` is bounded at `+∞`; this is the weak form of
`TauCeti.isBigO_norm_div_norm_inv`. -/
theorem isBigO_norm_mul_inv_norm_one (hγ : (fun s : ℝ ↦ (s ^ 2)⁻¹) =O[atTop] fun s ↦ ‖γ s‖)
    (hγ' : γ' =O[atTop] fun s : ℝ ↦ (s ^ 3)⁻¹) :
    (fun s ↦ ‖γ' s‖ * ‖γ s‖⁻¹) =O[atTop] fun _ ↦ (1 : ℝ) := by
  simpa only [div_eq_mul_inv] using
    (isBigO_norm_div_norm_inv hγ hγ').trans (tendsto_inv_atTop_zero.isBigO_one ℝ)

/-- **Pointwise fold bounds on a tail.** Under the fold estimates `‖γ‖ ≍ s⁻²` and `γ' = O(s⁻³)`,
there are constants `0 < k` and `K` such that eventually `k ≤ s ‖γ‖^{1/2} ≤ K`,
`s ‖γ'‖ ≤ K ‖γ‖` and `‖γ‖ ≤ 1`: the asymptotic fold estimates become pointwise bounds on a far
tail, the form in which estimates on a tail `(b, ∞)` take them. -/
theorem exists_eventually_le_mul_sqrt_norm_and_le_of_fold {F : Type*} [SeminormedAddCommGroup F]
    {γ γ' : ℝ → F}
    (hγ : (fun s ↦ ‖γ s‖) =Θ[atTop] fun s : ℝ ↦ (s ^ 2)⁻¹)
    (hγ' : γ' =O[atTop] fun s : ℝ ↦ (s ^ 3)⁻¹) :
    ∃ k K : ℝ, 0 < k ∧ ∀ᶠ s in atTop, k ≤ s * √‖γ s‖ ∧ s * √‖γ s‖ ≤ K ∧
      s * ‖γ' s‖ ≤ K * ‖γ s‖ ∧ ‖γ s‖ ≤ 1 := by
  obtain ⟨C₁, hC₁, h₁⟩ := hγ.2.exists_pos
  obtain ⟨C₂, -, h₂⟩ := hγ.1.exists_pos
  obtain ⟨C₃, hC₃, h₃⟩ := hγ'.exists_pos
  have hγ0 : Tendsto (fun s ↦ ‖γ s‖) atTop (𝓝 0) :=
    hγ.1.trans_tendsto ((tendsto_pow_atTop two_ne_zero).inv_tendsto_atTop)
  refine ⟨(√C₁)⁻¹, max √C₂ (C₃ * C₁), by positivity, ?_⟩
  filter_upwards [h₁.bound, h₂.bound, h₃.bound, eventually_gt_atTop 0,
    hγ0.eventually (ge_mem_nhds one_pos)] with s hs₁ hs₂ hs₃ hs hγ1
  simp only [norm_inv, norm_pow, Real.norm_of_nonneg hs.le, norm_norm] at hs₁ hs₂ hs₃
  have hsγ : s * √‖γ s‖ = √(s ^ 2 * ‖γ s‖) := by
    rw [Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.le]
  refine ⟨?_, ?_, ?_, hγ1⟩
  · rw [hsγ, ← Real.sqrt_inv]
    refine Real.sqrt_le_sqrt ?_
    rw [inv_le_iff_one_le_mul₀ hC₁]
    calc (1 : ℝ) = (s ^ 2)⁻¹ * s ^ 2 := by field_simp
      _ ≤ C₁ * ‖γ s‖ * s ^ 2 := by gcongr
      _ = s ^ 2 * ‖γ s‖ * C₁ := by ring
  · rw [hsγ]
    refine (Real.sqrt_le_sqrt ?_).trans (le_max_left _ _)
    calc s ^ 2 * ‖γ s‖ ≤ s ^ 2 * (C₂ * (s ^ 2)⁻¹) := by gcongr
      _ = C₂ := by field_simp
  · calc s * ‖γ' s‖ ≤ s * (C₃ * (s ^ 3)⁻¹) := by gcongr
      _ = C₃ * (s ^ 2)⁻¹ := by field_simp
      _ ≤ C₃ * (C₁ * ‖γ s‖) := by gcongr
      _ ≤ max √C₂ (C₃ * C₁) * ‖γ s‖ := by rw [← mul_assoc]; gcongr; exact le_max_right _ _

/-- **The fold estimates at `-∞` in the reversed coordinate.** If `s⁻² = O(‖γ s‖)` and
`γ' = O(|s|⁻³)` as `s → -∞`, then `s⁻² = O(‖γ (-s)‖)` and `γ' (-s) = O(s⁻³)` as `s → ∞`. -/
theorem isBigO_comp_neg_of_fold_atBot (hγ : (fun s : ℝ ↦ (s ^ 2)⁻¹) =O[atBot] fun s ↦ ‖γ s‖)
    (hγ' : γ' =O[atBot] fun s : ℝ ↦ (s ^ 3)⁻¹) :
    ((fun s : ℝ ↦ (s ^ 2)⁻¹) =O[atTop] fun s ↦ ‖γ (-s)‖) ∧
      (fun s ↦ γ' (-s)) =O[atTop] fun s : ℝ ↦ (s ^ 3)⁻¹ :=
  ⟨by simpa [Function.comp_def] using hγ.comp_tendsto tendsto_neg_atTop_atBot,
    by simpa [Function.comp_def, Odd.neg_pow (by decide : Odd 3)] using
      hγ'.comp_tendsto tendsto_neg_atTop_atBot⟩

/-- **The fold estimates of the reversed velocity.** If `s⁻² = O(‖γ s‖)` and `γ' = O(|s|⁻³)` as
`s → -∞`, for the derivative `γ'` of `γ`, then the reversed velocity `s ↦ γ (-s)` satisfies the fold
estimates as `s → ∞`. -/
theorem isBigO_deriv_comp_neg_of_fold_atBot [NormedSpace ℝ E]
    (hγ : (fun s : ℝ ↦ (s ^ 2)⁻¹) =O[atBot] fun s ↦ ‖γ s‖)
    (hγ' : deriv γ =O[atBot] fun s : ℝ ↦ (s ^ 3)⁻¹) :
    ((fun s : ℝ ↦ (s ^ 2)⁻¹) =O[atTop] fun s ↦ ‖γ (-s)‖) ∧
      deriv (fun s ↦ γ (-s)) =O[atTop] fun s : ℝ ↦ (s ^ 3)⁻¹ := by
  obtain ⟨h, h'⟩ := isBigO_comp_neg_of_fold_atBot hγ hγ'
  refine ⟨h, ?_⟩
  rw [show deriv (fun s ↦ γ (-s)) = fun s ↦ -deriv γ (-s) from
    funext fun s ↦ deriv_comp_neg (f := γ) (x := s)]
  exact h'.neg_left

/-- **The relative rate of change is bounded under fold decay at `-∞`.** If `s⁻² = O(‖γ s‖)` and
`γ' = O(|s|⁻³)` as `s → -∞`, then `‖γ'‖ / ‖γ‖` is bounded at `-∞`. -/
theorem isBigO_norm_mul_inv_norm_one_atBot
    (hγ : (fun s : ℝ ↦ (s ^ 2)⁻¹) =O[atBot] fun s ↦ ‖γ s‖)
    (hγ' : γ' =O[atBot] fun s : ℝ ↦ (s ^ 3)⁻¹) :
    (fun s ↦ ‖γ' s‖ * ‖γ s‖⁻¹) =O[atBot] fun _ ↦ (1 : ℝ) := by
  obtain ⟨h, h'⟩ := isBigO_comp_neg_of_fold_atBot hγ hγ'
  simpa only [Function.comp_def, neg_neg] using
    (isBigO_norm_mul_inv_norm_one h h').comp_tendsto tendsto_neg_atBot_atTop

/-- **The tail weight grows quadratically.** If `‖γ s‖ ≍ s⁻²` as `s → ∞`, then `σ ≍ s²`,
equivalently `σ ≍ (1 + s)²`. -/
theorem isTheta_tailWeight (hγ : (fun s ↦ ‖γ s‖) =Θ[atTop] fun s : ℝ ↦ (s ^ 2)⁻¹) :
    tailWeight γ c a =Θ[atTop] fun s ↦ s ^ 2 := by
  simpa only [inv_inv] using tailWeight_eventuallyEq_atTop.trans_isTheta hγ.inv

/-- **The tail weight grows at least quadratically.** If `‖γ s‖ = O(s⁻²)` as `s → ∞` and `γ` is
eventually nonzero, then `s² = O(σ)`. -/
theorem sq_isBigO_tailWeight (hne : ∀ᶠ s in atTop, γ s ≠ 0)
    (hγ : (fun s ↦ ‖γ s‖) =O[atTop] fun s : ℝ ↦ (s ^ 2)⁻¹) :
    (fun s : ℝ ↦ s ^ 2) =O[atTop] tailWeight γ c a := by
  have h := hγ.inv_rev (hne.mono fun s hs h ↦ absurd (norm_eq_zero.1 h) hs)
  simp only [inv_inv] at h
  exact h.trans_eventuallyEq tailWeight_eventuallyEq_atTop.symm

/-- **The square root of the tail weight grows at least linearly.** If `‖γ s‖ = O(s⁻²)` as
`s → ∞` and `γ` is eventually nonzero, then `s = O(σ^{1/2})`. -/
theorem id_isBigO_sqrt_tailWeight (hne : ∀ᶠ s in atTop, γ s ≠ 0)
    (hγ : (fun s ↦ ‖γ s‖) =O[atTop] fun s : ℝ ↦ (s ^ 2)⁻¹) :
    (fun s : ℝ ↦ s) =O[atTop] fun s ↦ √(tailWeight γ c a s) :=
  EventuallyEq.trans_isBigO ((eventually_ge_atTop 0).mono fun _ hs ↦ (Real.sqrt_sq hs).symm)
    ((sq_isBigO_tailWeight hne hγ).sqrt tailWeight_eventually_nonneg)

/-- **A curve whose norm decays at most like `s⁻²` is eventually nonzero.** If
`s⁻² = O(‖γ s‖)` as `s → ∞`, then `γ s ≠ 0` for all large `s`. -/
theorem eventually_ne_zero_of_inv_sq_isBigO
    (hγ : (fun s : ℝ ↦ (s ^ 2)⁻¹) =O[atTop] fun s ↦ ‖γ s‖) : ∀ᶠ s in atTop, γ s ≠ 0 :=
  (hγ.eventually_ne_zero ((eventually_gt_atTop 0).mono
    fun _ hs ↦ inv_ne_zero (pow_ne_zero 2 hs.ne'))).mono fun _ ↦ norm_ne_zero_iff.1

/-- **The square root of the tail weight grows linearly.** If `‖γ s‖ ≍ s⁻²` as `s → ∞`, then
`σ^{1/2} ≍ s`. -/
theorem isTheta_sqrt_tailWeight (hγ : (fun s ↦ ‖γ s‖) =Θ[atTop] fun s : ℝ ↦ (s ^ 2)⁻¹) :
    (fun s ↦ √(tailWeight γ c a s)) =Θ[atTop] fun s ↦ s := by
  refine ⟨IsBigO.trans_eventuallyEq
    ((isTheta_tailWeight hγ).1.sqrt (Eventually.of_forall fun s ↦ sq_nonneg s))
    ((eventually_ge_atTop 0).mono fun _ hs ↦ Real.sqrt_sq hs),
    id_isBigO_sqrt_tailWeight (eventually_ne_zero_of_inv_sq_isBigO hγ.2) hγ.1⟩

/-- **Displacements from the degenerate critical point are not in the weighted space.** If
`‖γ s‖ = O(s⁻²)` as `s → ∞` and `γ` is eventually nonzero, then for every `μ` with
`s⁻¹ = O(‖μ s‖)`, such as the displacement of a trajectory from its degenerate limit, the product
`σ^{1/2} μ` is bounded below at `+∞`, and so lies in `L^q` on no half-line `(s₀, ∞)` with
`0 < q < ∞`. -/
theorem not_memLp_sqrt_tailWeight_smul [NormedSpace ℝ E] (hne : ∀ᶠ s in atTop, γ s ≠ 0)
    (hγ : (fun s ↦ ‖γ s‖) =O[atTop] fun s : ℝ ↦ (s ^ 2)⁻¹) {μ : ℝ → E}
    (hμ : (fun s : ℝ ↦ s⁻¹) =O[atTop] fun s ↦ ‖μ s‖) {q : ℝ≥0∞} (hq : q ≠ 0) (hq' : q ≠ ∞)
    (s₀ : ℝ) :
    ¬MemLp (fun s ↦ √(tailWeight γ c a s) • μ s) q (volume.restrict (Ioi s₀)) := by
  refine IsBigO.not_memLp_Ioi (IsBigO.of_norm_right ?_) hq hq'
  refine ((id_isBigO_sqrt_tailWeight (c := c) (a := a) hne hγ).mul hμ).congr' ?_
    (Eventually.of_forall fun s ↦ ?_)
  · filter_upwards [eventually_gt_atTop 0] with s hs
    exact mul_inv_cancel₀ hs.ne'
  · simp only [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]

/-- **The weighted translation variation is in `L^q`.** If `γ` is continuous, does not vanish on
`[a, ∞)` and `‖γ s‖ = O(s⁻²)` as `s → ∞`, then `σ^{1/2} γ`, of norm `‖γ‖^{1/2} = O(s⁻¹)` on the
tail, lies in `L^q` on every half-line `(s₀, ∞)` for `1 < q < ∞`. For the velocity `γ = u_s` of a
trajectory this is the first term of the weighted norm of its translation variation. -/
theorem memLp_sqrt_tailWeight_smul [NormedSpace ℝ E] (hγc : Continuous γ) (hne : ∀ s ≥ a, γ s ≠ 0)
    (hγ : (fun s ↦ ‖γ s‖) =O[atTop] fun s : ℝ ↦ (s ^ 2)⁻¹) {q : ℝ≥0∞} (hq : 1 < q)
    (hq' : q ≠ ∞) (s₀ : ℝ) :
    MemLp (fun s ↦ √(tailWeight γ c a s) • γ s) q (volume.restrict (Ioi s₀)) := by
  have hq₁ : 1 < q.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hq').2 hq
  refine ((continuous_tailWeight hγc hne).sqrt.smul hγc).continuousOn.memLp_Ioi_of_isBigO_rpow
    (r := -1) ?_ (by linarith)
  refine IsBigO.of_norm_left ?_
  have hn : (fun s ↦ ‖√(tailWeight γ c a s) • γ s‖) =ᶠ[atTop] fun s ↦ √‖γ s‖ := by
    filter_upwards [tailWeight_eventuallyEq_atTop (γ := γ) (c := c) (a := a)] with s hs
    rw [hs]
    simp [norm_smul, Real.sqrt_inv, abs_of_nonneg, inv_mul_eq_div, Real.div_sqrt]
  refine hn.trans_isBigO
    ((hγ.sqrt (Eventually.of_forall fun s ↦ by positivity)).trans_eventuallyEq ?_)
  filter_upwards [eventually_gt_atTop 0] with s hs
  rw [Real.sqrt_inv, Real.sqrt_sq hs.le, Real.rpow_neg_one]

/-- **The weighted longitudinal derivative of the translation variation is in `L^q`.** If `γ` is
continuous and does not vanish on `[a, ∞)`, `γ'`, with values in any normed space, is continuous
on `[s₀, ∞)`, `s⁻² = O(‖γ s‖)` and `γ' = O(s⁻³)` as `s → ∞`, then `σ γ' = O(s⁻¹)` lies in `L^q`
on the half-line `(s₀, ∞)` for `1 < q < ∞`. For the velocity `γ = u_s` of a trajectory,
`Π_L u_s = u_s`, so `σ γ'` is the longitudinal term `σ ∇_s (Π_L u_s)` of the weighted norm of the
translation variation. -/
theorem memLp_tailWeight_smul_of_isBigO {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {γ' : ℝ → F} (hγc : Continuous γ) (hne : ∀ s ≥ a, γ s ≠ 0) {s₀ : ℝ}
    (hγ'c : ContinuousOn γ' (Ici s₀))
    (hγ : (fun s : ℝ ↦ (s ^ 2)⁻¹) =O[atTop] fun s ↦ ‖γ s‖)
    (hγ' : γ' =O[atTop] fun s : ℝ ↦ (s ^ 3)⁻¹) {q : ℝ≥0∞} (hq : 1 < q) (hq' : q ≠ ∞) :
    MemLp (fun s ↦ tailWeight γ c a s • γ' s) q (volume.restrict (Ioi s₀)) := by
  have hq₁ : 1 < q.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hq').2 hq
  refine ((continuous_tailWeight hγc hne).continuousOn.smul hγ'c).memLp_Ioi_of_isBigO_rpow
    (r := -1) ?_ (by linarith)
  refine ((isBigO_tailWeight hγ).smul hγ').trans_eventuallyEq ?_
  filter_upwards [eventually_gt_atTop 0] with s hs
  rw [smul_eq_mul, Real.rpow_neg_one]
  field_simp

/-! ### Smoothness and derivatives -/

variable [InnerProductSpace ℝ E]

/-- The tail weight is `Cⁿ` when `γ` is and `γ` does not vanish on `[a, ∞)`. -/
theorem contDiff_tailWeight {n : ℕ∞} (hγ : ContDiff ℝ n γ) (hne : ∀ s ≥ a, γ s ≠ 0) :
    ContDiff ℝ n (tailWeight γ c a) := by
  refine contDiff_iff_contDiffAt.2 fun s ↦ ?_
  rcases lt_or_ge s a with h | h
  · exact contDiffAt_const.congr_of_eventuallyEq
      ((eventually_lt_nhds h).mono fun _ h' ↦ tailWeight_of_le h'.le)
  · have hχ : ContDiff ℝ n fun s ↦ Real.smoothTransition (s - a) :=
      Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
    exact ((contDiff_const.sub hχ).mul contDiff_const).contDiffAt.add (hχ.contDiffAt.mul
      ((hγ.contDiffAt.norm ℝ (hne s h)).inv (norm_ne_zero_iff.2 (hne s h))))

/-- The tail weight is locally Lipschitz when `γ` is `C¹` and does not vanish on `[a, ∞)`. -/
theorem locallyLipschitz_tailWeight (hγ : ContDiff ℝ 1 γ) (hne : ∀ s ≥ a, γ s ≠ 0) :
    LocallyLipschitz (tailWeight γ c a) :=
  (contDiff_tailWeight (n := 1) hγ hne).locallyLipschitz

/-- **The derivative of `‖γ‖^{-1/2}`.** Where `γ` is differentiable and does not vanish, the
derivative of `√‖γ‖⁻¹` is bounded by `(‖γ'‖ / ‖γ‖) √‖γ‖⁻¹`. -/
theorem abs_deriv_sqrt_inv_norm_le (hd : DifferentiableAt ℝ γ s) (h0 : γ s ≠ 0) :
    |deriv (fun s ↦ √‖γ s‖⁻¹) s| ≤ ‖deriv γ s‖ * ‖γ s‖⁻¹ * √‖γ s‖⁻¹ := by
  have hn : 0 < ‖γ s‖ := norm_pos_iff.2 h0
  have hσ : 0 < ‖γ s‖⁻¹ := inv_pos.2 hn
  have hderiv : HasDerivAt (fun s ↦ √‖γ s‖⁻¹)
      (-⟪γ s, deriv γ s⟫ * (‖γ s‖ ^ 3 * (2 * √‖γ s‖⁻¹))⁻¹) s := by
    convert ((hd.hasDerivAt.norm h0).inv hn.ne').sqrt hσ.ne' using 1
    simp only [Pi.inv_apply]
    field_simp
  rw [hderiv.deriv, abs_mul, abs_neg, abs_of_pos (a := (‖γ s‖ ^ 3 * (2 * √‖γ s‖⁻¹))⁻¹)
    (by positivity)]
  calc |⟪γ s, deriv γ s⟫| * (‖γ s‖ ^ 3 * (2 * √‖γ s‖⁻¹))⁻¹
      ≤ ‖γ s‖ * ‖deriv γ s‖ * (‖γ s‖ ^ 3 * (2 * √‖γ s‖⁻¹))⁻¹ := by
        gcongr
        exact abs_real_inner_le_norm _ _
    _ = ‖deriv γ s‖ * ‖γ s‖⁻¹ * √‖γ s‖⁻¹ / 2 := by
        -- write `‖γ s‖ = r⁻²` for `r = √‖γ s‖⁻¹`
        have hr : 0 < √‖γ s‖⁻¹ := Real.sqrt_pos.2 hσ
        have h : ‖γ s‖ = (√‖γ s‖⁻¹ ^ 2)⁻¹ := by rw [Real.sq_sqrt hσ.le, inv_inv]
        generalize √‖γ s‖⁻¹ = r at hr h ⊢
        rw [h]
        field_simp
    _ ≤ _ := by
        have := mul_nonneg (mul_nonneg (norm_nonneg (deriv γ s)) hσ.le) (Real.sqrt_nonneg ‖γ s‖⁻¹)
        linarith

/-- **The derivative of the tail weight.** Where `γ` has derivative `γ'` and does not vanish, the
tail weight eventually has derivative `-⟪γ, γ'⟫ / ‖γ‖³`, the derivative of `‖γ‖⁻¹`. -/
theorem eventually_hasDerivAt_tailWeight (hγ : ∀ᶠ s in atTop, HasDerivAt γ (γ' s) s)
    (hne : ∀ᶠ s in atTop, γ s ≠ 0) :
    ∀ᶠ s in atTop, HasDerivAt (tailWeight γ c a) (-(⟪γ s, γ' s⟫ / ‖γ s‖ ^ 3)) s := by
  filter_upwards [hγ, hne, eventually_gt_atTop (a + 1)] with s hs h0 ha
  have hn : ‖γ s‖ ≠ 0 := norm_ne_zero_iff.2 h0
  refine (((hs.norm h0).inv hn).congr_of_eventuallyEq ?_).congr_deriv ?_
  · exact (eventually_gt_nhds ha).mono fun r hr ↦ tailWeight_of_add_one_le hr.le
  · field_simp

/-- **A bound for `⟪γ, γ'⟫ / ‖γ‖³`.** If `s⁻² = O(‖γ s‖)` and `γ' = O(s⁻³)` as `s → ∞`, then
`⟪γ, γ'⟫ / ‖γ‖³ = O(s)`. Here `γ'` is any function; when it is the derivative of `γ` and `γ` does
not vanish, this expression is, up to sign, the derivative of `‖γ‖⁻¹`
(`TauCeti.eventually_hasDerivAt_tailWeight`). -/
theorem isBigO_inner_div_norm_pow_three (hγ : (fun s : ℝ ↦ (s ^ 2)⁻¹) =O[atTop] fun s ↦ ‖γ s‖)
    (hγ' : γ' =O[atTop] fun s : ℝ ↦ (s ^ 3)⁻¹) :
    (fun s ↦ ⟪γ s, γ' s⟫ / ‖γ s‖ ^ 3) =O[atTop] fun s ↦ s := by
  have h : (fun s ↦ ‖γ' s‖ * ‖γ s‖⁻¹ ^ 2) =O[atTop] fun s : ℝ ↦ (s ^ 3)⁻¹ * (s ^ 2) ^ 2 :=
    hγ'.norm_left.mul (hγ.inv_rev_pow.pow 2)
  refine (IsBigO.of_norm_le fun s ↦ ?_).trans (h.trans_eventuallyEq ?_)
  · simp only [norm_div, norm_pow, norm_norm]
    rcases eq_or_ne (γ s) 0 with h0 | h0
    · simp [h0]
    · rw [div_le_iff₀ (pow_pos (norm_pos_iff.2 h0) 3)]
      calc ‖⟪γ s, γ' s⟫‖ ≤ ‖γ s‖ * ‖γ' s‖ := norm_inner_le_norm _ _
        _ = ‖γ' s‖ * ‖γ s‖⁻¹ ^ 2 * ‖γ s‖ ^ 3 := by field_simp
  · filter_upwards [eventually_gt_atTop 0] with s hs
    field_simp

/-- **The derivative of the square root of the tail weight.** Where `γ` has derivative `γ'` and
does not vanish, `σ^{1/2}` eventually has derivative `σ' / (2 σ^{1/2})` with
`σ' = -⟪γ, γ'⟫ / ‖γ‖³`. -/
theorem eventually_hasDerivAt_sqrt_tailWeight (hγ : ∀ᶠ s in atTop, HasDerivAt γ (γ' s) s)
    (hne : ∀ᶠ s in atTop, γ s ≠ 0) :
    ∀ᶠ s in atTop, HasDerivAt (fun s ↦ √(tailWeight γ c a s))
      (-(⟪γ s, γ' s⟫ / ‖γ s‖ ^ 3) / (2 * √(tailWeight γ c a s))) s := by
  filter_upwards [eventually_hasDerivAt_tailWeight hγ hne, hne, eventually_ge_atTop (a + 1)]
    with s hs h0 ha
  exact hs.sqrt (by rw [tailWeight_of_add_one_le ha]; exact inv_ne_zero (norm_ne_zero_iff.2 h0))

/-- **The derivative of the tail weight grows at most linearly.** If `γ` eventually has
derivative `γ'`, `s⁻² = O(‖γ s‖)` and `γ' = O(s⁻³)` as `s → ∞`, then `σ' = O(s)`. -/
theorem isBigO_deriv_tailWeight (hγd : ∀ᶠ s in atTop, HasDerivAt γ (γ' s) s)
    (hγ : (fun s : ℝ ↦ (s ^ 2)⁻¹) =O[atTop] fun s ↦ ‖γ s‖)
    (hγ' : γ' =O[atTop] fun s : ℝ ↦ (s ^ 3)⁻¹) :
    deriv (tailWeight γ c a) =O[atTop] fun s ↦ s :=
  have hne : ∀ᶠ s in atTop, γ s ≠ 0 := eventually_ne_zero_of_inv_sq_isBigO hγ
  ((isBigO_inner_div_norm_pow_three hγ hγ').neg_left).congr'
    ((eventually_hasDerivAt_tailWeight hγd hne).mono fun _ hs ↦ hs.deriv.symm) EventuallyEq.rfl

/-- **The derivative of `σ^{1/2}` on the tail.** Where `γ` is eventually differentiable and
nonzero, eventually `|(σ^{1/2})'| ≤ (‖γ'‖ / ‖γ‖) σ^{1/2}`: on `(a + 1, ∞)` the square root of the
tail weight is `‖γ‖^{-1/2}`, whose derivative obeys this bound
(`TauCeti.abs_deriv_sqrt_inv_norm_le`). -/
theorem eventually_abs_deriv_sqrt_tailWeight_le (hγd : ∀ᶠ s in atTop, DifferentiableAt ℝ γ s)
    (hne : ∀ᶠ s in atTop, γ s ≠ 0) :
    ∀ᶠ s in atTop, |deriv (fun s ↦ √(tailWeight γ c a s)) s| ≤
      ‖deriv γ s‖ / ‖γ s‖ * √(tailWeight γ c a s) := by
  filter_upwards [hγd, hne, eventually_gt_atTop (a + 1)] with s hd h0 hs
  have hloc : (fun s ↦ √(tailWeight γ c a s)) =ᶠ[𝓝 s] fun s ↦ √‖γ s‖⁻¹ :=
    (eventually_gt_nhds hs).mono fun r hr ↦ by simp only [tailWeight_of_add_one_le hr.le]
  rw [hloc.deriv_eq, tailWeight_of_add_one_le hs.le, div_eq_mul_inv]
  exact abs_deriv_sqrt_inv_norm_le hd h0

/-- **The square root of the tail weight has bounded derivative.** If `γ` eventually has
derivative `γ'`, `s⁻² = O(‖γ s‖)` and `γ' = O(s⁻³)` as `s → ∞`, then the derivative of `σ^{1/2}` is
bounded at `+∞`: it is at most `(‖γ'‖ / ‖γ‖) σ^{1/2} = O(s⁻¹ · s)`. On a far tail `(s₀, ∞)` where
this bound and `σ^{1/2} ≍ s` hold with `s₀ ≥ 1`, and `γ` is differentiable and nonzero, the product
rule `(σ^{1/2} ξ)' = σ^{1/2} ξ' + (σ^{1/2})' ξ` for a locally absolutely continuous `ξ` therefore
makes the `W^{1,q}(s₀, ∞)` norm of `σ^{1/2} ξ` comparable to the `L^q(s₀, ∞)` norms of `σ^{1/2} ξ`
and `σ^{1/2} ξ'`. -/
theorem isBigO_deriv_sqrt_tailWeight (hγd : ∀ᶠ s in atTop, HasDerivAt γ (γ' s) s)
    (hγ : (fun s : ℝ ↦ (s ^ 2)⁻¹) =O[atTop] fun s ↦ ‖γ s‖)
    (hγ' : γ' =O[atTop] fun s : ℝ ↦ (s ^ 3)⁻¹) :
    deriv (fun s ↦ √(tailWeight γ c a s)) =O[atTop] fun _ ↦ (1 : ℝ) := by
  have hne : ∀ᶠ s in atTop, γ s ≠ 0 := eventually_ne_zero_of_inv_sq_isBigO hγ
  -- on the tail `σ^{1/2} = ‖γ‖^{-1/2}`, whose derivative is at most `(‖γ'‖ / ‖γ‖) ‖γ‖^{-1/2}`
  have hb : deriv (fun s ↦ √(tailWeight γ c a s)) =O[atTop]
      fun s ↦ ‖γ' s‖ / ‖γ s‖ * √(tailWeight γ c a s) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_abs_deriv_sqrt_tailWeight_le
      (hγd.mono fun _ hd ↦ hd.differentiableAt) hne, hγd] with s hs hd
    rw [one_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), ← hd.deriv]
    exact hs
  refine hb.trans (((isBigO_norm_div_norm_inv hγ hγ').mul
    (isBigO_sqrt_tailWeight hγ)).trans_eventuallyEq ?_)
  filter_upwards [eventually_gt_atTop 0] with s hs
  exact inv_mul_cancel₀ hs.ne'

/-- **The logarithmic derivative of `σ^{1/2}` vanishes at both ends.** If `γ` is eventually
differentiable at `+∞`, `s⁻² = O(‖γ s‖)` and `γ' = O(s⁻³)` as `s → ∞`, then
`(σ^{1/2})' / σ^{1/2} → 0` at infinity: it vanishes on `(-∞, a)`, where `σ` is constant, and is at
most `‖γ'‖ / ‖γ‖ = O(s⁻¹)` in absolute value on the tail. -/
theorem tendsto_deriv_sqrt_tailWeight_div_sqrt_cocompact
    (hγd : ∀ᶠ s in atTop, DifferentiableAt ℝ γ s)
    (hfold : (fun s : ℝ ↦ (s ^ 2)⁻¹) =O[atTop] fun s ↦ ‖γ s‖)
    (hfold' : deriv γ =O[atTop] fun s : ℝ ↦ (s ^ 3)⁻¹) :
    Tendsto (fun s ↦ deriv (fun s ↦ √(tailWeight γ c a s)) s / √(tailWeight γ c a s))
      (cocompact ℝ) (𝓝 0) := by
  rw [cocompact_eq_atBot_atTop, tendsto_sup]
  constructor
  · refine tendsto_const_nhds.congr' ((eventually_lt_atBot a).mono fun s hs ↦ ?_)
    have hloc : (fun s ↦ √(tailWeight γ c a s)) =ᶠ[𝓝 s] fun _ ↦ √c :=
      (eventually_lt_nhds hs).mono fun r hr ↦ by simp [tailWeight_of_le hr.le]
    simp [hloc.deriv_eq]
  · refine squeeze_zero_norm' ?_ (((isBigO_norm_div_norm_inv hfold hfold').trans_tendsto
      tendsto_inv_atTop_zero))
    filter_upwards [eventually_abs_deriv_sqrt_tailWeight_le hγd
      (eventually_ne_zero_of_inv_sq_isBigO hfold)] with s hs
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact div_le_of_le_mul₀ (Real.sqrt_nonneg _) (by positivity) hs

/-- **The square root of the tail weight grows subexponentially.** If `γ` is `C¹` and does not
vanish on `[a, ∞)`, `c > 0`, `s⁻² = O(‖γ s‖)` and `γ' = O(s⁻³)` as `s → ∞`, then for every
`β > 0` there is `C` with `σ^{1/2}(t) ≤ C exp (β |t - s|) σ^{1/2}(s)` for all `t`, `s`. -/
theorem exists_forall_sqrt_tailWeight_le_mul_exp_mul_abs_sub_mul (hγ : ContDiff ℝ 1 γ)
    (hne : ∀ s ≥ a, γ s ≠ 0) (hc : 0 < c) (hfold : (fun s : ℝ ↦ (s ^ 2)⁻¹) =O[atTop] fun s ↦ ‖γ s‖)
    (hfold' : deriv γ =O[atTop] fun s : ℝ ↦ (s ^ 3)⁻¹) {β : ℝ} (hβ : 0 < β) :
    ∃ C, ∀ t s, √(tailWeight γ c a t) ≤ C * Real.exp (β * |t - s|) * √(tailWeight γ c a s) := by
  have hpos (s : ℝ) : 0 < √(tailWeight γ c a s) :=
    Real.sqrt_pos.2 (tailWeight_pos hc (fun s hs ↦ hne s hs.le) s)
  exact exists_forall_le_mul_exp_mul_abs_sub_mul
    (((contDiff_tailWeight hγ hne).sqrt fun s ↦ (Real.sqrt_pos.1 (hpos s)).ne').differentiable
      one_ne_zero) hpos
    (tendsto_deriv_sqrt_tailWeight_div_sqrt_cocompact
      (Eventually.of_forall fun s ↦ hγ.differentiable one_ne_zero s) hfold hfold') hβ

/-- **The square root of the tail weight varies slowly.** If `γ` is `C¹` and does not vanish on
`[a, ∞)`, `s⁻² = O(‖γ s‖)` and `γ' = O(s⁻³)` as `s → ∞`, then `|(σ^{1/2})'| ≤ K σ^{1/2}` on the
whole line for some constant `K`. -/
theorem exists_forall_abs_deriv_sqrt_tailWeight_le (hγ : ContDiff ℝ 1 γ) (hne : ∀ s ≥ a, γ s ≠ 0)
    (hc : 0 < c) (hfold : (fun s : ℝ ↦ (s ^ 2)⁻¹) =O[atTop] fun s ↦ ‖γ s‖)
    (hfold' : deriv γ =O[atTop] fun s : ℝ ↦ (s ^ 3)⁻¹) :
    ∃ K, ∀ s, |deriv (fun s ↦ √(tailWeight γ c a s)) s| ≤ K * √(tailWeight γ c a s) := by
  have hpos (s : ℝ) : 0 < √(tailWeight γ c a s) :=
    Real.sqrt_pos.2 (tailWeight_pos hc (fun s hs ↦ hne s hs.le) s)
  have hρ : ContDiff ℝ 1 fun s ↦ √(tailWeight γ c a s) :=
    (contDiff_tailWeight hγ hne).sqrt fun s ↦ (Real.sqrt_pos.1 (hpos s)).ne'
  -- the ratio `(σ^{1/2})' / σ^{1/2}` is continuous and tends to `0` at both ends
  have hcont : Continuous fun s ↦ deriv (fun s ↦ √(tailWeight γ c a s)) s / √(tailWeight γ c a s) :=
    (hρ.continuous_deriv (by norm_num)).div hρ.continuous fun s ↦ (hpos s).ne'
  have hlim := tendsto_deriv_sqrt_tailWeight_div_sqrt_cocompact (c := c) (a := a)
    (Eventually.of_forall fun s ↦ hγ.differentiable (by norm_num) s) hfold hfold'
  rw [cocompact_eq_atBot_atTop, tendsto_sup] at hlim
  obtain ⟨K, hK⟩ := isBounded_iff_forall_norm_le.1 (hcont.isBounded_range_iff_isBigO_atTop_atBot.2
    ⟨hlim.2.isBigO_one ℝ, hlim.1.isBigO_one ℝ⟩)
  refine ⟨K, fun s ↦ ?_⟩
  have h := hK _ (Set.mem_range_self s)
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (hpos s), div_le_iff₀ (hpos s)] at h
  exact h

end TauCeti
