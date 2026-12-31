/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InverseProblems.GeneralizedInverse
import Mathlib.Topology.MetricSpace.Antilipschitz

/-!
# Regularization schemes and parameter choices

For a bounded operator `K : X →L[𝕜] Y` between inner product spaces, with generalized inverse
`K†` (`TauCeti.generalizedInverse`), a family of bounded operators `R a : Y →L[𝕜] X` indexed by
parameters `a : κ` is a *regularization scheme* along a filter `l` on the parameters when
`R a y → K† y` along `l` for every `y` in the domain of `K†`. A *parameter choice*
`α : ℝ → Y → κ` selects a parameter from the noise level `δ` and the noisy data `yᵟ`; it is
*regular* when `R (α δ yᵟ) yᵟ → K† y` as `δ → 0⁺`, uniformly over the data with
`‖yᵟ - y‖ ≤ δ`.

## Main definitions

* `TauCeti.IsRegularizationScheme K R l`: `R a y → K† y` along `l` on the domain of `K†`.
* `TauCeti.IsRegularParameterChoice K R α`: the parameter choice `α` is regular.

## Main results

* `TauCeti.isRegularizationScheme_iff_forall_mem_orthogonal`: `R` is a regularization scheme
  if and only if `R a (K x) → x` for `x ∈ (ker K)ᗮ` and `R a z → 0` for `z ∈ (range K)ᗮ`.
* `TauCeti.isRegularizationScheme_iff_of_injective`: for injective `K`, the first condition is
  `R a (K x) → x` for every `x`.
* `ContinuousLinearMap.norm_sub_le_noise_add_bias`: the error splitting
  `‖B yᵟ - x‖ ≤ δ ‖B‖ + ‖B y - x‖` into propagated noise and approximation error.
* `TauCeti.not_tendsto_comp_of_not_isClosed_range`: for complete `X`, if the range of `K` is not
  closed then no family of bounded operators `R a` has `R a ∘L K → id` in operator norm along a
  nontrivial filter, so for injective `K` a regularization scheme has `R a ∘L K → id` only
  pointwise.
* `TauCeti.IsRegularizationScheme.isRegularParameterChoice`: an a priori choice `α δ` with
  `α δ → l` and `δ ‖R (α δ)‖ → 0` as `δ → 0⁺` is regular.
* `TauCeti.IsRegularizationScheme.tendsto_norm_atTop`: for complete `X`, if the range of `K` is
  not closed then every regularization scheme has `‖R a‖ → ∞` along `l`.
* `TauCeti.continuous_generalizedInverse_of_isRegularParameterChoice`: a regular parameter choice
  that does not use the noise level exists only when `K†` is continuous on its domain.
* `TauCeti.isClosed_range_of_isRegularParameterChoice`: **Bakushinskii's theorem**, for complete
  `X`: a regular parameter choice that does not use the noise level exists only when the range
  of `K` is closed and `K†` is bounded.

## References

* H. W. Engl, M. Hanke, A. Neubauer, *Regularization of Inverse Problems*, Kluwer, 1996,
  Definitions 3.1 and 3.2, pp. 50–51, Theorem 3.3 and Proposition 3.4, p. 52, and (3.9), p. 53.
* R. Kress, *Linear Integral Equations*, 3rd ed., Springer, 2014, Definitions 15.5 and 15.7,
  Theorem 15.6 and (15.7), pp. 301–302.
* A. B. Bakushinskii, *Remarks on choosing a regularization parameter using the quasi-optimality
  and ratio criterion*, USSR Comput. Math. Math. Phys. 24 (1984), 181–182.
-/

public section

noncomputable section

open Filter Topology

/-- **Error splitting into propagated noise and approximation error.** For a bounded operator
`B`, data `yᵟ` with `‖yᵟ - y‖ ≤ δ` and any `x`, `‖B yᵟ - x‖ ≤ δ ‖B‖ + ‖B y - x‖`. -/
theorem ContinuousLinearMap.norm_sub_le_noise_add_bias {𝕜 E F : Type*}
    [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] (B : E →L[𝕜] F) {y yδ : E} {δ : ℝ} (x : F)
    (hδ : ‖yδ - y‖ ≤ δ) : ‖B yδ - x‖ ≤ δ * ‖B‖ + ‖B y - x‖ := by
  have h1 : B yδ - x = B (yδ - y) + (B y - x) := by rw [map_sub]; abel
  rw [h1, mul_comm]
  exact (norm_add_le _ _).trans (add_le_add_left ((B.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left hδ (norm_nonneg _))) _)

namespace TauCeti

/-- **No convergence in operator norm.** Let `X` be complete. If the range of `K` is not closed,
then for no family of bounded operators `R a` does `R a ∘L K` tend to the identity in operator
norm along a nontrivial filter. In particular, for injective `K` a regularization scheme has
`R a ∘L K → id` only pointwise, not in operator norm. -/
theorem not_tendsto_comp_of_not_isClosed_range {𝕜 X Y κ : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X] [NormedAddCommGroup Y]
    [NormedSpace 𝕜 Y] {K : X →L[𝕜] Y} {R : κ → Y →L[𝕜] X} {l : Filter κ} [l.NeBot]
    (hK : ¬ IsClosed (Set.range K)) :
    ¬ Tendsto (fun a ↦ R a ∘L K) l (𝓝 (ContinuousLinearMap.id 𝕜 X)) := by
  intro h
  obtain ⟨a, ha⟩ := (h.eventually (Metric.ball_mem_nhds _ (by norm_num : (0 : ℝ) < 2⁻¹))).exists
  rw [dist_eq_norm] at ha
  have hbound : ∀ x, ‖x‖ ≤ ((2 * ‖R a‖₊ : NNReal) : ℝ) * ‖K x‖ := fun x => by
    have h1 : ‖x - R a (K x)‖ ≤ 2⁻¹ * ‖x‖ := by
      simpa [norm_sub_rev] using ((R a ∘L K - ContinuousLinearMap.id 𝕜 X).le_opNorm x).trans
        (mul_le_mul_of_nonneg_right ha.le (norm_nonneg x))
    have h2 := (R a).le_opNorm (K x)
    have h3 := norm_le_norm_add_norm_sub' x (R a (K x))
    push_cast
    linarith
  exact hK ((K.antilipschitz_of_bound hbound).isClosed_range K.uniformContinuous)

variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]
  [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] {κ : Type*}

/-- A **linear regularization scheme** for `K` along a filter `l` on the parameters: a family of
bounded operators with `R a y → K† y` along `l` for every `y` in the domain of `K†`. -/
def IsRegularizationScheme (K : X →L[𝕜] Y) (R : κ → Y →L[𝕜] X) (l : Filter κ) : Prop :=
  ∀ y : (generalizedInverse K).domain, Tendsto (fun a ↦ R a y) l (𝓝 (generalizedInverse K y))

/-- A **regular parameter choice** `α(δ, yᵟ)`: for every exact `y` in the domain of `K†` and every
`ε > 0` there is `δ₀ > 0` with `‖R (α δ yᵟ) yᵟ - K† y‖ < ε` whenever `0 < δ < δ₀` and
`‖yᵟ - y‖ ≤ δ`. -/
def IsRegularParameterChoice (K : X →L[𝕜] Y) (R : κ → Y →L[𝕜] X) (α : ℝ → Y → κ) : Prop :=
  ∀ y : (generalizedInverse K).domain, ∀ ε > 0, ∃ δ₀ > 0, ∀ δ, 0 < δ → δ < δ₀ →
    ∀ yδ : Y, ‖yδ - y‖ ≤ δ → ‖R (α δ yδ) yδ - generalizedInverse K y‖ < ε

variable {K : X →L[𝕜] Y} {R : κ → Y →L[𝕜] X} {l : Filter κ}

/-- The defining property of `TauCeti.IsRegularizationScheme`. -/
theorem isRegularizationScheme_iff :
    IsRegularizationScheme K R l ↔ ∀ y : (generalizedInverse K).domain,
      Tendsto (fun a ↦ R a y) l (𝓝 (generalizedInverse K y)) :=
  Iff.rfl

/-- The defining property of `TauCeti.IsRegularParameterChoice`. -/
theorem isRegularParameterChoice_iff {α : ℝ → Y → κ} :
    IsRegularParameterChoice K R α ↔ ∀ y : (generalizedInverse K).domain, ∀ ε > 0, ∃ δ₀ > 0,
      ∀ δ, 0 < δ → δ < δ₀ → ∀ yδ : Y, ‖yδ - y‖ ≤ δ →
        ‖R (α δ yδ) yδ - generalizedInverse K y‖ < ε :=
  Iff.rfl

/-- A family `R` is a regularization scheme for `K` if and only if `R a (K x) → x` for every `x`
orthogonal to the kernel of `K` and `R a z → 0` for every `z` orthogonal to the range of `K`. -/
theorem isRegularizationScheme_iff_forall_mem_orthogonal :
    IsRegularizationScheme K R l ↔
      (∀ x ∈ (LinearMap.ker (K : X →ₗ[𝕜] Y))ᗮ, Tendsto (fun a ↦ R a (K x)) l (𝓝 x)) ∧
        ∀ z ∈ (LinearMap.range (K : X →ₗ[𝕜] Y))ᗮ, Tendsto (fun a ↦ R a z) l (𝓝 0) := by
  refine ⟨fun hR => ⟨fun x hx => ?_, fun z hz => ?_⟩, fun ⟨h₁, h₂⟩ y => ?_⟩
  · simpa [generalizedInverse_apply_apply_of_mem_orthogonal_ker hx] using
      hR ⟨K x, apply_mem_domain_generalizedInverse hx⟩
  · simpa [generalizedInverse_apply_of_mem_orthogonal_range hz] using
      hR ⟨z, mem_domain_generalizedInverse_of_mem_orthogonal hz⟩
  obtain ⟨hx, hz⟩ := generalizedInverse_apply_mem y
  have h := (h₁ _ hx).add (h₂ _ hz)
  simpa only [← map_add, add_sub_cancel, add_zero] using h

/-- **Schemes for an injective operator.** For injective `K`, a family `R` is a regularization
scheme if and only if `R a (K x) → x` for every `x` and `R a z → 0` for every `z` orthogonal to
the range of `K`; for dense range the second condition is empty. -/
theorem isRegularizationScheme_iff_of_injective (hK : Function.Injective K) :
    IsRegularizationScheme K R l ↔
      (∀ x, Tendsto (fun a ↦ R a (K x)) l (𝓝 x)) ∧
        ∀ z ∈ (LinearMap.range (K : X →ₗ[𝕜] Y))ᗮ, Tendsto (fun a ↦ R a z) l (𝓝 0) := by
  have hker : (LinearMap.ker (K : X →ₗ[𝕜] Y))ᗮ = ⊤ := by
    rw [LinearMap.ker_eq_bot.2 hK, Submodule.bot_orthogonal_eq_top]
  simp [isRegularizationScheme_iff_forall_mem_orthogonal, hker]

/-- **A priori parameter choice.** If `R` is a regularization scheme along `l`, `α δ → l` and the
propagated noise `δ ‖R (α δ)‖` tends to `0` as `δ → 0⁺`, then the choice `(δ, yᵟ) ↦ α δ` is
regular. -/
theorem IsRegularizationScheme.isRegularParameterChoice (hR : IsRegularizationScheme K R l)
    (α : ℝ → κ) (hα : Tendsto α (𝓝[>] 0) l)
    (hnoise : Tendsto (fun δ ↦ δ * ‖R (α δ)‖) (𝓝[>] 0) (𝓝 0)) :
    IsRegularParameterChoice K R (fun δ _ ↦ α δ) := by
  intro y ε hε
  have hbias := (hR y).comp hα
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ * ‖R (α δ)‖ < ε / 2 ∧
      dist (R (α δ) y) (generalizedInverse K y) < ε / 2 :=
    (hnoise.eventually (gt_mem_nhds (half_pos hε))).and
      (hbias.eventually (Metric.ball_mem_nhds _ (half_pos hε)))
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.mem_nhdsWithin_iff.1 hev
  refine ⟨δ₀, hδ₀, fun δ hδ hδδ₀ yδ hyδ => ?_⟩
  obtain ⟨h1, h2⟩ := hball ⟨by rwa [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_pos hδ], hδ⟩
  rw [dist_eq_norm] at h2
  have := (R (α δ)).norm_sub_le_noise_add_bias (generalizedInverse K y) hyδ
  linarith

/-- **Frequently bounded schemes bound `K†`.** If `R` is a regularization scheme along `l` and
`‖R a‖ ≤ C` frequently along `l`, then `‖K† y‖ ≤ C ‖y‖` for every `y` in the domain of `K†`. -/
theorem IsRegularizationScheme.norm_generalizedInverse_le (hR : IsRegularizationScheme K R l)
    {C : ℝ} (hC : ∃ᶠ a in l, ‖R a‖ ≤ C) (y : (generalizedInverse K).domain) :
    ‖generalizedInverse K y‖ ≤ C * ‖(y : Y)‖ :=
  le_of_tendsto_of_frequently (hR y).norm <| hC.mono fun a ha ↦
    ((R a).le_opNorm y).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _))

/-- **Regularization schemes are unbounded.** Let `X` be complete. If the range of `K` is not
closed, then the operator norms of a regularization scheme tend to infinity: `‖R a‖ → ∞`
along `l`. -/
theorem IsRegularizationScheme.tendsto_norm_atTop [CompleteSpace X]
    (hR : IsRegularizationScheme K R l) (hK : ¬ IsClosed (Set.range K)) :
    Tendsto (fun a ↦ ‖R a‖) l atTop := by
  refine tendsto_atTop.2 fun C ↦ ?_
  by_contra h
  -- Otherwise `‖R a‖ < C` frequently, which bounds `K†` and makes the range closed.
  have hb := hR.norm_generalizedInverse_le
    ((not_eventually.1 h).mono fun a ha ↦ (not_le.1 ha).le)
  exact hK (isClosed_range_of_continuous_generalizedInverse
    (AddMonoidHomClass.continuous_of_bound (generalizedInverse K).toFun C hb))

/-- **A noise-free regular parameter choice bounds `K†`.** If a regular parameter choice `α(yᵟ)`
does not depend on the noise level `δ`, then `K†` is continuous on its domain. -/
theorem continuous_generalizedInverse_of_isRegularParameterChoice (α : Y → κ)
    (h : IsRegularParameterChoice K R (fun _ yδ ↦ α yδ)) :
    Continuous (generalizedInverse K) := by
  -- Exact data are noisy data at every noise level, so the choice reproduces `K†` on its domain.
  have hexact (y : (generalizedInverse K).domain) : R (α y) y = generalizedInverse K y := by
    refine eq_of_forall_dist_le fun ε hε ↦ ?_
    obtain ⟨δ₀, hδ₀, hδ⟩ := h y ε hε
    rw [dist_eq_norm]
    exact (hδ (δ₀ / 2) (half_pos hδ₀) (half_lt_self hδ₀) y (by simpa using (half_pos hδ₀).le)).le
  -- Data `y'` in the domain are noisy data for `y` at the noise level `‖y' - y‖`.
  refine Metric.continuous_iff.2 fun y ε hε ↦ ?_
  obtain ⟨δ₀, hδ₀, hδ⟩ := h y ε hε
  refine ⟨δ₀, hδ₀, fun y' hy' ↦ ?_⟩
  rcases eq_or_ne y' y with rfl | hne
  · simpa using hε
  rw [dist_eq_norm, ← hexact y']
  rw [dist_eq_norm, ← Submodule.norm_coe, Submodule.coe_sub] at hy'
  exact hδ _ (norm_pos_iff.2 (sub_ne_zero.2 (Subtype.coe_injective.ne hne))) hy' y' le_rfl

/-- **Bakushinskii's theorem.** Let `X` be complete. If a regular parameter choice `α(yᵟ)` does
not depend on the noise level `δ`, then the range of `K` is closed and `K†` is bounded on its
domain. -/
theorem isClosed_range_of_isRegularParameterChoice [CompleteSpace X] (α : Y → κ)
    (h : IsRegularParameterChoice K R (fun _ yδ ↦ α yδ)) :
    IsClosed (Set.range K) ∧
      ∃ C, ∀ y : (generalizedInverse K).domain, ‖generalizedInverse K y‖ ≤ C * ‖(y : Y)‖ := by
  have hcont := continuous_generalizedInverse_of_isRegularParameterChoice α h
  let B : (generalizedInverse K).domain →L[𝕜] X := ⟨(generalizedInverse K).toFun, hcont⟩
  exact ⟨isClosed_range_of_continuous_generalizedInverse hcont, ‖B‖, B.le_opNorm⟩

end TauCeti
