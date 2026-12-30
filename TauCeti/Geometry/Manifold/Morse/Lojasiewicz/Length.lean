/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.GradientFlow
public import TauCeti.Geometry.Manifold.Riemannian.ArcLength
import TauCeti.Analysis.Calculus.Lojasiewicz

/-!
# Length of gradient trajectories under a Łojasiewicz inequality

These finite-segment estimates apply to negative gradient trajectories without an assumption of
convergence or completeness. The energy identity reduces the estimate to the scalar inequality
`TauCeti.integral_le_rpow_sub_rpow_of_lojasiewicz`.

## Main results

* `IsMIntegralCurveOn.pathELength_neg_mgradient_le_of_lojasiewicz` and
  `IsMIntegralCurveOn.pathELength_neg_mgradient_le_rpow`: for a prescribed solution on `(a, b)`
  with `a < b`, assume `f` is differentiable along `γ` there and `f ∘ γ` is continuous on `[a, b]`.
  Put `e t = f (γ t) - c` for `c ≤ f (γ b)`.
  Both theorems assume `c₀ * e t ^ θ ≤ ‖grad f (γ t)‖` for `a < t < b` with
  `c < f (γ t)`, where `c₀ > 0` and `θ < 1`. Monotonicity gives `c ≤ f (γ t)` on `[a, b]`.
  The first bounds the length by the drop of `e ^ (1 - θ)` divided by `c₀ * (1 - θ)`.
  The second gives the simpler bound `e a ^ (1 - θ) / (c₀ * (1 - θ))`.
  For `b ≤ a` the length is zero and `ENNReal.ofReal` truncates negative bounds to zero.
  Both estimates work on finite-dimensional `C¹` manifolds with pointwise metrics, allowing
  boundaries and without a Hausdorff assumption.
* On a Hausdorff `C²` manifold with a `C¹` metric, assuming a `C²` potential and existence
  on `[a, b]`, the corresponding bounds for the maximal trajectory are
  `ContMDiff.pathELength_maximalIntegralCurve_neg_mgradient_le_of_lojasiewicz` and
  `ContMDiff.pathELength_maximalIntegralCurve_neg_mgradient_le_rpow`.
-/

public section

open Bundle Filter MeasureTheory Set Topology TauCeti.Manifold
open scoped ContDiff ENNReal Manifold

namespace TauCeti

/-- A Łojasiewicz length bound of exponent `1 / 2` gives a bound by a positive multiple of the
square root of the energy excess. For nonpositive `c` the assumed bound is zero. Both bounds
vanish for negative excess, using `Real.sqrt` and the real power with exponent `1 / 2`. -/
theorem exists_pathELength_le_mul_sqrt_of_le_rpow_half
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [∀ x : M, ENorm (TangentSpace I x)] {γ : ℝ → M} {e : ℝ → ℝ} {c : ℝ} {l : Filter ℝ}
    (h : ∀ᶠ t in l, ∀ s, Manifold.pathELength I γ t s ≤
      ENNReal.ofReal (e t ^ (1 - 1 / 2 : ℝ) / (c * (1 - 1 / 2)))) :
    ∃ K > 0, ∀ᶠ t in l, ∀ s, Manifold.pathELength I γ t s ≤ ENNReal.ofReal (K * √(e t)) := by
  refine ⟨max 1 (c * (1 / 2))⁻¹, one_pos.trans_le (le_max_left _ _), ?_⟩
  filter_upwards [h] with t ht s
  refine (ht s).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {f : M → ℝ} {b : ℝ}

/-- Along any filter, the one-sided square-gradient inequality gives the power inequality
with exponent `1 / 2` and multiplier `√lam` at points above the reference level. -/
theorem sqrt_mul_rpow_le_norm_mgradient_of_mul_sub_le_sq {l : Filter M} {lam : ℝ}
    (h : ∀ᶠ y in l, b ≤ f y → lam * (f y - b) ≤ ‖mgradient I f y‖ ^ 2) :
    ∀ᶠ y in l, b < f y → √lam * (f y - b) ^ (1 / 2 : ℝ) ≤ ‖mgradient I f y‖ :=
  h.mono fun _ hy hlt ↦ by
    rcases le_total 0 lam with hlam | hlam
    · exact sqrt_mul_rpow_le_of_mul_le_sq hlam (norm_nonneg _) (hy hlt.le)
    rw [Real.sqrt_eq_zero_of_nonpos hlam, zero_mul]
    exact norm_nonneg _

/-- A one-sided square-gradient estimate with positive multiplier supplies a Łojasiewicz
exponent below one and a positive constant along the same filter. -/
theorem exists_mul_sub_rpow_le_norm_mgradient_of_sq {l : Filter M}
    (h : ∃ lam > 0, ∀ᶠ y in l, b ≤ f y → lam * (f y - b) ≤ ‖mgradient I f y‖ ^ 2) :
    ∃ θ < (1 : ℝ), ∃ c > 0, ∀ᶠ y in l, b < f y → c * (f y - b) ^ θ ≤ ‖mgradient I f y‖ := by
  obtain ⟨lam, hlam, h⟩ := h
  exact ⟨1 / 2, by norm_num, √lam, Real.sqrt_pos.2 hlam,
    sqrt_mul_rpow_le_norm_mgradient_of_mul_sub_le_sq h⟩

end TauCeti

/-! ### Length of a prescribed gradient trajectory -/

namespace IsMIntegralCurveOn

open TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {f : M → ℝ} {γ : ℝ → M} {a b c θ c₀ : ℝ}
  (hγ : IsMIntegralCurveOn γ (-mgradient I f) (Ioo a b))
  (hfc : ContinuousOn (f ∘ γ) (Icc a b))
  (hf : ∀ t ∈ Ioo a b, MDifferentiableAt I 𝓘(ℝ) f (γ t))
  (hθ : θ < 1) (hc₀ : 0 < c₀) (hc : a < b → c ≤ f (γ b))
  (hloj : ∀ t ∈ Ioo a b, c < f (γ t) → c₀ * (f (γ t) - c) ^ θ ≤ ‖mgradient I f (γ t)‖)
include hγ hfc hf hθ hc₀ hc hloj

/-- **Łojasiewicz's length bound on a solution segment.** Let `γ` solve the negative gradient
equation on `(a, b)`, with `f ∘ γ` continuous on `[a, b]`. Put `e t = f (γ t) - c`.
For `a < b`, assume `c ≤ f (γ b)` and
`c₀ * e t ^ θ ≤ ‖grad f (γ t)‖` when `a < t < b` and `c < f (γ t)`, with `c₀ > 0` and `θ < 1`.
The length is at most
`(e a ^ (1 - θ) - e b ^ (1 - θ)) / (c₀ * (1 - θ))`. For `b ≤ a` the length is zero and
`ENNReal.ofReal` truncates any negative right-hand side to zero.

Differentiability of the potential along the open segment suffices, even for a pointwise metric.
The energy identity makes the squared speed integrable without assuming its continuity. -/
theorem pathELength_neg_mgradient_le_of_lojasiewicz :
    Manifold.pathELength I γ a b ≤ ENNReal.ofReal
      (((f (γ a) - c) ^ (1 - θ) - (f (γ b) - c) ^ (1 - θ)) / (c₀ * (1 - θ))) := by
  rcases lt_or_ge a b with hab | hba
  case inr => simp [pathELength_eq_zero_of_le hba]
  set e : ℝ → ℝ := fun t ↦ f (γ t) - c
  set g : ℝ → ℝ := fun t ↦ ‖mgradient I f (γ t)‖
  have hec : ContinuousOn e (Icc a b) := hfc.sub continuousOn_const
  have hd : ∀ t ∈ Ioo a b, HasDerivWithinAt e (-g t ^ 2) (Ici t) t := by
    intro t ht
    have he := hasDerivWithinAt_comp_curve (hf t ht) (hγ t ht)
    rw [Pi.neg_apply, mvfderiv_apply_neg_mgradient] at he
    exact ((he.hasDerivAt (isOpen_Ioo.mem_nhds ht)).sub_const c).hasDerivWithinAt
  have hint := hec.integrableOn_of_hasDerivWithinAt_neg_sq hd fun _ _ ↦ norm_nonneg _
  have hspeed : EqOn (fun t ↦ ‖curveVelocity I γ t‖ₑ) (fun t ↦ ENNReal.ofReal (g t)) (Ioo a b) := by
    intro t ht
    have hU := isOpen_Ioo.mem_nhds ht
    simp only [g, ← ofReal_norm, ← curveVelocityWithin_of_mem_nhds hU,
      curveVelocityWithin_eq_of_hasMFDerivWithinAt (hγ t ht)
        (uniqueDiffWithinAt_of_mem_nhds hU), Pi.neg_apply, norm_neg]
  rw [pathELength_eq_setLIntegral_enorm_curveVelocity_Ioo,
    setLIntegral_congr_fun measurableSet_Ioo hspeed, restrict_Ioo_eq_restrict_Ioc,
    ← ofReal_integral_eq_lintegral_ofReal hint.integrable
      (Eventually.of_forall fun _ ↦ norm_nonneg _),
    ← intervalIntegral.integral_of_le hab.le]
  exact ENNReal.ofReal_le_ofReal
    (integral_le_rpow_sub_rpow_of_lojasiewicz hab.le hc₀ hθ hec hd
      (fun h ↦ sub_nonneg.mpr (hc h)) fun t ht hpos ↦ hloj t ht (sub_pos.mp hpos))

/-- For a prescribed negative gradient solution on `(a, b)` with `a < b` and `f ∘ γ` continuous
on `[a, b]`, suppose `c ≤ f (γ b)`
and `c₀ * (f (γ t) - c) ^ θ ≤ ‖grad f (γ t)‖` when `a < t < b` and `c < f (γ t)`, with `c₀ > 0`
and `θ < 1`. If `f` is differentiable along the solution, its length is at most
`(f (γ a) - c) ^ (1 - θ) / (c₀ * (1 - θ))`.
The level `c` need not be attained. For `b ≤ a` the length is zero and `ENNReal.ofReal`
truncates any negative right-hand side to zero. -/
theorem pathELength_neg_mgradient_le_rpow :
    Manifold.pathELength I γ a b ≤ ENNReal.ofReal ((f (γ a) - c) ^ (1 - θ) / (c₀ * (1 - θ))) := by
  rcases lt_or_ge a b with hab | hba
  case inr => simp [pathELength_eq_zero_of_le hba]
  refine (hγ.pathELength_neg_mgradient_le_of_lojasiewicz hfc hf hθ hc₀ hc hloj).trans
    (ENNReal.ofReal_le_ofReal ?_)
  exact div_le_div_of_nonneg_right (sub_le_self _ (Real.rpow_nonneg (sub_nonneg.mpr (hc hab)) _))
    (mul_pos hc₀ (sub_pos.mpr hθ)).le

end IsMIntegralCurveOn

section Maximal

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  {f : M → ℝ} {x p : M}

namespace ContMDiff

/-! ### Length on a finite interval of the maximal trajectory -/

/-- **Łojasiewicz's length bound.** Let `f` be `C²` and let the maximal integral curve `γ` of
`-grad f` through `x` be defined on `[a, b]`. For `a < b`, assume `c ≤ f (γ b)` and
`c₀ * (f (γ t) - c) ^ θ ≤ ‖grad f (γ t)‖` when `a < t < b` and `c < f (γ t)`, with `c₀ > 0`
and `θ < 1`.
Then the Riemannian length of `γ` on `[a, b]` is at most
`((f (γ a) - c) ^ (1 - θ) - (f (γ b) - c) ^ (1 - θ)) / (c₀ * (1 - θ))`.
For `b ≤ a` the length is zero and `ENNReal.ofReal` truncates any negative right-hand side
to zero. -/
theorem pathELength_maximalIntegralCurve_neg_mgradient_le_of_lojasiewicz
    (hf : ContMDiff I 𝓘(ℝ) 2 f) {a b c θ c₀ : ℝ} (hθ : θ < 1) (hc₀ : 0 < c₀)
    (hsub : Icc a b ⊆ maximalIntegralCurveInterval (-mgradient I f) x)
    (hc : a < b → c ≤ f (maximalIntegralCurve (-mgradient I f) x b))
    (hloj : ∀ t ∈ Ioo a b, c < f (maximalIntegralCurve (-mgradient I f) x t) →
      c₀ * (f (maximalIntegralCurve (-mgradient I f) x t) - c) ^ θ ≤
        ‖mgradient I f (maximalIntegralCurve (-mgradient I f) x t)‖) :
    Manifold.pathELength I (maximalIntegralCurve (-mgradient I f) x) a b ≤
      ENNReal.ofReal (((f (maximalIntegralCurve (-mgradient I f) x a) - c) ^ (1 - θ) -
        (f (maximalIntegralCurve (-mgradient I f) x b) - c) ^ (1 - θ)) / (c₀ * (1 - θ))) := by
  have : IsManifold I 1 M := IsManifold.of_le one_le_two
  have hγ := (isMIntegralCurveOn_maximalIntegralCurve (contMDiff_neg_mgradient_one hf)).mono hsub
  exact (hγ.mono Ioo_subset_Icc_self).pathELength_neg_mgradient_le_of_lojasiewicz
    (hf.continuous.comp_continuousOn hγ.continuousOn)
    (fun _ _ ↦ hf.mdifferentiable two_ne_zero _) hθ hc₀ hc hloj

/-- **Length bound above an energy level.** Let `f` be `C²` and let the maximal trajectory `γ` of
`-grad f` exist on `[a, b]`. For `a < b`, assume `c ≤ f (γ b)` and
`c₀ * (f (γ t) - c) ^ θ ≤ ‖grad f (γ t)‖` when `a < t < b` and `c < f (γ t)`, where `c₀ > 0`
and `θ < 1`.
Then its length is at most `(f (γ a) - c) ^ (1 - θ) / (c₀ * (1 - θ))`.
The level `c` need not be attained. For `b ≤ a` the length is zero and `ENNReal.ofReal`
truncates any negative right-hand side to zero. -/
theorem pathELength_maximalIntegralCurve_neg_mgradient_le_rpow
    (hf : ContMDiff I 𝓘(ℝ) 2 f) {a b c θ c₀ : ℝ} (hθ : θ < 1) (hc₀ : 0 < c₀)
    (hsub : Icc a b ⊆ maximalIntegralCurveInterval (-mgradient I f) x)
    (hc : a < b → c ≤ f (maximalIntegralCurve (-mgradient I f) x b))
    (hloj : ∀ t ∈ Ioo a b, c < f (maximalIntegralCurve (-mgradient I f) x t) →
      c₀ * (f (maximalIntegralCurve (-mgradient I f) x t) - c) ^ θ ≤
        ‖mgradient I f (maximalIntegralCurve (-mgradient I f) x t)‖) :
    Manifold.pathELength I (maximalIntegralCurve (-mgradient I f) x) a b ≤
      ENNReal.ofReal
        ((f (maximalIntegralCurve (-mgradient I f) x a) - c) ^ (1 - θ) / (c₀ * (1 - θ))) := by
  have : IsManifold I 1 M := IsManifold.of_le one_le_two
  have hγ := (isMIntegralCurveOn_maximalIntegralCurve (contMDiff_neg_mgradient_one hf)).mono hsub
  exact (hγ.mono Ioo_subset_Icc_self).pathELength_neg_mgradient_le_rpow
    (hf.continuous.comp_continuousOn hγ.continuousOn)
    (fun _ _ ↦ hf.mdifferentiable two_ne_zero _) hθ hc₀ hc hloj

end ContMDiff

end Maximal
