/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Immersion.Stability.Ambient

/-!
# Strict ambient stability from a weighted inequality

Let `Q(ζ) = ∫ |∇ζ|² − ∫ |A|² ζ² − ∫ Ric(ν, ν) ζ²` be the stability form of a hypersurface tested
by compactly supported ambient functions, and `W(ζ) = ∫ w⁻² ζ²` the inverse-square weighted mass.
Strict stability with weight `w` (`CovariantDerivative.IsAmbientStrictlyStableWith`) asks for
`Q(ζ) ≥ κ (∫ |∇ζ|² + W(ζ))`. If the curvature term is controlled by the weight,
`∫ (|A|² + Ric(ν, ν)) ζ² ≤ c₀ W(ζ)`, then the weaker inequality `Q(ζ) ≥ λ W(ζ)`, `λ > 0`,
already gives strict stability, with `κ = ½ min(λ, (1 + c₀/λ)⁻¹)`: it gives
`∫ |∇ζ|² ≤ Q(ζ) + c₀ W(ζ) ≤ (1 + c₀/λ) Q(ζ)`, and averaging with `Q(ζ) ≥ λ W(ζ)` bounds
`κ (∫ |∇ζ|² + W(ζ))` by `Q(ζ)`. Conversely strict stability gives the weaker inequality with
`λ = κ`. This is Simon's reduction, here with the curvature bound in integrated form.

The gradient term is assumed integrable for every test (finite area over compact ambient sets
gives this through `TauCeti.Manifold.integrable_norm_sq_mgradient_comp_of_hasCompactSupport`).

## Main definitions and results

* `TauCeti.ambientTestWeightMass`: the inverse-square weighted mass `∫ w⁻² ζ²`, in `[0, ∞]`.
* `TauCeti.ambientTestWeightedEnergy_eq_ofReal_integral_add_weightMass`: the weighted energy is
  the Dirichlet energy plus the weighted mass.
* `TauCeti.add_mul_add_le_of_weighted`: the real inequality behind the reduction.
* `CovariantDerivative.isAmbientStrictlyStableWith_of_weighted`: the reduction.
* `CovariantDerivative.isAmbientStrictlyStable_iff_weighted`: strict stability is equivalent to
  the weighted inequality for some `λ > 0`.

## References

* Leon Simon, *Stable minimal hypersurfaces in ℝ^(N+1+ℓ) with singular set an arbitrary closed
  K ⊂ {0} × ℝ^ℓ*, Annals of Mathematics 197 (2023), §1, inequality (1.2), and 4.12 with the
  lines after it, pp. 21–22,
  [doi:10.4007/annals.2023.197.3.4](https://doi.org/10.4007/annals.2023.197.3.4).
-/

public noncomputable section

open Bundle MeasureTheory Set TauCeti.Manifold
open scoped ContDiff Manifold ENNReal NNReal

namespace TauCeti

/-- **The reduction, for real numbers.** Let `D ≥ 0` be a Dirichlet energy, `k` a curvature
term, `R` a Ricci term and `W ≥ 0` a weighted mass. If `k + λ W + R ≤ D` and `k + R ≤ c₀ W` with
`λ > 0`, `c₀ ≥ 0`, then `k + κ (D + W) + R ≤ D` for `κ = ½ min(λ, (1 + c₀/λ)⁻¹)`. -/
theorem add_mul_add_le_of_weighted {D k R W c₀ l : ℝ} (hl : 0 < l) (hc₀ : 0 ≤ c₀) (hD : 0 ≤ D)
    (hW : 0 ≤ W) (h₁ : k + l * W + R ≤ D) (h₂ : k + R ≤ c₀ * W) :
    k + (min l (1 + c₀ / l)⁻¹ / 2) * (D + W) + R ≤ D := by
  set Q := D - k - R with hQ
  have hlW : l * W ≤ Q := by rw [hQ]; linarith
  have ha : 0 < 1 + c₀ / l := by positivity
  -- `D ≤ (1 + c₀/l) Q`, from `D ≤ Q + c₀ W` and `l W ≤ Q`.
  have hcW : c₀ * W ≤ c₀ / l * Q := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hl]
    nlinarith
  have hDQ : (1 + c₀ / l)⁻¹ * D ≤ Q := by
    rw [inv_mul_le_iff₀ ha]
    nlinarith
  have hm₁ : min l (1 + c₀ / l)⁻¹ ≤ l := min_le_left _ _
  have hm₂ : min l (1 + c₀ / l)⁻¹ ≤ (1 + c₀ / l)⁻¹ := min_le_right _ _
  have hD' : min l (1 + c₀ / l)⁻¹ * D ≤ Q := (mul_le_mul_of_nonneg_right hm₂ hD).trans hDQ
  have hW' : min l (1 + c₀ / l)⁻¹ * W ≤ Q := (mul_le_mul_of_nonneg_right hm₁ hW).trans hlW
  have : min l (1 + c₀ / l)⁻¹ / 2 * (D + W) ≤ Q := by nlinarith
  rw [hQ] at this
  linarith

variable {E H M G N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [MeasurableSpace M] [TopologicalSpace N]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- The inverse-square weighted mass `∫ w⁻² ζ²` of a test along the immersion, in `[0, ∞]`. The
weight may vanish, and its inverse there is infinite. -/
def ambientTestWeightMass (f : M → N) (μ : Measure M) (w : C(N, ℝ≥0)) (ζ : N → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ((w (f x) : ℝ≥0∞)⁻¹) ^ 2 * ENNReal.ofReal (ζ (f x) ^ 2) ∂μ

omit [TopologicalSpace M] in
/-- Evaluation of the inverse-square weighted mass. -/
theorem ambientTestWeightMass_def (f : M → N) (μ : Measure M) (w : C(N, ℝ≥0)) (ζ : N → ℝ) :
    ambientTestWeightMass f μ w ζ =
      ∫⁻ x, ((w (f x) : ℝ≥0∞)⁻¹) ^ 2 * ENNReal.ofReal (ζ (f x) ^ 2) ∂μ :=
  (rfl)

/-- For an integrable gradient term, the weighted energy is the Dirichlet energy plus the
inverse-square weighted mass. -/
theorem ambientTestWeightedEnergy_eq_ofReal_integral_add_weightMass {f : M → N}
    {μ : Measure M} {w : C(N, ℝ≥0)} {ζ : N → ℝ}
    (hG : Integrable (fun x ↦ ‖mgradient I (ζ ∘ f) x‖ ^ 2) μ) :
    ambientTestWeightedEnergy I f μ w ζ =
      ENNReal.ofReal (∫ x, ‖mgradient I (ζ ∘ f) x‖ ^ 2 ∂μ) + ambientTestWeightMass f μ w ζ := by
  rw [ambientTestWeightedEnergy_def, ambientTestWeightMass_def,
    lintegral_add_left' hG.aestronglyMeasurable.aemeasurable.ennreal_ofReal,
    ofReal_integral_eq_lintegral_ofReal hG (.of_forall fun _ ↦ sq_nonneg _)]

end TauCeti

namespace CovariantDerivative

open TauCeti

variable {E H M V G N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [MeasurableSpace M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [TopologicalSpace G]
  {J : ModelWithCorners ℝ V G} [TopologicalSpace N] [ChartedSpace G N]
  [T2Space N] [IsManifold J ∞ N]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  (cov : CovariantDerivative J V (TangentSpace J : N → Type _))
  [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
  {f : M → N} {μ : Measure M}

/-- **Reduction to a weighted inequality.** Suppose the gradient term of every test is
integrable and the curvature term is controlled by the weight,
`∫ |A|² ζ² + ∫ Ric(ν, ν) ζ² ≤ c₀ ∫ w⁻² ζ²`. If every test satisfies the weaker inequality
`∫ |A|² ζ² + l ∫ w⁻² ζ² + ∫ Ric(ν, ν) ζ² ≤ ∫ |∇ζ|²` with `l > 0`, then the hypersurface is strictly
stable with weight `w` and constant `½ min(l, (1 + c₀/l)⁻¹)`. -/
theorem isAmbientStrictlyStableWith_of_weighted {w : C(N, ℝ≥0)} {c₀ l : ℝ≥0} (hl : 0 < l)
    (hG : ∀ ζ : C^∞⟮J, N; ℝ⟯, HasCompactSupport ζ →
      Integrable (fun x ↦ ‖mgradient I (ζ ∘ f) x‖ ^ 2) μ)
    (hc : ∀ ζ : C^∞⟮J, N; ℝ⟯, HasCompactSupport ζ →
      (ambientTestSecondFundamentalEnergy (I := I) cov f μ ζ : EReal) +
        (↑(∫ x, cov.normalRicciTrace (I := I) f x * ζ (f x) ^ 2 ∂μ) : EReal) ≤
        ((c₀ * ambientTestWeightMass f μ w ζ : ℝ≥0∞) : EReal))
    (h : ∀ ζ : C^∞⟮J, N; ℝ⟯, HasCompactSupport ζ →
      ((ambientTestSecondFundamentalEnergy (I := I) cov f μ ζ +
        l * ambientTestWeightMass f μ w ζ : ℝ≥0∞) : EReal) +
        (↑(∫ x, cov.normalRicciTrace (I := I) f x * ζ (f x) ^ 2 ∂μ) : EReal) ≤
        (↑(∫ x, ‖mgradient I (ζ ∘ f) x‖ ^ 2 ∂μ) : EReal)) :
    IsAmbientStrictlyStableWith (I := I) cov f μ w (min l (1 + c₀ / l)⁻¹ / 2) := by
  rw [isAmbientStrictlyStableWith_iff_add_ricci]
  refine ⟨by positivity, fun ζ hζ ↦ ?_⟩
  have hD : 0 ≤ ∫ x, ‖mgradient I (ζ ∘ f) x‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have h₁ := h ζ hζ
  have h₂ := hc ζ hζ
  rw [ambientTestWeightedEnergy_eq_ofReal_integral_add_weightMass (hG ζ hζ)]
  generalize ambientTestSecondFundamentalEnergy (I := I) cov f μ ζ = K at h₁ h₂ ⊢
  generalize ambientTestWeightMass f μ w ζ = Wm at h₁ h₂ ⊢
  generalize ∫ x, cov.normalRicciTrace (I := I) f x * ζ (f x) ^ 2 ∂μ = R at h₁ h₂ ⊢
  generalize ∫ x, ‖mgradient I (ζ ∘ f) x‖ ^ 2 ∂μ = D at hD h₁ h₂ ⊢
  -- The weaker inequality forces the curvature term and the weighted mass to be finite.
  have hfin : K + l * Wm ≠ ⊤ := by
    intro htop
    rw [htop, EReal.coe_ennreal_top, EReal.top_add_coe] at h₁
    exact EReal.coe_ne_top D (top_le_iff.1 h₁)
  have hK : K ≠ ⊤ := fun hK ↦ hfin (by rw [hK, top_add])
  have hWm : Wm ≠ ⊤ := fun hW ↦ hfin (by
    rw [hW, ENNReal.mul_top (by exact_mod_cast hl.ne'), add_top])
  have hcoe (x : ℝ) (hx : 0 ≤ x) : ((ENNReal.ofReal x : ℝ≥0∞) : EReal) = (x : EReal) := by
    rw [EReal.coe_ennreal_ofReal, max_eq_left hx]
  rw [← ENNReal.ofReal_toReal hK, ← ENNReal.ofReal_toReal hWm] at h₁ h₂ ⊢
  have hk := ENNReal.toReal_nonneg (a := K)
  have hw := ENNReal.toReal_nonneg (a := Wm)
  have hl' : (0 : ℝ) ≤ l := l.coe_nonneg
  have hc' : (0 : ℝ) ≤ c₀ := c₀.coe_nonneg
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul hl', ← ENNReal.ofReal_add hk
    (by positivity), hcoe _ (by positivity)] at h₁
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul hc', hcoe _ hk,
    hcoe _ (mul_nonneg hc' hw)] at h₂
  have key := add_mul_add_le_of_weighted (D := D) (W := Wm.toReal) (by exact_mod_cast hl) hc' hD
    hw (by exact_mod_cast h₁) (by exact_mod_cast h₂)
  have hκ : (((min l (1 + c₀ / l)⁻¹ / 2 : ℝ≥0)) : ℝ) = min (l : ℝ) (1 + c₀ / l)⁻¹ / 2 := by
    push_cast
    rfl
  have hκ₀ : (0 : ℝ) ≤ min (l : ℝ) (1 + c₀ / l)⁻¹ / 2 := by positivity
  rw [← ENNReal.ofReal_add hD hw, ← ENNReal.ofReal_coe_nnreal, hκ, ← ENNReal.ofReal_mul hκ₀,
    ← ENNReal.ofReal_add hk (by positivity), hcoe _ (by positivity)]
  exact_mod_cast key

/-- Strict stability with constant `κ` gives the weighted inequality with `l = κ`. -/
theorem IsAmbientStrictlyStableWith.weighted {w : C(N, ℝ≥0)} {κ : ℝ≥0}
    (hs : IsAmbientStrictlyStableWith (I := I) cov f μ w κ)
    (hG : ∀ ζ : C^∞⟮J, N; ℝ⟯, HasCompactSupport ζ →
      Integrable (fun x ↦ ‖mgradient I (ζ ∘ f) x‖ ^ 2) μ)
    (ζ : C^∞⟮J, N; ℝ⟯) (hζ : HasCompactSupport ζ) :
    ((ambientTestSecondFundamentalEnergy (I := I) cov f μ ζ +
      κ * ambientTestWeightMass f μ w ζ : ℝ≥0∞) : EReal) +
      (↑(∫ x, cov.normalRicciTrace (I := I) f x * ζ (f x) ^ 2 ∂μ) : EReal) ≤
      (↑(∫ x, ‖mgradient I (ζ ∘ f) x‖ ^ 2 ∂μ) : EReal) := by
  refine le_trans ?_ ((isAmbientStrictlyStableWith_iff_add_ricci cov).1 hs |>.2 ζ hζ)
  refine add_le_add_left (EReal.coe_ennreal_le_coe_ennreal_iff.2 ?_) _
  rw [ambientTestWeightedEnergy_eq_ofReal_integral_add_weightMass (hG ζ hζ)]
  gcongr
  exact le_add_self

/-- **Simon's reduction.** If the gradient term of every test is integrable and the curvature
term is controlled by the weight, `∫ |A|² ζ² + ∫ Ric(ν, ν) ζ² ≤ c₀ ∫ w⁻² ζ²`, then the hypersurface
is strictly stable with weight `w` exactly when for some `l > 0` every test satisfies
`∫ |A|² ζ² + l ∫ w⁻² ζ² + ∫ Ric(ν, ν) ζ² ≤ ∫ |∇ζ|²`. -/
theorem isAmbientStrictlyStable_iff_weighted {w : C(N, ℝ≥0)} {c₀ : ℝ≥0}
    (hG : ∀ ζ : C^∞⟮J, N; ℝ⟯, HasCompactSupport ζ →
      Integrable (fun x ↦ ‖mgradient I (ζ ∘ f) x‖ ^ 2) μ)
    (hc : ∀ ζ : C^∞⟮J, N; ℝ⟯, HasCompactSupport ζ →
      (ambientTestSecondFundamentalEnergy (I := I) cov f μ ζ : EReal) +
        (↑(∫ x, cov.normalRicciTrace (I := I) f x * ζ (f x) ^ 2 ∂μ) : EReal) ≤
        ((c₀ * ambientTestWeightMass f μ w ζ : ℝ≥0∞) : EReal)) :
    IsAmbientStrictlyStable (I := I) cov f μ w ↔
      ∃ l : ℝ≥0, 0 < l ∧ ∀ ζ : C^∞⟮J, N; ℝ⟯, HasCompactSupport ζ →
        ((ambientTestSecondFundamentalEnergy (I := I) cov f μ ζ +
          l * ambientTestWeightMass f μ w ζ : ℝ≥0∞) : EReal) +
          (↑(∫ x, cov.normalRicciTrace (I := I) f x * ζ (f x) ^ 2 ∂μ) : EReal) ≤
          (↑(∫ x, ‖mgradient I (ζ ∘ f) x‖ ^ 2 ∂μ) : EReal) := by
  rw [isAmbientStrictlyStable_def]
  constructor
  · rintro ⟨κ, hκ⟩
    exact ⟨κ, ((isAmbientStrictlyStableWith_def cov f μ w κ).1 hκ).1, hκ.weighted cov hG⟩
  · rintro ⟨l, hl, h⟩
    exact ⟨_, isAmbientStrictlyStableWith_of_weighted cov hl hG hc h⟩

end CovariantDerivative
