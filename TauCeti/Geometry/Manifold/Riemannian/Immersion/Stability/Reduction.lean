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
already gives strict stability, with `κ = λ / (1 + c₀ + λ)`: it gives
`λ ∫ |∇ζ|² ≤ λ Q(ζ) + c₀ λ W(ζ) ≤ (λ + c₀) Q(ζ)`, and adding `λ W(ζ) ≤ Q(ζ)` bounds
`λ (∫ |∇ζ|² + W(ζ))` by `(1 + c₀ + λ) Q(ζ)`. Conversely strict stability gives the weaker
inequality with `λ = κ`. This is Simon's reduction, here with the curvature bound in integrated
form. It holds for each test separately, which matters when the weaker inequality is only known for
some tests, for instance those vanishing on the singular set.

The reduction assumes the gradient term of the test integrable. For a `C¹` map with
`‖df‖ ≤ 1`, continuous Riemannian metrics and finite area over compact ambient sets, this
follows from `TauCeti.Manifold.integrable_norm_sq_mgradient_comp_of_hasCompactSupport`. The
converse needs no integrability. The weighted mass `W(ζ)` is `TauCeti.ambientTestWeightMass`.

## Main results

* `CovariantDerivative.ambientTest_strictStability_of_weighted`: the reduction for one test.
* `CovariantDerivative.isAmbientStrictlyStableWith_of_weighted`: the reduction for all tests.
* `CovariantDerivative.IsAmbientStrictlyStableWith.weighted`: strict stability with constant `κ`
  gives the weighted inequality with `λ = κ`.
* `CovariantDerivative.IsAmbientStrictlyStable.ambientTestWeightMass_ne_top`: strict stability
  gives finite weighted mass for every test.
* `CovariantDerivative.isAmbientStrictlyStable_iff_weighted`: under gradient integrability and
  the integrated curvature bound, strict stability is equivalent to the weighted inequality for
  some `λ > 0`.

## References

* Leon Simon, *Stable minimal hypersurfaces in ℝ^(N+1+ℓ) with singular set an arbitrary closed
  K ⊂ {0} × ℝ^ℓ*, Annals of Mathematics 197 (2023),
  [doi:10.4007/annals.2023.197.3.4](https://doi.org/10.4007/annals.2023.197.3.4); locators are
  to [arXiv:2101.06401v2](https://arxiv.org/abs/2101.06401v2): §1, inequality (1.2), and 4.12
  with the lines after it, pp. 21–22.
-/

public noncomputable section

open Bundle MeasureTheory Set TauCeti.Manifold
open scoped ContDiff Manifold ENNReal NNReal

namespace TauCeti

/-- **The reduction, for real numbers.** Let `D` be a Dirichlet energy, `k` a curvature term, `R` a
Ricci term and `W` a weighted mass. If `k + l W + R ≤ D` and `k + R ≤ c₀ W` with `l, c₀ ≥ 0`, then
`k + κ (D + W) + R ≤ D` for `κ = l / (1 + c₀ + l)`. -/
private theorem add_mul_add_le_of_weighted {D k R W c₀ l : ℝ} (hl : 0 ≤ l) (hc₀ : 0 ≤ c₀)
    (h₁ : k + l * W + R ≤ D) (h₂ : k + R ≤ c₀ * W) :
    k + l / (1 + c₀ + l) * (D + W) + R ≤ D := by
  have h : l / (1 + c₀ + l) * (D + W) ≤ D - k - R := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h₁ hc₀, mul_le_mul_of_nonneg_left h₂ hl]
  linarith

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

/-- **Reduction to a weighted inequality, for one test.** Suppose the gradient term of the test `ζ`
is integrable and the curvature term is controlled by the weight,
`∫ |A|² ζ² + ∫ Ric(ν, ν) ζ² ≤ c₀ ∫ w⁻² ζ²`. If `ζ` satisfies the weaker inequality
`∫ |A|² ζ² + l ∫ w⁻² ζ² + ∫ Ric(ν, ν) ζ² ≤ ∫ |∇ζ|²`, then it satisfies the strict stability
inequality with weight `w` and constant `l / (1 + c₀ + l)`. -/
theorem ambientTest_strictStability_of_weighted {ζ : N → ℝ} {w : C(N, ℝ≥0)} {c₀ l : ℝ≥0}
    (hG : Integrable (fun x ↦ ‖mgradient I (ζ ∘ f) x‖ ^ 2) μ)
    (hc : (ambientTestSecondFundamentalEnergy (I := I) cov f μ ζ : EReal) +
        (↑(∫ x, cov.normalRicciTrace (I := I) f x * ζ (f x) ^ 2 ∂μ) : EReal) ≤
        ((c₀ * ambientTestWeightMass f μ w ζ : ℝ≥0∞) : EReal))
    (h : ((ambientTestSecondFundamentalEnergy (I := I) cov f μ ζ +
        l * ambientTestWeightMass f μ w ζ : ℝ≥0∞) : EReal) +
        (↑(∫ x, cov.normalRicciTrace (I := I) f x * ζ (f x) ^ 2 ∂μ) : EReal) ≤
        (↑(∫ x, ‖mgradient I (ζ ∘ f) x‖ ^ 2 ∂μ) : EReal)) :
    ((ambientTestSecondFundamentalEnergy (I := I) cov f μ ζ +
        ((l / (1 + c₀ + l) : ℝ≥0) : ℝ≥0∞) * ambientTestWeightedEnergy I f μ w ζ : ℝ≥0∞) : EReal) ≤
      (ambientTestDirichletSubRicci (I := I) cov f μ ζ : EReal) := by
  have hD : 0 ≤ ∫ x, ‖mgradient I (ζ ∘ f) x‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  rw [ambientTestDirichletSubRicci_def, EReal.coe_sub,
    EReal.le_sub_iff_add_le (.inl (by simp)) (.inl (by simp)),
    ambientTestWeightedEnergy_eq_ofReal_integral_add_weightMass hG]
  generalize ambientTestSecondFundamentalEnergy (I := I) cov f μ ζ = K at hc h ⊢
  generalize ambientTestWeightMass f μ w ζ = Wm at hc h ⊢
  generalize ∫ x, cov.normalRicciTrace (I := I) f x * ζ (f x) ^ 2 ∂μ = R at hc h ⊢
  generalize ∫ x, ‖mgradient I (ζ ∘ f) x‖ ^ 2 ∂μ = D at hD h ⊢
  rcases eq_zero_or_pos l with rfl | hl
  · simpa using h
  -- The weaker inequality forces the curvature term and the weighted mass to be finite.
  have hfin : K + l * Wm ≠ ⊤ := by
    intro htop
    rw [htop, EReal.coe_ennreal_top, EReal.top_add_coe] at h
    exact EReal.coe_ne_top D (top_le_iff.1 h)
  lift K to ℝ≥0 using fun hK ↦ hfin (by rw [hK, top_add])
  lift Wm to ℝ≥0 using fun hW ↦ hfin (by
    rw [hW, ENNReal.mul_top (by exact_mod_cast hl.ne'), add_top])
  lift D to ℝ≥0 using hD
  -- Everything is now a nonnegative real, and the reduction is the real inequality.
  simp only [ENNReal.ofReal_coe_nnreal, ← ENNReal.coe_mul, ← ENNReal.coe_add,
    EReal.coe_nnreal_eq_coe_real] at hc h ⊢
  exact_mod_cast add_mul_add_le_of_weighted l.coe_nonneg c₀.coe_nonneg (by exact_mod_cast h)
    (by exact_mod_cast hc)

/-- **Reduction to a weighted inequality.** Suppose the gradient term of every test is
integrable and the curvature term is controlled by the weight,
`∫ |A|² ζ² + ∫ Ric(ν, ν) ζ² ≤ c₀ ∫ w⁻² ζ²`. If every test satisfies the weaker inequality
`∫ |A|² ζ² + l ∫ w⁻² ζ² + ∫ Ric(ν, ν) ζ² ≤ ∫ |∇ζ|²` with `l > 0`, then the hypersurface is strictly
stable with weight `w` and constant `l / (1 + c₀ + l)`. -/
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
    IsAmbientStrictlyStableWith (I := I) cov f μ w (l / (1 + c₀ + l)) :=
  (isAmbientStrictlyStableWith_def ..).2 ⟨by positivity, fun ζ hζ ↦
    ambientTest_strictStability_of_weighted cov (hG ζ hζ) (hc ζ hζ) (h ζ hζ)⟩

/-- Strict stability with constant `κ` gives the weighted inequality with `l = κ`. -/
theorem IsAmbientStrictlyStableWith.weighted {w : C(N, ℝ≥0)} {κ : ℝ≥0}
    (hs : IsAmbientStrictlyStableWith (I := I) cov f μ w κ)
    (ζ : C^∞⟮J, N; ℝ⟯) (hζ : HasCompactSupport ζ) :
    ((ambientTestSecondFundamentalEnergy (I := I) cov f μ ζ +
      κ * ambientTestWeightMass f μ w ζ : ℝ≥0∞) : EReal) +
      (↑(∫ x, cov.normalRicciTrace (I := I) f x * ζ (f x) ^ 2 ∂μ) : EReal) ≤
      (↑(∫ x, ‖mgradient I (ζ ∘ f) x‖ ^ 2 ∂μ) : EReal) := by
  refine le_trans ?_ ((isAmbientStrictlyStableWith_iff_add_ricci cov).1 hs |>.2 ζ hζ)
  refine add_le_add_left (EReal.coe_ennreal_le_coe_ennreal_iff.2 ?_) _
  gcongr
  exact ambientTestWeightMass_le_ambientTestWeightedEnergy

/-- For a strictly stable hypersurface every test has finite inverse-square weighted mass. A single
test with infinite mass shows that a hypersurface is not strictly stable. -/
theorem IsAmbientStrictlyStable.ambientTestWeightMass_ne_top {w : C(N, ℝ≥0)}
    (hs : IsAmbientStrictlyStable (I := I) cov f μ w) (ζ : C^∞⟮J, N; ℝ⟯)
    (hζ : HasCompactSupport ζ) : ambientTestWeightMass f μ w ζ ≠ ⊤ := by
  obtain ⟨κ, hκ⟩ := (isAmbientStrictlyStable_def cov f μ w).1 hs
  intro htop
  have h := hκ.weighted cov ζ hζ
  rw [htop, ENNReal.mul_top (by
    exact_mod_cast ((isAmbientStrictlyStableWith_def cov f μ w κ).1 hκ).1.ne'), add_top,
    EReal.coe_ennreal_top, EReal.top_add_coe] at h
  exact EReal.coe_ne_top _ (top_le_iff.1 h)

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
    exact ⟨κ, ((isAmbientStrictlyStableWith_def cov f μ w κ).1 hκ).1, hκ.weighted cov⟩
  · rintro ⟨l, hl, h⟩
    exact ⟨_, isAmbientStrictlyStableWith_of_weighted cov hl hG hc h⟩

end CovariantDerivative
