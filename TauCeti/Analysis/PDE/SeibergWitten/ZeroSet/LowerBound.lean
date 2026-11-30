/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.ConfinedLimit
public import TauCeti.Analysis.PDE.SeibergWitten.Rescaling.Compactness
public import TauCeti.Analysis.PDE.SeibergWitten.ZeroSet.Defect.BlowUp
import TauCeti.Analysis.Calculus.Equicontinuity

/-!
# The lower bound on the section away from its zeros

In the large-parameter analysis of the Seiberg–Witten equations on a symplectic four-manifold, a
solution at parameter `r` has normalized spinor `χ = α u₀ + β` and natural length scale
`h = (2 r)^(-1/2)`. Taubes's zero localization starts from a lower bound on `|α|` at a fixed
rescaled distance from the zeros of `α`: for every `δ > 0` there is `θ > 0` with `|α|² ≥ θ` at
every point whose distance to the zeros is at least `δ h`, once `r` is large. The decay of the
vacuum defect then upgrades this single threshold to localization at every threshold `σ < 1`
(`TauCeti.SeibergWitten.exists_forall_exists_dist_le_div_sqrt_of_sq_le`). This file proves the
lower bound, along any sequence of solutions in a flat chart, from rescaled compactness.

Write the spinor in a constant frame `(w₀, w₁) = (u₀, w₁)` of the positive half-spinors as
`α₀ w₀ + α₁ w₁`, so that `α = α₀` and `β = α₁ w₁`. Consider solutions at parameters `r n → ∞` and
points `x n`, blown up by `h n` about `x n`. Suppose that the blown-up fields have derivatives of
every order bounded on every ball uniformly in `n` modulo gauge, that `β → 0` after blowing up,
that the defect energy satisfies Taubes's quadratic upper bound `E_r(B_σ) ≤ C σ²` on the balls
about `x n` (`TauCeti.exists_forall_measure_closedBall_le_of_ae_le`), and that `α₀` has no zero
within distance `δ h n` of `x n`. Then `|α₀ (x n)|²` is eventually bounded below by a positive
constant (`TauCeti.SeibergWitten.exists_pos_eventually_le_norm_sq_of_ne_zero`).

The proof is by contradiction. If `α₀ (x n) → 0` along a subsequence, a further subsequence of the
blown-up fields converges in radial gauge, in every order, to a smooth solution `(b', α'₀ u₀)` of
the flat limiting equations
(`TauCeti.SeibergWitten.exists_strictMono_forall_tendstoLocallyUniformly_radialGauge_rescale`),
since the second component tends to zero. The radial gauge is one at the centre, so the limit
vanishes at the origin. The quadratic defect bound passes to the limit,
`∫_{B_R} (1 - |α'₀|²) ≤ C' R²`
(`TauCeti.SeibergWitten.setIntegral_ball_one_sub_norm_sq_le_of_tendsto`), and the sections of the
blown-up fields have no zero on the ball of radius `δ`, so by Hurwitz's theorem the limit has none
there either
(`TauCeti.SeibergWitten.forall_ne_zero_of_tendstoLocallyUniformlyOn_of_setIntegral_ball_le`), a
contradiction.

The hypotheses on the solutions, the uniform derivative bounds modulo gauge, the decay of `β` and
the quadratic defect bound, are the inputs that Taubes's coarse bounds, the rescaled elliptic
estimates and the monotonicity formula supply for actual solutions on a closed symplectic
four-manifold; they are not derived here.

## Main results

* `TauCeti.SeibergWitten.exists_pos_eventually_le_norm_sq_of_ne_zero`: along a sequence of
  large-parameter solutions, `|α|²` is eventually bounded below by a positive constant at points
  whose distance to the zeros of `α` is at least a fixed multiple of `h`.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 4 (Propositions 4.2 and 4.4).
-/

public section

open CliffordAlgebra Filter Metric Module MeasureTheory Set
open scoped Topology ContDiff

namespace TauCeti.SeibergWitten

-- The dimension `Fact` makes the oriented four-space finite-dimensional.
attribute [local instance] finiteDimensional_of_finrank_four

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]
  {e : OrthonormalBasis (Fin 4) ℝ V} {J : AlmostComplexStructure V}
  {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  (hkl : 2 + 2 = finrank ℝ V) (he : e.toBasis.orientation = o) (h₀ : J (e 0) = e 1)
  (h₂₃ : J (e 2) = e 3) (hQ : ∀ v, Q v = -‖v‖ ^ 2)
  (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2)
  (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)) {u₀ : positiveHalfSpinors o ρ}
  (hu₀ : cliffordProjection o ρ J.kahlerForm u₀ = u₀) (hu₀₁ : ‖u₀‖ = 1)

/-- A two-component solution of the flat limiting equations whose second component vanishes is a
solution `(b, α u₀)` of the flat limiting equations for its first component. -/
private theorem flat_of_flat_of_apply_one_eq_zero {w : Fin 2 → positiveHalfSpinors o ρ}
    (hw : w 0 = u₀) {b : V → V [⋀^Fin 1]→L[ℝ] ℝ} {α : V → Fin 2 → ℂ} (hα₁ : ∀ z, α z 1 = 0)
    (hflat : ∀ y, ∑ i, ∑ j, covariantDeriv b (fun z ↦ α z j) y (e i) • ρ (ι Q (e i)) (w j : W) = 0 ∧
      (alternatingFormEquiv V 2).symm (-extDeriv b y) +
          o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (-extDeriv b y)) =
        (8⁻¹ : ℝ) • J.kahlerForm -
          (2⁻¹ : ℝ) • (quadraticTwoForm o ρ hkl (∑ j, α y j • w j) : ⋀[ℝ]^2 V)) :
    (∀ y, ∑ k, covariantDeriv b (fun z ↦ α z 0) y (e k) • ρ (ι Q (e k)) u₀ = 0) ∧
      ∀ y, (alternatingFormEquiv V 2).symm (-extDeriv b y) +
          o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (-extDeriv b y)) =
        (1 / 8 : ℝ) • J.kahlerForm -
          (1 / 2 : ℝ) • (quadraticTwoForm o ρ hkl (α y 0 • u₀) : ⋀[ℝ]^2 V) := by
  refine ⟨fun y ↦ ?_, fun y ↦ ?_⟩
  · have h := (hflat y).1
    simp only [Fin.sum_univ_two, hα₁, hw, covariantDeriv_apply, fderiv_const_apply,
      zero_apply, smul_zero, add_zero, zero_smul] at h
    simpa only [covariantDeriv_apply] using h
  · have h := (hflat y).2
    rw [Fin.sum_univ_two, hα₁, zero_smul, add_zero, hw] at h
    simpa only [one_div] using h

omit [Fact (finrank ℝ V = 4)] in
/-- The section of a blown-up field in radial gauge, `z ↦ u z α (x + h z)`, is continuous, and it
has no zero on the ball of radius `δ` when `α` has none within distance `δ h` of `x`. -/
private theorem continuousOn_and_ne_zero_radialGauge_mul {b : V → V [⋀^Fin 1]→L[ℝ] ℝ}
    {α : V → ℂ} (hb : ContDiff ℝ ∞ b) (hα : ContDiff ℝ ∞ α) {x : V} {h δ : ℝ} (hh : 0 < h)
    (hZ : ∀ z ∈ ball x (δ * h), α z ≠ 0) :
    ContinuousOn (fun z ↦ radialGauge 0 (fun z ↦ h • b (x + h • z)) z * α (x + h • z))
        (ball 0 δ) ∧
      ∀ z ∈ ball (0 : V) δ, radialGauge 0 (fun z ↦ h • b (x + h • z)) z * α (x + h • z) ≠ 0 := by
  have hdil : ContDiff ℝ ∞ fun z : V ↦ x + h • z :=
    contDiff_const.add (contDiff_const.smul contDiff_id)
  refine ⟨((contDiff_radialGauge 0 ((hb.comp hdil).const_smul h)).continuous.mul
    (hα.comp hdil).continuous).continuousOn, fun z hz ↦ ?_⟩
  rw [← norm_ne_zero_iff, norm_mul, norm_radialGauge, one_mul, norm_ne_zero_iff]
  refine hZ _ ?_
  rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hh.le, mul_comm δ]
  exact mul_lt_mul_of_pos_left (mem_ball_zero_iff.1 hz) hh

include hkl he h₀ h₂₃ hQ h₂ hρ hu₀ hu₀₁ in
/-- The sequential form of `exists_pos_eventually_le_norm_sq_of_ne_zero`: under its hypotheses,
the section at the centres does not tend to zero. -/
private theorem not_tendsto_norm_nhds_zero_of_ne_zero [MeasurableSpace V] [BorelSpace V]
    {μ : Measure V} [μ.IsAddHaarMeasure] {w : Fin 2 → positiveHalfSpinors o ρ} (hw : w 0 = u₀)
    {h r : ℕ → ℝ} {x : ℕ → V} {b : ℕ → V → V [⋀^Fin 1]→L[ℝ] ℝ} {α : ℕ → Fin 2 → V → ℂ}
    {η : ℕ → V → ⋀[ℝ]^2 V} (hh : ∀ n, 0 < h n) (hr : ∀ n, h n ^ 2 * r n = 1 / 2)
    (hr_top : Tendsto r atTop atTop)
    (hb : ∀ n, ContDiff ℝ ∞ (b n)) (hα : ∀ n j, ContDiff ℝ ∞ (α n j))
    (hD : ∀ y, ∀ᶠ n in atTop, ∑ i, ∑ j,
      covariantDeriv (b n) (α n j) (x n + h n • y) (e i) • ρ (ι Q (e i)) (w j : W) = 0)
    (hF : ∀ y, ∀ᶠ n in atTop,
      (alternatingFormEquiv V 2).symm (-extDeriv (b n) (x n + h n • y)) +
          o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (-extDeriv (b n) (x n + h n • y))) =
        (r n / 4) • J.kahlerForm - (quadraticTwoForm o ρ hkl
          (((√(r n) : ℝ) : ℂ) • ∑ j, α n j (x n + h n • y) • w j) : ⋀[ℝ]^2 V) -
          η n (x n + h n • y))
    (hη : ∀ y, Tendsto (fun n ↦ h n ^ 2 • η n (x n + h n • y)) atTop (𝓝 0))
    (hFb : ∀ m R, ∃ A, ∀ n, ∀ z ∈ ball (0 : V) R,
      ‖iteratedFDeriv ℝ m (extDeriv fun z ↦ h n • b n (x n + h n • z)) z‖ ≤ A)
    (hcov : ∀ m R, ∃ C, ∀ n j, ∀ z ∈ ball (0 : V) R,
      ‖iteratedCovariantDeriv (fun z ↦ h n • b n (x n + h n • z))
        (fun z ↦ α n j (x n + h n • z)) m z‖ ≤ C)
    (hβ : ∀ y, Tendsto (fun n ↦ ‖α n 1 (x n + h n • y)‖) atTop (𝓝 0))
    {C c₀ σ₀ : ℝ} (hC : 0 ≤ C) (hσ₀ : 0 < σ₀)
    (hbound : ∀ᶠ n in atTop, ∀ σ, c₀ / √(r n) ≤ σ → σ ≤ σ₀ →
      defectMeasure μ (r n) (α n 0) (α n 1) (closedBall (x n) σ) ≤ ENNReal.ofReal (C * σ ^ 2))
    {δ : ℝ} (hδ : 0 < δ) (hZ : ∀ᶠ n in atTop, ∀ z ∈ ball (x n) (δ * h n), α n 0 z ≠ 0) :
    ¬Tendsto (fun n ↦ ‖α n 0 (x n)‖) atTop (𝓝 0) := by
  intro hlim
  -- A subsequence `N` of the blown-up fields converges in radial gauge, in every order, to a
  -- smooth solution of the flat limiting equations.
  obtain ⟨N, hN, b', α', hb', hα', -, hconvα, hflat⟩ :=
    exists_strictMono_forall_tendstoLocallyUniformly_radialGauge_rescale hkl (⇑e) w J.kahlerForm
      hr hb hα hD hF hη hFb hcov
  set G : ℕ → V → Fin 2 → ℂ := fun n z j ↦
    radialGauge 0 (fun z ↦ h (N n) • b (N n) (x (N n) + h (N n) • z)) z *
      α (N n) j (x (N n) + h (N n) • z) with hG_def
  have hG : TendstoLocallyUniformly G α' atTop :=
    tendstoLocallyUniformly_iteratedFDeriv_zero_iff.1 (hconvα 0)
  -- The radial gauge has modulus one, so it does not change the moduli of the sections.
  have hGj (z : V) (j : Fin 2) : Tendsto (fun n ↦ ‖α (N n) j (x (N n) + h (N n) • z)‖) atTop
      (𝓝 ‖α' z j‖) := by
    simpa [hG_def, norm_radialGauge] using (((continuous_apply j).tendsto _).comp
      ((tendstoLocallyUniformlyOn_univ.2 hG).tendsto_at (mem_univ z))).norm
  -- The second component of the limit vanishes, and the first vanishes at the origin, where the
  -- radial gauge is one.
  have hα'₁ (z : V) : α' z 1 = 0 :=
    norm_eq_zero.1 (tendsto_nhds_unique (hGj z 1) ((hβ z).comp hN.tendsto_atTop))
  have hα'₀ : α' 0 0 = 0 := norm_eq_zero.1 (tendsto_nhds_unique (hGj 0 0)
    (by simpa only [Function.comp_def, smul_zero, add_zero] using hlim.comp hN.tendsto_atTop))
  obtain ⟨hD', hF'⟩ := flat_of_flat_of_apply_one_eq_zero hkl hw hα'₁ hflat
  -- The quadratic defect bound passes to the limit.
  have hdefect (R : ℝ) (hR : 1 ≤ R) : ∫ z in ball 0 R, (1 - ‖α' z 0‖ ^ 2) ∂μ ≤
      8 * C * (1 + 2 * c₀ ^ 2) * R ^ 2 :=
    setIntegral_ball_one_sub_norm_sq_le_of_tendsto (l := atTop) Fact.out hC hσ₀ hR
      (r := r ∘ N) (h := h ∘ N) (x := x ∘ N) (φ := fun n ↦ α (N n) 0) (β := fun n ↦ α (N n) 1)
      (fun n ↦ hh (N n)) (fun n ↦ hr (N n)) (hr_top.comp hN.tendsto_atTop)
      (fun n ↦ (hα (N n) 0).continuous.aestronglyMeasurable)
      (fun n ↦ (hα (N n) 1).continuous.aestronglyMeasurable) (fun z _ ↦ hGj z 0)
      (fun z _ ↦ (hβ z).comp hN.tendsto_atTop)
      (by simpa only [Function.comp_apply, smul_zero, add_zero] using
        hN.tendsto_atTop.eventually hbound)
  -- The blown-up sections have no zero on the ball of radius `δ`, so neither has the limit.
  have hFU : ∃ᶠ n in atTop, ContinuousOn (fun z ↦ G n z 0) (ball 0 δ) ∧
      ∀ z ∈ ball (0 : V) δ, G n z 0 ≠ 0 :=
    (hN.tendsto_atTop.eventually hZ).frequently.mono fun n hn ↦
      continuousOn_and_ne_zero_radialGauge_mul (hb (N n)) (hα (N n) 0) (hh (N n)) hn
  exact forall_ne_zero_of_tendstoLocallyUniformlyOn_of_setIntegral_ball_le hkl he h₀ h₂₃ hQ h₂ hρ
    hu₀ hu₀₁ (μ := μ) hb' (differentiable_pi.1 (hα'.differentiable (by simp)) 0) hD' hF'
    (y₀ := 0) hdefect isOpen_ball
    ((Pi.uniformContinuous_proj _ 0).comp_tendstoLocallyUniformly hG).tendstoLocallyUniformlyOn
    hFU 0 (mem_ball_self hδ) hα'₀

include hkl he h₀ h₂₃ hQ h₂ hρ hu₀ hu₀₁ in
/-- **The section is bounded below away from its zeros.** Let `e` be a positively oriented unitary
frame of `V = ℂ_base × ℂ_normal`, `J e₀ = e₁` and `J e₂ = e₃`, `u₀` a unit spinor of the canonical
line and `(w₀, w₁) = (u₀, w₁)` a frame of the positive half-spinors. Let `(b n, ∑ⱼ αₙⱼ wⱼ)` be
smooth fields at parameters `r n → ∞`, with scales `h n > 0`, `h n ^ 2 * r n = 1 / 2`, blown up
about points `x n`: `Bₙ z = h n • b n (x n + h n • z)`, `Aₙⱼ z = αₙⱼ (x n + h n • z)`. Suppose that

* at each point `y`, for all large `n`, the fields solve the large-parameter equations
  `∑ₖ ∑ⱼ (∇_{b n} αₙⱼ)(eₖ) c(eₖ) wⱼ = 0`, `F + ⋆F = (r n / 4) ω - q(√(r n) ∑ⱼ αₙⱼ wⱼ) - η n` at
  `x n + h n • y`, with blown-up forcing `h n ^ 2 • η n (x n + h n • y) → 0`;
* on every ball about the origin, the derivatives of every order of the blown-up curvatures `dBₙ`
  and the iterated covariant derivatives of every order of the `Aₙⱼ` are bounded uniformly in `n`
  and `j`;
* the second component tends to zero after blowing up, `|Aₙ₁ y| → 0` for every `y`;
* eventually the defect energy `E_{r n}(B_σ) = (r n / 4) ∫_{B_σ} |1 - |αₙ₀|² - |αₙ₁|²|` of the
  closed balls about `x n` is at most `C σ²` for every radius `c₀ / √(r n) ≤ σ ≤ σ₀`;
* eventually `αₙ₀` has no zero within distance `δ h n` of `x n`, for a fixed `δ > 0`.

Then `|αₙ₀ (x n)|²` is eventually bounded below by a positive constant. -/
theorem exists_pos_eventually_le_norm_sq_of_ne_zero [MeasurableSpace V] [BorelSpace V]
    {μ : Measure V} [μ.IsAddHaarMeasure] {w : Fin 2 → positiveHalfSpinors o ρ} (hw : w 0 = u₀)
    {h r : ℕ → ℝ} {x : ℕ → V} {b : ℕ → V → V [⋀^Fin 1]→L[ℝ] ℝ} {α : ℕ → Fin 2 → V → ℂ}
    {η : ℕ → V → ⋀[ℝ]^2 V} (hh : ∀ n, 0 < h n) (hr : ∀ n, h n ^ 2 * r n = 1 / 2)
    (hr_top : Tendsto r atTop atTop)
    (hb : ∀ n, ContDiff ℝ ∞ (b n)) (hα : ∀ n j, ContDiff ℝ ∞ (α n j))
    (hD : ∀ y, ∀ᶠ n in atTop, ∑ i, ∑ j,
      covariantDeriv (b n) (α n j) (x n + h n • y) (e i) • ρ (ι Q (e i)) (w j : W) = 0)
    (hF : ∀ y, ∀ᶠ n in atTop,
      (alternatingFormEquiv V 2).symm (-extDeriv (b n) (x n + h n • y)) +
          o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (-extDeriv (b n) (x n + h n • y))) =
        (r n / 4) • J.kahlerForm - (quadraticTwoForm o ρ hkl
          (((√(r n) : ℝ) : ℂ) • ∑ j, α n j (x n + h n • y) • w j) : ⋀[ℝ]^2 V) -
          η n (x n + h n • y))
    (hη : ∀ y, Tendsto (fun n ↦ h n ^ 2 • η n (x n + h n • y)) atTop (𝓝 0))
    (hFb : ∀ m R, ∃ A, ∀ n, ∀ z ∈ ball (0 : V) R,
      ‖iteratedFDeriv ℝ m (extDeriv fun z ↦ h n • b n (x n + h n • z)) z‖ ≤ A)
    (hcov : ∀ m R, ∃ C, ∀ n j, ∀ z ∈ ball (0 : V) R,
      ‖iteratedCovariantDeriv (fun z ↦ h n • b n (x n + h n • z))
        (fun z ↦ α n j (x n + h n • z)) m z‖ ≤ C)
    (hβ : ∀ y, Tendsto (fun n ↦ ‖α n 1 (x n + h n • y)‖) atTop (𝓝 0))
    {C c₀ σ₀ : ℝ} (hC : 0 ≤ C) (hσ₀ : 0 < σ₀)
    (hbound : ∀ᶠ n in atTop, ∀ σ, c₀ / √(r n) ≤ σ → σ ≤ σ₀ →
      defectMeasure μ (r n) (α n 0) (α n 1) (closedBall (x n) σ) ≤ ENNReal.ofReal (C * σ ^ 2))
    {δ : ℝ} (hδ : 0 < δ) (hZ : ∀ᶠ n in atTop, ∀ z ∈ ball (x n) (δ * h n), α n 0 z ≠ 0) :
    ∃ θ > 0, ∀ᶠ n in atTop, θ ≤ ‖α n 0 (x n)‖ ^ 2 := by
  by_contra! H
  -- Along a subsequence `ψ`, the section at the centres tends to zero.
  obtain ⟨ψ, hψ, hψα⟩ := extraction_forall_of_frequently
    (P := fun m n ↦ ‖α n 0 (x n)‖ < 1 / (m + 1)) fun m ↦ (H _ (by positivity)).mono
      fun n hn ↦ lt_of_pow_lt_pow_left₀ 2 (by positivity) hn
  have hψ' := hψ.tendsto_atTop
  refine not_tendsto_norm_nhds_zero_of_ne_zero hkl he h₀ h₂₃ hQ h₂ hρ hu₀ hu₀₁ (μ := μ) hw
    (h := h ∘ ψ) (r := r ∘ ψ) (x := x ∘ ψ) (b := b ∘ ψ) (α := α ∘ ψ) (η := η ∘ ψ)
    (fun n ↦ hh (ψ n)) (fun n ↦ hr (ψ n)) (hr_top.comp hψ') (fun n ↦ hb (ψ n))
    (fun n j ↦ hα (ψ n) j) (fun y ↦ hψ'.eventually (hD y)) (fun y ↦ hψ'.eventually (hF y))
    (fun y ↦ (hη y).comp hψ')
    (fun m R ↦ (hFb m R).imp fun _ hA n ↦ hA (ψ n))
    (fun m R ↦ (hcov m R).imp fun _ hC n ↦ hC (ψ n)) (fun y ↦ (hβ y).comp hψ') hC hσ₀
    (hψ'.eventually hbound) hδ (hψ'.eventually hZ) ?_
  exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ (hψα n).le)
    tendsto_one_div_add_atTop_nhds_zero_nat

end TauCeti.SeibergWitten
