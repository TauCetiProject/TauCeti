/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.ConfinedLimit
public import TauCeti.Analysis.PDE.SeibergWitten.Rescaling.Compactness
public import TauCeti.Analysis.PDE.SeibergWitten.ZeroSet.Defect.BlowUp
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Blow-ups far from the zeros tend to the vacuum

In the large-parameter analysis of the Seiberg–Witten equations on a symplectic four-manifold, a
solution at parameter `r` has normalized spinor `χ = α u₀ + β v₀`, where `u₀` spans the canonical
line and `v₀` its complement, and the natural length scale is `h = (2 r)^(-1/2)`. Taubes's zero
localization needs a lower bound on `|α|` at points whose distance to the zero set of `α` is a
large multiple of `h`. This file proves it in sequential form, in a flat chart `V`: if the
blown-up sections `z ↦ α (x + h • z)` have no zeros on balls whose radius tends to infinity, then
`|α (x)| → 1` (`TauCeti.SeibergWitten.tendsto_norm_of_eventually_ne_zero_rescale`).

The proof is by blowing up. Along a subsequence the blown-up fields converge modulo gauge, in all
orders, to a smooth solution of the unforced flat limiting equations
(`TauCeti.SeibergWitten.exists_strictMono_forall_tendstoLocallyUniformly_radialGauge_rescale`).
Taubes's coarse bounds `|α|² ≤ 1 + K / r` and `|β|² ≤ K / r` make the limit a pair `(b, α u₀)`
with `|α| ≤ 1`, and his quadratic bound on the defect energy gives the limit a defect
`1 - |α|²` of quadratic growth
(`TauCeti.SeibergWitten.setIntegral_ball_one_sub_norm_sq_le_of_tendsto`).
Since the approximants have no zeros on larger and larger balls, Hurwitz's theorem for flat pairs
shows that the limit has no zeros at all
(`TauCeti.SeibergWitten.forall_ne_zero_of_tendstoLocallyUniformlyOn_of_setIntegral_ball_le`), and
a zero-free flat limit of quadratic defect growth is the vacuum, `|α| = 1`
(`TauCeti.SeibergWitten.norm_eq_one_and_eq_neg_phaseForm_of_sum_covariantDeriv_smul_eq_zero`). The
radial gauge preserves norms, so `|α (x)|` tends to `1` along the subsequence, hence along the
whole sequence.

This is the sequential form of the single-threshold lower bound that
`TauCeti.Analysis.PDE.SeibergWitten.ZeroSet.DecayLocalization` upgrades to localization at every
threshold: arguing by contradiction along a sequence, for a class of solutions satisfying the
hypotheses with uniform constants and every `θ < 1`, there are `ρ` and `r₀` such that `|α (x)|² ≥ θ`
whenever `r ≥ r₀` and the ball of radius `ρ / √r` about `x` misses the zeros of `α`.

The analytic inputs are hypotheses: the equations at each point of the blown-up picture for all
large indices, uniform bounds on all derivatives of the blown-up curvatures and covariant
derivatives (from elliptic regularity), the coarse pointwise bounds, and the quadratic upper bound
on the defect energy from monotonicity
(`TauCeti.exists_forall_measure_closedBall_le_of_ae_le`).

## Main results

* `TauCeti.SeibergWitten.tendsto_norm_of_eventually_ne_zero_rescale`: blow-ups whose zero-free
  radius tends to infinity have `|α (x)| → 1`.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 4 (Propositions 4.2 and 4.4).
-/

public section

open CliffordAlgebra Filter Metric Module Set
open scoped Topology

namespace TauCeti.SeibergWitten

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]

-- The dimension `Fact` makes the oriented four-space finite-dimensional.
attribute [local instance] finiteDimensional_of_finrank_four

variable {e : OrthonormalBasis (Fin 4) ℝ V} {J : AlmostComplexStructure V}
  {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  (hkl : 2 + 2 = finrank ℝ V) (he : e.toBasis.orientation = o) (h₀ : J (e 0) = e 1)
  (h₂₃ : J (e 2) = e 3) (hQ : ∀ v, Q v = -‖v‖ ^ 2)
  (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2)
  (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)) {u₀ : positiveHalfSpinors o ρ}
  (hu₀ : cliffordProjection o ρ J.kahlerForm u₀ = u₀) (hu₀₁ : ‖u₀‖ = 1)

/-- A solution of the flat limiting equations in the frame `(u₀, v₀)` whose second component
vanishes is a solution `(b, α u₀)` of the flat limiting equations on the canonical line. -/
private theorem flat_of_flat_of_forall_eq_zero (v₀ : positiveHalfSpinors o ρ)
    {b : V → V [⋀^Fin 1]→L[ℝ] ℝ} {α : V → Fin 2 → ℂ} (hα₁ : ∀ z, α z 1 = 0)
    (hflat : ∀ y, ∑ i, ∑ j, covariantDeriv b (fun z ↦ α z j) y (e i) •
        ρ (ι Q (e i)) ((![u₀, v₀] j : positiveHalfSpinors o ρ) : W) = 0 ∧
      (alternatingFormEquiv V 2).symm (-extDeriv b y) +
          o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (-extDeriv b y)) =
        (8⁻¹ : ℝ) • J.kahlerForm -
          (2⁻¹ : ℝ) • (quadraticTwoForm o ρ hkl (∑ j, α y j • ![u₀, v₀] j) : ⋀[ℝ]^2 V)) :
    (∀ y, ∑ k, covariantDeriv b (fun z ↦ α z 0) y (e k) • ρ (ι Q (e k)) u₀ = 0) ∧
      ∀ y, (alternatingFormEquiv V 2).symm (-extDeriv b y) +
          o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (-extDeriv b y)) =
        (1 / 8 : ℝ) • J.kahlerForm -
          (1 / 2 : ℝ) • (quadraticTwoForm o ρ hkl ((α y 0) • u₀) : ⋀[ℝ]^2 V) := by
  have h0 : (fun z ↦ α z 1) = fun _ ↦ 0 := funext hα₁
  refine ⟨fun y ↦ ?_, fun y ↦ ?_⟩
  · simpa [Fin.sum_univ_two, h0, hα₁] using (hflat y).1
  · simpa [Fin.sum_univ_two, hα₁, one_div] using (hflat y).2

include hkl he h₀ h₂₃ hQ h₂ hρ hu₀ hu₀₁ in
/-- The step of `tendsto_norm_of_eventually_ne_zero_rescale` after the extraction of a limit:
if, along indices `N n → ∞`, unit gauges `u n` times the blown-up components `(α, β)` converge
locally uniformly to a smooth solution `α'` of the flat limiting equations in the frame
`(u₀, v₀)`, the limit is the vacuum and `|α (x)| → 1` along `N`. -/
private theorem tendsto_norm_of_tendstoLocallyUniformly_mul [MeasurableSpace V] [BorelSpace V]
    {μ : MeasureTheory.Measure V} [μ.IsAddHaarMeasure] (v₀ : positiveHalfSpinors o ρ)
    {h r : ℕ → ℝ} {x : ℕ → V} {α β : ℕ → V → ℂ} {K C c₀ σ₀ : ℝ} (hh : ∀ n, 0 < h n)
    (hrh : ∀ n, h n ^ 2 * r n = 1 / 2) (hr : Tendsto r atTop atTop)
    (hα : ∀ n, Continuous (α n)) (hβ : ∀ n, Continuous (β n))
    (hα₁ : ∀ y, ∀ᶠ n in atTop, ‖α n (x n + h n • y)‖ ^ 2 ≤ 1 + K / r n)
    (hβ₁ : ∀ y, ∀ᶠ n in atTop, ‖β n (x n + h n • y)‖ ^ 2 ≤ K / r n) (hσ₀ : 0 < σ₀)
    (hbound : ∀ y, ∀ᶠ n in atTop, ∀ σ, c₀ / √(r n) ≤ σ → σ ≤ σ₀ →
      defectMeasure μ (r n) (α n) (β n) (closedBall (x n + h n • y) σ) ≤
        ENNReal.ofReal (C * σ ^ 2))
    (hZ : ∀ R, ∀ᶠ n in atTop, ∀ z ∈ ball (0 : V) R, α n (x n + h n • z) ≠ 0)
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) {u : ℕ → V → ℂ} (hu : ∀ n z, ‖u n z‖ = 1)
    (hucont : ∀ n, Continuous (u n)) {b' : V → V [⋀^Fin 1]→L[ℝ] ℝ} {α' : V → Fin 2 → ℂ}
    (hb' : ContDiff ℝ (⊤ : ℕ∞) b') (hα' : ContDiff ℝ (⊤ : ℕ∞) α')
    (hflat : ∀ y, ∑ i, ∑ j, covariantDeriv b' (fun z ↦ α' z j) y (e i) •
        ρ (ι Q (e i)) ((![u₀, v₀] j : positiveHalfSpinors o ρ) : W) = 0 ∧
      (alternatingFormEquiv V 2).symm (-extDeriv b' y) +
          o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (-extDeriv b' y)) =
        (8⁻¹ : ℝ) • J.kahlerForm -
          (2⁻¹ : ℝ) • (quadraticTwoForm o ρ hkl (∑ j, α' y j • ![u₀, v₀] j) : ⋀[ℝ]^2 V))
    (hG : TendstoLocallyUniformly
      (fun n z ↦ u n z • ![α (N n) (x (N n) + h (N n) • z), β (N n) (x (N n) + h (N n) • z)])
        α' atTop) :
    Tendsto (fun n ↦ ‖α (N n) (x (N n))‖) atTop (𝓝 1) := by
  -- The gauges are unitary, so the moduli of the blown-up components converge.
  have hnorm (j : Fin 2) (z : V) : Tendsto (fun n ↦
      ‖![α (N n) (x (N n) + h (N n) • z), β (N n) (x (N n) + h (N n) • z)] j‖)
      atTop (𝓝 ‖α' z j‖) := by
    have := (((continuous_apply j).tendsto _).comp (hG.tendsto_at z)).norm
    fin_cases j <;> simpa [norm_mul, hu] using this
  -- The coarse bounds make the second component of the limit vanish and give `|α'₀| ≤ 1`.
  have hKr : Tendsto (fun n ↦ K / r (N n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hr.comp hN)
  have hα'1 (z : V) : α' z 1 = 0 := by
    have := le_of_tendsto_of_tendsto ((hnorm 1 z).pow 2) hKr
      ((hN.eventually (hβ₁ z)).mono fun n hn ↦ by simpa using hn)
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _)))
  have hα'0 (z : V) : ‖α' z 0‖ ≤ 1 := (sq_le_one_iff₀ (norm_nonneg _)).1 <|
    le_of_tendsto_of_tendsto ((hnorm 0 z).pow 2) (by simpa using tendsto_const_nhds.add hKr)
      ((hN.eventually (hα₁ z)).mono fun n hn ↦ by simpa using hn)
  obtain ⟨hD', hF'⟩ := flat_of_flat_of_forall_eq_zero hkl v₀ hα'1 hflat
  -- The defect of the limit grows at most quadratically.
  have hgrowth (y : V) (R : ℝ) (hR : 1 ≤ R) :
      ∫ z in ball y R, (1 - ‖α' z 0‖ ^ 2) ∂μ ≤ 8 * max C 0 * (1 + 2 * c₀ ^ 2) * R ^ 2 :=
    setIntegral_ball_one_sub_norm_sq_le_of_tendsto Fact.out (le_max_right C 0) hσ₀ hR
      (fun n ↦ hh (N n)) (fun n ↦ hrh (N n)) (hr.comp hN) (φ := fun n ↦ α (N n))
      (β := fun n ↦ β (N n)) (x := fun n ↦ x (N n)) (fun n ↦ (hα _).aestronglyMeasurable)
      (fun n ↦ (hβ _).aestronglyMeasurable) (fun z _ ↦ by simpa using hnorm 0 z)
      (fun z _ ↦ by simpa [hα'1] using hnorm 1 z)
      ((hN.eventually (hbound y)).mono fun n hn σ h₁ h₂ ↦ (hn σ h₁ h₂).trans
        (ENNReal.ofReal_le_ofReal (by gcongr; exact le_max_left _ _)))
  -- The limit is the vacuum: by Hurwitz's theorem it has no zeros, since the approximants have
  -- none on large balls, and a zero-free flat limit of quadratic defect growth is the vacuum.
  have hdil (n : ℕ) : Continuous fun z : V ↦ x (N n) + h (N n) • z := by fun_prop
  have hvac := (norm_eq_one_and_eq_neg_phaseForm_of_tendstoLocallyUniformly hkl he h₀ h₂₃ hQ h₂
    hρ hu₀ hu₀₁ (μ := μ) hb' ((contDiff_pi.1 hα' 0).of_le (by simp)) hα'0 hD' hF' hgrowth
    ((Pi.uniformContinuous_proj _ 0).comp_tendstoLocallyUniformly hG) fun R ↦
      ((hN.eventually (hZ R)).mono fun n hn ↦
        ⟨((hucont n).mul ((hα (N n)).comp (hdil n))).continuousOn.congr fun z _ ↦ by simp,
          fun y hy ↦ by
            simp only [Function.comp_apply, Pi.smul_apply, Matrix.cons_val_zero, smul_eq_mul]
            exact mul_ne_zero (norm_ne_zero_iff.1 (by rw [hu]; exact one_ne_zero)) (hn y hy)⟩
        ).frequently).1
  simpa [hvac 0] using hnorm 0 0

include hkl he h₀ h₂₃ hQ h₂ hρ hu₀ hu₀₁ in
/-- **Blow-ups far from the zeros tend to the vacuum.** Let `e` be a positively oriented unitary
frame of `V = ℂ_base × ℂ_normal`, `J e₀ = e₁` and `J e₂ = e₃`, `u₀` a unit spinor of the canonical
line and `v₀` a second spinor. Let `(b n, α n u₀ + β n v₀)` be smooth fields at parameters
`r n → ∞`, with scales `h n > 0`, `h n ^ 2 * r n = 1 / 2`, blown up about points `x n`:
`Bₙ z = h n • b n (x n + h n • z)`. Suppose that

* at each point `y`, for all large `n`, the fields solve the large-parameter equations
  `∑ₖ c(eₖ) ∇_{b n, eₖ} (α n u₀ + β n v₀) = 0`,
  `F + ⋆F = (r n / 4) ω - q(√(r n) (α n u₀ + β n v₀)) - η n` at `x n + h n • y`, with blown-up
  forcing `h n ^ 2 • η n (x n + h n • y) → 0`, and satisfy the coarse bounds
  `|α n|² ≤ 1 + K / r n` and `|β n|² ≤ K / r n` there;
* on every ball about the origin and for every order, the derivatives of the blown-up curvatures
  `dBₙ` and the iterated covariant derivatives `∇ʲ_{Bₙ}` of the blown-up `α n` and `β n` are
  bounded uniformly in `n`;
* at each point `y`, for all large `n`, the defect energy satisfies Taubes's quadratic upper bound
  `E_{r n}(B_σ(x n + h n • y)) ≤ C σ²` for `c₀ / √(r n) ≤ σ ≤ σ₀`, where `σ₀ > 0`;
* the blown-up sections have no zeros on balls of radius tending to infinity: for every `R`,
  eventually `α n (x n + h n • z) ≠ 0` for `|z| < R`.

Then `|α n (x n)| → 1`. -/
theorem tendsto_norm_of_eventually_ne_zero_rescale [MeasurableSpace V] [BorelSpace V]
    {μ : MeasureTheory.Measure V} [μ.IsAddHaarMeasure] (v₀ : positiveHalfSpinors o ρ)
    {h r : ℕ → ℝ} {x : ℕ → V} {b : ℕ → V → V [⋀^Fin 1]→L[ℝ] ℝ} {α β : ℕ → V → ℂ}
    {η : ℕ → V → ⋀[ℝ]^2 V} {K C c₀ σ₀ : ℝ} (hh : ∀ n, 0 < h n)
    (hrh : ∀ n, h n ^ 2 * r n = 1 / 2) (hr : Tendsto r atTop atTop)
    (hb : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (b n)) (hα : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (α n))
    (hβ : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (β n))
    (hD : ∀ y, ∀ᶠ n in atTop, ∑ i,
      (covariantDeriv (b n) (α n) (x n + h n • y) (e i) • ρ (ι Q (e i)) (u₀ : W) +
        covariantDeriv (b n) (β n) (x n + h n • y) (e i) • ρ (ι Q (e i)) (v₀ : W)) = 0)
    (hF : ∀ y, ∀ᶠ n in atTop,
      (alternatingFormEquiv V 2).symm (-extDeriv (b n) (x n + h n • y)) +
          o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (-extDeriv (b n) (x n + h n • y))) =
        (r n / 4) • J.kahlerForm - (quadraticTwoForm o ρ hkl (((√(r n) : ℝ) : ℂ) •
          (α n (x n + h n • y) • u₀ + β n (x n + h n • y) • v₀)) : ⋀[ℝ]^2 V) -
          η n (x n + h n • y))
    (hη : ∀ y, Tendsto (fun n ↦ h n ^ 2 • η n (x n + h n • y)) atTop (𝓝 0))
    (hFb : ∀ R m, ∃ A, ∀ n, ∀ z ∈ ball (0 : V) R,
      ‖iteratedFDeriv ℝ m (extDeriv fun z ↦ h n • b n (x n + h n • z)) z‖ ≤ A)
    (hcovα : ∀ R m, ∃ A, ∀ n, ∀ z ∈ ball (0 : V) R,
      ‖iteratedCovariantDeriv (fun z ↦ h n • b n (x n + h n • z))
        (fun z ↦ α n (x n + h n • z)) m z‖ ≤ A)
    (hcovβ : ∀ R m, ∃ A, ∀ n, ∀ z ∈ ball (0 : V) R,
      ‖iteratedCovariantDeriv (fun z ↦ h n • b n (x n + h n • z))
        (fun z ↦ β n (x n + h n • z)) m z‖ ≤ A)
    (hα₁ : ∀ y, ∀ᶠ n in atTop, ‖α n (x n + h n • y)‖ ^ 2 ≤ 1 + K / r n)
    (hβ₁ : ∀ y, ∀ᶠ n in atTop, ‖β n (x n + h n • y)‖ ^ 2 ≤ K / r n)
    (hσ₀ : 0 < σ₀)
    (hbound : ∀ y, ∀ᶠ n in atTop, ∀ σ, c₀ / √(r n) ≤ σ → σ ≤ σ₀ →
      defectMeasure μ (r n) (α n) (β n) (closedBall (x n + h n • y) σ) ≤
        ENNReal.ofReal (C * σ ^ 2))
    (hZ : ∀ R, ∀ᶠ n in atTop, ∀ z ∈ ball (0 : V) R, α n (x n + h n • z) ≠ 0) :
    Tendsto (fun n ↦ ‖α n (x n)‖) atTop (𝓝 1) := by
  refine tendsto_of_subseq_tendsto fun ψ hψ ↦ ?_
  have hdil (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) fun z : V ↦ x n + h n • z :=
    contDiff_const.add (contDiff_const.smul contDiff_id)
  -- Blow up the spinor, written in the frame `(u₀, v₀)`, along the subsequence `ψ`.
  set A : ℕ → Fin 2 → V → ℂ := fun n ↦ ![α (ψ n), β (ψ n)] with hA
  obtain ⟨φ, hφ, b', α', hb', hα', -, hconvα, hflat⟩ :=
    exists_strictMono_forall_tendstoLocallyUniformly_radialGauge_rescale hkl e ![u₀, v₀]
      J.kahlerForm (h := fun n ↦ h (ψ n)) (r := fun n ↦ r (ψ n)) (x := fun n ↦ x (ψ n))
      (b := fun n ↦ b (ψ n)) (α := A) (η := fun n ↦ η (ψ n))
      (fun n ↦ hrh (ψ n)) (fun n ↦ hb (ψ n)) (fun n j ↦ by fin_cases j <;> simp [hA, hα, hβ])
      (fun y ↦ (hψ.eventually (hD y)).mono fun n hn ↦ by simpa [hA, Fin.sum_univ_two] using hn)
      (fun y ↦ (hψ.eventually (hF y)).mono fun n hn ↦ by simpa [hA, Fin.sum_univ_two] using hn)
      (fun y ↦ (hη y).comp hψ) (fun R m ↦ (hFb R m).imp fun _ hB n ↦ hB (ψ n)) fun R m ↦ by
        obtain ⟨A₁, hA₁⟩ := hcovα R m
        obtain ⟨A₂, hA₂⟩ := hcovβ R m
        refine ⟨max A₁ A₂, fun n j z hz ↦ ?_⟩
        fin_cases j
        · simpa [hA] using (hA₁ (ψ n) z hz).trans (le_max_left _ _)
        · simpa [hA] using (hA₂ (ψ n) z hz).trans (le_max_right _ _)
  -- The blown-up fields in radial gauge converge locally uniformly to the limit.
  have hG := (continuousMultilinearCurryFin0 ℝ V (Fin 2 → ℂ)).isometry.uniformContinuous
    |>.comp_tendstoLocallyUniformly (hconvα 0)
  simp only [iteratedFDeriv_zero_eq_comp, Function.comp_def, LinearIsometryEquiv.apply_symm_apply]
    at hG
  refine ⟨φ, tendsto_norm_of_tendstoLocallyUniformly_mul hkl he h₀ h₂₃ hQ h₂ hρ hu₀ hu₀₁ v₀ hh hrh
    hr (fun n ↦ (hα n).continuous) (fun n ↦ (hβ n).continuous) hα₁ hβ₁ hσ₀ hbound hZ
    (hψ.comp hφ.tendsto_atTop) (fun n ↦ norm_radialGauge 0 _)
    (fun n ↦ (contDiff_radialGauge (r := ⊤) 0
      (((hb (ψ (φ n))).comp (hdil (ψ (φ n)))).const_smul (h (ψ (φ n))))).continuous) hb' hα' hflat
    ?_⟩
  convert hG using 3 with n z
  ext j
  fin_cases j <;> simp [hA]

end TauCeti.SeibergWitten
