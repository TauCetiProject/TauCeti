/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.InternalEnergy.FirstVariation
import TauCeti.Analysis.Calculus.FDeriv.Remainder
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.OptimalTransport.Existence.Basic
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.BoltzmannEntropy
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.WeakConvergence

/-!
# The Jordan–Kinderlehrer–Otto scheme converges to a weak solution of the Fokker–Planck equation

Let `E` be a finite-dimensional real inner product space with an additive Haar measure `volume`,
such as Lebesgue measure on `ℝⁿ`, and let `V : E → ℝ` be a potential. The *Fokker–Planck energy*
of a law `ρ` of finite second moment is `Φ ρ = Ent ρ + ∫ V dρ`, with `Ent` the Boltzmann entropy
relative to `volume`. A step of the Jordan–Kinderlehrer–Otto scheme (JKO scheme) with time step
`τ > 0` from a law `μ` is a minimizer `ν` of `ρ ↦ Φ ρ + W₂ (μ, ρ) ^ 2 / (2τ)`, that is, a point of
`TauCeti.moreauYosidaResolvent Φ τ μ`. Jordan, Kinderlehrer and Otto showed that, as `τ → 0`, the
piecewise constant interpolants of the scheme converge to the solution of the Fokker–Planck
equation `∂ₜρ = Δρ + div (ρ ∇V)`. This file proves the identification half of their theorem: every
limit of the interpolants is a weak solution, in the sense that for every compactly supported `C²`
test function `ψ`,

`∫ ψ dμₜ - ∫ ψ dμ₀ = ∫₀ᵗ ∫ (Δψ - ⟪∇V, ∇ψ⟫) dμₛ ds`.

For a JKO step `ν` from `μ`, the Euler–Lagrange equation of the step
(`TauCeti.integral_inner_eq_mul_integral_laplacian_sub_of_mem_moreauYosidaResolvent`) reads
`∫ ⟪x - y, ∇ψ x⟫ dγ(x, y) = τ ∫ (Δψ - ⟪∇V, ∇ψ⟫) dν` along an optimal coupling `γ` of `ν` and `μ`.
Since `ψ x - ψ y` differs from `⟪x - y, ∇ψ x⟫` by at most `L ‖x - y‖²` when `∇ψ` is
`L`-Lipschitz, integrating against `γ` gives the discrete weak equation

`|∫ ψ dν - ∫ ψ dμ - τ ∫ (Δψ - ⟪∇V, ∇ψ⟫) dν| ≤ L W₂ (ν, μ) ^ 2`

(`TauCeti.abs_integral_sub_integral_sub_mul_le_of_mem_moreauYosidaResolvent`). Summed along a JKO
sequence, the errors add up to `L ∑ₖ W₂ (μₖ, μₖ₊₁) ^ 2`
(`TauCeti.abs_integral_sub_integral_sub_mul_sum_le_of_forall_mem_moreauYosidaResolvent`), which the
discrete energy estimate `∑ₖ W₂ (μₖ, μₖ₊₁) ^ 2 ≤ 2τ (Φ μ₀ - Φ μₙ)`
(`TauCeti.sum_dist_sq_le_of_forall_mem_moreauYosidaResolvent`) makes `O(τ)`, as soon as the
energy of the scheme stays bounded below. It does: the entropy is bounded below by minus the second
moment up to a constant (`TauCeti.WassersteinSpace.neg_mul_integral_sub_log_le_boltzmannEntropy`),
so does the potential energy of a potential whose gradient grows at most linearly, and second
moments stay bounded along a `W₂`-convergent family. The sum `τ ∑ₖ ∫ (Δψ - ⟪∇V, ∇ψ⟫) dμₖ₊₁` is
the time integral of the piecewise constant interpolant, and since `ρ ↦ ∫ f dρ` is continuous on
`P₂(E)` for a bounded continuous `f`, dominated convergence passes it to the limit
(`TauCeti.integral_sub_integral_eq_intervalIntegral_of_tendsto_moreauYosidaResolvent`).

The convergence of the interpolants is a hypothesis of the identification theorem. For an energy
that is lower semicontinuous and convex along generalized geodesics it is supplied by
`TauCeti.exists_isEVISolution_tendstoUniformlyOn_of_generalizedGeodesicallyConvex`, whose limit is
the `EVI_λ` gradient flow of the energy.

## Main results

* `TauCeti.abs_integral_sub_integral_sub_mul_le_of_mem_moreauYosidaResolvent`: a JKO step for the
  Fokker–Planck energy solves the implicit Euler step of the Fokker–Planck equation weakly, up to
  the squared length of the step.
* `TauCeti.abs_integral_sub_integral_sub_mul_sum_le_of_forall_mem_moreauYosidaResolvent`: the same
  along a JKO sequence, up to the sum of the squared lengths of the steps.
* `TauCeti.integral_sub_integral_eq_intervalIntegral_of_tendsto_moreauYosidaResolvent`: a limit of
  the interpolants of JKO schemes with time steps `τ → 0` is a weak solution of the Fokker–Planck
  equation.

## References

* R. Jordan, D. Kinderlehrer and F. Otto, *The variational formulation of the Fokker–Planck
  equation*, SIAM J. Math. Anal. 29 (1998), 1–17, Theorem 5.1 and its proof in Section 5.
* F. Santambrogio, *Optimal Transport for Applied Mathematicians*, Birkhäuser 2015, Section 8.3.
-/

public section

open MeasureTheory Filter Set InnerProductSpace
open scoped ENNReal NNReal Topology RealInnerProductSpace Gradient Laplacian Interval

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  {ψ V : E → ℝ} {C : ℝ} {τ : ℝ≥0}

omit [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [(volume : Measure E).IsAddHaarMeasure] in
/-- The first-order Taylor remainder of a function with `L`-Lipschitz derivative, written with the
gradient at the first point: `|ψ x - ψ y - ⟪x - y, ∇ψ x⟫| ≤ L ‖x - y‖²`. -/
private theorem abs_sub_sub_inner_gradient_le [CompleteSpace E] (hψ : Differentiable ℝ ψ)
    {L : ℝ≥0} (hL : LipschitzWith L (fderiv ℝ ψ)) (x y : E) :
    |ψ x - ψ y - ⟪x - y, ∇ ψ x⟫| ≤ L * ‖x - y‖ ^ 2 := by
  have h := hL.norm_add_sub_sub_fderiv_le hψ x (y - x)
  rw [add_sub_cancel, Real.norm_eq_abs] at h
  have hinner : ⟪x - y, ∇ ψ x⟫ = -fderiv ℝ ψ x (y - x) := by
    rw [real_inner_comm, inner_gradient_left, ← neg_sub y x, map_neg]
  rw [hinner, ← abs_neg, norm_sub_rev x y, sq, ← mul_assoc]
  convert h using 2
  ring

/-- **A JKO step for the Fokker–Planck energy solves the Fokker–Planck equation weakly, up to the
squared length of the step.** Let `V` be a differentiable potential whose gradient grows at most
linearly, `‖∇V x‖ ≤ C (1 + ‖x‖)`, and let `ν` be a step of time step `τ > 0` from `μ` of the
Jordan–Kinderlehrer–Otto scheme for the energy `ρ ↦ Ent ρ + ∫ V dρ`, with the Boltzmann entropy
relative to `volume`. Then for every compactly supported `C²` function `ψ` whose derivative is
`L`-Lipschitz,

`|∫ ψ dν - ∫ ψ dμ - τ (∫ Δψ dν - ∫ ⟪∇V, ∇ψ⟫ dν)| ≤ L W₂ (ν, μ) ^ 2`,

a weak form of the implicit Euler step `(ν - μ) / τ = Δν + div (ν ∇V)` of the Fokker–Planck
equation, with an error quadratic in the length of the step. -/
theorem abs_integral_sub_integral_sub_mul_le_of_mem_moreauYosidaResolvent
    (hψ : ContDiff ℝ 2 ψ) (hψc : HasCompactSupport ψ) {L : ℝ≥0}
    (hL : LipschitzWith L (fderiv ℝ ψ)) (hV : Differentiable ℝ V)
    (hV' : ∀ x, ‖∇ V x‖ ≤ C * (1 + ‖x‖)) (hτ : 0 < τ) {μ ν : WassersteinSpace 2 E}
    (hν : ν ∈ moreauYosidaResolvent (fun ρ : WassersteinSpace 2 E ↦
      boltzmannEntropy volume ((ρ : ProbabilityMeasure E) : Measure E) +
        potentialEnergy V ((ρ : ProbabilityMeasure E) : Measure E)) τ μ) :
    |∫ x, ψ x ∂((ν : ProbabilityMeasure E) : Measure E) -
        ∫ x, ψ x ∂((μ : ProbabilityMeasure E) : Measure E) -
        τ * (∫ x, Δ ψ x ∂((ν : ProbabilityMeasure E) : Measure E) -
          ∫ x, ⟪∇ V x, ∇ ψ x⟫ ∂((ν : ProbabilityMeasure E) : Measure E))| ≤
      L * dist ν μ ^ 2 := by
  obtain ⟨γ, hγ⟩ := exists_isOptimalCoupling_edist_rpow
    ((ν : ProbabilityMeasure E) : Measure E) ((μ : ProbabilityMeasure E) : Measure E) 2
  have hc := hγ.toIsCoupling
  have : IsProbabilityMeasure γ := hc.isProbabilityMeasure
  have hγ₂ : Integrable (fun z : E × E ↦ ‖z.1 - z.2‖ ^ 2) γ :=
    integrable_norm_sub_sq_of_hasFiniteMoment (hc.fst_eq ▸ ν.hasFiniteMoment)
      (hc.snd_eq ▸ μ.hasFiniteMoment)
  have hψd : Differentiable ℝ ψ := hψ.differentiable two_ne_zero
  -- `ψ` is bounded and continuous, hence integrable against every probability measure.
  obtain ⟨B, hB⟩ := hψ.continuous.bounded_above_of_compact_support hψc
  have hψi (ρ : WassersteinSpace 2 E) :
      Integrable ψ ((ρ : ProbabilityMeasure E) : Measure E) :=
    (integrable_const B).mono' hψ.continuous.aestronglyMeasurable (ae_of_all _ hB)
  have h₁ : Integrable (fun z : E × E ↦ ψ z.1) γ := hc.integrable_comp_fst (hψi ν)
  have h₂ : Integrable (fun z : E × E ↦ ψ z.2) γ := hc.integrable_comp_snd (hψi μ)
  have hinner := hc.integrable_inner_sub_comp_fst hγ₂
    ((hψ.gradient_right (m := 1) (by norm_num)).continuous.memLp_of_hasCompactSupport
      hψc.gradient)
  rw [← integral_inner_eq_mul_integral_laplacian_sub_of_mem_moreauYosidaResolvent hψ hψc hV hV' hτ
      hν hγ, WassersteinSpace.dist_sq_eq_integral hγ,
    ← hc.integral_comp_fst hψ.continuous.aestronglyMeasurable,
    ← hc.integral_comp_snd hψ.continuous.aestronglyMeasurable, ← integral_sub h₁ h₂,
    ← integral_sub (f := fun z : E × E ↦ ψ z.1 - ψ z.2) (h₁.sub h₂) hinner, ← integral_const_mul,
    ← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le (hγ₂.const_mul _) (ae_of_all _ fun z ↦
    (Real.norm_eq_abs _).trans_le (abs_sub_sub_inner_gradient_le hψd hL z.1 z.2))

/-- **A JKO sequence for the Fokker–Planck energy solves the Fokker–Planck equation weakly, up to
the squared lengths of its steps.** Let `V` be a differentiable potential whose gradient grows at
most linearly, and let `J` be a sequence of steps of time step `τ > 0` of the
Jordan–Kinderlehrer–Otto scheme for the energy `ρ ↦ Ent ρ + ∫ V dρ`. Then for every compactly
supported `C²` function `ψ` whose derivative is `L`-Lipschitz and every `n`,

`|∫ ψ dJₙ - ∫ ψ dJ₀ - τ ∑_{k < n} (∫ Δψ dJₖ₊₁ - ∫ ⟪∇V, ∇ψ⟫ dJₖ₊₁)| ≤ L ∑_{k < n} W₂ (Jₖ, Jₖ₊₁) ^ 2`.
-/
theorem abs_integral_sub_integral_sub_mul_sum_le_of_forall_mem_moreauYosidaResolvent
    (hψ : ContDiff ℝ 2 ψ) (hψc : HasCompactSupport ψ) {L : ℝ≥0}
    (hL : LipschitzWith L (fderiv ℝ ψ)) (hV : Differentiable ℝ V)
    (hV' : ∀ x, ‖∇ V x‖ ≤ C * (1 + ‖x‖)) (hτ : 0 < τ) {J : ℕ → WassersteinSpace 2 E}
    (hJ : ∀ k, J (k + 1) ∈ moreauYosidaResolvent (fun ρ : WassersteinSpace 2 E ↦
      boltzmannEntropy volume ((ρ : ProbabilityMeasure E) : Measure E) +
        potentialEnergy V ((ρ : ProbabilityMeasure E) : Measure E)) τ (J k)) (n : ℕ) :
    |∫ x, ψ x ∂((J n : ProbabilityMeasure E) : Measure E) -
        ∫ x, ψ x ∂((J 0 : ProbabilityMeasure E) : Measure E) -
        τ * ∑ k ∈ Finset.range n,
          (∫ x, Δ ψ x ∂((J (k + 1) : ProbabilityMeasure E) : Measure E) -
            ∫ x, ⟪∇ V x, ∇ ψ x⟫ ∂((J (k + 1) : ProbabilityMeasure E) : Measure E))| ≤
      L * ∑ k ∈ Finset.range n, dist (J k) (J (k + 1)) ^ 2 := by
  set a : ℕ → ℝ := fun k ↦ ∫ x, ψ x ∂((J k : ProbabilityMeasure E) : Measure E)
  rw [← Finset.sum_range_sub a, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [dist_comm]
  exact abs_integral_sub_integral_sub_mul_le_of_mem_moreauYosidaResolvent hψ hψc hL hV hV' hτ
    (hJ k)

omit [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [(volume : Measure E).IsAddHaarMeasure] in
/-- The time integral of a piecewise constant interpolant: for `τ > 0`, the function
`s ↦ g ⌈s / τ⌉₊` takes the value `g (k + 1)` on `(kτ, (k + 1)τ]`, so it is interval integrable on
`[0, nτ]` with integral `τ ∑_{k < n} g (k + 1)`. -/
private theorem intervalIntegrable_and_integral_comp_ceil_div (g : ℕ → ℝ) {τ : ℝ} (hτ : 0 < τ)
    (n : ℕ) :
    IntervalIntegrable (fun s ↦ g ⌈s / τ⌉₊) volume 0 (n * τ) ∧
      ∫ s in (0 : ℝ)..n * τ, g ⌈s / τ⌉₊ = τ * ∑ k ∈ Finset.range n, g (k + 1) := by
  -- On `(kτ, (k + 1)τ]` the interpolant is the constant `g (k + 1)`.
  have hpiece (k : ℕ) : ∀ᵐ s ∂volume, s ∈ Ι ((k : ℝ) * τ) ((k + 1 : ℕ) * τ) →
      g (k + 1) = g ⌈s / τ⌉₊ := ae_of_all _ fun s hs ↦ by
    rw [uIoc_of_le (by gcongr; omega), mem_Ioc] at hs
    rw [Nat.cast_succ, add_mul, one_mul] at hs
    refine congrArg g ((Nat.ceil_eq_iff (a := s / τ) (Nat.succ_ne_zero k)).2 ⟨?_, ?_⟩).symm
    · rw [Nat.succ_sub_one, lt_div_iff₀ hτ]
      exact hs.1
    · rw [div_le_iff₀ hτ, Nat.cast_succ, add_mul, one_mul]
      exact hs.2
  have hint (k : ℕ) :
      IntervalIntegrable (fun s ↦ g ⌈s / τ⌉₊) volume ((k : ℝ) * τ) ((k + 1 : ℕ) * τ) :=
    (intervalIntegrable_const (c := g (k + 1))).congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).2 (hpiece k))
  have hval (k : ℕ) : ∫ s in (k : ℝ) * τ..(k + 1 : ℕ) * τ, g ⌈s / τ⌉₊ = τ * g (k + 1) := by
    rw [← intervalIntegral.integral_congr_ae (hpiece k), intervalIntegral.integral_const,
      smul_eq_mul, Nat.cast_succ]
    ring
  induction n with
  | zero => simp
  | succ n ih =>
    refine ⟨ih.1.trans (by simpa using hint n), ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals ih.1 (by simpa using hint n), ih.2,
      Finset.sum_range_succ, mul_add, hval n]

/-- Dominated convergence for the time integrals of piecewise constant interpolants: if `F` is
bounded and continuous and the interpolants `s ↦ J j ⌈s / τ j⌉₊` converge pointwise on `[0, t]` to
`u`, then `∫₀ᵗ F (J j ⌈s / τ j⌉₊) ds → ∫₀ᵗ F (u s) ds`. -/
private theorem tendsto_intervalIntegral_comp_ceil_div {X : Type*} [TopologicalSpace X]
    {F : X → ℝ} (hFc : Continuous F) {B : ℝ} (hFb : ∀ x, ‖F x‖ ≤ B) {τ : ℕ → ℝ≥0}
    {J : ℕ → ℕ → X} {t : ℝ} (ht : 0 ≤ t) {u : ℝ → X}
    (hu : ∀ s ∈ Icc 0 t, Tendsto (fun j ↦ J j ⌈s / (τ j : ℝ)⌉₊) atTop (𝓝 (u s))) :
    Tendsto (fun j ↦ ∫ s in (0 : ℝ)..t, F (J j ⌈s / (τ j : ℝ)⌉₊)) atTop
      (𝓝 (∫ s in (0 : ℝ)..t, F (u s))) := by
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ B)
    (.of_forall fun j ↦ ?_) (.of_forall fun j ↦ ae_of_all _ fun s _ ↦ hFb _)
    intervalIntegrable_const (ae_of_all _ fun s hs ↦ ?_)
  · exact ((measurable_from_nat (f := fun k ↦ F (J j k))).comp
      (Nat.measurable_ceil.comp (measurable_id.div_const (τ j : ℝ)))).aestronglyMeasurable
  · rw [uIoc_of_le ht] at hs
    exact (hFc.tendsto (u s)).comp (hu s (Ioc_subset_Icc_self hs))

/-- The Fokker–Planck energy `Ent ρ + ∫ V dρ` of a law of finite second moment is bounded below by
a constant minus a multiple of its second moment, when the gradient of `V` grows at most
linearly: the entropy by `TauCeti.WassersteinSpace.neg_mul_integral_sub_log_le_boltzmannEntropy`
with a Gaussian weight, and the potential by its quadratic growth. -/
private theorem exists_le_boltzmannEntropy_add_potentialEnergy (hV : Differentiable ℝ V)
    (hV' : ∀ x, ‖∇ V x‖ ≤ C * (1 + ‖x‖)) :
    ∃ c₀ c₁ : ℝ, 0 ≤ c₁ ∧ ∀ ρ : WassersteinSpace 2 E,
      ((c₀ - c₁ * ∫ x, dist x 0 ^ (2 : ℝ≥0∞).toReal ∂((ρ : ProbabilityMeasure E) : Measure E) :
          ℝ) : EReal) ≤
        boltzmannEntropy volume ((ρ : ProbabilityMeasure E) : Measure E) +
          potentialEnergy V ((ρ : ProbabilityMeasure E) : Measure E) := by
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (hV' 0)
  refine ⟨V 0 - C - Real.log (∫ x, Real.exp (-(1 * dist x (0 : E) ^ (2 : ℝ≥0∞).toReal)) ∂volume),
    1 + 2 * C, by positivity, fun ρ ↦ ?_⟩
  set M := ∫ x, dist x 0 ^ (2 : ℝ≥0∞).toReal ∂((ρ : ProbabilityMeasure E) : Measure E)
  have hent := WassersteinSpace.neg_mul_integral_sub_log_le_boltzmannEntropy
    (WassersteinSpace.integrable_exp_neg_one_mul_dist_rpow_volume (E := E)
      (by simp : (1 : ℝ) ≤ (2 : ℝ≥0∞).toReal)) ρ
  have hρ : MemLp id 2 ((ρ : ProbabilityMeasure E) : Measure E) := ρ.hasFiniteMoment.memLp_id
  have hx₂ : Integrable (fun x : E ↦ ‖x‖ ^ 2) ((ρ : ProbabilityMeasure E) : Measure E) :=
    (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).1 hρ
  have hM : M = ∫ x, ‖x‖ ^ 2 ∂((ρ : ProbabilityMeasure E) : Measure E) := by
    simp [M, dist_zero_right]
  -- The potential grows at most quadratically: `V x ≥ V 0 - C - 2 C ‖x‖²`.
  have hpot : ((V 0 - C - 2 * C * M : ℝ) : EReal) ≤
      potentialEnergy V ((ρ : ProbabilityMeasure E) : Measure E) := by
    have hconst : ∫ x, (V 0 - C - 2 * C * ‖x‖ ^ 2) ∂((ρ : ProbabilityMeasure E) : Measure E) =
        V 0 - C - 2 * C * M := by
      rw [integral_sub (integrable_const _) (hx₂.const_mul _), integral_const, integral_const_mul,
        hM]
      simp
    rw [potentialEnergy_eq_integral_of_norm_gradient_le hV hV' hρ, EReal.coe_le_coe_iff,
      ← hconst]
    refine integral_mono ((integrable_const _).sub (hx₂.const_mul _))
      (integrable_comp_of_norm_gradient_le (T := id) hV hV' hρ) fun x ↦ ?_
    have h := abs_sub_apply_zero_le_of_norm_gradient_le hV hV' x
    have h' : C * (1 + ‖x‖) * ‖x‖ ≤ C + 2 * C * ‖x‖ ^ 2 := by
      nlinarith [sq_nonneg (‖x‖ - 1), norm_nonneg x]
    dsimp only [id]
    linarith [(abs_le.1 h).1]
  calc ((V 0 - C - Real.log (∫ x, Real.exp (-(1 * dist x (0 : E) ^ (2 : ℝ≥0∞).toReal)) ∂volume) -
        (1 + 2 * C) * M : ℝ) : EReal)
      = ((-(1 * M) - Real.log (∫ x, Real.exp (-(1 * dist x (0 : E) ^ (2 : ℝ≥0∞).toReal))
          ∂volume) : ℝ) : EReal) + ((V 0 - C - 2 * C * M : ℝ) : EReal) := by
        rw [← EReal.coe_add]
        ring_nf
    _ ≤ _ := add_le_add hent hpot

omit [(volume : Measure E).IsAddHaarMeasure] in
/-- For a compactly supported `C²` function `ψ` and a `C¹` potential `V`, the function
`Δψ - ⟪∇V, ∇ψ⟫` is continuous with compact support, so its integral is a bounded continuous function
of the law on `P₂(E)`. -/
private theorem exists_continuous_and_norm_integral_laplacian_sub_le (hψ : ContDiff ℝ 2 ψ)
    (hψc : HasCompactSupport ψ) (hV : ContDiff ℝ 1 V) :
    ∃ B : ℝ, (Continuous fun ρ : WassersteinSpace 2 E ↦
        ∫ x, Δ ψ x ∂((ρ : ProbabilityMeasure E) : Measure E) -
          ∫ x, ⟪∇ V x, ∇ ψ x⟫ ∂((ρ : ProbabilityMeasure E) : Measure E)) ∧
      ∀ ρ : WassersteinSpace 2 E, ‖∫ x, Δ ψ x ∂((ρ : ProbabilityMeasure E) : Measure E) -
          ∫ x, ⟪∇ V x, ∇ ψ x⟫ ∂((ρ : ProbabilityMeasure E) : Measure E)‖ ≤ B := by
  have hΔc : HasCompactSupport (Δ ψ) := by
    have h : Δ ψ = (fun A : E →L[ℝ] E ↦ LinearMap.trace ℝ E (A : E →ₗ[ℝ] E)) ∘ fderiv ℝ (∇ ψ) :=
      funext (laplacian_eq_trace_fderiv_gradient ψ)
    rw [h]
    exact hψc.gradient.fderiv ℝ |>.comp_left (by simp)
  have hWc : Continuous fun x ↦ ⟪∇ V x, ∇ ψ x⟫ :=
    (hV.continuous_fderiv one_ne_zero |> (toDual ℝ E).symm.continuous.comp).inner
      (hψ.gradient_right (m := 1) (by norm_num)).continuous
  have hWs : HasCompactSupport fun x ↦ ⟪∇ V x, ∇ ψ x⟫ :=
    hψc.gradient.mono (Function.support_subset_iff'.2 fun x hx ↦ by
      rw [Function.notMem_support.1 hx, inner_zero_right])
  obtain ⟨B₁, hB₁⟩ := hψ.continuous_laplacian.bounded_above_of_compact_support hΔc
  obtain ⟨B₂, hB₂⟩ := hWc.bounded_above_of_compact_support hWs
  refine ⟨B₁ + B₂, ?_, fun ρ ↦ (norm_sub_le _ _).trans (add_le_add ?_ ?_)⟩
  · exact ((ProbabilityMeasure.continuous_integral_of_continuous_of_norm_le B₁
      hψ.continuous_laplacian hB₁).sub
      (ProbabilityMeasure.continuous_integral_of_continuous_of_norm_le B₂ hWc hB₂)).comp
      WassersteinSpace.continuous_toProbabilityMeasure
  · simpa using norm_integral_le_of_norm_le_const (μ := ((ρ : ProbabilityMeasure E) : Measure E))
      (ae_of_all _ hB₁)
  · simpa using norm_integral_le_of_norm_le_const (μ := ((ρ : ProbabilityMeasure E) : Measure E))
      (ae_of_all _ hB₂)

/-- The weak Fokker–Planck equation for the piecewise constant interpolant `s ↦ J ⌈s / τ⌉₊` of one
JKO sequence, at a time `t ≥ 0`: the error is at most `(2 L (a - K) + B) τ`, where `a` is the
energy at time `0`, `K` is a lower bound for the energy at time `⌈t / τ⌉₊` and `B` bounds the
integral of `Δψ - ⟪∇V, ∇ψ⟫`. The first term is the accumulated error of the discrete equation,
bounded by the discrete energy estimate, and the second the part of the Riemann sum beyond time
`t`. -/
private theorem norm_integral_sub_integral_sub_intervalIntegral_le (hψ : ContDiff ℝ 2 ψ)
    (hψc : HasCompactSupport ψ) {L : ℝ≥0} (hL : LipschitzWith L (fderiv ℝ ψ))
    (hV : Differentiable ℝ V) (hV' : ∀ x, ‖∇ V x‖ ≤ C * (1 + ‖x‖)) (hτ : 0 < τ)
    {J : ℕ → WassersteinSpace 2 E}
    (hJ : ∀ k, J (k + 1) ∈ moreauYosidaResolvent (fun ρ : WassersteinSpace 2 E ↦
      boltzmannEntropy volume ((ρ : ProbabilityMeasure E) : Measure E) +
        potentialEnergy V ((ρ : ProbabilityMeasure E) : Measure E)) τ (J k))
    {t : ℝ} (ht : 0 ≤ t) {a K B : ℝ}
    (ha : boltzmannEntropy volume ((J 0 : ProbabilityMeasure E) : Measure E) +
      potentialEnergy V ((J 0 : ProbabilityMeasure E) : Measure E) = a)
    (hK : (K : EReal) ≤ boltzmannEntropy volume ((J ⌈t / τ⌉₊ : ProbabilityMeasure E) : Measure E) +
      potentialEnergy V ((J ⌈t / τ⌉₊ : ProbabilityMeasure E) : Measure E))
    (hB : ∀ ρ : WassersteinSpace 2 E, ‖∫ x, Δ ψ x ∂((ρ : ProbabilityMeasure E) : Measure E) -
      ∫ x, ⟪∇ V x, ∇ ψ x⟫ ∂((ρ : ProbabilityMeasure E) : Measure E)‖ ≤ B) :
    ‖∫ x, ψ x ∂((J ⌈t / τ⌉₊ : ProbabilityMeasure E) : Measure E) -
        ∫ x, ψ x ∂((J 0 : ProbabilityMeasure E) : Measure E) -
        ∫ s in (0 : ℝ)..t, (∫ x, Δ ψ x ∂((J ⌈s / τ⌉₊ : ProbabilityMeasure E) : Measure E) -
          ∫ x, ⟪∇ V x, ∇ ψ x⟫ ∂((J ⌈s / τ⌉₊ : ProbabilityMeasure E) : Measure E))‖ ≤
      (2 * L * (a - K) + B) * τ := by
  -- The energy at time `⌈t / τ⌉₊` is real, between `K` and `a`.
  obtain ⟨b, hb⟩ : ∃ b : ℝ, boltzmannEntropy volume
      ((J ⌈t / τ⌉₊ : ProbabilityMeasure E) : Measure E) +
      potentialEnergy V ((J ⌈t / τ⌉₊ : ProbabilityMeasure E) : Measure E) = b := by
    refine ⟨_, (EReal.coe_toReal (ne_top_of_le_ne_top (ha ▸ EReal.coe_ne_top a) ?_)
      (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hK)).symm⟩
    exact antitone_comp_of_forall_mem_moreauYosidaResolvent hJ (Nat.zero_le _)
  have hbK : K ≤ b := EReal.coe_le_coe_iff.1 (hK.trans_eq hb)
  set F : WassersteinSpace 2 E → ℝ := fun ρ ↦
    ∫ x, Δ ψ x ∂((ρ : ProbabilityMeasure E) : Measure E) -
      ∫ x, ⟪∇ V x, ∇ ψ x⟫ ∂((ρ : ProbabilityMeasure E) : Measure E)
  set n := ⌈t / τ⌉₊
  have hτ' : (0 : ℝ) < τ := hτ
  obtain ⟨hii, hRiemann⟩ := intervalIntegrable_and_integral_comp_ceil_div (fun k ↦ F (J k)) hτ' n
  have htn : t ≤ n * τ := (div_le_iff₀ hτ').1 (Nat.le_ceil _)
  have hnt : n * τ - t ≤ τ := by
    have := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg ht hτ'.le)) hτ'
    rw [add_mul, div_mul_cancel₀ _ hτ'.ne', one_mul] at this
    linarith
  -- The discrete equation, with the error bounded by the discrete energy estimate.
  have hhead : ‖∫ x, ψ x ∂((J n : ProbabilityMeasure E) : Measure E) -
      ∫ x, ψ x ∂((J 0 : ProbabilityMeasure E) : Measure E) -
      τ * ∑ k ∈ Finset.range n, F (J (k + 1))‖ ≤ 2 * L * (a - K) * τ := by
    rw [Real.norm_eq_abs]
    refine (abs_integral_sub_integral_sub_mul_sum_le_of_forall_mem_moreauYosidaResolvent hψ hψc
      hL hV hV' hτ hJ n).trans ?_
    have h := mul_le_mul_of_nonneg_left (sum_dist_sq_le_of_forall_mem_moreauYosidaResolvent hJ
      ha hb) L.coe_nonneg
    have hLτ : 0 ≤ (L : ℝ) * τ * (b - K) := mul_nonneg (by positivity) (sub_nonneg.2 hbK)
    linarith
  -- The part of the Riemann sum beyond time `t` is at most `B τ`.
  have htail : ‖τ * ∑ k ∈ Finset.range n, F (J (k + 1)) - ∫ s in (0 : ℝ)..t, F (J ⌈s / τ⌉₊)‖ ≤
      B * τ := by
    rw [← hRiemann, intervalIntegral.integral_interval_sub_left hii
      (hii.mono_set (uIcc_subset_uIcc_left (mem_uIcc_of_le ht htn)))]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const fun s _ ↦ hB _).trans ?_
    rw [abs_of_nonneg (sub_nonneg.2 htn)]
    exact mul_le_mul_of_nonneg_left hnt ((norm_nonneg _).trans (hB (J 0)))
  exact (norm_sub_le_norm_sub_add_norm_sub _ (τ * ∑ k ∈ Finset.range n, F (J (k + 1))) _).trans
    (by linarith)

/-- **The limit of the Jordan–Kinderlehrer–Otto scheme solves the Fokker–Planck equation weakly.**
Let `V` be a `C¹` potential whose gradient grows at most linearly, `‖∇V x‖ ≤ C (1 + ‖x‖)`, and
`Φ ρ = Ent ρ + ∫ V dρ` the Fokker–Planck energy, with the Boltzmann entropy relative to `volume`.
Let `μ₀` be a law with `Φ μ₀ < ∞`, `τ j → 0` eventually positive time steps and `J j` JKO sequences
for `Φ` with time step `τ j`, eventually starting at `μ₀`. If on `[0, t]` the piecewise constant
interpolants `s ↦ J j ⌈s / τ j⌉₊` converge pointwise in `P₂(E)` to a curve `u`, then for every
compactly supported `C²` function `ψ`,

`∫ ψ d(u t) - ∫ ψ dμ₀ = ∫₀ᵗ (∫ Δψ d(u s) - ∫ ⟪∇V, ∇ψ⟫ d(u s)) ds`,

the weak form of the Fokker–Planck equation `∂ₜρ = Δρ + div (ρ ∇V)` tested against `ψ`. This is
the identification of the limit in the proof of Jordan–Kinderlehrer–Otto, Theorem 5.1. -/
theorem integral_sub_integral_eq_intervalIntegral_of_tendsto_moreauYosidaResolvent
    (hψ : ContDiff ℝ 2 ψ) (hψc : HasCompactSupport ψ) (hV : ContDiff ℝ 1 V)
    (hV' : ∀ x, ‖∇ V x‖ ≤ C * (1 + ‖x‖)) {μ₀ : WassersteinSpace 2 E}
    (hμ₀ : boltzmannEntropy volume ((μ₀ : ProbabilityMeasure E) : Measure E) +
      potentialEnergy V ((μ₀ : ProbabilityMeasure E) : Measure E) ≠ ⊤)
    {τ : ℕ → ℝ≥0} {J : ℕ → ℕ → WassersteinSpace 2 E} (hτ : ∀ᶠ j in atTop, 0 < τ j)
    (hτ₀ : Tendsto τ atTop (𝓝 0)) (hJ₀ : ∀ᶠ j in atTop, J j 0 = μ₀)
    (hJ : ∀ᶠ j in atTop, ∀ k, J j (k + 1) ∈ moreauYosidaResolvent
      (fun ρ : WassersteinSpace 2 E ↦
        boltzmannEntropy volume ((ρ : ProbabilityMeasure E) : Measure E) +
          potentialEnergy V ((ρ : ProbabilityMeasure E) : Measure E)) (τ j) (J j k))
    {t : ℝ} (ht : 0 ≤ t) {u : ℝ → WassersteinSpace 2 E}
    (hu : ∀ s ∈ Icc 0 t, Tendsto (fun j ↦ J j ⌈s / (τ j : ℝ)⌉₊) atTop (𝓝 (u s))) :
    ∫ x, ψ x ∂((u t : ProbabilityMeasure E) : Measure E) -
        ∫ x, ψ x ∂((μ₀ : ProbabilityMeasure E) : Measure E) =
      ∫ s in (0 : ℝ)..t, (∫ x, Δ ψ x ∂((u s : ProbabilityMeasure E) : Measure E) -
        ∫ x, ⟪∇ V x, ∇ ψ x⟫ ∂((u s : ProbabilityMeasure E) : Measure E)) := by
  have hVd : Differentiable ℝ V := hV.differentiable one_ne_zero
  obtain ⟨c₀, c₁, hc₁, hΦ⟩ := exists_le_boltzmannEntropy_add_potentialEnergy hVd hV'
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (hψc.fderiv ℝ)
    (hψ.fderiv_right (m := 1) (by norm_num)) one_ne_zero
  obtain ⟨B, hFc, hFb⟩ := exists_continuous_and_norm_integral_laplacian_sub_le hψ hψc hV
  obtain ⟨B₀, hB₀⟩ := hψ.continuous.bounded_above_of_compact_support hψc
  set F : WassersteinSpace 2 E → ℝ := fun ρ ↦
    ∫ x, Δ ψ x ∂((ρ : ProbabilityMeasure E) : Measure E) -
      ∫ x, ⟪∇ V x, ∇ ψ x⟫ ∂((ρ : ProbabilityMeasure E) : Measure E)
  -- The energy at time `t` along the schemes is eventually at least `K`: it is bounded below by
  -- the second moment, which converges.
  set M : WassersteinSpace 2 E → ℝ := fun ρ ↦
    ∫ x, dist x 0 ^ (2 : ℝ≥0∞).toReal ∂((ρ : ProbabilityMeasure E) : Measure E)
  have hM : ∀ᶠ j in atTop, M (J j ⌈t / (τ j : ℝ)⌉₊) ≤ M (u t) + 1 :=
    ((WassersteinSpace.continuous_integral_dist_rpow (0 : E)).tendsto (u t) |>.comp
      (hu t ⟨ht, le_rfl⟩)).eventually (eventually_le_nhds (lt_add_one _))
  obtain ⟨a, ha⟩ : ∃ a : ℝ, boltzmannEntropy volume ((μ₀ : ProbabilityMeasure E) : Measure E) +
      potentialEnergy V ((μ₀ : ProbabilityMeasure E) : Measure E) = a :=
    ⟨_, (EReal.coe_toReal hμ₀ (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (hΦ μ₀))).symm⟩
  set K : ℝ := c₀ - c₁ * (M (u t) + 1)
  -- Along each scheme the weak equation holds at time `t` up to `O(τ)`.
  set A : ℕ → ℝ := fun j ↦ ∫ x, ψ x ∂((J j ⌈t / (τ j : ℝ)⌉₊ : ProbabilityMeasure E) : Measure E) -
    ∫ x, ψ x ∂((μ₀ : ProbabilityMeasure E) : Measure E)
  set I : ℕ → ℝ := fun j ↦ ∫ s in (0 : ℝ)..t, F (J j ⌈s / (τ j : ℝ)⌉₊)
  have hest : ∀ᶠ j in atTop, ‖A j - I j‖ ≤ (2 * L * (a - K) + B) * τ j := by
    filter_upwards [hτ, hJ₀, hJ, hM] with j hτj hJ₀j hJj hMj
    have h := norm_integral_sub_integral_sub_intervalIntegral_le hψ hψc hL hVd hV' hτj hJj ht
      (hJ₀j ▸ ha) ((EReal.coe_le_coe_iff.2
        (sub_le_sub_left (mul_le_mul_of_nonneg_left hMj hc₁) c₀)).trans (hΦ _)) hFb
    rwa [hJ₀j] at h
  -- Pass to the limit `j → ∞` on both sides.
  have hA : Tendsto A atTop (𝓝 (∫ x, ψ x ∂((u t : ProbabilityMeasure E) : Measure E) -
      ∫ x, ψ x ∂((μ₀ : ProbabilityMeasure E) : Measure E))) :=
    (((ProbabilityMeasure.continuous_integral_of_continuous_of_norm_le B₀ hψ.continuous
      hB₀).comp WassersteinSpace.continuous_toProbabilityMeasure |>.tendsto (u t)).comp
      (hu t ⟨ht, le_rfl⟩)).sub_const _
  have hI : Tendsto I atTop (𝓝 (∫ s in (0 : ℝ)..t, F (u s))) :=
    tendsto_intervalIntegral_comp_ceil_div hFc hFb ht hu
  have hdiff : Tendsto (fun j ↦ A j - I j) atTop (𝓝 0) :=
    squeeze_zero_norm' hest (by
      simpa using (NNReal.continuous_coe.tendsto 0 |>.comp hτ₀).const_mul (2 * L * (a - K) + B))
  have h := hI.add hdiff
  rw [add_zero] at h
  exact tendsto_nhds_unique hA (h.congr fun j ↦ add_sub_cancel _ _)

end TauCeti
