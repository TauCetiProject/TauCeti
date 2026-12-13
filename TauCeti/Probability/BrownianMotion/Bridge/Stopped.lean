/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.BrownianMotion.Bridge.Standard
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import TauCeti.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import TauCeti.MeasureTheory.Measure.ContinuousMap
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Gaussian.IsGaussianProcess
import TauCeti.Probability.Distributions.Gaussian.PDF

/-!
# The Brownian bridge before a fixed time

A *Brownian bridge* on `[0, 1]` is a centred Gaussian process with continuous paths and
covariance `min s t - s t`; *Brownian motion* on `[0, 1]` is the centred Gaussian process with
continuous paths and covariance `min s t`. This file states both as hypotheses on a random path
`b : Ω → C(I, ℝ)` (`TauCeti.IsBrownianBridge`, `TauCeti.IsBrownianOnUnit`), shows that a Brownian
bridge exists and is an almost everywhere measurable random path, and proves that before a fixed
time `a < 1` the law of the bridge has an explicit density with respect to the law of Brownian
motion.

Write `p_t(x, y)` for the Gaussian density of mean `x` and variance `t` at `y`, Mathlib's
`gaussianPDFReal x t y`. The law of the bridge stopped at `a` (`TauCeti.stopAt`) is the law of
Brownian motion stopped at `a` with density `f ↦ p_{1-a}(f a, 0) / p_1(0, 0)`
(`TauCeti.IsBrownianBridge.map_stopAt_eq_withDensity`): the bridge is Brownian motion
conditioned to return to `0` at time `1`, and the density is the likelihood of that return given
the position at time `a`.

The proof splits a path `X` on `[0, a]` into its value `X a` and the residual process
`X (t ∧ a) - ((t ∧ a) / a) X a`. For both processes the two parts are uncorrelated, hence
independent, and the residual processes have the same covariance, hence the same law. Weighting
by a function of `X a` therefore changes only the law of `X a`, from `N(0, a)` to
`N(0, a (1 - a))` (`TauCeti.withDensity_gaussianReal_eq_gaussianReal_mul_one_sub`), which is the
law of the bridge at time `a`.

## Main definitions

* `TauCeti.IsBrownianBridge`, `TauCeti.IsBrownianOnUnit`: the Brownian bridge and Brownian motion
  on `[0, 1]`, as hypotheses on a random continuous path.
* `TauCeti.stopAt`: the path `f` stopped at time `a`, `t ↦ f (t ∧ a)`.

## Main results

* `TauCeti.exists_isBrownianBridge`: a Brownian bridge exists, as the coordinate process of
  `TauCeti.standardBrownianBridgeMeasure`.
* `TauCeti.IsBrownianBridge.aemeasurable`: a Brownian bridge is an almost everywhere measurable
  random path.
* `TauCeti.withDensity_gaussianReal_eq_gaussianReal_mul_one_sub`: the law `N(0, a)` with density
  `p_{1-a}(x, 0) / p_1(0, 0)` is `N(0, a (1 - a))`.
* `TauCeti.IsBrownianBridge.map_stopAt_eq_withDensity`: before time `a < 1`, the law of the bridge
  is the law of Brownian motion with density `p_{1-a}(f a, 0) / p_1(0, 0)`.

## References

* I. Karatzas, S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, §5.6.B.
-/

public section

open MeasureTheory ProbabilityTheory unitInterval
open scoped NNReal ENNReal

namespace TauCeti

/-- A random path `b : Ω → C(I, ℝ)` is a **Brownian bridge** on `[0, 1]` under `P` when its
coordinates form a centred Gaussian process with covariance `min s t - s t`. A Gaussian process
lives on a probability space, so `IsProbabilityMeasure P` follows
(`TauCeti.IsBrownianBridge.isProbabilityMeasure`). -/
abbrev IsBrownianBridge {Ω : Type*} [MeasurableSpace Ω] (b : Ω → C(I, ℝ)) (P : Measure Ω) :
    Prop :=
  IsGaussianProcess (fun (t : I) ω ↦ b ω t) P ∧
    (∀ t : I, ∫ ω, b ω t ∂P = 0) ∧
    ∀ s t : I, cov[fun ω ↦ b ω s, fun ω ↦ b ω t; P] = min (s : ℝ) t - s * t

/-- A random path `B : Ω → C(I, ℝ)` is a **Brownian motion** on `[0, 1]` under `P` when its
coordinates form a centred Gaussian process with covariance `min s t`. Mathlib's
`IsGaussianProcess.isPreBrownianReal_of_covariance` is the same characterization for processes
indexed by `ℝ≥0`. -/
abbrev IsBrownianOnUnit {Ω : Type*} [MeasurableSpace Ω] (B : Ω → C(I, ℝ)) (P : Measure Ω) :
    Prop :=
  IsGaussianProcess (fun (t : I) ω ↦ B ω t) P ∧
    (∀ t : I, ∫ ω, B ω t ∂P = 0) ∧
    ∀ s t : I, cov[fun ω ↦ B ω s, fun ω ↦ B ω t; P] = min (s : ℝ) t

/-- **A Brownian bridge exists**: the coordinate process of the standard Brownian bridge law
`TauCeti.standardBrownianBridgeMeasure`, the image of Wiener measure under
`ω ↦ (t ↦ ω t - t ω 1)`. -/
theorem exists_isBrownianBridge :
    ∃ P : Measure C(I, ℝ), IsBrownianBridge (fun ω : C(I, ℝ) ↦ ω) P :=
  ⟨standardBrownianBridgeMeasure, isGaussianProcess_eval_standardBrownianBridgeMeasure,
    integral_eval_standardBrownianBridgeMeasure, covariance_eval_standardBrownianBridgeMeasure⟩

section Paths

variable {Ω : Type*} [MeasurableSpace Ω] {b : Ω → C(I, ℝ)} {P : Measure Ω}

/-- The law of a Brownian bridge lives on a probability space. -/
theorem IsBrownianBridge.isProbabilityMeasure (hb : IsBrownianBridge b P) :
    IsProbabilityMeasure P :=
  hb.1.isProbabilityMeasure

/-- A Brownian bridge is an almost everywhere measurable random path: its evaluations are, and
the Borel σ-algebra of `C(I, ℝ)` is generated by the evaluations at countably many times. -/
theorem IsBrownianBridge.aemeasurable (hb : IsBrownianBridge b P) : AEMeasurable b P :=
  ContinuousMap.aemeasurable_iff_eval.2 hb.1.aemeasurable

/-- Brownian motion on `[0, 1]` lives on a probability space. -/
theorem IsBrownianOnUnit.isProbabilityMeasure (hb : IsBrownianOnUnit b P) :
    IsProbabilityMeasure P :=
  hb.1.isProbabilityMeasure

/-- Brownian motion on `[0, 1]` is an almost everywhere measurable random path. -/
theorem IsBrownianOnUnit.aemeasurable (hb : IsBrownianOnUnit b P) : AEMeasurable b P :=
  ContinuousMap.aemeasurable_iff_eval.2 hb.1.aemeasurable

end Paths

/-- The path `f` **stopped at time `a`**: `t ↦ f (min t a)`. -/
noncomputable def stopAt {α : Type*} [TopologicalSpace α] (a : I) (f : C(I, α)) : C(I, α) :=
  f.comp ⟨fun t ↦ min t a, continuous_id.min continuous_const⟩

@[simp]
theorem stopAt_apply {α : Type*} [TopologicalSpace α] (a : I) (f : C(I, α)) (t : I) :
    stopAt a f t = f (min t a) := (rfl)

/-- Stopping at a fixed time is continuous for the compact-open topology. -/
@[fun_prop]
theorem continuous_stopAt {α : Type*} [TopologicalSpace α] (a : I) :
    Continuous (stopAt (α := α) a) :=
  ContinuousMap.continuous_precomp _

/-- **The bridge marginal as a weighted Brownian marginal.** For `0 ≤ a < 1`, the Gaussian law
`N(0, a)` with density `x ↦ p_{1-a}(x, 0) / p_1(0, 0)` is `N(0, a (1 - a))`: the law at time `a`
of Brownian motion conditioned on `B 1 = 0`. Here `p_t(x, y)` is `gaussianPDFReal x t y`. -/
theorem withDensity_gaussianReal_eq_gaussianReal_mul_one_sub {a : ℝ} (ha₀ : 0 ≤ a)
    (ha₁ : a < 1) :
    (gaussianReal 0 a.toNNReal).withDensity
        (fun x ↦ ENNReal.ofReal (gaussianPDFReal x (1 - a).toNNReal 0 / gaussianPDFReal 0 1 0)) =
      gaussianReal 0 (a * (1 - a)).toNNReal := by
  have h1 : 0 < gaussianPDFReal 0 1 0 := gaussianPDFReal_pos _ _ _ one_ne_zero
  rcases ha₀.eq_or_lt with rfl | ha
  · simp only [Real.toNNReal_zero, zero_mul, gaussianReal_zero_var, sub_zero, Real.toNNReal_one]
    rw [withDensity_congr_ae (g := 1) ?_, withDensity_one]
    rw [Filter.EventuallyEq, ae_dirac_eq, Filter.eventually_pure]
    simp [h1.ne']
  have hv : a.toNNReal ≠ 0 := by simpa using ha
  have hu : (a * (1 - a)).toNNReal ≠ 0 := by simpa using mul_pos ha (sub_pos.2 ha₁)
  rw [gaussianReal_of_var_ne_zero _ hv, gaussianReal_of_var_ne_zero _ hu,
    ← withDensity_mul _ (measurable_gaussianPDF _ _) (by fun_prop)]
  refine withDensity_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Pi.mul_apply, gaussianPDF, gaussianPDF,
    ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  have hb : 0 < 1 - a := sub_pos.2 ha₁
  simp only [gaussianPDFReal, Real.coe_toNNReal _ ha₀, Real.coe_toNNReal _ hb.le,
    Real.coe_toNNReal _ (mul_pos ha hb).le, NNReal.coe_one, sub_zero, zero_sub, sub_self, neg_sq]
  have he : Real.exp (-x ^ 2 / (2 * a)) * Real.exp (-x ^ 2 / (2 * (1 - a))) =
      Real.exp (-x ^ 2 / (2 * (a * (1 - a)))) := by
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  have hs : √(2 * Real.pi * a) * √(2 * Real.pi * (1 - a)) =
      √(2 * Real.pi * 1) * √(2 * Real.pi * (a * (1 - a))) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    ring_nf
  have hD : √(2 * Real.pi * (a * (1 - a))) =
      √(2 * Real.pi * a) * √(2 * Real.pi * (1 - a)) / √(2 * Real.pi * 1) := by
    rw [hs]
    field_simp
  rw [← he, hD]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
    Real.exp_zero, mul_one]
  field_simp

section Residual

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : I → Ω → ℝ}

/-- The residual of a process `X` before time `a`: `X (t ∧ a) - ((t ∧ a) / a) X a`. -/
private noncomputable def residualBefore (a : I) (X : I → Ω → ℝ) (t : I) (ω : Ω) : ℝ :=
  X (min t a) ω - ((min t a : I) : ℝ) / a * X a ω

/-- The residual process and the value at `a` are jointly Gaussian. -/
private lemma isGaussianProcess_sumElim_residual (hX : IsGaussianProcess X P) (a : I) :
    IsGaussianProcess (Sum.elim (residualBefore a X) fun _ : Unit ↦ X a) P := by
  classical
  refine hX.of_isGaussianProcess fun s ↦ ?_
  rcases s with t | _
  · refine ⟨{min t a, a}, ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : ({min t a, a} : Finset I) ↦ ℝ) ⟨min t a, by simp⟩ -
        (((min t a : I) : ℝ) / a) • ContinuousLinearMap.proj ⟨a, by simp⟩, fun ω ↦ ?_⟩
    simp [residualBefore]
  · exact ⟨{a}, ContinuousLinearMap.proj ⟨a, by simp⟩, fun ω ↦ rfl⟩

private lemma memLp_residual (hX : IsGaussianProcess X P) (a t : I) :
    MemLp (residualBefore a X t) 2 P :=
  (hX.hasGaussianLaw_eval _).memLp_two.sub ((hX.hasGaussianLaw_eval a).memLp_two.const_mul _)

/-- The residual process is an almost everywhere measurable function of the path. -/
private lemma aemeasurable_residualBefore (a : I) (hXm : AEMeasurable (fun ω t ↦ X t ω) P) :
    AEMeasurable (fun ω t ↦ residualBefore a X t ω) P :=
  (Measurable.of_eval fun t ↦ (by fun_prop :
      Measurable fun x : I → ℝ ↦ x (min t a) - ((min t a : I) : ℝ) / a * x a)).comp_aemeasurable
    hXm

/-- The residual of a centred process is centred. -/
private lemma integral_residual (hX : IsGaussianProcess X P) (hc : ∀ t, ∫ ω, X t ω ∂P = 0)
    (a t : I) : ∫ ω, residualBefore a X t ω ∂P = 0 := by
  have := hX.isProbabilityMeasure
  simp only [residualBefore]
  rw [integral_sub ((hX.hasGaussianLaw_eval _).memLp_two.integrable one_le_two)
    (((hX.hasGaussianLaw_eval a).memLp_two.integrable one_le_two).const_mul _),
    integral_const_mul, hc, hc, mul_zero, sub_zero]

/-- Covariance with the residual, by bilinearity. -/
private lemma covariance_residual_left (hX : IsGaussianProcess X P) (a t : I) {Z : Ω → ℝ}
    (hZ : MemLp Z 2 P) :
    cov[residualBefore a X t, Z; P] =
      cov[X (min t a), Z; P] - ((min t a : I) : ℝ) / a * cov[X a, Z; P] := by
  have := hX.isProbabilityMeasure
  rw [show residualBefore a X t = X (min t a) - fun ω ↦ ((min t a : I) : ℝ) / a * X a ω from rfl,
    covariance_sub_left (hX.hasGaussianLaw_eval _).memLp_two
      ((hX.hasGaussianLaw_eval a).memLp_two.const_mul _) hZ, covariance_const_mul_left]

/-- The covariance of two residuals, by bilinearity. -/
private lemma covariance_residual (hX : IsGaussianProcess X P) (a s t : I) :
    cov[residualBefore a X t, residualBefore a X s; P] =
      cov[X (min s a), X (min t a); P] - ((min s a : I) : ℝ) / a * cov[X a, X (min t a); P] -
        ((min t a : I) : ℝ) / a *
          (cov[X (min s a), X a; P] - ((min s a : I) : ℝ) / a * cov[X a, X a; P]) := by
  rw [covariance_residual_left hX a t (memLp_residual hX a s), covariance_comm (X (min t a)),
    covariance_residual_left hX a s (hX.hasGaussianLaw_eval _).memLp_two,
    covariance_comm (X := X a) (Y := residualBefore a X s),
    covariance_residual_left hX a s (hX.hasGaussianLaw_eval a).memLp_two]

/-- If the residuals are uncorrelated with `X a`, the residual process and `X a` are
independent, so their joint law is the product of their laws. -/
private lemma map_residual_prod (hX : IsGaussianProcess X P)
    (hXm : AEMeasurable (fun ω t ↦ X t ω) P) (a : I)
    (h : ∀ t, cov[residualBefore a X t, X a; P] = 0) :
    P.map (fun ω ↦ (fun t ↦ residualBefore a X t ω, X a ω)) =
      (P.map fun ω t ↦ residualBefore a X t ω).prod (P.map (X a)) := by
  have := hX.isProbabilityMeasure
  have hR := aemeasurable_residualBefore a hXm
  have hind := (isGaussianProcess_sumElim_residual hX a).indepFun_of_covariance_eq_zero
    (fun t ↦ (memLp_residual hX a t).aestronglyMeasurable.aemeasurable)
    (fun _ ↦ hX.aemeasurable a) fun t _ ↦ h t
  exact (indepFun_iff_map_prod_eq_prod_map_map hR (hX.aemeasurable a)).1
    (hind.comp measurable_id (measurable_pi_apply ()))

/-- Two centred Gaussian processes whose residuals have the same covariances have residual
processes with the same law. -/
private lemma map_residual_eq {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    {Y : I → Ω' → ℝ} (hX : IsGaussianProcess X P) (hY : IsGaussianProcess Y P')
    (hXm : AEMeasurable (fun ω t ↦ X t ω) P) (hYm : AEMeasurable (fun ω t ↦ Y t ω) P')
    (hXc : ∀ t, ∫ ω, X t ω ∂P = 0) (hYc : ∀ t, ∫ ω, Y t ω ∂P' = 0) (a : I)
    (h : ∀ s t, cov[residualBefore a X s, residualBefore a X t; P] =
      cov[residualBefore a Y s, residualBefore a Y t; P']) :
    P.map (fun ω t ↦ residualBefore a X t ω) = P'.map fun ω t ↦ residualBefore a Y t ω := by
  classical
  have := hX.isProbabilityMeasure
  have := hY.isProbabilityMeasure
  have hXl := IsGaussianProcess.isProjectiveLimit_map_multivariateGaussian
    (aemeasurable_residualBefore a hXm)
    ((isGaussianProcess_sumElim_residual hX a).comp_right Sum.inl)
  have hYl := IsGaussianProcess.isProjectiveLimit_map_multivariateGaussian
    (aemeasurable_residualBefore a hYm)
    ((isGaussianProcess_sumElim_residual hY a).comp_right Sum.inl)
  simp only [integral_residual hX hXc, h] at hXl
  simp only [integral_residual hY hYc] at hYl
  exact hXl.unique hYl

end Residual


/-- The times `t ∧ a` lie in `[0, a]`. -/
private lemma coe_min_mem (a t : I) : 0 ≤ ((min t a : I) : ℝ) ∧ ((min t a : I) : ℝ) ≤ a :=
  ⟨(min t a).property.1, min_le_right t a⟩

/-- The residuals of a Brownian bridge are uncorrelated with its value at `a`. -/
private lemma covariance_residual_eval_bridge {Ω : Type*} [MeasurableSpace Ω]
    {b : Ω → C(I, ℝ)} {P : Measure Ω} (hb : IsBrownianBridge b P) (a t : I) :
    cov[residualBefore a (fun t ω ↦ b ω t) t, fun ω ↦ b ω a; P] = 0 := by
  rw [covariance_residual_left hb.1 a t (hb.1.hasGaussianLaw_eval a).memLp_two, hb.2.2, hb.2.2]
  obtain ⟨hx₀, hx⟩ := coe_min_mem a t
  rcases eq_or_ne (a : ℝ) 0 with h | h
  · have : ((min t a : I) : ℝ) = 0 := by linarith
    simp [this, h]
  · rw [min_eq_left hx, min_self]
    field_simp
    ring

/-- The residuals of Brownian motion are uncorrelated with its value at `a`. -/
private lemma covariance_residual_eval_brownian {Ω : Type*} [MeasurableSpace Ω]
    {B : Ω → C(I, ℝ)} {P : Measure Ω} (hB : IsBrownianOnUnit B P) (a t : I) :
    cov[residualBefore a (fun t ω ↦ B ω t) t, fun ω ↦ B ω a; P] = 0 := by
  rw [covariance_residual_left hB.1 a t (hB.1.hasGaussianLaw_eval a).memLp_two, hB.2.2, hB.2.2]
  obtain ⟨hx₀, hx⟩ := coe_min_mem a t
  rcases eq_or_ne (a : ℝ) 0 with h | h
  · have : ((min t a : I) : ℝ) = 0 := by linarith
    simp [this, h]
  · rw [min_eq_left hx, min_self]
    field_simp
    ring

/-- The covariance of the residuals of a Brownian bridge: `min s t - s t / a` on `[0, a]`. -/
private lemma covariance_residual_bridge {Ω : Type*} [MeasurableSpace Ω] {b : Ω → C(I, ℝ)}
    {P : Measure Ω} (hb : IsBrownianBridge b P) (a s t : I) :
    cov[residualBefore a (fun t ω ↦ b ω t) t, residualBefore a (fun t ω ↦ b ω t) s; P] =
      min ((min s a : I) : ℝ) (min t a : I) - (min s a : I) * (min t a : I) / a := by
  rw [covariance_residual hb.1, hb.2.2, hb.2.2, hb.2.2, hb.2.2]
  obtain ⟨hx₀, hx⟩ := coe_min_mem a t
  obtain ⟨hy₀, hy⟩ := coe_min_mem a s
  rcases eq_or_ne (a : ℝ) 0 with h | h
  · have h₁ : ((min t a : I) : ℝ) = 0 := by linarith
    have h₂ : ((min s a : I) : ℝ) = 0 := by linarith
    simp [h₁, h₂, h]
  · rw [min_eq_right hx, min_eq_left hy, min_self]
    field_simp
    ring

/-- The covariance of the residuals of Brownian motion: `min s t - s t / a` on `[0, a]`. -/
private lemma covariance_residual_brownian {Ω : Type*} [MeasurableSpace Ω] {B : Ω → C(I, ℝ)}
    {P : Measure Ω} (hB : IsBrownianOnUnit B P) (a s t : I) :
    cov[residualBefore a (fun t ω ↦ B ω t) t, residualBefore a (fun t ω ↦ B ω t) s; P] =
      min ((min s a : I) : ℝ) (min t a : I) - (min s a : I) * (min t a : I) / a := by
  rw [covariance_residual hB.1, hB.2.2, hB.2.2, hB.2.2, hB.2.2]
  obtain ⟨hx₀, hx⟩ := coe_min_mem a t
  obtain ⟨hy₀, hy⟩ := coe_min_mem a s
  rcases eq_or_ne (a : ℝ) 0 with h | h
  · have h₁ : ((min t a : I) : ℝ) = 0 := by linarith
    have h₂ : ((min s a : I) : ℝ) = 0 := by linarith
    simp [h₁, h₂, h]
  · rw [min_eq_right hx, min_eq_left hy, min_self]
    field_simp
    ring

/-- A stopped path is its residual plus a multiple of its value at `a`. -/
private lemma coe_stopAt_eq_comp {Ω₀ : Type*} (a : I) (c : Ω₀ → C(I, ℝ)) :
    (fun ω ↦ ⇑(stopAt a (c ω))) =
      (fun p : (I → ℝ) × ℝ ↦ fun t ↦ p.1 t + ((min t a : I) : ℝ) / a * p.2) ∘
        fun ω ↦ (fun t ↦ residualBefore a (fun t ω ↦ c ω t) t ω, c ω a) := by
  ext ω t
  simp [residualBefore]

/-- The residual process of a random path and its value at `a`, as a random pair. -/
private lemma aemeasurable_residualBefore_prodMk {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {Q : Measure Ω₀} {c : Ω₀ → C(I, ℝ)} (hc : AEMeasurable c Q) (a : I) :
    AEMeasurable (fun ω ↦ (fun t ↦ residualBefore a (fun t ω ↦ c ω t) t ω, c ω a)) Q :=
  (aemeasurable_residualBefore a (ContinuousMap.measurable_coeFun.comp_aemeasurable hc)).prodMk
    ((ContinuousMap.measurable_eval a).comp_aemeasurable hc)

/-- The value at `a` of a centred Gaussian process has the centred Gaussian law with variance
`cov[X a, X a]`. -/
private lemma map_eval_eq_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : I → Ω → ℝ} (hX : IsGaussianProcess X P) (hc : ∀ t, ∫ ω, X t ω ∂P = 0) (a : I) :
    P.map (X a) = gaussianReal 0 cov[X a, X a; P].toNNReal := by
  rw [(hX.hasGaussianLaw_eval a).map_eq_gaussianReal, hc, covariance_self (hX.aemeasurable a)]

/-- The laws of the stopped bridge and of the weighted stopped Brownian motion, read on `I → ℝ`:
both are the image of the product of the law of the residual process and the law
`N(0, a (1 - a))` under `(y, x) ↦ (t ↦ y t + ((t ∧ a) / a) x)`. -/
private lemma map_coe_stopAt_eq {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {b : Ω → C(I, ℝ)} {P : Measure Ω} {B : Ω' → C(I, ℝ)} {P' : Measure Ω'}
    (hb : IsBrownianBridge b P) (hB : IsBrownianOnUnit B P') {a : I} (ha : (a : ℝ) < 1) :
    ((P'.map (fun ω ↦ stopAt a (B ω))).withDensity fun f ↦
        ENNReal.ofReal (gaussianPDFReal (f a) (1 - (a : ℝ)).toNNReal 0 /
          gaussianPDFReal 0 1 0)).map (fun f : C(I, ℝ) ↦ ⇑f) =
      (P.map (fun ω ↦ stopAt a (b ω))).map fun f : C(I, ℝ) ↦ ⇑f := by
  have := hb.isProbabilityMeasure
  have := hB.isProbabilityMeasure
  set g : ℝ → ℝ≥0∞ := fun x ↦
    ENNReal.ofReal (gaussianPDFReal x (1 - (a : ℝ)).toNNReal 0 / gaussianPDFReal 0 1 0) with hg_def
  have hg : Measurable g := by
    simp only [hg_def, gaussianPDFReal]
    fun_prop
  have hΦ : Measurable fun p : (I → ℝ) × ℝ ↦ fun t ↦ p.1 t + ((min t a : I) : ℝ) / a * p.2 :=
    Measurable.of_eval fun t ↦ by fun_prop
  have hbm' : AEMeasurable (fun ω t ↦ b ω t) P :=
    ContinuousMap.measurable_coeFun.comp_aemeasurable hb.aemeasurable
  have hBm' : AEMeasurable (fun ω t ↦ B ω t) P' :=
    ContinuousMap.measurable_coeFun.comp_aemeasurable hB.aemeasurable
  have hSB : AEMeasurable (fun ω ↦ stopAt a (B ω)) P' :=
    (continuous_stopAt a).measurable.comp_aemeasurable hB.aemeasurable
  have hSb : AEMeasurable (fun ω ↦ stopAt a (b ω)) P :=
    (continuous_stopAt a).measurable.comp_aemeasurable hb.aemeasurable
  have hpB := aemeasurable_residualBefore_prodMk hB.aemeasurable a
  rw [← Measure.map_withDensity_comp (g := fun f : C(I, ℝ) ↦ g (f a)) hSB
      (hg.comp (ContinuousMap.measurable_eval a)).aemeasurable,
    AEMeasurable.map_map_of_aemeasurable ContinuousMap.measurable_coeFun.aemeasurable
      (hSB.mono_ac (withDensity_absolutelyContinuous _ _)),
    AEMeasurable.map_map_of_aemeasurable ContinuousMap.measurable_coeFun.aemeasurable hSb]
  -- the weight only sees the value at `a`
  have hGB : (fun f : C(I, ℝ) ↦ g (f a)) ∘ (fun ω ↦ stopAt a (B ω)) =
      (fun z : (I → ℝ) × ℝ ↦ g z.2) ∘
        fun ω ↦ (fun t ↦ residualBefore a (fun t ω ↦ B ω t) t ω, B ω a) := by
    ext ω
    simp
  rw [hGB, Function.comp_def (fun f : C(I, ℝ) ↦ ⇑f), coe_stopAt_eq_comp a B,
    Function.comp_def (fun f : C(I, ℝ) ↦ ⇑f), coe_stopAt_eq_comp a b,
    ← AEMeasurable.map_map_of_aemeasurable hΦ.aemeasurable
      (hpB.mono_ac (withDensity_absolutelyContinuous _ _)),
    ← AEMeasurable.map_map_of_aemeasurable hΦ.aemeasurable
      (aemeasurable_residualBefore_prodMk hb.aemeasurable a),
    Measure.map_withDensity_comp (g := fun z : (I → ℝ) × ℝ ↦ g z.2) hpB
      (hg.comp measurable_snd).aemeasurable,
    map_residual_prod hB.1 hBm' a (covariance_residual_eval_brownian hB a),
    map_residual_prod hb.1 hbm' a (covariance_residual_eval_bridge hb a),
    ← prod_withDensity_right hg,
    map_residual_eq hb.1 hB.1 hbm' hBm' hb.2.1 hB.2.1 a fun s t ↦ by
      rw [covariance_residual_bridge hb, covariance_residual_brownian hB]]
  congr 2
  rw [map_eval_eq_gaussianReal hB.1 hB.2.1, map_eval_eq_gaussianReal hb.1 hb.2.1, hB.2.2, hb.2.2,
    min_self, hg_def, withDensity_gaussianReal_eq_gaussianReal_mul_one_sub a.property.1 ha]
  ring_nf

/-- **The bridge before time `a < 1`.** The law of a Brownian bridge stopped at `a` is the law of
Brownian motion stopped at `a` with density `f ↦ p_{1-a}(f a, 0) / p_1(0, 0)`, where `p_t(x, y)`
is the Gaussian density `gaussianPDFReal x t y`. The two parts of a stopped path, its value at
`a` and its residual `f (t ∧ a) - ((t ∧ a) / a) f a`, are independent for both processes; the
residuals have the same law, and the weight turns the law `N(0, a)` of the value at `a` into the
law `N(0, a (1 - a))` of the bridge at `a`. -/
theorem IsBrownianBridge.map_stopAt_eq_withDensity {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {b : Ω → C(I, ℝ)} {P : Measure Ω} {B : Ω' → C(I, ℝ)} {P' : Measure Ω'}
    (hb : IsBrownianBridge b P) (hB : IsBrownianOnUnit B P') {a : I} (ha : (a : ℝ) < 1) :
    P.map (fun ω ↦ stopAt a (b ω)) =
      (P'.map (fun ω ↦ stopAt a (B ω))).withDensity
        fun f ↦ ENNReal.ofReal (gaussianPDFReal (f a) (1 - (a : ℝ)).toNNReal 0 /
          gaussianPDFReal 0 1 0) := by
  have := hb.isProbabilityMeasure
  refine (continuousMap_measure_ext_of_forall_finset_map_restrict_eq fun J ↦ ?_).symm
  have hJ := congrArg (fun μ : Measure (I → ℝ) ↦ μ.map J.restrict) (map_coe_stopAt_eq hb hB ha)
  rwa [Measure.map_map (Finset.measurable_restrict J) ContinuousMap.measurable_coeFun,
    Measure.map_map (Finset.measurable_restrict J) ContinuousMap.measurable_coeFun] at hJ

end TauCeti
