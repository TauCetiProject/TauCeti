/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.BrownianMotion.Bridge.Standard
public import TauCeti.Topology.ContinuousMap.Stopped
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import TauCeti.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.MeasureTheory.Measure.ContinuousMap
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.PDF
import TauCeti.Probability.RandomField.GaussianField.Basic

/-!
# The Brownian bridge before a fixed time

Before a fixed time `a < 1` the law of a Brownian bridge on `[0, 1]` (`TauCeti.IsBrownianBridge`)
has an explicit density with respect to the law of Brownian motion (`TauCeti.IsBrownianOnUnit`).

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
`N(0, a (1 - a))` (`TauCeti.Probability.withDensity_gaussianPDFReal_div_gaussianReal`), which is the
law of the bridge at time `a`.

## Main results

* `TauCeti.IsBrownianBridge.map_stopAt_eq_withDensity`: before time `a < 1`, the law of the bridge
  is the law of Brownian motion with density `p_{1-a}(f a, 0) / p_1(0, 0)`.
* `TauCeti.IsBrownianBridge.absolutelyContinuous_map_stopAt`: before time `a < 1`, the law of the
  bridge is absolutely continuous with respect to the law of Brownian motion.
* `TauCeti.IsBrownianBridge.integral_stopAt_eq`: the same comparison for the means of a function of
  the path stopped at `a < 1`.
* `MeasureTheory.TendstoInDistribution.tendsto_integral_stopAt_mul_gaussianPDFReal`: if random paths
  `X i` converge in distribution to Brownian motion, then for every bounded continuous `F` and every
  `a < 1`, the means of `F (stopAt a (X i))`, weighted by `p_{1-a}(X i a, 0) / p_1(0, 0)`, converge
  to the mean of `F` of the bridge stopped at `a`.

## References

* I. Karatzas, S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, §5.6.B.
-/

public section

open Filter MeasureTheory ProbabilityTheory unitInterval
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace TauCeti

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
  unfold residualBefore
  rw [covariance_fun_sub_left (hX.hasGaussianLaw_eval _).memLp_two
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

/-- The times `t ∧ a` lie in `[0, a]`. -/
private lemma coe_min_mem (a t : I) : 0 ≤ ((min t a : I) : ℝ) ∧ ((min t a : I) : ℝ) ≤ a :=
  ⟨(min t a).property.1, min_le_right t a⟩

variable (hX : IsGaussianProcess X P) (κ : ℝ)
  (hcov : ∀ s t : I, cov[X s, X t; P] = min (s : ℝ) t - κ * s * t)

include hX hcov in
/-- The residual is uncorrelated with the endpoint for every coefficient `κ`. -/
private lemma covariance_residual_eval (a t : I) :
    cov[residualBefore a X t, X a; P] = 0 := by
  rw [covariance_residual_left hX a t (hX.hasGaussianLaw_eval a).memLp_two, hcov, hcov]
  obtain ⟨hx₀, hx⟩ := coe_min_mem a t
  rcases eq_or_ne (a : ℝ) 0 with h | h
  · have : ((min t a : I) : ℝ) = 0 := by linarith
    simp [this, h]
  · rw [min_eq_left hx, min_self]
    field_simp
    ring

include hX hcov in
/-- The term `κ * s * t` cancels from the covariance of the residuals. -/
private lemma covariance_residual_of_covariance_eq (a s t : I) :
    cov[residualBefore a X t, residualBefore a X s; P] =
      min ((min s a : I) : ℝ) (min t a : I) - (min s a : I) * (min t a : I) / a := by
  rw [covariance_residual hX, hcov, hcov, hcov, hcov]
  obtain ⟨hx₀, hx⟩ := coe_min_mem a t
  obtain ⟨hy₀, hy⟩ := coe_min_mem a s
  rcases eq_or_ne (a : ℝ) 0 with h | h
  · have h₁ : ((min t a : I) : ℝ) = 0 := by linarith
    have h₂ : ((min s a : I) : ℝ) = 0 := by linarith
    simp [h₁, h₂, h]
  · rw [min_eq_right hx, min_eq_left hy, min_self]
    field_simp
    ring

end Residual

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

/-- The law `N(0, a)` with density `x ↦ p_{1-a}(x, 0) / p_1(0, 0)` is `N(0, a (1 - a))`: the case
`v = a`, `w = 1 - a` of the Gaussian identity. -/
private lemma withDensity_gaussianReal_eq {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a < 1) :
    (gaussianReal 0 a.toNNReal).withDensity
        (fun x ↦ ENNReal.ofReal (gaussianPDFReal x (1 - a).toNNReal 0 / gaussianPDFReal 0 1 0)) =
      gaussianReal 0 (a * (1 - a)).toNNReal := by
  have hadd : a.toNNReal + (1 - a).toNNReal = 1 := by
    rw [← Real.toNNReal_add ha₀ (sub_nonneg.2 ha₁.le), add_sub_cancel, Real.toNNReal_one]
  have h := Probability.withDensity_gaussianPDFReal_div_gaussianReal 0 0 a.toNNReal
    (w := (1 - a).toNNReal) (by simpa using ha₁)
  simpa only [hadd, mul_zero, add_zero, zero_div, div_one, ← Real.toNNReal_mul ha₀] using h

/-- The law of a stopped random path, weighted by a function `g` of the value at `a` and read on
`I → ℝ`, is the image under `(y, x) ↦ (t ↦ y t + ((t ∧ a) / a) x)` of the joint law of the residual
process and the value at `a`, weighted by `g`. -/
private lemma map_coe_withDensity_stopAt {Ω₀ : Type*} [MeasurableSpace Ω₀] {Q : Measure Ω₀}
    {c : Ω₀ → C(I, ℝ)} (hc : AEMeasurable c Q) (a : I) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ((Q.map (fun ω ↦ stopAt a (c ω))).withDensity fun f ↦ g (f a)).map (fun f : C(I, ℝ) ↦ ⇑f) =
      ((Q.map fun ω ↦ (fun t ↦ residualBefore a (fun t ω ↦ c ω t) t ω, c ω a)).withDensity
        fun z ↦ g z.2).map fun p t ↦ p.1 t + ((min t a : I) : ℝ) / a * p.2 := by
  have hΦ : Measurable fun p : (I → ℝ) × ℝ ↦ fun t ↦ p.1 t + ((min t a : I) : ℝ) / a * p.2 :=
    Measurable.of_eval fun t ↦ by fun_prop
  have hS : AEMeasurable (fun ω ↦ stopAt a (c ω)) Q :=
    (continuous_stopAt a).measurable.comp_aemeasurable hc
  have hp := aemeasurable_residualBefore_prodMk hc a
  -- The weight only sees the value at `a`, which stopping does not change.
  have hG : (fun f : C(I, ℝ) ↦ g (f a)) ∘ (fun ω ↦ stopAt a (c ω)) =
      (fun z : (I → ℝ) × ℝ ↦ g z.2) ∘
        fun ω ↦ (fun t ↦ residualBefore a (fun t ω ↦ c ω t) t ω, c ω a) := by
    simp [Function.comp_def]
  rw [← Measure.map_withDensity_comp (g := fun f : C(I, ℝ) ↦ g (f a)) hS
      (hg.comp (ContinuousMap.measurable_eval a)).aemeasurable,
    AEMeasurable.map_map_of_aemeasurable ContinuousMap.measurable_coeFun.aemeasurable
      (hS.mono_ac (withDensity_absolutelyContinuous _ _)),
    -- Reconstruct the stopped path from its residual and its value at `a`.
    hG, Function.comp_def (fun f : C(I, ℝ) ↦ ⇑f), coe_stopAt_eq_comp a c,
    ← AEMeasurable.map_map_of_aemeasurable hΦ.aemeasurable
      (hp.mono_ac (withDensity_absolutelyContinuous _ _)),
    Measure.map_withDensity_comp (g := fun z : (I → ℝ) × ℝ ↦ g z.2) hp
      (hg.comp measurable_snd).aemeasurable]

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
  have hg : Measurable fun x ↦ ENNReal.ofReal
      (gaussianPDFReal x (1 - (a : ℝ)).toNNReal 0 / gaussianPDFReal 0 1 0) := by
    simp only [gaussianPDFReal]
    fun_prop
  have hbm' : AEMeasurable (fun ω t ↦ b ω t) P :=
    ContinuousMap.measurable_coeFun.comp_aemeasurable hb.aemeasurable
  have hBm' : AEMeasurable (fun ω t ↦ B ω t) P' :=
    ContinuousMap.measurable_coeFun.comp_aemeasurable hB.aemeasurable
  -- The bridge is the case of the constant weight `1`.
  have hbridge := map_coe_withDensity_stopAt hb.aemeasurable a (g := fun _ ↦ 1) measurable_const
  simp only [← Pi.one_def, withDensity_one] at hbridge
  rw [hbridge, map_coe_withDensity_stopAt hB.aemeasurable a hg,
    -- Independence factors the joint laws, leaving the weight on the endpoint.
    map_residual_prod hB.1 hBm' a (covariance_residual_eval hB.1 0 (by simpa using hB.2.2) a),
    map_residual_prod hb.1 hbm' a (covariance_residual_eval hb.1 1 (by simpa using hb.2.2) a),
    ← prod_withDensity_right hg,
    -- The residual laws agree because their covariances are independent of κ.
    map_eq_of_isGaussianProcess (aemeasurable_residualBefore a hbm')
      (aemeasurable_residualBefore a hBm')
      ((isGaussianProcess_sumElim_residual hb.1 a).comp_right Sum.inl)
      ((isGaussianProcess_sumElim_residual hB.1 a).comp_right Sum.inl)
      (fun t ↦ by rw [integral_residual hb.1 hb.2.1, integral_residual hB.1 hB.2.1])
      (fun s t ↦ by
        rw [covariance_residual_of_covariance_eq hb.1 1 (by simpa using hb.2.2),
          covariance_residual_of_covariance_eq hB.1 0 (by simpa using hB.2.2)])]
  -- Only the one-dimensional Gaussian density identity remains.
  congr 2
  rw [map_eval_eq_gaussianReal hB.1 hB.2.1, map_eval_eq_gaussianReal hb.1 hb.2.1, hB.2.2, hb.2.2,
    min_self, withDensity_gaussianReal_eq a.property.1 ha, mul_sub, mul_one]

/-- **The bridge before time `a < 1`.** The law of a Brownian bridge stopped at `a` is the law of
Brownian motion stopped at `a` with density `f ↦ p_{1-a}(f a, 0) / p_1(0, 0)`, where `p_t(x, y)`
is the Gaussian density `gaussianPDFReal x t y`. -/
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

/-- Before a fixed time `a < 1` the law of a Brownian bridge is absolutely continuous with respect
to the law of Brownian motion: a null event of Brownian motion which depends only on the path up to
time `a` is null for the bridge. -/
theorem IsBrownianBridge.absolutelyContinuous_map_stopAt {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {b : Ω → C(I, ℝ)} {P : Measure Ω} {B : Ω' → C(I, ℝ)} {P' : Measure Ω'}
    (hb : IsBrownianBridge b P) (hB : IsBrownianOnUnit B P') {a : I} (ha : (a : ℝ) < 1) :
    P.map (fun ω ↦ stopAt a (b ω)) ≪ P'.map (fun ω ↦ stopAt a (B ω)) :=
  hb.map_stopAt_eq_withDensity hB ha ▸ withDensity_absolutelyContinuous _ _

/-- The weight `f ↦ p_{1-a}(f a, 0) / p_1(0, 0)` is a continuous function of the path. -/
private lemma continuous_gaussianPDFReal_apply_div (a : I) : Continuous fun f : C(I, ℝ) ↦
    gaussianPDFReal (f a) (1 - (a : ℝ)).toNNReal 0 / gaussianPDFReal 0 1 0 := by
  simp only [gaussianPDFReal]
  fun_prop

/-- Integral form of `TauCeti.IsBrownianBridge.map_stopAt_eq_withDensity`: before time `a < 1`, the
mean of a function `F` of the stopped bridge is the mean of `F` of the stopped Brownian motion,
weighted by `p_{1-a}(B a, 0) / p_1(0, 0)`. If `F` is not integrable, both sides are `0`. -/
theorem IsBrownianBridge.integral_stopAt_eq {Ω Ω' E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [NormedAddCommGroup E] [NormedSpace ℝ E] {b : Ω → C(I, ℝ)} {P : Measure Ω}
    {B : Ω' → C(I, ℝ)} {P' : Measure Ω'} (hb : IsBrownianBridge b P) (hB : IsBrownianOnUnit B P')
    {a : I} (ha : (a : ℝ) < 1) {F : C(I, ℝ) → E}
    (hF : AEStronglyMeasurable F (P'.map fun ω ↦ stopAt a (B ω))) :
    ∫ ω, F (stopAt a (b ω)) ∂P =
      ∫ ω, (gaussianPDFReal (B ω a) (1 - (a : ℝ)).toNNReal 0 / gaussianPDFReal 0 1 0) •
        F (stopAt a (B ω)) ∂P' := by
  have hsb : AEMeasurable (fun ω ↦ stopAt a (b ω)) P :=
    (continuous_stopAt a).measurable.comp_aemeasurable hb.aemeasurable
  have hsB : AEMeasurable (fun ω ↦ stopAt a (B ω)) P' :=
    (continuous_stopAt a).measurable.comp_aemeasurable hB.aemeasurable
  have hD := (continuous_gaussianPDFReal_apply_div a).measurable
  rw [← integral_map hsb (hF.mono_ac (hb.absolutelyContinuous_map_stopAt hB ha)),
    hb.map_stopAt_eq_withDensity hB ha,
    MeasureTheory.integral_withDensity_ofReal hD.aemeasurable (.of_forall fun _ ↦
      div_nonneg (gaussianPDFReal_nonneg _ _ _) (gaussianPDFReal_nonneg _ _ _)),
    integral_map hsB (hD.aestronglyMeasurable.fun_smul hF)]
  simp

/-- **From Brownian motion to the bridge before time `a < 1`.** Let `B` be a Brownian motion on
`[0, 1]` and `b` a Brownian bridge. If the random paths `X i` converge in distribution to `B`, then
for every bounded continuous `F` the means of `F (stopAt a (X i))`, weighted by
`p_{1-a}(X i a, 0) / p_1(0, 0)`, converge to the mean of `F (stopAt a b)`. Here `p_t(x, y)` is the
Gaussian density `gaussianPDFReal x t y`, and the weight is that of
`TauCeti.IsBrownianBridge.map_stopAt_eq_withDensity`. -/
theorem _root_.MeasureTheory.TendstoInDistribution.tendsto_integral_stopAt_mul_gaussianPDFReal
    {ι : Type*} {l : Filter ι} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)] {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁] {P₂ : Measure Ω₂}
    {X : ∀ i, Ω i → C(I, ℝ)} {B : Ω₁ → C(I, ℝ)} {b : Ω₂ → C(I, ℝ)}
    (hX : TendstoInDistribution X l B μ P₁) (hB : IsBrownianOnUnit B P₁)
    (hb : IsBrownianBridge b P₂) {a : I} (ha : (a : ℝ) < 1) (F : C(I, ℝ) →ᵇ ℝ) :
    Tendsto (fun i ↦ ∫ ω, F (stopAt a (X i ω)) *
        (gaussianPDFReal (X i ω a) (1 - (a : ℝ)).toNNReal 0 / gaussianPDFReal 0 1 0) ∂μ i) l
      (𝓝 (∫ ω, F (stopAt a (b ω)) ∂P₂)) := by
  -- The weight is a bounded continuous function `D` of the path.
  let D (f : C(I, ℝ)) : ℝ :=
    gaussianPDFReal (f a) (1 - (a : ℝ)).toNNReal 0 / gaussianPDFReal 0 1 0
  have hD0 (f : C(I, ℝ)) : 0 ≤ D f :=
    div_nonneg (gaussianPDFReal_nonneg _ _ _) (gaussianPDFReal_nonneg _ _ _)
  have hDc : Continuous D := continuous_gaussianPDFReal_apply_div a
  let G : C(I, ℝ) →ᵇ ℝ := F.compContinuous ⟨stopAt a, continuous_stopAt a⟩ *
    .ofNormedAddCommGroup D hDc _ fun f ↦ (Real.norm_of_nonneg (hD0 f)).trans_le
      (div_le_div_of_nonneg_right (Probability.gaussianPDFReal_le _ _ _)
        (gaussianPDFReal_nonneg _ _ _))
  have hG (f : C(I, ℝ)) : G f = F (stopAt a f) * D f := by simp [G]
  have hlim := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hX.forall_aemeasurable
    hB.aemeasurable).1 hX G
  -- In the limit, the weight is the density of the stopped bridge.
  rw [hb.integral_stopAt_eq hB ha F.continuous.aestronglyMeasurable]
  simpa only [hG, D, smul_eq_mul, mul_comm] using hlim

end TauCeti
