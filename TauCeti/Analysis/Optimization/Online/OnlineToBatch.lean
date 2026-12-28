/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Analysis.Optimization.Online.Regret
import TauCeti.Probability.Independence.CondExp

/-!
# Online-to-batch conversion

An online learner that sees independent samples one at a time can be turned into a batch
learner: the weighted average of its plays has small expected risk. Let `f : V → Ξ → ℝ` be a
loss, convex in the point, and let `F y = ∫ z, f y z ∂μ` be the risk of `y` for samples of law
`μ`. At round `t` the learner plays the random point `x t`, then the sample `ξ t` of law `μ` is
revealed and the learner pays `f (x t) (ξ t)`. If the sample `ξ t` is independent of the
information `𝓕 t` on which the play `x t` depends, the expected loss of round `t` is the expected
risk of `x t`, so the expected regret is a weighted sum of expected excess risks. Jensen's
inequality for the convex risk `F` then bounds the expected risk of the weighted average of the
plays by the risk of any comparator plus the expected regret divided by the total weight.

The hypothesis on the information covers i.i.d. samples with `x t` a measurable function of
`ξ 0, …, ξ (t - 1)` and of randomness independent of the samples: take for `𝓕 t` the σ-algebra
these generate. The weights `α t` give the plain average of the plays for `α = 1`; the losses of
round `t` are weighted by `α t` in the regret as well.

## Main results

* `TauCeti.OnlineConvexOptimization.integral_regret_eq_sum_mul_sub`: the expected weighted
  regret is `∑_{t < T} α t (E[F (x t)] - F u)`.
* `TauCeti.OnlineConvexOptimization.integral_risk_weightedAverage_le`: the
  **online-to-batch conversion**, the expected risk of the weighted average
  `(range T).centerMass α x` of the plays is at most `F u` plus the expected weighted regret
  divided by `∑_{t < T} α t`.

## References

* F. Orabona, *A modern introduction to online learning*, arXiv:1912.13213, Theorem 3.1.
* N. Cesa-Bianchi, A. Conconi and C. Gentile, *On the generalization ability of on-line learning
  algorithms*, IEEE Trans. Inform. Theory **50** (2004), 2050–2057.
-/

public section

open Finset MeasureTheory ProbabilityTheory

namespace TauCeti.OnlineConvexOptimization

variable {Ω Ξ V : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [MeasurableSpace Ξ] {μ : Measure Ξ} [MeasurableSpace V] {K : Set V} {f : V → Ξ → ℝ} {M : ℝ}
  {ξ : ℕ → Ω → Ξ} {x : ℕ → Ω → V} {𝓕 : ℕ → MeasurableSpace Ω} {α : ℕ → ℝ} {T : ℕ} {u : V}

/-- **The expected regret as a sum of excess risks.** If the sample `ξ t` has law `μ` and is
independent of the information `𝓕 t` that determines the play `x t`, the expected regret on the
losses `α t * f · (ξ t)` is `∑_{t < T} α t (E[F (x t)] - F u)`, where `F y = ∫ z, f y z ∂μ` is the
risk. The loss `f` is jointly measurable and bounded on `K`, where the plays and the comparator
lie. -/
theorem integral_regret_eq_sum_mul_sub [IsFiniteMeasure P] (hf : Measurable (Function.uncurry f))
    (hfM : ∀ y ∈ K, ∀ z, |f y z| ≤ M) (hξ : ∀ t < T, Measurable (ξ t))
    (hlaw : ∀ t < T, P.map (ξ t) = μ) (h𝓕 : ∀ t < T, 𝓕 t ≤ mΩ)
    (hx : ∀ t < T, Measurable[𝓕 t] (x t)) (hxK : ∀ t < T, ∀ ω, x t ω ∈ K)
    (hind : ∀ t < T, Indep (𝓕 t) (MeasurableSpace.comap (ξ t) inferInstance) P) (hu : u ∈ K) :
    ∫ ω, regret (fun t y ↦ α t * f y (ξ t ω)) (fun t ↦ x t ω) T u ∂P =
      ∑ t ∈ range T, α t * (∫ ω, ∫ z, f (x t ω) z ∂μ ∂P - ∫ z, f u z ∂μ) := by
  -- Each loss is a measurable function of the round's play and sample, bounded by `M`.
  have hloss : ∀ t < T, ∀ {y : Ω → V}, Measurable y → (∀ ω, y ω ∈ K) →
      Integrable (fun ω ↦ f (y ω) (ξ t ω)) P := fun t ht y hy hyK ↦
    .of_bound (hf.comp (hy.prodMk (hξ t ht))).aestronglyMeasurable M
      (ae_of_all _ fun ω ↦ hfM _ (hyK ω) _)
  have hx' : ∀ t < T, Measurable (x t) := fun t ht ↦ (hx t ht).mono (h𝓕 t ht) le_rfl
  simp only [regret_def]
  rw [integral_finsetSum _ fun t ht ↦ ?_]
  swap
  · have ht := mem_range.1 ht
    exact ((hloss t ht (hx' t ht) (hxK t ht)).const_mul _).sub
      ((hloss t ht measurable_const fun _ ↦ hu).const_mul _)
  refine sum_congr rfl fun t ht ↦ ?_
  have ht := mem_range.1 ht
  rw [integral_sub ((hloss t ht (hx' t ht) (hxK t ht)).const_mul _)
      ((hloss t ht measurable_const fun _ ↦ hu).const_mul _), integral_const_mul,
    integral_const_mul, mul_sub]
  -- Integrating out the sample, which is independent of the play.
  have hplay := TauCeti.Probability.integral_comp_prodMk_eq_integral_integral_of_indep (h𝓕 t ht)
    (hx t ht) (hξ t ht) (hind t ht).symm hf.aestronglyMeasurable (hloss t ht (hx' t ht) (hxK t ht))
  simp only [Function.uncurry_apply_pair, hlaw t ht] at hplay
  have hcomp : ∫ ω, f u (ξ t ω) ∂P = ∫ z, f u z ∂μ := by
    rw [← hlaw t ht, integral_map (hξ t ht).aemeasurable hf.of_uncurry_left.aestronglyMeasurable]
  rw [hplay, hcomp]

/-- **Online-to-batch conversion.** Let `f` be a jointly measurable loss, bounded on `K` and
convex on `K` in the point, with risk `F y = ∫ z, f y z ∂μ`. If at each round `t < T` the
sample `ξ t` has law `μ` and is independent of the information `𝓕 t` that determines the play
`x t ∈ K`, then for nonnegative weights `α` of positive total and every comparator `u ∈ K`, the
expected risk of the weighted average `(range T).centerMass α x` of the plays, which is
`(∑_{t < T} α t)⁻¹ • ∑_{t < T} α t • x t`, is at most `F u` plus the expected regret on the
losses `α t * f · (ξ t)` divided by `∑_{t < T} α t`.

Positive weights and `T ≥ 1` give a positive total. -/
theorem integral_risk_weightedAverage_le [IsProbabilityMeasure P] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [BorelSpace V] [SecondCountableTopology V]
    (hf : Measurable (Function.uncurry f)) (hfM : ∀ y ∈ K, ∀ z, |f y z| ≤ M)
    (hconv : ∀ z, ConvexOn ℝ K (f · z)) (hξ : ∀ t < T, Measurable (ξ t))
    (hlaw : ∀ t < T, P.map (ξ t) = μ) (h𝓕 : ∀ t < T, 𝓕 t ≤ mΩ)
    (hx : ∀ t < T, Measurable[𝓕 t] (x t)) (hxK : ∀ t < T, ∀ ω, x t ω ∈ K)
    (hind : ∀ t < T, Indep (𝓕 t) (MeasurableSpace.comap (ξ t) inferInstance) P)
    (hα : ∀ t < T, 0 ≤ α t) (hαT : 0 < ∑ t ∈ range T, α t) (hu : u ∈ K) :
    ∫ ω, ∫ z, f ((range T).centerMass α fun t ↦ x t ω) z ∂μ ∂P ≤
      ∫ z, f u z ∂μ +
        (∫ ω, regret (fun t y ↦ α t * f y (ξ t ω)) (fun t ↦ x t ω) T u ∂P) /
          ∑ t ∈ range T, α t := by
  have hT : 0 < T := Nat.pos_of_ne_zero <| by rintro rfl; simp at hαT
  have : IsProbabilityMeasure μ := hlaw 0 hT ▸ inferInstance
  have hK : Convex ℝ K := (hconv (nonempty_of_isProbabilityMeasure μ).some).1
  have hx' : ∀ t < T, Measurable (x t) := fun t ht ↦ (hx t ht).mono (h𝓕 t ht) le_rfl
  -- The risk `F` is measurable, bounded by `M` and convex on `K`.
  have hFmeas : Measurable fun y ↦ ∫ z, f y z ∂μ :=
    hf.stronglyMeasurable.integral_prod_right'.measurable
  have hFM : ∀ y ∈ K, ‖∫ z, f y z ∂μ‖ ≤ M := fun y hy ↦ by
    simpa using norm_integral_le_of_norm_le_const (μ := μ) (ae_of_all _ fun z ↦
      (Real.norm_eq_abs _).trans_le (hfM y hy z))
  have hFconv : ConvexOn ℝ K fun y ↦ ∫ z, f y z ∂μ :=
    integral_convexOn_of_integrand_ae (f := fun z y ↦ f y z) hK (ae_of_all _ hconv) fun y hy ↦
      .of_bound hf.of_uncurry_left.aestronglyMeasurable M (ae_of_all _ (hfM y hy))
  have hrisk : ∀ t < T, Integrable (fun ω ↦ ∫ z, f (x t ω) z ∂μ) P := fun t ht ↦
    .of_bound (hFmeas.comp (hx' t ht)).aestronglyMeasurable M
      (ae_of_all _ fun ω ↦ hFM _ (hxK t ht ω))
  -- The weighted average of the plays lies in `K` and is measurable.
  have hmem : ∀ ω, (range T).centerMass α (fun t ↦ x t ω) ∈ K := fun ω ↦
    hK.centerMass_mem (fun t ht ↦ hα t (mem_range.1 ht)) hαT fun t ht ↦ hxK t (mem_range.1 ht) ω
  have hmeas : Measurable fun ω ↦ (range T).centerMass α fun t ↦ x t ω :=
    (Finset.measurable_sum _ fun t ht ↦ (hx' t (mem_range.1 ht)).const_smul (α t)).const_smul _
  -- Jensen's inequality for the convex risk, integrated over `ω`.
  calc ∫ ω, ∫ z, f ((range T).centerMass α fun t ↦ x t ω) z ∂μ ∂P
      ≤ ∫ ω, (∑ t ∈ range T, α t)⁻¹ * ∑ t ∈ range T, α t * ∫ z, f (x t ω) z ∂μ ∂P := by
        refine integral_mono (.of_bound (hFmeas.comp hmeas).aestronglyMeasurable M
          (ae_of_all _ fun ω ↦ hFM _ (hmem ω)))
          ((integrable_finsetSum _ fun t ht ↦ (hrisk t (mem_range.1 ht)).const_mul _).const_mul _)
          fun ω ↦ ?_
        simpa [Finset.centerMass, smul_eq_mul] using
          hFconv.map_centerMass_le (fun t ht ↦ hα t (mem_range.1 ht)) hαT
            fun t ht ↦ hxK t (mem_range.1 ht) ω
    _ = (∑ t ∈ range T, α t)⁻¹ * ∑ t ∈ range T, α t * ∫ ω, ∫ z, f (x t ω) z ∂μ ∂P := by
        rw [integral_const_mul, integral_finsetSum _ fun t ht ↦
          (hrisk t (mem_range.1 ht)).const_mul _]
        simp only [integral_const_mul]
    _ = _ := by
        rw [integral_regret_eq_sum_mul_sub hf hfM hξ hlaw h𝓕 hx hxK hind hu]
        simp only [mul_sub, sum_sub_distrib, ← sum_mul]
        field_simp
        ring

end TauCeti.OnlineConvexOptimization
