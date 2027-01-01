/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.DifferentialEntropy.Basic
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.InformationTheory.DifferentialEntropy.Convolution
import TauCeti.InformationTheory.DifferentialEntropy.Gaussian
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.LinearAlgebra.Matrix.PosSemidef
import TauCeti.MeasureTheory.Group.Convolution.Integrable
import TauCeti.Probability.Distributions.Gaussian.Continuity
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Sum.Multivariate

/-!
# Differential entropy at the two ends of the heat flow

For a probability measure `μ` on `EuclideanSpace ℝ ι` and `t ≥ 0`, the heat flow of `μ` at time `t`
is `μ ∗ N(0, t • 1)`, the law of `X + √t Z` for `X ∼ μ` and an independent standard Gaussian `Z`.
When `μ` has a finite second moment, write `h_t = h(μ ∗ N(0, t • 1))` for its differential entropy
and `d` for the dimension. This file proves that `h_t` tends to the entropy `h(μ)` of the initial
law as `t → 0⁺` and behaves like the entropy `(d / 2) log (2πe t)` of the Gaussian noise alone as
`t → ∞`:

* `TauCeti.tendsto_differentialEntropy_conv_nhdsGT_zero`: `h_t → h(μ)` in `EReal` as `t → 0⁺`,
  including when `h(μ) = ⊥`, for instance when `μ` has no density;
* `TauCeti.tendsto_differentialEntropy_conv_sub_atTop`: `h_t - (d / 2) log (2πe t) → 0` in `EReal`
  as `t → ∞`.

These limits are the boundary values needed to integrate de Bruijn's identity along the heat flow,
as in Stam's proof of the entropy power inequality.

For small times, `h(μ) ≤ h_t` because adding an independent summand does not decrease the
entropy (`TauCeti.differentialEntropy_le_conv_left`). Conversely, against the standard Gaussian law
`γ = N(0, 1)`, `h(ρ) = (d log (2π) + ∫ ‖x‖² dρ) / 2 - klDiv ρ γ` for every `ρ` with a finite second
moment (`TauCeti.klDiv_multivariateGaussian_zero_one`). Along the heat flow the second moment is
`∫ ‖x‖² dμ + t d` (`TauCeti.Probability.integral_norm_sq_conv_multivariateGaussian_smul_one`),
which tends to `∫ ‖x‖² dμ`, while `μ ∗ N(0, t • 1)` tends weakly to `μ`
(`MeasureTheory.ProbabilityMeasure.tendsto_conv_multivariateGaussian_smul_one_nhdsGE_zero`), so
the lower semicontinuity of the divergence (`TauCeti.lowerSemicontinuous_klDiv_probabilityMeasure`)
bounds the limit superior of `h_t` by `h(μ)`.

For large times, `(d / 2) log (2πe t) = h(N(0, t • 1)) ≤ h_t`, again because adding an independent
summand does not decrease the entropy. In the other direction the maximum entropy bound under a
second moment constraint (`TauCeti.differentialEntropy_le_of_integral_norm_sq_le`) gives
`h_t ≤ (d / 2) log (2πe (∫ ‖x‖² dμ + t d) / d)`, which exceeds `(d / 2) log (2πe t)` by
`(d / 2) log (1 + ∫ ‖x‖² dμ / (t d)) → 0`.

For a Gaussian law the whole flow is explicit: for positive semidefinite `S` and `t > 0`,
`h(N(m, S) ∗ N(0, t • 1)) = (1/2) log ((2πe)^d det (S + t • 1))`
(`TauCeti.differentialEntropy_multivariateGaussian_conv`).

## References

* O. Rioul, *Information theoretic proofs of entropy power inequalities*, IEEE Trans. Inform.
  Theory 57 (2011), 33–55, Lemma 3 and its proof, and §II-E1.
* Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, Cambridge University
  Press, 2024, proof of Theorem 3.16.
-/

public section

open Filter Matrix MeasureTheory ProbabilityTheory InformationTheory Real Topology

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure (EuclideanSpace ℝ ι)}

/-- The differential entropy is the Gaussian bound minus the divergence from `N(0, 1)`. -/
private theorem differentialEntropy_eq_sub_klDiv {ρ : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure ρ] (hρ : MemLp id 2 ρ) :
    differentialEntropy ρ =
      (((Fintype.card ι * Real.log (2 * π) + ∫ x, ‖x‖ ^ 2 ∂ρ) / 2 : ℝ) : EReal) -
        klDiv ρ (multivariateGaussian 0 (1 : Matrix ι ι ℝ)) := by
  rw [klDiv_multivariateGaussian_zero_one hρ]
  generalize differentialEntropy ρ = e
  induction e using EReal.rec with
  | bot => simp
  | top => simp
  | coe e => norm_cast; ring

/-- The divergence from a fixed probability measure `ν` is lower semicontinuous along the heat
flow at time zero, which tends weakly to `μ`. -/
private theorem eventually_lt_klDiv_conv_multivariateGaussian [IsProbabilityMeasure μ]
    {ν : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure ν] {y : EReal}
    (hy : y < klDiv μ ν) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, y < klDiv (μ ∗ multivariateGaussian 0 (t • (1 : Matrix ι ι ℝ))) ν := by
  have hl := continuous_coe_ennreal_ereal.continuousAt.comp_lowerSemicontinuousAt
    (lowerSemicontinuous_klDiv_probabilityMeasure (α := EuclideanSpace ℝ ι)
      (μ.toProbabilityMeasure, ν.toProbabilityMeasure))
    (fun _ _ h ↦ EReal.coe_ennreal_le_coe_ennreal_iff.2 h)
  have hT := ((ProbabilityMeasure.tendsto_conv_multivariateGaussian_smul_one_nhdsGE_zero
    μ.toProbabilityMeasure).mono_left (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)).prodMk_nhds
    (tendsto_const_nhds (x := ν.toProbabilityMeasure))
  simpa using hT.eventually (hl y (by simpa using hy))

/-- **Differential entropy for small times along the heat flow.** For a probability measure `μ`
with a finite second moment, `h(μ ∗ N(0, t • 1)) → h(μ)` in `EReal` as `t → 0⁺`, including when
`h(μ) = ⊥` (Rioul, Lemma 3; Polyanskiy–Wu, proof of Theorem 3.16). -/
theorem tendsto_differentialEntropy_conv_nhdsGT_zero [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) :
    Tendsto (fun t : ℝ ↦ differentialEntropy (μ ∗ multivariateGaussian 0 (t • 1))) (𝓝[>] 0)
      (𝓝 (differentialEntropy μ)) := by
  set γ := multivariateGaussian 0 (1 : Matrix ι ι ℝ)
  set c : ℝ := Fintype.card ι * Real.log (2 * π)
  set M := ∫ x, ‖x‖ ^ 2 ∂μ
  set Q : ℝ → ℝ := fun t ↦ (c + (M + t * Fintype.card ι)) / 2
  have hent (t : ℝ) (ht : 0 ≤ t) :
      differentialEntropy (μ ∗ multivariateGaussian 0 (t • (1 : Matrix ι ι ℝ))) =
        (Q t : EReal) - klDiv (μ ∗ multivariateGaussian 0 (t • (1 : Matrix ι ι ℝ))) γ := by
    rw [differentialEntropy_eq_sub_klDiv (Measure.memLp_id_conv hμ IsGaussian.memLp_two_id),
      Probability.integral_norm_sq_conv_multivariateGaussian_smul_one hμ ht]
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · -- Adding Gaussian noise does not decrease the entropy.
    exact .of_forall fun t ↦
      ha.trans_le (differentialEntropy_le_conv_left hμ IsGaussian.memLp_two_id)
  · -- Squeeze a real `r` and then a real `s` between `h(μ) = Q 0 - klDiv μ γ` and `b`.
    rw [differentialEntropy_eq_sub_klDiv hμ] at hb
    obtain ⟨r, hr, hrb⟩ := EReal.lt_iff_exists_real_btwn.1 hb
    have hK : (((c + M) / 2 - r : ℝ) : EReal) < klDiv μ γ := by
      generalize klDiv μ γ = K at hr ⊢
      induction K using ENNReal.recTopCoe with
      | top =>
        rw [EReal.coe_ennreal_top]
        exact EReal.coe_lt_top _
      | coe k =>
        rw [EReal.coe_nnreal_eq_coe_real] at hr ⊢
        norm_cast at hr ⊢
        linarith
    obtain ⟨s, hs, hsK⟩ := EReal.lt_iff_exists_real_btwn.1 hK
    have hQ : ∀ᶠ t : ℝ in 𝓝[>] 0, Q t < s + r := by
      have hc : Continuous Q := by fun_prop
      have hs' : Q 0 < s + r := by
        norm_cast at hs
        simp only [Q]
        linarith
      exact (hc.tendsto 0).mono_left nhdsWithin_le_nhds |>.eventually (gt_mem_nhds hs')
    filter_upwards [eventually_lt_klDiv_conv_multivariateGaussian hsK, hQ,
      self_mem_nhdsWithin] with t hKt hQt (ht : 0 < t)
    rw [hent t ht.le]
    calc (Q t : EReal) - klDiv (μ ∗ multivariateGaussian 0 (t • (1 : Matrix ι ι ℝ))) γ
        ≤ (Q t : EReal) - s := EReal.sub_le_sub le_rfl hKt.le
      _ < r := by norm_cast; linarith
      _ < b := hrb

/-- **Differential entropy for large times along the heat flow.** For a probability measure `μ`
with a finite second moment, `h(μ ∗ N(0, t • 1)) - (d / 2) log (2πe t) → 0` in `EReal` as
`t → ∞`, where `d` is the dimension: for large times the entropy is that of the Gaussian noise
`N(0, t • 1)` alone (Rioul, §II-E1). -/
theorem tendsto_differentialEntropy_conv_sub_atTop [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) :
    Tendsto (fun t : ℝ ↦ differentialEntropy (μ ∗ multivariateGaussian 0 (t • 1)) -
      ((Fintype.card ι / 2 * Real.log (2 * π * exp 1 * t) : ℝ) : EReal)) atTop (𝓝 0) := by
  set d : ℝ := (Fintype.card ι : ℝ) with hd
  set M := ∫ x, ‖x‖ ^ 2 ∂μ
  -- The gap between the second moment bound and the Gaussian entropy tends to `0`.
  set g : ℝ → ℝ := fun t ↦ d / 2 * Real.log (2 * π * exp 1 * (M + t * d) / d) -
    d / 2 * Real.log (2 * π * exp 1 * t)
  have hg : Tendsto g atTop (𝓝 0) := by
    rcases (Nat.cast_nonneg (Fintype.card ι) : (0 : ℝ) ≤ d).eq_or_lt with h0 | hd0
    · have hd0 : d = 0 := by rw [hd, ← h0]
      simp [g, hd0]
    have h1 : Tendsto (fun t : ℝ ↦ 1 + M / (t * d)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add
        (tendsto_const_nhds.div_atTop (tendsto_id.atTop_mul_const hd0))
    have h2 := ((Real.continuousAt_log one_ne_zero).tendsto.comp h1).const_mul (d / 2)
    rw [Real.log_one, mul_zero] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    simp only [Function.comp_apply, g]
    rw [← mul_sub, ← Real.log_div (by positivity) (by positivity)]
    have hd0' : d ≠ 0 := hd0.ne'
    congr 2
    field_simp
    ring
  -- Adding `μ` to the Gaussian noise does not decrease the entropy.
  have hlow : ∀ᶠ t in atTop, ((d / 2 * Real.log (2 * π * exp 1 * t) : ℝ) : EReal) ≤
      differentialEntropy (μ ∗ multivariateGaussian 0 (t • (1 : Matrix ι ι ℝ))) := by
    filter_upwards [eventually_gt_atTop 0] with t ht
    have h := differentialEntropy_le_conv_right hμ
      (IsGaussian.memLp_two_id (μ := multivariateGaussian 0 (t • (1 : Matrix ι ι ℝ))))
    rw [differentialEntropy_multivariateGaussian (PosDef.one.smul ht)] at h
    convert h using 3
    rw [det_smul, det_one, mul_one, ← mul_pow, Real.log_pow]
    ring
  -- The Gaussian maximum entropy bound under the second moment `M + t d`.
  have hup : ∀ᶠ t in atTop,
      differentialEntropy (μ ∗ multivariateGaussian 0 (t • (1 : Matrix ι ι ℝ))) ≤
        ((d / 2 * Real.log (2 * π * exp 1 * (M + t * d) / d) : ℝ) : EReal) := by
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact differentialEntropy_le_of_integral_norm_sq_le
      (Measure.memLp_id_conv hμ IsGaussian.memLp_two_id)
      (Probability.integral_norm_sq_conv_multivariateGaussian_smul_one hμ ht).le
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (continuous_coe_real_ereal.tendsto 0).comp hg) ?_ ?_
  · filter_upwards [hlow] with t ht
    exact (EReal.sub_nonneg (.inr (EReal.coe_ne_top _)) (.inr (EReal.coe_ne_bot _))).2 ht
  · filter_upwards [hup] with t ht
    exact (EReal.sub_le_sub ht le_rfl).trans_eq (by simp [g])

/-- **Differential entropy of a Gaussian law along the heat flow.**
`h(N(m, S) ∗ N(0, t • 1)) = (1/2) log ((2πe)^d det (S + t • 1))` for positive semidefinite `S` and
`t > 0`. -/
theorem differentialEntropy_multivariateGaussian_conv (m : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {t : ℝ} (ht : 0 < t) :
    differentialEntropy (multivariateGaussian m S ∗ multivariateGaussian 0 (t • 1)) =
      ((Real.log ((2 * π * exp 1) ^ Fintype.card ι * (S + t • 1).det) / 2 : ℝ) : EReal) := by
  rw [Probability.multivariateGaussian_conv_multivariateGaussian _ _ hS
    (PosSemidef.one.smul ht.le), add_zero,
    differentialEntropy_multivariateGaussian (hS.posDef_add_smul_one ht)]

end TauCeti
