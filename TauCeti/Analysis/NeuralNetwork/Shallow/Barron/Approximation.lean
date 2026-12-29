/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.NeuralNetwork.Shallow.Barron.Basic
public import TauCeti.Analysis.NeuralNetwork.Shallow.Basic
public import TauCeti.Analysis.NeuralNetwork.Shallow.Sigmoidal
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import TauCeti.Analysis.Convex.Maurey
import TauCeti.Analysis.NeuralNetwork.Shallow.Barron.StepRepresentation
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow

/-!
# Barron's theorem

Let `f` be a continuous integrable real function on a finite-dimensional real inner product space
whose Fourier transform has an integrable first moment, let `σ` be a sigmoidal activation, and let
`μ` be a probability measure carried by the closed ball of radius `r` about `0`. Barron's theorem
says that for every `m ≥ 1` some one-hidden-layer network of width `m` with activation `σ`
approximates `f` in `L²(μ)` with squared error at most `(2 * r * barronNorm f) ^ 2 / m`. The
dimension of the space enters only through the Barron norm.

The function `f - f 0` lies in the closed convex hull in `L²(μ)` of steps `x ↦ 1[⟪u, x⟫ + t ≥ 0]`
multiplied by constants of absolute value `b = 2 * r * barronNorm f`, all of norm at most `b`.
Maurey's lemma approximates it by an average of `m` of them, which together with the output bias
`f 0` is a network of width `m` with the Heaviside activation, with squared error less than
`b ^ 2 / m` unless `f` is almost everywhere equal to `f 0`. This strict inequality leaves room to
replace the Heaviside activation by `σ`: networks with a sigmoidal activation approximate in `L^p`
those of the same width with the Heaviside activation.

## Main results

* `TauCeti.exists_shallowNet_lintegral_sq_le`: Barron's theorem.

## References

* A. R. Barron, *Universal approximation bounds for superpositions of a sigmoidal function*,
  IEEE Trans. Inform. Theory 39 (1993), 930–945.
* M. Telgarsky, *Deep learning theory lecture notes*, version 2021-10-27, Example 3.1, p. 22, for
  `r = 1` and threshold units.
* A. Pinkus, *Approximation theory of the MLP model in neural networks*, Acta Numerica 8 (1999),
  143–195: pp. 179–181.
-/

public section

open MeasureTheory Set
open scoped ENNReal FourierTransform RealInnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  {μ : Measure E} [IsProbabilityMeasure μ]

/-- A step multiplied by a constant of absolute value `b` has norm at most `b` in `L²(μ)`. -/
private theorem norm_le_of_ae_eq_step {b c t : ℝ} {u : E} {G : Lp ℝ 2 μ} (hc : |c| = b)
    (hG : G =ᵐ[μ] fun x ↦ c * (Ici (0 : ℝ)).indicator 1 (⟪u, x⟫ + t)) : ‖G‖ ≤ b := by
  have hb : 0 ≤ b := hc ▸ abs_nonneg c
  have h := Lp.norm_le_of_ae_bound hb (hG.mono fun x hx ↦ by
    rw [hx, norm_mul, Real.norm_eq_abs, hc]
    exact mul_le_of_le_one_right hb ((norm_indicator_le_norm_self _ _).trans (by simp)))
  have hμ : measureUnivNNReal μ = 1 := by simp [measureUnivNNReal]
  simpa [hμ] using h

variable [FiniteDimensional ℝ E] [BorelSpace E] {f : E → ℝ} {r : ℝ} {m : ℕ} {σ : ℝ → ℝ}

/-- A function of finite Barron norm is bounded on balls, so `f - f 0` is in `L²(μ)`. -/
private theorem memLp_sub_apply_zero (hf : Continuous f) (hfi : Integrable f)
    (hB : Integrable fun ξ ↦ ‖ξ‖ * ‖𝓕 (fun x => (f x : ℂ)) ξ‖)
    (hμ : μ (Metric.closedBall 0 r)ᶜ = 0) : MemLp (fun x ↦ f x - f 0) 2 μ := by
  refine .of_bound (by fun_prop) (r * barronNorm f) ?_
  filter_upwards [compl_mem_ae_iff.2 hμ] with x hx
  rw [compl_compl, mem_closedBall_zero_iff] at hx
  exact (abs_sub_apply_zero_le_norm_mul_barronNorm hf hfi hB x).trans
    (mul_le_mul_of_nonneg_right hx (barronNorm_nonneg f))

/-- Barron's theorem for the Heaviside activation, with a strict inequality: the average given by
Maurey's lemma is a network of width `m`. -/
private theorem exists_eLpNorm_sub_eval_step_lt (hf : Continuous f) (hfi : Integrable f)
    (hB : Integrable fun ξ ↦ ‖ξ‖ * ‖𝓕 (fun x => (f x : ℂ)) ξ‖) (hr : 0 ≤ r)
    (hμ : μ (Metric.closedBall 0 r)ᶜ = 0) (hne : ¬ f =ᵐ[μ] fun _ ↦ f 0) (hm : 0 < m) :
    ∃ N : ShallowNet E m, eLpNorm (fun x ↦ f x - N.eval ((Ici (0 : ℝ)).indicator 1) x) 2 μ <
      ENNReal.ofReal √((2 * r * barronNorm f) ^ 2 / m) := by
  set b := 2 * r * barronNorm f
  have hmem : MemLp (fun x ↦ f x - f 0) 2 μ := memLp_sub_apply_zero hf hfi hB hμ
  set F : Lp ℝ 2 μ := hmem.toLp with hFdef
  have hF : 0 < ‖F‖ := by
    refine norm_pos_iff.2 fun h ↦ hne ?_
    filter_upwards [hmem.coeFn_toLp, Lp.coeFn_zero ℝ 2 μ] with x hx h0
    rw [← hFdef, h, h0] at hx
    exact (sub_eq_zero.1 hx.symm)
  obtain ⟨g, hg, hgF⟩ := maurey_closure_convexHull (b := b) (c := b ^ 2 - ‖F‖ ^ 2 / 2)
    (by rintro G ⟨c, u, t, hc, hG⟩; exact norm_le_of_ae_eq_step hc hG)
    (mem_closure_convexHull_step_of_ae_eq hf hfi hB hr hμ hmem.coeFn_toLp) hm
    (by linarith [pow_pos hF 2])
  choose c u t _ hgi using hg
  refine ⟨⟨u, t, fun i ↦ (m : ℝ)⁻¹ * c i, f 0⟩, ?_⟩
  have hae : (F - (m : ℝ)⁻¹ • ∑ i, g i : Lp ℝ 2 μ) =ᵐ[μ] fun x ↦
      f x - (⟨u, t, fun i ↦ (m : ℝ)⁻¹ * c i, f 0⟩ : ShallowNet E m).eval
        ((Ici (0 : ℝ)).indicator 1) x := by
    filter_upwards [Lp.coeFn_sub F ((m : ℝ)⁻¹ • ∑ i, g i), hmem.coeFn_toLp,
      Lp.coeFn_smul (m : ℝ)⁻¹ (∑ i, g i), Lp.coeFn_finsetSum Finset.univ g,
      ae_all_iff.2 hgi] with x h₁ h₂ h₃ h₄ h₅
    rw [h₁, Pi.sub_apply, h₂, h₃, Pi.smul_apply, h₄, Finset.sum_apply, ShallowNet.eval_apply]
    simp only [h₅, smul_eq_mul, Finset.mul_sum, mul_assoc]
    ring
  rw [← eLpNorm_congr_ae hae, ← Lp.eNorm_def, ← ofReal_norm]
  refine (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (norm_nonneg _)).2
    (Real.lt_sqrt_of_sq_lt (hgF.trans_lt ?_))
  gcongr
  linarith [pow_pos hF 2]

/-- **Barron's theorem.** Let `f` be a continuous integrable real function on a finite-dimensional
real inner product space whose Fourier transform has an integrable first moment
`ξ ↦ ‖ξ‖ ‖𝓕 f ξ‖`. For every sigmoidal activation `σ`, every probability measure `μ` carried by the
closed ball of radius `r` about `0` and every `m ≥ 1`, some network with `m` hidden units and
activation `σ` approximates `f` in `L²(μ)` with squared error at most
`(2 * r * barronNorm f) ^ 2 / m`. -/
theorem exists_shallowNet_lintegral_sq_le (hf : Continuous f) (hfi : Integrable f)
    (hB : Integrable fun ξ ↦ ‖ξ‖ * ‖𝓕 (fun x => (f x : ℂ)) ξ‖) (hσ : IsSigmoidal σ)
    (hμ : μ (Metric.closedBall 0 r)ᶜ = 0) (hm : 0 < m) :
    ∃ N : ShallowNet E m, ∫⁻ x, ENNReal.ofReal ((f x - N.eval σ x) ^ 2) ∂μ ≤
      ENNReal.ofReal ((2 * r * barronNorm f) ^ 2 / m) := by
  have hr : 0 ≤ r := by
    by_contra! hr
    simp [Metric.closedBall_eq_empty.2 hr] at hμ
  by_cases hne : f =ᵐ[μ] fun _ ↦ f 0
  · -- If `f = f 0` almost everywhere, the network with zero output coefficients is exact.
    refine ⟨⟨0, 0, 0, f 0⟩, le_of_eq_of_le ?_ zero_le⟩
    refine lintegral_eq_zero_of_ae_eq_zero (hne.mono fun x hx ↦ ?_)
    simp [ShallowNet.eval_apply, hx]
  obtain ⟨N, hN⟩ := exists_eLpNorm_sub_eval_step_lt hf hfi hB hr hμ hne hm
  obtain ⟨M, hM⟩ := hσ.exists_eLpNorm_eval_sub_eval_step_lt (μ := μ) N one_le_two
    ENNReal.ofNat_ne_top (tsub_pos_of_lt hN).ne'
  refine ⟨M, ?_⟩
  have hsm : AEStronglyMeasurable (fun x ↦ f x - M.eval σ x) μ :=
    hf.aestronglyMeasurable.sub (hσ.memLp_eval (p := 2) M).aestronglyMeasurable
  have hle : eLpNorm (fun x ↦ f x - M.eval σ x) 2 μ ≤
      ENNReal.ofReal √((2 * r * barronNorm f) ^ 2 / m) := by
    have h := eLpNorm_sub_le (μ := μ) (p := 2)
      (f := fun x ↦ f x - N.eval ((Ici (0 : ℝ)).indicator 1) x)
      (g := fun x ↦ M.eval σ x - N.eval ((Ici (0 : ℝ)).indicator 1) x) one_le_two
    refine (h.trans (add_le_add_right hM.le _)).trans_eq' ?_ |>.trans_eq
      (add_tsub_cancel_of_le hN.le)
    congr 1
    funext x
    simp
  calc ∫⁻ x, ENNReal.ofReal ((f x - M.eval σ x) ^ 2) ∂μ
      = eLpNorm (fun x ↦ f x - M.eval σ x) 2 μ ^ 2 := by
        rw [eLpNorm_two_sq_eq_lintegral hsm]
        simp_rw [← Real.eNorm_of_nonneg (sq_nonneg _), eNorm_pow]
    _ ≤ ENNReal.ofReal √((2 * r * barronNorm f) ^ 2 / m) ^ 2 := by gcongr
    _ = ENNReal.ofReal ((2 * r * barronNorm f) ^ 2 / m) := by
        rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]

end TauCeti
