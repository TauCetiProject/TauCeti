/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Optimization.LipschitzSmooth
public import TauCeti.InformationTheory.KullbackLeibler.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Calculus.Gradient.SqrtLog
import TauCeti.Analysis.Optimization.LipschitzSmooth.Log
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.MeasureTheory.Measure.LogLikelihoodRatio

/-!
# A first variation lower bound for relative entropy

For a compactly supported nonnegative density `f` with Lipschitz gradient and a displacement
field `v` in `L²(f μ)`, the pairing of `∇ log f` with `v` under `f μ` bounds the lower right
derivative of relative entropy from below.
This is the first variation needed in the displacement convexity proof of the HWI inequality.

The variational test `log (f + δt)` stays finite even at zeros of the density. Its cost at
the initial law is at most `δt μ(univ)`. The logarithmic mean bound and the quadratic
Taylor estimate give an integrable majorant for the difference quotients for each `δ > 0`.
-/

public section

open Filter InformationTheory MeasureTheory Real
open scoped ENNReal Gradient InnerProductSpace NNReal Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {f : E → ℝ} {K : ℝ≥0}

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {μ : Measure E} [IsFiniteMeasure μ] {v : E → E}

private theorem LipschitzSmoothWith.tendsto_integral_log_slope
    (hf : LipschitzSmoothWith ℝ K f) (hn : ∀ x, 0 ≤ f x)
    (hv : MemLp v 2 (μ.withDensity fun x ↦ ENNReal.ofReal (f x))) {δ : ℝ} (hd : 0 < δ) :
    let ν := μ.withDensity fun x ↦ ENNReal.ofReal (f x)
    Tendsto (fun t : ℝ ↦ ∫ x, (log (f (x + t • v x) + δ * t) - log (f x + δ * t)) / t ∂ν)
      (𝓝[>] 0) (𝓝 (∫ x, ⟪∇ (fun z ↦ log (f z)) x, v x⟫_ℝ ∂ν)) := by
  intro ν
  have hc := hf.differentiable.continuous
  have hp : ∀ᵐ x ∂ν, 0 < f x := ae_pos_withDensity_ofReal hc.aemeasurable
  -- Weighting by f cancels the singularity of the squared majorant.
  have hi : MemLp (fun x ↦ (√(f x))⁻¹) 2 ν := by
    apply (memLp_two_iff_integrable_sq (by fun_prop)).2
    simpa only [inv_pow, sq_sqrt (hn _), ENNReal.toReal_ofReal (hn _)] using
      hc.aemeasurable.ennreal_ofReal.integrable_inv_toReal_withDensity (μ := μ)
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x ↦ √(2 * K) * ((√(f x))⁻¹ * ‖v x‖) + K / 2 / δ * ‖v x‖ ^ 2) ?_ ?_
    (((hi.integrable_mul hv.norm).const_mul _).add (hv.norm.integrable_sq.const_mul _)) ?_
  · have hm : AEMeasurable v ν := hv.aemeasurable
    exact .of_forall fun t ↦ AEMeasurable.aestronglyMeasurable (by fun_prop)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact hp.mono fun x hx ↦ by
      rw [Real.norm_eq_abs]
      exact hf.abs_log_slope_le hn hx (v x) hd ht
  · exact hp.mono fun x hx ↦ (hf.differentiable x).tendsto_log_slope hx.ne' (v x) δ

omit [CompleteSpace E] in
private theorem klDiv_add_integral_log_slope_le
    (hc : Continuous f) (hs : HasCompactSupport f) (hn : ∀ x, 0 ≤ f x)
    (hv : AEMeasurable v (μ.withDensity fun x ↦ ENNReal.ofReal (f x)))
    {δ t : ℝ} (hd : 0 < δ) (ht : 0 < t) :
    let ν := μ.withDensity fun x ↦ ENNReal.ofReal (f x)
    ENNReal.ofReal ((klDiv ν μ).toReal + t *
      ((∫ x, (log (f (x + t • v x) + δ * t) - log (f x + δ * t)) / t ∂ν) -
        δ * μ.real Set.univ)) ≤ klDiv (ν.map fun x ↦ x + t • v x) μ := by
  intro ν
  let T := fun x ↦ x + t • v x
  let g := fun x ↦ log (f x + δ * t)
  have hT : AEMeasurable T ν := aemeasurable_id.add (hv.const_smul _)
  have hpos (x : E) : 0 < f x + δ * t := add_pos_of_nonneg_of_pos (hn x) (by positivity)
  have hg : Continuous g := (hc.add continuous_const).log fun x ↦ (hpos x).ne'
  have hi := hc.integrable_of_hasCompactSupport hs (μ := μ)
  have : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal hi.2
  have hgi (ρ : Measure E) [IsFiniteMeasure ρ] : Integrable g ρ := by
    have hsub : HasCompactSupport (fun x ↦ g x - log (δ * t)) :=
      hs.comp_left (g := fun z ↦ log (z + δ * t) - log (δ * t)) (by simp)
    simpa using (((hg.sub continuous_const).integrable_of_hasCompactSupport hsub (μ := ρ)).add
      (integrable_const (log (δ * t))))
  have he : (fun x ↦ exp (g x)) = fun x ↦ f x + δ * t := funext fun x ↦ exp_log (hpos x)
  have h := ofReal_integral_sub_integral_exp_sub_one_le_klDiv (hgi (ν.map T))
    (μ := ν.map T) (ν := μ) (by rw [he]; exact hi.add (integrable_const _))
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) h
  have hlog : Integrable (fun x ↦ f x * log (f x)) μ :=
    (continuous_mul_log.comp hc).integrable_of_hasCompactSupport hs.mul_right
  have hle : (∫ x, f x * log (f x) ∂μ) ≤ ∫ x, g x ∂ν := by
    rw [MeasureTheory.integral_withDensity_ofReal hc.aemeasurable (.of_forall hn)]
    refine integral_mono hlog ((MeasureTheory.integrable_withDensity_ofReal_iff hc.aemeasurable
      (.of_forall hn)).1 (hgi ν)) fun x ↦ ?_
    rcases (hn x).eq_or_lt with hx | hx
    · simp [← hx]
    exact mul_le_mul_of_nonneg_left (log_le_log hx (le_add_of_nonneg_right (by positivity))) hx.le
  have hent : (klDiv ν μ).toReal =
      (∫ x, f x * log (f x) ∂μ) + μ.real Set.univ - ∫ x, f x ∂μ :=
    (Measure.toReal_klDiv_withDensity_ofReal (.of_forall hn) hi).trans
      (integral_klFun_comp hi.aestronglyMeasurable hlog)
  have hslope : (∫ x, (g (T x) - g x) / t ∂ν) =
      ((∫ x, g x ∂ν.map T) - ∫ x, g x ∂ν) / t := by
    have hgT : Integrable (fun x ↦ g (T x)) ν := (hgi (ν.map T)).comp_aemeasurable hT
    rw [integral_div, integral_sub hgT (hgi ν),
      integral_map hT hg.aestronglyMeasurable]
  have hcost : (∫ x, (exp (g x) - 1) ∂μ) =
      (∫ x, f x ∂μ) + μ.real Set.univ * (δ * t) - μ.real Set.univ := by
    have hi' : Integrable (fun x ↦ f x + δ * t) μ := hi.add (integrable_const _)
    simp only [fun x ↦ congrFun he x]
    rw [integral_sub hi' (integrable_const _), integral_add hi (integrable_const _)]
    simp only [integral_const, smul_eq_mul, mul_one]
  rw [hent, hslope, hcost]
  rw [mul_sub, mul_div_cancel₀ _ ht.ne']
  linarith only [hle]

/-- A first variation lower bound for the relative entropy of a displaced density.
Every slope strictly below the pairing with the score gives a local affine lower bound to
the right of zero. This formulation allows infinite entropy at positive times. -/
theorem LipschitzSmoothWith.eventually_le_klDiv_map_add_smul
    (hf : LipschitzSmoothWith ℝ K f) (hs : HasCompactSupport f) (hn : ∀ x, 0 ≤ f x)
    (hv : MemLp v 2 (μ.withDensity fun x ↦ ENNReal.ofReal (f x))) {a : ℝ}
    (ha : a < ∫ x, ⟪∇ (fun z ↦ log (f z)) x, v x⟫_ℝ
      ∂μ.withDensity fun x ↦ ENNReal.ofReal (f x)) :
    let ν := μ.withDensity fun x ↦ ENNReal.ofReal (f x)
    ∀ᶠ t : ℝ in 𝓝[>] 0, ENNReal.ofReal ((klDiv ν μ).toReal + t * a) ≤
      klDiv (ν.map fun x ↦ x + t • v x) μ := by
  intro ν
  let b := ∫ x, ⟪∇ (fun z ↦ log (f z)) x, v x⟫_ℝ ∂ν
  have hlim : Tendsto (fun δ : ℝ ↦ b - δ * μ.real Set.univ) (𝓝[>] 0) (𝓝 b) := by
    have hid : Tendsto (fun δ : ℝ ↦ δ) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (tendsto_const_nhds (x := b)).sub (hid.mul_const (μ.real Set.univ))
  obtain ⟨δ, hd, hδ⟩ := (eventually_mem_nhdsWithin.and (hlim.eventually (lt_mem_nhds ha))).exists
  have h := (hf.tendsto_integral_log_slope hn hv hd).sub_const (δ * μ.real Set.univ)
  filter_upwards [self_mem_nhdsWithin, h.eventually (lt_mem_nhds hδ)] with t ht hta
  refine le_trans (ENNReal.ofReal_le_ofReal ?_)
    (klDiv_add_integral_log_slope_le hf.differentiable.continuous hs hn hv.aemeasurable hd ht)
  exact add_le_add_right (mul_le_mul_of_nonneg_left hta.le (le_of_lt ht)) _

end TauCeti
