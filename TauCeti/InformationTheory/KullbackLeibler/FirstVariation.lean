/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Optimization.LipschitzSmooth
public import TauCeti.InformationTheory.KullbackLeibler.Basic
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Calculus.Gradient.SqrtLog
import TauCeti.Analysis.SpecialFunctions.Log.LogarithmicMean
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity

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

private theorem LipschitzSmoothWith.abs_sub_le_sqrt_mul
    (hf : LipschitzSmoothWith ℝ K f) (hn : ∀ x, 0 ≤ f x)
    (x y : E) {r : ℝ} (hr : 0 ≤ r) :
    |f y - f x| ≤ √(2 * K) * √(f y + r) * ‖y - x‖ + K / 2 * ‖y - x‖ ^ 2 := by
  have hg : ‖∇ f y‖ ≤ √(2 * K) * √(f y + r) := by
    rw [← sqrt_mul (by positivity)]
    apply le_sqrt_of_sq_le
    exact (hf.norm_gradient_sq_le hn y).trans
      (mul_le_mul_of_nonneg_left (by linarith : f y - 0 ≤ f y + r) (by positivity))
  rw [abs_sub_comm, norm_sub_rev]
  calc
    _ ≤ |⟪∇ f y, x - y⟫_ℝ| + |f x - f y - ⟪∇ f y, x - y⟫_ℝ| :=
      by simpa using abs_add_le ⟪∇ f y, x - y⟫_ℝ (f x - f y - ⟪∇ f y, x - y⟫_ℝ)
    _ ≤ _ := add_le_add ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right hg (norm_nonneg _))) (hf.abs_sub_sub_inner_gradient_le y x)

private theorem LipschitzSmoothWith.abs_log_slope_le
    (hf : LipschitzSmoothWith ℝ K f) (hn : ∀ x, 0 ≤ f x)
    {x : E} (hx : 0 < f x) (v : E) {δ t : ℝ} (hd : 0 < δ) (ht : 0 < t) :
    |(log (f (x + t • v) + δ * t) - log (f x + δ * t)) / t| ≤
      √(2 * K) * ((√(f x))⁻¹ * ‖v‖) + K / 2 / δ * ‖v‖ ^ 2 := by
  let y := x + t • v
  let a := f x + δ * t
  let b := f y + δ * t
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := add_pos_of_nonneg_of_pos (hn y) (by positivity)
  have hlog : |log b - log a| ≤ |f y - f x| / (√a * √b) := by
    rw [← sqrt_mul ha.le]
    have he : b - a = f y - f x := by simp [a, b]
    rw [← he]
    rcases le_total a b with h | h
    · rw [abs_of_nonneg (sub_nonneg.2 (log_le_log ha h)), abs_of_nonneg (sub_nonneg.2 h),
        ← log_div hb.ne' ha.ne']
      exact log_div_le_sub_div_sqrt_mul ha h
    · rw [abs_sub_comm, abs_sub_comm b, abs_of_nonneg (sub_nonneg.2 (log_le_log hb h)),
        abs_of_nonneg (sub_nonneg.2 h), ← log_div ha.ne' hb.ne', mul_comm a]
      exact log_div_le_sub_div_sqrt_mul hb h
  have hs : δ * t ≤ √a * √b := by
    rw [← sqrt_mul ha.le, le_sqrt (by positivity) (by positivity), sq]
    exact mul_le_mul (le_add_of_nonneg_left hx.le) (le_add_of_nonneg_left (hn y))
      (by positivity) ha.le
  -- Expand at the displaced point so the factor √b cancels in the linear term.
  have hsub := hf.abs_sub_le_sqrt_mul hn x y (mul_pos hd ht).le
  have hy : ‖y - x‖ = t * ‖v‖ := by simp [y, norm_smul, abs_of_pos ht]
  rw [hy] at hsub
  rw [abs_div, abs_of_pos ht]
  refine (div_le_div_of_nonneg_right (hlog.trans
    (div_le_div_of_nonneg_right hsub (by positivity))) ht.le).trans ?_
  rw [add_div, add_div]
  apply add_le_add
  · calc
      _ = √(2 * K) * ((√a)⁻¹ * ‖v‖) := by
        dsimp only [b] at hb ⊢
        field_simp
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (by positivity)
  · calc
      _ ≤ K / 2 * (t * ‖v‖) ^ 2 / (δ * t) / t := by gcongr
      _ = _ := by field_simp

private theorem tendsto_log_slope {x : E} (hf : DifferentiableAt ℝ f x)
    (hx : 0 < f x) (v : E) (δ : ℝ) :
    Tendsto (fun t : ℝ ↦ (log (f (x + t • v) + δ * t) - log (f x + δ * t)) / t)
      (𝓝[>] 0) (𝓝 ⟪∇ (fun z ↦ log (f z)) x, v⟫_ℝ) := by
  have h : HasDerivAt (fun t : ℝ ↦ f (x + t • v)) ⟪∇ f x, v⟫_ℝ 0 :=
    hf.hasGradientAt.hasFDerivAt.hasLineDerivAt v
  have hd := (hasDerivAt_id' (0 : ℝ)).const_mul δ
  have h₁ := (h.add hd).log (by simpa using hx.ne')
  have h₂ := ((hasDerivAt_const (0 : ℝ) (f x)).add hd).log (by simpa using hx.ne')
  rw [gradient_log hf.continuousAt, real_inner_smul_left]
  simpa [smul_eq_mul, div_eq_inv_mul, mul_add, mul_comm] using
    (h₁.sub h₂).tendsto_slope_zero_right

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
  have hp : ∀ᵐ x ∂ν, 0 < f x := (ae_withDensity_iff hc.measurable.ennreal_ofReal).2
    (.of_forall fun _ h ↦ ENNReal.ofReal_pos.mp (pos_of_ne_zero h))
  -- Weighting by f cancels the singularity of the squared majorant.
  have hi : MemLp (fun x ↦ (√(f x))⁻¹) 2 ν := by
    apply (memLp_two_iff_integrable_sq (by fun_prop)).2
    rw [MeasureTheory.integrable_withDensity_ofReal_iff hc.aemeasurable (.of_forall hn)]
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (.of_forall fun x ↦ ?_)
    rw [smul_eq_mul, inv_pow, sq_sqrt (hn x)]
    rcases (hn x).eq_or_lt with h | h
    · simp [← h]
    simp [h.ne']
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x ↦ √(2 * K) * ((√(f x))⁻¹ * ‖v x‖) + K / 2 / δ * ‖v x‖ ^ 2) ?_ ?_
    (((hi.integrable_mul hv.norm).const_mul _).add (hv.norm.integrable_sq.const_mul _)) ?_
  · have hm : AEMeasurable v ν := hv.aemeasurable
    exact .of_forall fun t ↦ AEMeasurable.aestronglyMeasurable (by fun_prop)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact hp.mono fun x hx ↦ by
      rw [Real.norm_eq_abs]
      exact hf.abs_log_slope_le hn hx (v x) hd ht
  · exact hp.mono fun x hx ↦ tendsto_log_slope (hf.differentiable x) hx (v x) δ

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
  rw [Measure.toReal_klDiv_withDensity_ofReal (.of_forall hn) hi,
    integral_klFun_comp hi.aestronglyMeasurable hlog, integral_div,
    integral_sub (f := fun x ↦ g (T x)) ((hgi (ν.map T)).comp_aemeasurable hT) (hgi ν),
    integral_map hT hg.aestronglyMeasurable]
  simp_rw [fun x ↦ congrFun he x]
  rw [integral_sub (f := fun x ↦ f x + δ * t) (hi.add (integrable_const _))
      (integrable_const _),
    integral_add hi (integrable_const _), integral_const, integral_const, smul_eq_mul, smul_eq_mul,
    mul_sub, mul_div_cancel₀ _ ht.ne']
  linarith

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
