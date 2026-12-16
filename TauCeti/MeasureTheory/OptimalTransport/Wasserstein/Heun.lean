/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.ODE.Gronwall
public import TauCeti.Analysis.ODE.OneStep.Basic
public import TauCeti.Analysis.ODE.RungeKutta.Embedded
public import TauCeti.Dynamics.Flow.Interval
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
import TauCeti.Analysis.ODE.Gronwall.Discrete
import TauCeti.Analysis.ODE.RungeKutta.SecondOrder

/-!
# The law of Heun's method along a flow

Let `ψ` be a flow on `[0, b]` of a field `w` that is `K`-Lipschitz in space, and run Heun's method
(the explicit trapezoidal method) for `w` from every initial point `x` on a mesh of `[0, b]` with
steps in `[0, hmax]`. Suppose that along the trajectory from `x` the velocity `r ↦ w r (ψ r x)` is
`M₂ x`-Lipschitz on `[0, b]` and has a derivative within `[0, b]` that is `M₃ x`-Lipschitz there.
The global error bound of Heun's method, `TauCeti.ButcherTableau.heun_error_le`, controls the
distance between `ψ b x` and the Heun iterate by
`(M₃ x / 12 + K M₂ x / 4) hmax² · gronwallBound 0 K' 1 b`, with `K' = K (1 + hmax K / 2)`, a
bound linear in `M₂ x` and `M₃ x`.

Pushing a measure `μ` forward along both maps and coupling the two laws through the common
initial point, Minkowski's inequality in `Lᵖ(μ)` turns the pathwise bound into a bound on the
Wasserstein distance of order `p` between the law of the flow and the law of Heun's method: it is
`gronwallBound 0 K' ((m₃ / 12 + K m₂ / 4) hmax²) b` whenever the `Lᵖ(μ)` norms of `M₂` and `M₃`
are at most `m₂` and `m₃`. For a standard Gaussian `μ` and `p = 2` this is the discretization
error of a deterministic flow sampler integrated by Heun's method; it is of order `hmax²`.

## Main results

* `TauCeti.wassersteinEDist_flow_heun_le`: the Wasserstein distance between the laws of the flow
  and of Heun's method at time `b`.

## References

* J. Benton, G. Deligiannidis and A. Doucet, *Error bounds for flow matching methods*,
  Transactions on Machine Learning Research, 2024,
  [arXiv:2305.16860v2](https://arxiv.org/abs/2305.16860v2), for the coupling of a flow sampler
  through its initial point.
* E. Süli, *Numerical Solution of Ordinary Differential Equations*, lecture notes, University of
  Oxford, 2022, Section 2.4, for Heun's method and its global error.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace TauCeti

open ButcherTableau

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {w ψ : ℝ → E → E} {K : ℝ≥0} {b hmax : ℝ} {h : ℕ → ℝ} {N : ℕ}

/-- The pathwise error of Heun's method along a flow, written as the linear bound
`(M₃ / 12 + K M₂ / 4) · (hmax² · gronwallBound 0 K' 1 b)` in the two Lipschitz constants. -/
private theorem norm_flow_sub_heun_le (hK : ∀ t, LipschitzWith K (w t))
    (hψ : IsFlowOn w ψ 0 b) {x : E} {M₂ M₃ : ℝ≥0}
    (hM₂ : LipschitzOnWith M₂ (fun r ↦ w r (ψ r x)) (Icc 0 b))
    (hM₃ : ∃ y₂ : ℝ → E,
      (∀ r ∈ Icc 0 b, HasDerivWithinAt (fun r ↦ w r (ψ r x)) (y₂ r) (Icc 0 b) r) ∧
        LipschitzOnWith M₃ y₂ (Icc 0 b))
    (hh : ∀ n < N, 0 ≤ h n ∧ h n ≤ hmax) (hN : meshNode 0 h N = b) :
    ‖ψ b x - oneStepSeq (heun.increment w) 0 h x N‖ ≤
      (M₃ / 12 + K * M₂ / 4) *
        (hmax ^ 2 * gronwallBound 0 (K * (1 + hmax * K / 2)) 1 b) := by
  obtain ⟨y₂, hy₂, hM₃⟩ := hM₃
  have h := heun_error_le (hψ.isIntegralCurveOn x) hK hM₂ hy₂ hM₃ x hh hN.le le_rfl
  rw [hN, hψ.initial, sub_self, norm_zero, sub_zero, gronwallBound_eq_mul_exp_add_mul, zero_mul,
    zero_add] at h
  exact h.trans_eq (by ring)

/-- The factor `hmax² · gronwallBound 0 K' 1 b` of the pathwise bound is nonnegative on a mesh of
`[0, b]` with steps in `[0, hmax]`: either the mesh is empty and `b = 0`, or it has a step and
`0 ≤ hmax`. -/
private theorem sq_mul_gronwallBound_nonneg (hh : ∀ n < N, 0 ≤ h n ∧ h n ≤ hmax)
    (hN : meshNode 0 h N = b) :
    0 ≤ hmax ^ 2 * gronwallBound 0 (K * (1 + hmax * K / 2)) 1 b := by
  refine mul_nonneg (sq_nonneg _) ?_
  rcases Nat.eq_zero_or_pos N with rfl | hN0
  · rw [← hN, meshNode_zero, gronwallBound_x0]
  · have hmax0 : 0 ≤ hmax := (hh 0 hN0).1.trans (hh 0 hN0).2
    simpa only [gronwallBound_x0] using gronwallBound_mono le_rfl zero_le_one
      (by positivity : 0 ≤ K * (1 + hmax * K / 2))
      (hN ▸ self_le_meshNode (fun n hn ↦ (hh n hn).1) le_rfl : 0 ≤ b)

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {μ : Measure E} {p : ℝ≥0∞}

/-- **The law of Heun's method along a flow.** Let `ψ` be a flow on `[0, b]` of a field `w` that is
`K`-Lipschitz in space. Suppose that for `μ`-almost every `x` the velocity `r ↦ w r (ψ r x)` along
the trajectory from `x` is `M₂ x`-Lipschitz on `[0, b]` and has a derivative within `[0, b]` that
is `M₃ x`-Lipschitz there, and that `M₂` and `M₃` have `Lᵖ(μ)` norms at most `m₂` and `m₃`, for
some `1 ≤ p ≤ ∞`. Then on a mesh of `[0, b]` with steps in `[0, hmax]`, the laws under `μ` of the
flow at time `b` and of Heun's method are within
`gronwallBound 0 (K (1 + hmax K / 2)) ((m₃ / 12 + K m₂ / 4) hmax²) b` in the Wasserstein distance
of order `p`. -/
theorem wassersteinEDist_flow_heun_le (hK : ∀ t, LipschitzWith K (w t))
    (hψ : IsFlowOn w ψ 0 b) {M₂ M₃ : E → ℝ≥0} {m₂ m₃ : ℝ≥0}
    (hm₂ : eLpNorm (fun x ↦ (M₂ x : ℝ)) p μ ≤ m₂) (hm₃ : eLpNorm (fun x ↦ (M₃ x : ℝ)) p μ ≤ m₃)
    (hM₂ : ∀ᵐ x ∂μ, LipschitzOnWith (M₂ x) (fun r ↦ w r (ψ r x)) (Icc 0 b))
    (hM₃ : ∀ᵐ x ∂μ, ∃ y₂ : ℝ → E,
      (∀ r ∈ Icc 0 b, HasDerivWithinAt (fun r ↦ w r (ψ r x)) (y₂ r) (Icc 0 b) r) ∧
        LipschitzOnWith (M₃ x) y₂ (Icc 0 b))
    (hh : ∀ n < N, 0 ≤ h n ∧ h n ≤ hmax) (hN : meshNode 0 h N = b) (hp : 1 ≤ p) :
    wassersteinEDist p (μ.map (ψ b)) (μ.map fun x ↦ oneStepSeq (heun.increment w) 0 h x N) ≤
      ENNReal.ofReal
        (gronwallBound 0 (K * (1 + hmax * K / 2)) ((m₃ / 12 + K * m₂ / 4) * hmax ^ 2) b) := by
  set G := hmax ^ 2 * gronwallBound 0 (K * (1 + hmax * K / 2)) 1 b
  have hb : 0 ≤ b := hN ▸ self_le_meshNode (fun n hn ↦ (hh n hn).1) le_rfl
  have hG : 0 ≤ G := sq_mul_gronwallBound_nonneg hh hN
  -- Both maps are continuous, so the pushforward of `μ` along `x ↦ (ψ b x, Y x)` couples the
  -- two laws.
  have hψb : Measurable (ψ b) :=
    (hψ.lipschitzWith (fun t _ ↦ hK t) (right_mem_Icc.2 hb)).continuous.measurable
  have hY : Measurable fun x ↦ oneStepSeq (heun.increment w) 0 h x N :=
    (continuous_oneStepSeq_of_continuous (fun t s ↦
      (lipschitzWith_increment_of_isExplicit heun_isExplicit hK t s).continuous) 0 h N).measurable
  calc wassersteinEDist p (μ.map (ψ b)) (μ.map fun x ↦ oneStepSeq (heun.increment w) 0 h x N)
      ≤ eLpNorm (fun z : E × E ↦ edist z.1 z.2) p
          (μ.map fun x ↦ (ψ b x, oneStepSeq (heun.increment w) 0 h x N)) :=
        wassersteinEDist_le (isCoupling_map_prodMk_of_measurePreserving ⟨hψb, rfl⟩ ⟨hY, rfl⟩) p
    _ = eLpNorm (fun x ↦ ψ b x - oneStepSeq (heun.increment w) 0 h x N) p μ := by
        rw [eLpNorm_map_measure measurable_edist.aestronglyMeasurable
          (hψb.prodMk hY).aemeasurable]
        exact eLpNorm_congr_eNorm_ae (hψb.edist hY).aestronglyMeasurable
          (hψb.sub hY).aestronglyMeasurable (.of_forall fun x ↦ by simp [eDist_eq_eNorm_sub])
    -- Pathwise, the error is at most `G` times `M₃ / 12 + K M₂ / 4`.
    _ ≤ eLpNorm (G • ((12⁻¹ : ℝ) • (fun x ↦ (M₃ x : ℝ)) + (K / 4 : ℝ) • fun x ↦ (M₂ x : ℝ)))
          p μ := by
        refine eLpNorm_mono_ae (hψb.sub hY).aestronglyMeasurable ?_
        filter_upwards [hM₂, hM₃] with x hx₂ hx₃
        refine (norm_flow_sub_heun_le hK hψ hx₂ hx₃ hh hN).trans (le_of_eq ?_)
        simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Real.norm_eq_abs]
        rw [abs_of_nonneg (by positivity)]
        ring
    -- Minkowski's inequality.
    _ ≤ ENNReal.ofReal G *
          (ENNReal.ofReal 12⁻¹ * m₃ + ENNReal.ofReal (K / 4) * m₂) := by
        rw [eLpNorm_const_smul, Real.eNorm_of_nonneg hG]
        gcongr
        refine (eLpNorm_add_le hp).trans (add_le_add ?_ ?_) <;>
          rw [eLpNorm_const_smul, Real.eNorm_of_nonneg (by positivity)] <;> gcongr
    _ = _ := by
        have hid : gronwallBound 0 (K * (1 + hmax * K / 2)) ((m₃ / 12 + K * m₂ / 4) * hmax ^ 2) b =
            G * (12⁻¹ * m₃ + K / 4 * m₂) := by
          rw [gronwallBound_eq_mul_exp_add_mul]
          ring
        rw [hid, ENNReal.ofReal_mul hG, ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (p := 12⁻¹) (by positivity),
          ENNReal.ofReal_mul (p := K / 4) (by positivity), ENNReal.ofReal_coe_nnreal,
          ENNReal.ofReal_coe_nnreal]

end TauCeti
