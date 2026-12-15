/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Analysis.ODE.RungeKutta.SecondOrder
public import TauCeti.Dynamics.Flow.Interval
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
import TauCeti.Analysis.ODE.Gronwall.Discrete
import TauCeti.Analysis.ODE.OneStep.Stability
import TauCeti.MeasureTheory.OptimalTransport.Coupling
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward

/-!
# The law of Heun's method against the law of the flow

Let `ψ` be a flow on `[0, b]` of a field `w` that is `K`-Lipschitz in space. Suppose that, for
each initial point `x`, the map `r ↦ w r (ψ r x)` is `M₂ x`-Lipschitz on `[0, b]` and has an
`M₃ x`-Lipschitz derivative there. Heun's method from `x` on a mesh of `[0, b]` with steps in
`[0, hmax]` then errs at time `b` by at most
`gronwallBound 0 (K (1 + hmax K / 2)) ((M₃ x / 12 + K M₂ x / 4) hmax²) b`.

If the initial point has the law `μ` and `M₂`, `M₃` have `L²(μ)` norms at most `m₂`, `m₃`, the
coupling by the same initial point and Minkowski's inequality bound the Wasserstein distance of
order two between the two laws at time `b`. No continuity of `w` in time is used.

## Main statements

* `TauCeti.norm_flow_sub_heun_le`: the error of Heun's method along one trajectory of a flow.
* `TauCeti.lipschitzWith_oneStepSeq_heun`: Heun's method is Lipschitz in the initial value.
* `TauCeti.eLpNorm_coe_le_of_lintegral_sq_le`: an `L²` bound from a bound of `∫⁻ M²`.
* `TauCeti.wassersteinEDist_map_le_eLpNorm_of_norm_sub_le`: two maps with `‖f x - g x‖ ≤ M x`
  push `μ` to laws at Wasserstein distance at most `‖M‖_(Lᵖ(μ))`.
* `TauCeti.wassersteinEDist_map_flow_heun_le`: the Wasserstein bound for an initial measure `μ`.
* `TauCeti.wassersteinEDist_flow_heun_le`: the Wasserstein bound for the standard Gaussian.

## References

* J. Benton, G. Deligiannidis and A. Doucet, *Error bounds for flow matching methods*,
  Transactions on Machine Learning Research, 2024, arXiv:2305.16860 (version 2).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace TauCeti

open ButcherTableau

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The error of Heun's method along a flow.** Let `ψ` be a flow of `w` on `[0, b]`, let `w` be
`K`-Lipschitz in space, and let `r ↦ w r (ψ r x)` be `M₂`-Lipschitz on `[0, b]` with an
`M₃`-Lipschitz derivative `y₂` within `[0, b]`. On a mesh from `0` with steps in `[0, hmax]` and
last node `b`, Heun's method from `x` satisfies
`‖ψ b x - Y N‖ ≤ gronwallBound 0 (K (1 + hmax K / 2)) ((M₃ / 12 + K M₂ / 4) hmax²) b`. -/
theorem norm_flow_sub_heun_le {w ψ : ℝ → E → E} {K M₂ M₃ : ℝ≥0} {b hmax : ℝ}
    (hK : ∀ t, LipschitzWith K (w t)) (hψ : IsFlowOn w ψ 0 b) {x : E} {y₂ : ℝ → E}
    (hM₂ : LipschitzOnWith M₂ (fun r ↦ w r (ψ r x)) (Icc 0 b))
    (hy₂ : ∀ r ∈ Icc 0 b, HasDerivWithinAt (fun r ↦ w r (ψ r x)) (y₂ r) (Icc 0 b) r)
    (hM₃ : LipschitzOnWith M₃ y₂ (Icc 0 b)) {h : ℕ → ℝ} {N : ℕ}
    (hh : ∀ n < N, 0 ≤ h n ∧ h n ≤ hmax) (hN : meshNode 0 h N = b) :
    ‖ψ b x - oneStepSeq (heun.increment w) 0 h x N‖ ≤
      gronwallBound 0 (K * (1 + hmax * K / 2)) ((M₃ / 12 + K * M₂ / 4) * hmax ^ 2) b := by
  have h := heun_error_le (hψ.isIntegralCurveOn x) hK hM₂ hy₂ hM₃ x hh hN.le le_rfl
  rwa [hN, hψ.initial, sub_self, norm_zero, sub_zero] at h

/-- **Lipschitz dependence of Heun's method on the initial value.** If `w` is `K`-Lipschitz in
space and the steps lie in `[0, hmax]`, then the value of Heun's method after `N` steps is
`exp (K (1 + hmax K / 2) (t_N - t₀))`-Lipschitz in the initial value. -/
theorem lipschitzWith_oneStepSeq_heun {w : ℝ → E → E} {K : ℝ≥0} {t₀ hmax : ℝ}
    (hK : ∀ t, LipschitzWith K (w t)) {h : ℕ → ℝ} {N : ℕ}
    (hh : ∀ n < N, 0 ≤ h n ∧ h n ≤ hmax) :
    LipschitzWith (Real.exp ((K * (1 + hmax * K / 2)).toNNReal * (meshNode t₀ h N - t₀))).toNNReal
      fun x ↦ oneStepSeq (heun.increment w) t₀ h x N := by
  refine LipschitzWith.of_dist_le' fun x x' ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  refine norm_oneStepSeq_sub_oneStepSeq_le (fun n hn ↦ (hh n hn).1) (fun n hn ↦ ?_) x x' le_rfl
  refine (lipschitzWith_increment_of_isExplicit heun_isExplicit hK _ _).weaken
    (Real.toNNReal_le_toNNReal ?_)
  rw [abs_of_nonneg (hh n hn).1, ← explicitLipschitzConst_heun]
  exact monotoneOn_explicitLipschitzConst heun K.coe_nonneg (mem_Ici.2 (hh n hn).1)
    (mem_Ici.2 ((hh n hn).1.trans (hh n hn).2)) (hh n hn).2

/-- If `∫⁻ M² dμ ≤ m²`, the `L²(μ)` seminorm of `M`, read as a real function, is at most `m`. -/
theorem eLpNorm_coe_le_of_lintegral_sq_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {M : α → ℝ≥0} {m : ℝ≥0}
    (hMm : AEMeasurable M μ) (hm : ∫⁻ x, (M x : ℝ≥0∞) ^ 2 ∂μ ≤ (m : ℝ≥0∞) ^ 2) :
    eLpNorm (fun x ↦ (M x : ℝ)) 2 μ ≤ m := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    hMm.coe_nnreal_real.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two, NNReal.eNorm_eq]
  calc (∫⁻ x, (M x : ℝ≥0∞) ^ 2 ∂μ) ^ (1 / 2 : ℝ) ≤ ((m : ℝ≥0∞) ^ 2) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow hm (by norm_num)
    _ = m := by
      rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
      norm_num

/-- Two maps on one measure space with `‖f x - g x‖ ≤ M x` for each `x` push `μ` to laws at
Wasserstein distance at most `‖M‖_(Lᵖ(μ))`. -/
theorem wassersteinEDist_map_le_eLpNorm_of_norm_sub_le {α F : Type*} [MeasurableSpace α]
    [SeminormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F] {μ : Measure α} {p : ℝ≥0∞}
    {f g : α → F} {M : α → ℝ} (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hM : ∀ x, ‖f x - g x‖ ≤ M x) :
    wassersteinEDist p (μ.map f) (μ.map g) ≤ eLpNorm M p μ := by
  have hπ := μ.isCoupling_diagonalCoupling
  refine (wassersteinEDist_map_le_eLpNorm hπ hf hg).trans ?_
  have hd : AEStronglyMeasurable (fun q : α × α ↦ edist (f q.1) (g q.2)) μ.diagonalCoupling :=
    continuous_edist.comp_aestronglyMeasurable₂
      (hf.comp_quasiMeasurePreserving hπ.measurePreserving_fst.quasiMeasurePreserving)
      (hg.comp_quasiMeasurePreserving hπ.measurePreserving_snd.quasiMeasurePreserving)
  rw [← eLpNorm_comp_measurePreserving hd (Measure.measurePreserving_diagonal μ)]
  refine eLpNorm_mono_eNorm (continuous_edist.comp_aestronglyMeasurable₂ hf hg) fun x ↦ ?_
  simp only [Function.comp_apply, eNorm_eq_self, eDist_eq_eNorm_sub]
  exact eNorm_le_iff_norm_le.2 ((hM x).trans (Real.le_norm_self _))

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- **The law of Heun's method against the law of the flow.** Let `ψ` be a flow of `w` on
`[0, b]` and let `w` be `K`-Lipschitz in space. Suppose that for each `x` the map
`r ↦ w r (ψ r x)` is `M₂ x`-Lipschitz on `[0, b]` with an `M₃ x`-Lipschitz derivative within
`[0, b]`, and that `∫⁻ M₂² dμ ≤ m₂²` and `∫⁻ M₃² dμ ≤ m₃²`. On a mesh from `0` with steps in
`[0, hmax]` and last node `b`, the Wasserstein distance of order two between `μ.map (ψ b)` and the
law of Heun's method is at most
`gronwallBound 0 (K (1 + hmax K / 2)) ((m₃ / 12 + K m₂ / 4) hmax²) b`. -/
theorem wassersteinEDist_map_flow_heun_le {μ : Measure E} {w ψ : ℝ → E → E} {K : ℝ≥0}
    {b hmax : ℝ} (hK : ∀ t, LipschitzWith K (w t)) (hψ : IsFlowOn w ψ 0 b) {M₂ M₃ : E → ℝ≥0}
    (hM₂m : AEMeasurable M₂ μ) (hM₃m : AEMeasurable M₃ μ) {m₂ m₃ : ℝ≥0}
    (hm₂ : ∫⁻ x, (M₂ x : ℝ≥0∞) ^ 2 ∂μ ≤ (m₂ : ℝ≥0∞) ^ 2)
    (hm₃ : ∫⁻ x, (M₃ x : ℝ≥0∞) ^ 2 ∂μ ≤ (m₃ : ℝ≥0∞) ^ 2)
    (hM₂ : ∀ x, LipschitzOnWith (M₂ x) (fun r ↦ w r (ψ r x)) (Icc 0 b))
    (hM₃ : ∀ x, ∃ y₂ : ℝ → E,
      (∀ r ∈ Icc 0 b, HasDerivWithinAt (fun r ↦ w r (ψ r x)) (y₂ r) (Icc 0 b) r) ∧
        LipschitzOnWith (M₃ x) y₂ (Icc 0 b))
    {h : ℕ → ℝ} {N : ℕ} (hh : ∀ n < N, 0 ≤ h n ∧ h n ≤ hmax) (hN : meshNode 0 h N = b) :
    wassersteinEDist 2 (μ.map (ψ b))
        (μ.map fun x ↦ oneStepSeq (heun.increment w) 0 h x N) ≤
      ENNReal.ofReal
        (gronwallBound 0 (K * (1 + hmax * K / 2)) ((m₃ / 12 + K * m₂ / 4) * hmax ^ 2) b) := by
  set Y : E → E := fun x ↦ oneStepSeq (heun.increment w) 0 h x N
  set L : ℝ := K * (1 + hmax * K / 2)
  have hb : 0 ≤ b := by
    simpa only [meshNode_zero, hN] using
      meshNode_le_meshNode_of_le (t₀ := 0) (fun k hk ↦ (hh k hk).1) (Nat.zero_le N)
  set A : ℝ := hmax ^ 2 * gronwallBound 0 L 1 b
  have hA : 0 ≤ A := by
    refine mul_nonneg (sq_nonneg _) ?_
    rcases N.eq_zero_or_pos with rfl | hN₀
    · rw [← hN, meshNode_zero, gronwallBound_x0]
    · have hL : 0 ≤ L := mul_nonneg K.coe_nonneg (add_nonneg zero_le_one (div_nonneg
        (mul_nonneg ((hh 0 hN₀).1.trans (hh 0 hN₀).2) K.coe_nonneg) zero_le_two))
      simpa only [gronwallBound_x0] using gronwallBound_mono le_rfl zero_le_one hL hb
  have hpt (x : E) : ‖ψ b x - Y x‖ ≤ (A / 12) • (M₃ x : ℝ) + (A * K / 4) • (M₂ x : ℝ) := by
    obtain ⟨y₂, hy₂, hM₃x⟩ := hM₃ x
    refine (norm_flow_sub_heun_le hK hψ (hM₂ x) hy₂ hM₃x hh hN).trans_eq ?_
    rw [gronwallBound_eq_mul_exp_add_mul, zero_mul, zero_add, smul_eq_mul, smul_eq_mul]
    ring
  have hψc : Continuous (ψ b) := (hψ.lipschitzWith (fun s _ ↦ hK s) ⟨hb, le_rfl⟩).continuous
  have hYc : Continuous Y := (lipschitzWith_oneStepSeq_heun hK hh).continuous
  calc wassersteinEDist 2 (μ.map (ψ b)) (μ.map Y)
      ≤ eLpNorm (fun x ↦ (A / 12) • (M₃ x : ℝ) + (A * K / 4) • (M₂ x : ℝ)) 2 μ :=
        wassersteinEDist_map_le_eLpNorm_of_norm_sub_le hψc.aestronglyMeasurable
          hYc.aestronglyMeasurable hpt
    _ ≤ eLpNorm (fun x ↦ (A / 12) • (M₃ x : ℝ)) 2 μ +
          eLpNorm (fun x ↦ (A * K / 4) • (M₂ x : ℝ)) 2 μ :=
        eLpNorm_add_le (f := fun x ↦ (A / 12) • (M₃ x : ℝ))
          (g := fun x ↦ (A * K / 4) • (M₂ x : ℝ)) one_le_two
    _ ≤ ‖A / 12‖ₑ * m₃ + ‖A * K / 4‖ₑ * m₂ := by
        refine add_le_add ?_ ?_
        · exact (eLpNorm_const_smul_le (c := A / 12) (f := fun x ↦ (M₃ x : ℝ))).trans
            (mul_le_mul_of_nonneg_left (eLpNorm_coe_le_of_lintegral_sq_le hM₃m hm₃) (by positivity))
        · exact (eLpNorm_const_smul_le (c := A * K / 4) (f := fun x ↦ (M₂ x : ℝ))).trans
            (mul_le_mul_of_nonneg_left (eLpNorm_coe_le_of_lintegral_sq_le hM₂m hm₂) (by positivity))
    _ = _ := by
        rw [gronwallBound_eq_mul_exp_add_mul, zero_mul, zero_add,
          Real.eNorm_of_nonneg (by positivity), Real.eNorm_of_nonneg (by positivity),
          ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring

/-- **The law of Heun's method against the law of the flow, from the standard Gaussian.** This is
`TauCeti.wassersteinEDist_map_flow_heun_le` for `μ = stdGaussian (EuclideanSpace ℝ (Fin d))`. -/
theorem wassersteinEDist_flow_heun_le {d : ℕ} {w ψ : ℝ → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d)} {K : ℝ≥0} {b hmax : ℝ}
    (hK : ∀ t, LipschitzWith K (w t)) (hψ : IsFlowOn w ψ 0 b)
    {M₂ M₃ : EuclideanSpace ℝ (Fin d) → ℝ≥0}
    (hM₂m : Measurable M₂) (hM₃m : Measurable M₃) {m₂ m₃ : ℝ≥0}
    (hm₂ : ∫⁻ x, (M₂ x : ℝ≥0∞) ^ 2 ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) ≤ (m₂ : ℝ≥0∞) ^ 2)
    (hm₃ : ∫⁻ x, (M₃ x : ℝ≥0∞) ^ 2 ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) ≤ (m₃ : ℝ≥0∞) ^ 2)
    (hM₂ : ∀ x, LipschitzOnWith (M₂ x) (fun r ↦ w r (ψ r x)) (Icc 0 b))
    (hM₃ : ∀ x, ∃ y₂ : ℝ → EuclideanSpace ℝ (Fin d),
      (∀ r ∈ Icc 0 b, HasDerivWithinAt (fun r ↦ w r (ψ r x)) (y₂ r) (Icc 0 b) r) ∧
        LipschitzOnWith (M₃ x) y₂ (Icc 0 b))
    {h : ℕ → ℝ} {N : ℕ} (hh : ∀ n < N, 0 ≤ h n ∧ h n ≤ hmax) (hN : meshNode 0 h N = b) :
    wassersteinEDist 2 ((stdGaussian (EuclideanSpace ℝ (Fin d))).map (ψ b))
        ((stdGaussian (EuclideanSpace ℝ (Fin d))).map fun x ↦
          oneStepSeq (heun.increment w) 0 h x N) ≤
      ENNReal.ofReal
        (gronwallBound 0 (K * (1 + hmax * K / 2)) ((m₃ / 12 + K * m₂ / 4) * hmax ^ 2) b) :=
  wassersteinEDist_map_flow_heun_le hK hψ hM₂m.aemeasurable hM₃m.aemeasurable hm₂ hm₃ hM₂ hM₃ hh
    hN

end TauCeti
