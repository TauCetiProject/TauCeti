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

/-- `gronwallBound 0 K 1 x` is nonnegative for `0 ≤ x`, for every real `K`. -/
private theorem gronwallBound_zero_one_nonneg (K : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ gronwallBound 0 K 1 x := by
  rcases eq_or_ne K 0 with rfl | hK
  · simpa only [gronwallBound_K0, one_mul, zero_add] using hx
  · simp only [gronwallBound_of_K_ne_0 hK, zero_mul, zero_add]
    rcases hK.lt_or_gt with hK | hK
    · exact mul_nonneg_of_nonpos_of_nonpos (one_div_nonpos.2 hK.le)
        (sub_nonpos.2 (Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg hK.le hx)))
    · exact mul_nonneg (one_div_nonneg.2 hK.le)
        (sub_nonneg.2 (Real.one_le_exp (mul_nonneg hK.le hx)))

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
space and the steps are nonnegative, then the value of Heun's method after `N` steps is
`exp (K (t_N - t₀))`-Lipschitz in the initial value. -/
theorem lipschitzWith_oneStepSeq_heun {w : ℝ → E → E} {K : ℝ≥0} {t₀ : ℝ}
    (hK : ∀ t, LipschitzWith K (w t)) {h : ℕ → ℝ} {N : ℕ} (hh : ∀ n < N, 0 ≤ h n) :
    LipschitzWith (Real.exp (K * (meshNode t₀ h N - t₀))).toNNReal
      fun x ↦ oneStepSeq (heun.increment w) t₀ h x N := by
  refine LipschitzWith.of_dist_le_mul fun x x' ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (Real.exp_pos _).le]
  induction N with
  | zero => simp [meshNode_zero]
  | succ n ih =>
    have hn := hh n n.lt_succ_self
    rw [oneStepSeq_succ, oneStepSeq_succ]
    set Y := oneStepSeq (heun.increment w) t₀ h x n
    set Y' := oneStepSeq (heun.increment w) t₀ h x' n
    have hΦ := norm_increment_sub_le_of_isExplicit heun_isExplicit hK (meshNode t₀ h n) Y Y' (h n)
    rw [explicitLipschitzConst_heun, abs_of_nonneg hn] at hΦ
    calc ‖Y + h n • heun.increment w (meshNode t₀ h n) Y (h n) -
          (Y' + h n • heun.increment w (meshNode t₀ h n) Y' (h n))‖
        = ‖(Y - Y') + h n • (heun.increment w (meshNode t₀ h n) Y (h n) -
            heun.increment w (meshNode t₀ h n) Y' (h n))‖ := by
          rw [smul_sub]
          congr 1
          abel
      _ ≤ ‖Y - Y'‖ + h n * (K * (1 + h n * K / 2) * ‖Y - Y'‖) := by
          refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
          rw [norm_smul, Real.norm_of_nonneg hn]
          exact mul_le_mul_of_nonneg_left hΦ hn
      _ = (1 + h n * K + (h n * K) ^ 2 / 2) * ‖Y - Y'‖ := by ring
      _ ≤ Real.exp (h n * K) * (Real.exp (K * (meshNode t₀ h n - t₀)) * ‖x - x'‖) := by
          gcongr
          · exact Real.quadratic_le_exp_of_nonneg (by positivity)
          · exact ih fun k hk ↦ hh k (hk.trans n.lt_succ_self)
      _ = Real.exp (K * (meshNode t₀ h (n + 1) - t₀)) * ‖x - x'‖ := by
          rw [← mul_assoc, ← Real.exp_add, meshNode_succ]
          ring_nf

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
  have hA : 0 ≤ A := mul_nonneg (sq_nonneg _) (gronwallBound_zero_one_nonneg _ hb)
  have hpt (x : E) : ‖ψ b x - Y x‖ ≤ (A / 12) • (M₃ x : ℝ) + (A * K / 4) • (M₂ x : ℝ) := by
    obtain ⟨y₂, hy₂, hM₃x⟩ := hM₃ x
    refine (norm_flow_sub_heun_le hK hψ (hM₂ x) hy₂ hM₃x hh hN).trans_eq ?_
    rw [gronwallBound_eq_mul_exp_add_mul, zero_mul, zero_add, smul_eq_mul, smul_eq_mul]
    ring
  have hψm : Measurable (ψ b) :=
    (hψ.lipschitzWith (fun s _ ↦ hK s) ⟨hb, le_rfl⟩).continuous.measurable
  have hYm : Measurable Y :=
    (lipschitzWith_oneStepSeq_heun hK fun n hn ↦ (hh n hn).1).continuous.measurable
  calc wassersteinEDist 2 (μ.map (ψ b)) (μ.map Y)
      ≤ eLpNorm (fun z : E × E ↦ edist z.1 z.2) 2 (μ.map fun x ↦ (ψ b x, Y x)) :=
        wassersteinEDist_le (isCoupling_map_prodMk_of_measurePreserving
          ⟨hψm, rfl⟩ ⟨hYm, rfl⟩) 2
    _ = eLpNorm (fun x ↦ ψ b x - Y x) 2 μ := by
        rw [eLpNorm_map_measure measurable_edist.aestronglyMeasurable
          (hψm.prodMk hYm).aemeasurable]
        exact eLpNorm_congr_eNorm_ae (hψm.edist hYm).aestronglyMeasurable
          (hψm.sub hYm).aestronglyMeasurable (.of_forall fun x ↦ by
            simp only [Function.comp_apply, eNorm_eq_self, eDist_eq_eNorm_sub])
    _ ≤ eLpNorm (fun x ↦ (A / 12) • (M₃ x : ℝ) + (A * K / 4) • (M₂ x : ℝ)) 2 μ :=
        eLpNorm_mono_real (hψm.sub hYm).aestronglyMeasurable hpt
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
