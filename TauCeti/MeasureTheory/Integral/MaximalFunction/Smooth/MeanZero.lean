/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.MaximalFunction.Smooth
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.Topology.Instances.RealVectorSpace

/-!
# Functions with integrable smooth maximal function have mean zero

Let `μ` be an additive Haar measure on a real space `E` of finite dimension `n`, let `φ` be
essentially bounded, continuous at `0` with `φ 0 ≠ 0`, and let `f` be integrable. At scales `t`
comparable to a large `‖x‖`, the convolution `(φ_t ⋆ f) x` is close to `(t ^ n)⁻¹ • φ 0 • ∫ f`. If
`∫ f ≠ 0`, then `M_φ f x` is therefore at least a constant times `‖x‖ ^ (-n)` for large `x`, which
is not integrable in positive dimension.

## Main results

* `MeasureTheory.MemLp.tendsto_integral_comp_sub_smul_smul`: `∫ φ (z - s • y) • f y ∂y` converges to
  `φ 0 • ∫ f` as `s → 0⁺` and `z → 0`.
* `MeasureTheory.MemLp.exists_forall_ofReal_mul_norm_rpow_le_smoothMaximalFunction`: the lower
  bound for `M_φ f x` at large `x`.
* `MeasureTheory.MemLp.lintegral_smoothMaximalFunction_eq_top`: `∫⁻ M_φ f = ∞` if `∫ f ≠ 0` and
  `E` is nontrivial.
* `MeasureTheory.MemLp.integral_eq_zero_of_lintegral_smoothMaximalFunction_ne_top`: hence
  `∫ f = 0` if `∫⁻ M_φ f` is finite.

## References

* E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory
  Integrals*, Princeton University Press, 1993, Chapter III.
-/

public section

open MeasureTheory Module Filter ContinuousLinearMap Metric
open scoped ENNReal Convolution Topology

namespace TauCeti

variable {E 𝕜 F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NontriviallyNormedField 𝕜] [NormedSpace ℝ 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedSpace ℝ F]
  {φ : E → 𝕜} {f : E → F}

omit [NormedSpace ℝ 𝕜] in
/-- Let `φ` be essentially bounded and continuous at `0`, and let `f` be integrable. Then
`∫ φ (z - s • y) • f y ∂y` converges to `φ 0 • ∫ f` as `s → 0⁺` and `z → 0`. -/
theorem _root_.MeasureTheory.MemLp.tendsto_integral_comp_sub_smul_smul
    (hφ : MemLp φ ∞ μ) (hφc : ContinuousAt φ 0) (hf : Integrable f μ) :
    Tendsto (fun p : ℝ × E ↦ ∫ y, φ (p.2 - p.1 • y) • f y ∂μ) (𝓝[>] 0 ×ˢ 𝓝 0)
      (𝓝 (φ 0 • ∫ y, f y ∂μ)) := by
  have : SMulCommClass ℝ 𝕜 F := (ContinuousConstSMul.smulCommClass_real 𝕜 F).symm
  have hq {p : ℝ × E} (hp : 0 < p.1) :
      QuasiMeasurePreserving (fun y ↦ p.2 - p.1 • y) μ μ :=
    (Measure.measurePreserving_sub_left μ p.2).quasiMeasurePreserving.comp
      (Measure.quasiMeasurePreserving_smul μ hp.ne')
  have hpos : ∀ᶠ p : ℝ × E in 𝓝[>] 0 ×ˢ 𝓝 0, 0 < p.1 :=
    tendsto_fst.eventually self_mem_nhdsWithin
  rw [← integral_smul]
  refine tendsto_integral_filter_of_dominated_convergence (fun y ↦ lpNorm φ ∞ μ * ‖f y‖)
    (hpos.mono fun p hp ↦ (hφ.aestronglyMeasurable.comp_quasiMeasurePreserving (hq hp)).smul
      hf.aestronglyMeasurable) (hpos.mono fun p hp ↦ ?_) (hf.norm.const_mul _)
    (ae_of_all _ fun y ↦ ?_)
  · filter_upwards [(hq hp).ae (ae_le_lpNorm_exponent_top hφ)] with y hy
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right hy (norm_nonneg _)
  · have hc : Continuous fun p : ℝ × E ↦ p.2 - p.1 • y := by fun_prop
    have h : Tendsto (fun p : ℝ × E ↦ p.2 - p.1 • y) (𝓝[>] 0 ×ˢ 𝓝 0) (𝓝 0) :=
      (hc.tendsto' (0, 0) 0 (by simp)).mono_left
        (by rw [nhds_prod_eq]; exact Filter.prod_mono nhdsWithin_le_nhds le_rfl)
    exact (hφc.tendsto.comp h).smul_const (f y)

/-- **Lower bound for the smooth maximal function.** Let `φ` be essentially bounded and continuous
at `0` with `φ 0 ≠ 0`, and let `∫ f ≠ 0`; in particular `f` is integrable. Then there are
`c, R > 0` with `c * ‖x‖ ^ (-n) ≤ M_φ f x` for all `x` with `R < ‖x‖`, where `n` is the dimension
of `E`. -/
theorem _root_.MeasureTheory.MemLp.exists_forall_ofReal_mul_norm_rpow_le_smoothMaximalFunction
    (hφ : MemLp φ ∞ μ) (hφc : ContinuousAt φ 0) (hφ0 : φ 0 ≠ 0) (hf0 : ∫ y, f y ∂μ ≠ 0) :
    ∃ c > 0, ∃ R > 0, ∀ x : E, R < ‖x‖ →
      ENNReal.ofReal (c * ‖x‖ ^ (-(finrank ℝ E : ℝ))) ≤ smoothMaximalFunction μ φ f x := by
  have : IsScalarTower ℝ 𝕜 F := ContinuousSMul.isScalarTower_real 𝕜 F
  have hv : 0 < ‖φ 0 • ∫ y, f y ∂μ‖ := norm_pos_iff.2 (smul_ne_zero hφ0 hf0)
  obtain ⟨pa, ha, pb, hb, h⟩ := eventually_prod_iff.1
    ((hφ.tendsto_integral_comp_sub_smul_smul hφc
      (.of_integral_ne_zero hf0)).norm.eventually_const_lt (half_lt_self hv))
  obtain ⟨u, hu, hua⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 ha
  obtain ⟨ε, hε, hεb⟩ := Metric.eventually_nhds_iff.1 hb
  rw [Set.mem_Ioi] at hu
  generalize ‖φ 0 • ∫ y, f y ∂μ‖ = v at hv h
  refine ⟨v / 2 * (ε / 2) ^ finrank ℝ E, by positivity, ε / (2 * u), by positivity,
    fun x hx ↦ ?_⟩
  have hx0 : 0 < ‖x‖ := lt_trans (by positivity) hx
  -- Take the scale `t = s⁻¹` proportional to `‖x‖`, so that `s • x` has norm `ε / 2`.
  obtain ⟨s, hs⟩ : ∃ s, s = ε / 2 / ‖x‖ := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; positivity
  have hsu : s < u := by
    rw [div_lt_iff₀ (by positivity)] at hx
    rw [hs, div_lt_iff₀ hx0]
    linarith
  have hsx : dist (s • x) 0 < ε := by
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hs0.le, hs, div_mul_cancel₀ _ hx0.ne']
    exact half_lt_self hε
  have hlow := h (hua ⟨hs0, hsu⟩) (hεb hsx)
  have hconv : ((fun y ↦ (s⁻¹ ^ finrank ℝ E)⁻¹ • φ (s⁻¹⁻¹ • y)) ⋆[lsmul 𝕜 𝕜, μ] f) x =
      s ^ finrank ℝ E • ∫ y, φ (s • x - s • y) • f y ∂μ := by
    rw [convolution_lsmul_swap, ← integral_smul]
    simp only [inv_pow, inv_inv, smul_sub, smul_assoc]
  refine le_trans ?_ (eNorm_convolution_le_smoothMaximalFunction μ φ f x (inv_pos.2 hs0))
  rw [hconv, ← ofReal_norm, norm_smul, Real.norm_of_nonneg (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc v / 2 * (ε / 2) ^ finrank ℝ E * ‖x‖ ^ (-(finrank ℝ E : ℝ))
      = s ^ finrank ℝ E * (v / 2) := by
        rw [Real.rpow_neg (norm_nonneg x), Real.rpow_natCast, hs, div_pow (ε / 2) ‖x‖]
        ring
    _ ≤ s ^ finrank ℝ E * ‖∫ y, φ (s • x - s • y) • f y ∂μ‖ :=
        mul_le_mul_of_nonneg_left hlow.le (by positivity)

/-- **The smooth maximal function of a function with nonzero mean is not integrable.** Let `E` be
nontrivial, `φ` essentially bounded and continuous at `0` with `φ 0 ≠ 0`, and `∫ f ≠ 0`; in
particular `f` is integrable. Then `∫⁻ M_φ f = ∞`. -/
theorem _root_.MeasureTheory.MemLp.lintegral_smoothMaximalFunction_eq_top [Nontrivial E]
    (hφ : MemLp φ ∞ μ) (hφc : ContinuousAt φ 0) (hφ0 : φ 0 ≠ 0) (hf0 : ∫ y, f y ∂μ ≠ 0) :
    ∫⁻ x, smoothMaximalFunction μ φ f x ∂μ = ∞ := by
  obtain ⟨c, hc, R, hR, h⟩ :=
    hφ.exists_forall_ofReal_mul_norm_rpow_le_smoothMaximalFunction hφc hφ0 hf0
  by_contra htop
  have hint : Integrable (fun x : E ↦ c * ‖x‖ ^ (-(finrank ℝ E : ℝ)))
      (μ.restrict (closedBall 0 R)ᶜ) := by
    refine (lintegral_ofReal_ne_top_iff_integrable
      (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun x ↦ ?_)).1 ?_
    · change 0 ≤ c * ‖x‖ ^ (-(finrank ℝ E : ℝ))
      positivity
    · exact ne_top_of_le_ne_top htop ((setLIntegral_mono' measurableSet_closedBall.compl
        fun x hx ↦ h x (by simpa using hx)).trans (setLIntegral_le_lintegral _ _))
  exact lt_irrefl _ ((integrableOn_norm_rpow_compl_closedBall_iff hR).1
    ((integrable_const_mul_iff hc.ne'.isUnit _).1 hint))

/-- **Mean zero.** Let `E` be nontrivial, `φ` essentially bounded and continuous at `0` with
`φ 0 ≠ 0`. If `∫⁻ M_φ f` is finite, then `∫ f = 0`; no integrability of `f` is assumed, and the
Bochner integral of a non-integrable function is `0` by convention. -/
theorem _root_.MeasureTheory.MemLp.integral_eq_zero_of_lintegral_smoothMaximalFunction_ne_top
    [Nontrivial E] (hφ : MemLp φ ∞ μ) (hφc : ContinuousAt φ 0) (hφ0 : φ 0 ≠ 0)
    (h : ∫⁻ x, smoothMaximalFunction μ φ f x ∂μ ≠ ∞) : ∫ y, f y ∂μ = 0 :=
  by_contra fun hf0 ↦ h (hφ.lintegral_smoothMaximalFunction_eq_top hφc hφ0 hf0)

end TauCeti
