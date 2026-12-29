/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.LpSpace
public import TauCeti.Analysis.MellinTransform.Convolution
public import TauCeti.Analysis.MellinTransform.WeightedNorm
public import TauCeti.Analysis.MellinTransform.WeightedPlancherel
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.Fourier.L2Multiplier.Basic
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.MellinTransform.Fourier
import TauCeti.MeasureTheory.Function.Lp.Restriction
import TauCeti.MeasureTheory.Function.LpSeminorm.AeEq
import TauCeti.MeasureTheory.Measure.Haar.MultHaar.Truncation

/-!
# The Mellin convolution on the weighted `L²` space

For a real number `c` let `X_c` be the space of functions whose Mellin transform converges
absolutely on the line `Re s = c`, with the norm `TauCeti.mellinWeightedENorm c`, and let `X²_c` be
the `L²` space of the measure `x ^ (2c - 1) dx` on `(0, ∞)`, `TauCeti.mellinL2Measure c`. The Mellin
convolution `(f ⋆ g)(x) = ∫₀^∞ f(y) g(x / y) dy / y` maps `X²_c × X_c` to `X²_c`, with
`‖f ⋆ g‖ ≤ ‖f‖ ‖g‖`. The Mellin transform on `X²_c` is a limit in mean of the transforms of the
truncations to `[1 / ρ, ρ]`, and it turns this convolution into a product.

In the variable `u = -log x` the function `x ^ c f(x)` becomes a function on `ℝ`, the weighted norms
become the norms of `L²(ℝ)` and `L¹(ℝ)`, and the Mellin convolution becomes the convolution on `ℝ`.
The bound is then Young's inequality, and the product formula is the statement that convolution
with an integrable function is a Fourier multiplier on `L²(ℝ)`.

## Main results

* `TauCeti.eLpNorm_rpow_smul_mellinConv_multHaar_le`: Young's inequality for the Mellin convolution,
  with the weight `x ^ c`, in `Lᵖ(dx / x)` for `1 ≤ p ≤ ∞`.
* `TauCeti.eLpNorm_mellinConv_mellinL2Measure_le`: the case `p = 2`, `‖f ⋆ g‖ ≤ ‖f‖ ‖g‖` for the
  norms of `X²_c`, `X²_c` and `X_c`.
* `TauCeti.tendsto_eLpNorm_mellin_truncate_sub_fourier`: the Mellin transform on `X²_c` as a limit
  in mean is a rescaled `L²` Fourier transform.
* `TauCeti.mellinConv_memLp_and_tendsto`: the convolution theorem for `f ∈ X²_c` and `g ∈ X_c`.

## References

* C. Bardaro, P. L. Butzer, I. Mantellini and G. Schmeisser, *Mellin Analysis, Transform Theory, and
  Applications*, Birkhäuser, 2025, Theorem 6.12, p. 131, and Proposition 7.6, p. 205.
-/

public section

open Complex Filter MeasureTheory Set Topology
open ContinuousLinearMap (lsmul)
open scoped Convolution ENNReal FourierTransform Real

namespace TauCeti

/-! ### Young's inequality -/

/-- In the variable `v = -log x`, the Mellin convolution with the weight `x ^ c` is the convolution
on `ℝ` of the two functions with the same weight. No integrability is needed. -/
private theorem exp_neg_rpow_smul_mellinConv (f g : ℝ → ℂ) (c v : ℝ) :
    Real.exp (-v) ^ c • mellinConv f g (Real.exp (-v)) =
      ((fun u ↦ Real.exp (-u) ^ c • g (Real.exp (-u))) ⋆[lsmul ℂ ℂ, volume]
        fun u ↦ Real.exp (-u) ^ c • f (Real.exp (-u))) v := by
  rw [mellinConv_comm_of_pos f g (Real.exp_pos _), mellinConv_exp_neg_eq_convolution,
    convolution_def, convolution_def, ← integral_smul]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  have h : Real.exp (-v) ^ c = Real.exp (-t) ^ c * Real.exp (-(v - t)) ^ c := by
    rw [← Real.mul_rpow (Real.exp_pos _).le (Real.exp_pos _).le, ← Real.exp_add]
    ring_nf
  simp only [ContinuousLinearMap.mul_apply', ContinuousLinearMap.lsmul_apply, smul_eq_mul,
    real_smul, h]
  push_cast
  ring

/-- The substitution `x = e^{-u}` for `Lᵖ` norms, without measurability assumptions. -/
private theorem eLpNorm_comp_exp_neg {E : Type*} [NormedAddCommGroup E] (φ : ℝ → E) (p : ℝ≥0∞) :
    eLpNorm (fun u ↦ φ (Real.exp (-u))) p volume = eLpNorm φ p multHaar := by
  have he : MeasurableEmbedding fun u : ℝ ↦ Real.exp (-u) :=
    (Real.continuous_exp.comp continuous_neg).measurableEmbedding
      (Real.exp_injective.comp neg_injective)
  rw [← map_volume_exp_neg, he.eLpNorm_map_measure, Function.comp_def]

/-- The norm of `X_c` is the `L¹(ℝ)` norm of `x ^ c g(x)` in the variable `u = -log x`. -/
private theorem eLpNorm_one_exp_neg_rpow_smul {g : ℝ → ℂ} (c : ℝ)
    (hg : AEStronglyMeasurable g multHaar) :
    eLpNorm (fun u ↦ Real.exp (-u) ^ c • g (Real.exp (-u))) 1 volume =
      mellinWeightedENorm c g := by
  have hm : AEStronglyMeasurable (fun x : ℝ ↦ x ^ c • g x) multHaar :=
    (by fun_prop : Measurable fun x : ℝ ↦ x ^ c).aestronglyMeasurable.smul hg
  rw [eLpNorm_comp_exp_neg fun x ↦ x ^ c • g x, eLpNorm_one_eq_lintegral_eNorm hm,
    mellinWeightedENorm_def, multHaar_def, lintegral_withDensity_eq_lintegral_mul_non_measurable₀ _
      (by fun_prop) (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
  simp only [Pi.mul_apply]
  rw [eNorm_smul, Real.eNorm_of_nonneg (by positivity), ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), Real.rpow_sub_one hx.ne', inv_mul_eq_div]

/-- **Young's inequality for the Mellin convolution**, with the weight `x ^ c`: for `1 ≤ p ≤ ∞` the
`Lᵖ(dx / x)` norm of `x ^ c (f ⋆ g)(x)` is at most that of `x ^ c f(x)` multiplied by
`∫₀^∞ x ^ (c - 1) ‖g(x)‖ dx`. Where the integral defining the convolution does not converge, its
value is `0`, so no integrability is needed. -/
theorem eLpNorm_rpow_smul_mellinConv_multHaar_le (f : ℝ → ℂ) {g : ℝ → ℂ} (c : ℝ) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hg : AEStronglyMeasurable g (volume.restrict (Ioi 0))) :
    eLpNorm (fun x ↦ x ^ c • mellinConv f g x) p multHaar ≤
      eLpNorm (fun x ↦ x ^ c • f x) p multHaar * mellinWeightedENorm c g := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  by_cases hf : AEStronglyMeasurable (fun x ↦ x ^ c • f x) multHaar
  swap
  · -- Then the right-hand side is `∞`, unless `g = 0` almost everywhere on `(0, ∞)`.
    rw [eLpNorm_of_not_aestronglyMeasurable hf]
    rcases eq_or_ne (mellinWeightedENorm c g) 0 with h0 | h0
    · have hg0 := (mellinWeightedENorm_eq_zero_iff c hg).1 h0
      refine (eLpNorm_eq_zero_iff hp0).2 ?_ |>.trans_le zero_le
      filter_upwards [ae_pos_multHaar] with x hx
      simp [mellinConv_congr_ae (f₁ := f) .rfl hg0 hx]
    · simp [ENNReal.top_mul h0]
  have hg' : AEStronglyMeasurable g multHaar := aestronglyMeasurable_volume_Ioi_iff_multHaar.1 hg
  have hgw : AEStronglyMeasurable (fun x : ℝ ↦ x ^ c • g x) multHaar :=
    (by fun_prop : Measurable fun x : ℝ ↦ x ^ c).aestronglyMeasurable.smul hg'
  have h := eLpNorm_convolution_le (lsmul ℂ ℂ)
    (hgw.comp_measurePreserving measurePreserving_exp_neg)
    (hf.comp_measurePreserving measurePreserving_exp_neg) hp
  simp only [Function.comp_def] at h
  rw [← eLpNorm_comp_exp_neg fun x ↦ x ^ c • mellinConv f g x,
    ← eLpNorm_comp_exp_neg fun x ↦ x ^ c • f x, mul_comm, ← eLpNorm_one_exp_neg_rpow_smul c hg',
    funext (exp_neg_rpow_smul_mellinConv f g c)]
  refine h.trans ?_
  gcongr
  exact mul_le_of_le_one_left zero_le (by simp [← ofReal_norm])

/-- **The norm bound for the Mellin convolution on `X²_c`**: `‖f ⋆ g‖ ≤ ‖f‖ ‖g‖`, where `f ⋆ g` and
`f` have the `L²` norm for `x ^ (2c - 1) dx` on `(0, ∞)` and `g` has the norm
`∫₀^∞ x ^ (c - 1) ‖g(x)‖ dx`. -/
theorem eLpNorm_mellinConv_mellinL2Measure_le (f : ℝ → ℂ) {g : ℝ → ℂ} (c : ℝ)
    (hg : AEStronglyMeasurable g (volume.restrict (Ioi 0))) :
    eLpNorm (mellinConv f g) 2 (mellinL2Measure c) ≤
      eLpNorm f 2 (mellinL2Measure c) * mellinWeightedENorm c g := by
  simpa only [eLpNorm_mellinL2Measure_eq_multHaar] using
    eLpNorm_rpow_smul_mellinConv_multHaar_le f c one_le_two hg

/-! ### The convolution theorem -/

/-- **The Mellin transform on `X²_c` is a rescaled `L²` Fourier transform.** Let `x ^ c f(x)` be
square integrable for `dx / x`, that is, `u ↦ e^{-cu} f(e^{-u})` square integrable on `ℝ`. Then the
Mellin transforms on `Re s = c` of the truncations of `f` to `[1 / ρ, ρ]` converge in `L²(ℝ)`, as
`ρ → ∞`, to the `L²` Fourier transform of that function, at the frequency `τ / (2π)`. -/
theorem tendsto_eLpNorm_mellin_truncate_sub_fourier {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {f : ℝ → E} {c : ℝ}
    (hf : MemLp (fun u ↦ Real.exp (-u) ^ c • f (Real.exp (-u))) 2 volume) :
    Tendsto (fun ρ : ℝ ↦ eLpNorm (fun τ : ℝ ↦ mellin ((Icc ρ⁻¹ ρ).indicator f) (c + τ * I) -
      (𝓕 (hf.toLp _) : Lp E 2 (volume : Measure ℝ)) ((2 * π)⁻¹ • τ)) 2 volume) atTop (𝓝 0) := by
  set w : ℝ → E := fun u ↦ Real.exp (-u) ^ c • f (Real.exp (-u))
  let W : ℝ → ℝ → E := fun ρ u ↦ (Icc ρ⁻¹ ρ).indicator (fun t ↦ t ^ c • f t) (Real.exp (-u))
  have hf' : MemLp (fun t ↦ t ^ c • f t) 2 multHaar := by
    rwa [memLp_iff_eLpNorm_of_ne_zero two_ne_zero, ← eLpNorm_comp_exp_neg,
      ← memLp_iff_eLpNorm_of_ne_zero two_ne_zero]
  have hW : ∀ᶠ ρ in atTop, Integrable (W ρ) := (eventually_gt_atTop 0).mono fun ρ hρ ↦
    measurePreserving_exp_neg.integrable_comp_of_integrable <|
      ((hf'.restrict (Icc ρ⁻¹ ρ)).integrableOn_of_subset one_le_two subset_rfl
        (multHaar_Icc_lt_top (inv_pos.2 hρ) ρ).ne).integrable_indicator measurableSet_Icc
  have hlim := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal ((2 * π) ^ (1 / 2 : ℝ)))
    (tendsto_eLpNorm_indicator_Icc_inv_sub_multHaar ENNReal.ofNat_ne_top hf')
    (.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at hlim
  refine hlim.congr' (hW.mono fun ρ hρ ↦ ?_)
  have hscale (v : ℝ → E) : eLpNorm (fun τ : ℝ ↦ v ((2 * π)⁻¹ • τ)) 2 volume =
      ENNReal.ofReal ((2 * π) ^ (1 / 2 : ℝ)) * eLpNorm v 2 volume := by
    simpa [abs_of_pos Real.pi_pos] using
      Measure.eLpNorm_comp_inv_smul volume v (by positivity : 2 * π ≠ 0) 2
  have hmellin (τ : ℝ) : mellin ((Icc ρ⁻¹ ρ).indicator f) (c + τ * I) =
      𝓕 (W ρ) ((2 * π)⁻¹ • τ) := by
    rw [mellin_eq_fourier_exp_neg]
    simp only [W, indicator_smul_apply]
  simp only [hmellin]
  rw [hscale (fun ξ ↦ 𝓕 (W ρ) ξ - (𝓕 (hf.toLp w) : Lp E 2 (volume : Measure ℝ)) ξ),
    ← eLpNorm_comp_exp_neg]
  exact congrArg _ (hρ.eLpNorm_fourier_sub_fourier_toLp hf).symm

/-- The `L²` Fourier transform of `w = k ⋆ f`, for an integrable `k` and `f ∈ L²`, is almost
everywhere the product of the Fourier transforms. -/
private theorem coeFn_fourier_toLp_of_eq_convolution {k f w : ℝ → ℂ} (hk : Integrable k)
    (hf : MemLp f 2) (hw : w = k ⋆[lsmul ℂ ℂ, volume] f) (h : MemLp w 2) :
    ⇑(𝓕 (h.toLp w) : Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume]
      fun ξ ↦ 𝓕 k ξ • (𝓕 (hf.toLp f) : Lp ℂ 2 (volume : Measure ℝ)) ξ := by
  subst hw
  have hk' : MemLp (𝓕 k) ∞ volume := hk.memLp_fourier_top
  have he : h.toLp _ = Lp.fourierMultiplierCLM ℂ (hk'.toLp _) (hf.toLp f) := by
    rw [← addConvolutionL_toL1_eq_fourierMultiplierCLM hk hk'.coeFn_toLp]
    exact Lp.ext (h.coeFn_toLp.trans (Lp.coeFn_addConvolutionL_toL1_toLp hk hf).symm)
  rw [he]
  exact Lp.coeFn_fourier_fourierMultiplierCLM_toLp _ hk'

/-- **The convolution theorem for the Mellin transform on `X²_c`.** Let `f` be square integrable for
`x ^ (2c - 1) dx` on `(0, ∞)`, let the Mellin transform of `g` converge absolutely at `c`, and let
`F` be the limit in `L²(ℝ)` of the Mellin transforms on `Re s = c` of the truncations of `f` to
`[1 / ρ, ρ]`. Then `f ⋆ g` is square integrable for `x ^ (2c - 1) dx`, with norm at most the product
of the norms of `f` and `g`, and the Mellin transforms of its truncations converge in `L²(ℝ)` to
`τ ↦ F(τ) mellin g (c + τ i)`. -/
theorem mellinConv_memLp_and_tendsto {f g : ℝ → ℂ} {c : ℝ} {F : ℝ → ℂ}
    (hf₂ : MemLp f 2 (mellinL2Measure c)) (hg : MellinConvergent g c)
    (hF : Tendsto (fun ρ : ℝ ↦ eLpNorm
      (fun τ : ℝ ↦ mellin ((Icc ρ⁻¹ ρ).indicator f) (c + τ * I) - F τ) 2 volume) atTop (𝓝 0)) :
    MemLp (mellinConv f g) 2 (mellinL2Measure c) ∧
      eLpNorm (mellinConv f g) 2 (mellinL2Measure c) ≤
        eLpNorm f 2 (mellinL2Measure c) * mellinWeightedENorm c g ∧
      Tendsto (fun ρ : ℝ ↦ eLpNorm
        (fun τ : ℝ ↦ mellin ((Icc ρ⁻¹ ρ).indicator (mellinConv f g)) (c + τ * I) -
          F τ * mellin g (c + τ * I)) 2 volume) atTop (𝓝 0) := by
  -- `u` and `k` are `f` and `g` with the weight `x ^ c`, in the variable `v = -log x`.
  set u : ℝ → ℂ := fun v ↦ Real.exp (-v) ^ c • f (Real.exp (-v))
  set k : ℝ → ℂ := fun v ↦ Real.exp (-v) ^ c • g (Real.exp (-v)) with hk
  have hk₁ : Integrable k := by
    refine ((mellinConvergent_ofReal_iff_integrable_exp_smul g c).1 hg).congr
      (.of_forall fun v ↦ ?_)
    simp only [hk, ← Real.exp_mul, neg_mul, mul_comm c v]
  have hgm : AEStronglyMeasurable g (volume.restrict (Ioi 0)) :=
    (aestronglyMeasurable_fun_smul_iff₀ (by fun_prop : Measurable fun x : ℝ ↦
      (x : ℂ) ^ ((c : ℂ) - 1)).aestronglyMeasurable (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
        simp [cpow_eq_zero_iff, hx.ne'])).1 hg.aestronglyMeasurable
  have hbound := eLpNorm_mellinConv_mellinL2Measure_le f c hgm
  have hmem : MemLp (mellinConv f g) 2 (mellinL2Measure c) := by
    refine (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (hbound.trans_lt ?_)
    exact ENNReal.mul_lt_top hf₂.eLpNorm_lt_top (by simpa using hg.mellinWeightedENorm_lt_top)
  refine ⟨hmem, hbound, ?_⟩
  have hu₂ : MemLp u 2 :=
    (memLp_mellinL2Measure_iff_multHaar.1 hf₂).comp_measurePreserving measurePreserving_exp_neg
  have hw : MemLp (fun v ↦ Real.exp (-v) ^ c • mellinConv f g (Real.exp (-v))) 2 :=
    (memLp_mellinL2Measure_iff_multHaar.1 hmem).comp_measurePreserving measurePreserving_exp_neg
  have hFu : F =ᵐ[volume] fun τ ↦
      (𝓕 (hu₂.toLp u) : Lp ℂ 2 (volume : Measure ℝ)) ((2 * π)⁻¹ • τ) :=
    ae_eq_of_tendsto_eLpNorm_sub two_ne_zero le_rfl hF
      (tendsto_eLpNorm_mellin_truncate_sub_fourier hu₂)
  have hprod := (Measure.quasiMeasurePreserving_smul volume
    (inv_ne_zero Real.two_pi_pos.ne')).ae_eq_comp
      (coeFn_fourier_toLp_of_eq_convolution hk₁ hu₂
        (funext (exp_neg_rpow_smul_mellinConv f g c)) hw)
  refine (tendsto_eLpNorm_mellin_truncate_sub_fourier hw).congr fun ρ ↦ eLpNorm_congr_ae ?_
  filter_upwards [hFu, hprod] with τ h₁ h₂
  simp only [Function.comp_apply] at h₂
  rw [h₁, h₂, mellin_eq_fourier_exp_neg g c τ, smul_eq_mul, mul_comm (𝓕 k _)]

end TauCeti
