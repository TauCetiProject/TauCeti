/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convolution
public import TauCeti.Analysis.Distribution.SchwartzSpace.Dilation
public import TauCeti.MeasureTheory.Integral.MaximalFunction
import TauCeti.Analysis.Distribution.SchwartzSpace.ApproximateIdentity
import TauCeti.MeasureTheory.Integral.MaximalFunction.Nontangential
import TauCeti.MeasureTheory.Integral.Radial.Shift
import TauCeti.MeasureTheory.Measure.Carleson.Embedding
import TauCeti.MeasureTheory.Measure.Doubling.Haar

/-!
# Maximal bounds for convolution with dilated Schwartz functions

Let `Φ` be a Schwartz function on a real normed space `E` of finite dimension `n`, and for `c ≠ 0`
write `Φ_c z = |cⁿ| Φ(c z)`. For an additive Haar measure `μ` on `E` and a continuous bilinear
pairing `L : G →L[𝕜] F →L[𝕜] W`, the convolutions `Φ_c ⋆[L, μ] f` are bounded by
`‖L‖ₑ * (C * M f x)`, with one constant `C` for all pairings `L`, at all points `y` with
`|c| d(y, x) ≤ α`, where `M f` is the centred maximal function of `f`. With Carleson's embedding
this bounds, for `1 < p < ∞` and any family of scales `c i ≠ 0`, the sum of the integrals of
`a i * ‖Φ_{c i} ⋆ f‖ᵖ` by the integral of `‖f‖ᵖ`, if the weights `a i` satisfy the Carleson
condition on all balls.

## Main results

* `SchwartzMap.exists_eNorm_convolution_dilate_le_eNorm_mul_maximalFunction`: the pointwise bound
  for vector-valued Schwartz kernels and an arbitrary continuous bilinear map.
* `SchwartzMap.exists_eNorm_convolution_dilate_le_mul_maximalFunction`: the specialization to
  scalar-valued Schwartz kernels and `lsmul`.
* `SchwartzMap.exists_tsum_lintegral_mul_eNorm_convolution_dilate_rpow_le`: the bound for the
  weighted sum over discrete scales.

## References

* E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory
  Integrals*, Princeton University Press, 1993, Chapter II, §2 and Chapter IV, §4.3.
-/

public section

open MeasureTheory Metric Module Set TauCeti
open ContinuousLinearMap (lsmul)
open scoped Convolution ENNReal NNReal SchwartzMap

namespace SchwartzMap

variable {𝕜 E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **Nontangential maximal bound for vector-valued Schwartz kernels.** For a Schwartz function
`Φ : 𝓢(E, G)` on a real normed space `E` of finite dimension `n`, an additive Haar measure `μ`,
and a real `α`, there is a constant `C`
such that, for every continuous bilinear pairing `L : G →L[𝕜] F →L[𝕜] W`, every `c ≠ 0` and every
`f : E → F`,
`‖(Φ_c ⋆[L, μ] f) y‖ₑ ≤ ‖L‖ₑ * (C * M f x)` whenever `|c| * d(y, x) ≤ α`. Here
`Φ_c z = |cⁿ| Φ(c z)` and `M f` is the centred maximal function. The constant `C` does not
depend on `L`. -/
theorem exists_eNorm_convolution_dilate_le_eNorm_mul_maximalFunction {G W : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace 𝕜 G]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace 𝕜 W]
    (μ : Measure E) [μ.IsAddHaarMeasure] (Φ : 𝓢(E, G)) (α : ℝ) :
    ∃ C : ℝ≥0, ∀ (L : G →L[𝕜] F →L[𝕜] W) {c : ℝ} (hc : c ≠ 0) {f : E → F} {x y : E},
      |c| * dist y x ≤ α →
      ‖((|c ^ finrank ℝ E| • Φ.dilate hc : 𝓢(E, G)) ⋆[L, μ] f) y‖ₑ ≤
        ‖L‖ₑ * (C * maximalFunction μ f x) := by
  obtain ⟨ρ₀, hρ₀, hmass, hΦ⟩ := Φ.exists_antitoneOn_lintegral_ne_top_eNorm_le μ
  -- Truncate the radial majorant at the supremum of `Φ`, to make it finite at `0`.
  set ρ : ℝ → ℝ≥0∞ := fun r ↦ min (ρ₀ r) (ENNReal.ofReal (SchwartzMap.seminorm ℝ 0 0 Φ))
  have hρ : AntitoneOn ρ (Ici 0) := fun a ha b hb hab ↦ min_le_min_right _ (hρ₀ ha hb hab)
  have hle (z : E) : ‖Φ z‖ₑ ≤ ρ ‖z‖ := le_min (hΦ z) <| by
    rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (norm_le_seminorm ℝ Φ z)
  have hfin : ∫⁻ z, ρ (max (‖z‖ - α) 0) ∂μ ≠ ∞ := hρ.lintegral_comp_max_sub_zero_ne_top
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_right _ _))
    (ne_top_of_le_ne_top hmass (lintegral_mono fun _ ↦ min_le_left _ _)) α
  refine ⟨(∫⁻ z, ρ (max (‖z‖ - α) 0) ∂μ).toNNReal,
    fun L {c} hc {f x y} hxy ↦ ?_⟩
  have hc' : 0 < |c| := abs_pos.2 hc
  rw [ENNReal.coe_toNNReal hfin]
  -- The kernel `Φ_c` is the dilate by `|c|` of `z ↦ Φ (± z)`, with the sign of `c`.
  have hker : ⇑(|c ^ finrank ℝ E| • Φ.dilate hc) =
      fun z ↦ (|c|⁻¹ ^ finrank ℝ E)⁻¹ • Φ (c • |c|⁻¹ • |c|⁻¹⁻¹ • z) := by
    ext z
    simp only [smul_apply, dilate_apply, abs_pow, inv_pow, inv_inv, inv_smul_smul₀ hc'.ne']
  rw [hker]
  exact eNorm_convolution_dilation_le_eNorm_mul_lintegral_mul_maximalFunction_of_dist_le L
    (k := fun z ↦ Φ (c • |c|⁻¹ • z)) hρ
    (Φ.continuous.comp (by fun_prop)).eNorm.measurable.aemeasurable
    (ae_of_all μ fun z ↦ (hle _).trans_eq (by
      rw [norm_smul, norm_smul, norm_inv, Real.norm_eq_abs, Real.norm_eq_abs, abs_abs,
        mul_inv_cancel_left₀ hc'.ne'])) (inv_pos.2 hc')
    (by rwa [← div_eq_mul_inv, le_div_iff₀' hc'])

/-- **Nontangential maximal bound for scalar Schwartz kernels.** For a scalar-valued Schwartz
function `Φ : 𝓢(E, 𝕜)` on a real normed space `E` of finite dimension `n`, an additive Haar
measure `μ`, and a real `α`, there is a constant `C` such that, for every `c ≠ 0` and every
`f : E → F`, `‖(Φ_c ⋆ f) y‖ₑ ≤ C * M f x` whenever `|c| * d(y, x) ≤ α`. Here
`Φ_c z = |cⁿ| Φ(c z)` and `M f` is the centred maximal function. -/
theorem exists_eNorm_convolution_dilate_le_mul_maximalFunction [NormedSpace ℝ 𝕜]
    [NormedSpace ℝ F] (μ : Measure E) [μ.IsAddHaarMeasure] (Φ : 𝓢(E, 𝕜)) (α : ℝ) :
    ∃ C : ℝ≥0, ∀ {c : ℝ} (hc : c ≠ 0) {f : E → F} {x y : E}, |c| * dist y x ≤ α →
      ‖((|c ^ finrank ℝ E| • Φ.dilate hc : 𝓢(E, 𝕜)) ⋆[lsmul 𝕜 𝕜, μ] f) y‖ₑ ≤
        C * maximalFunction μ f x := by
  obtain ⟨C, hC⟩ := Φ.exists_eNorm_convolution_dilate_le_eNorm_mul_maximalFunction
    (𝕜 := 𝕜) (F := F) (W := F) μ α
  exact ⟨C, fun {_} hc {_ _ _} hxy ↦
    (hC (lsmul 𝕜 𝕜) hc hxy).trans (mul_le_of_le_one_left' ContinuousLinearMap.opENorm_lsmul_le)⟩

/-- **Carleson's embedding for convolutions at discrete scales.** For a scalar-valued
Schwartz function `Φ` on a real normed space `E` of finite dimension `n`, an additive Haar measure
`μ` and `1 < p < ∞` there is a constant `C` with the following property. Let `c i ≠ 0` for `i` in
any index set, and let `a i : E → [0, ∞]` be a.e. measurable with
`∑ i ∈ s, ∫_{B(x, r)} a i dμ ≤ A * μ (B(x, r))` for all `x`, `r` and all finite sets `s` of indices
with `|c i|⁻¹ < r`. Then, for every `f : E → F` with a.e. measurable norm,
`∑ i, ∫ a i * ‖Φ_i ⋆ f‖ᵖ dμ ≤ C * A * ∫ ‖f‖ᵖ dμ`, where `Φ_i z = |(c i)ⁿ| Φ(c i z)`. -/
theorem exists_tsum_lintegral_mul_eNorm_convolution_dilate_rpow_le [NormedSpace ℝ 𝕜]
    [NormedSpace ℝ F] {ι : Type*} (μ : Measure E) [μ.IsAddHaarMeasure] (Φ : 𝓢(E, 𝕜)) {p : ℝ}
    (hp : 1 < p) :
    ∃ C : ℝ≥0, ∀ {c : ι → ℝ} (hc : ∀ i, c i ≠ 0) {a : ι → E → ℝ≥0∞} {A : ℝ≥0∞},
      (∀ i, AEMeasurable (a i) μ) →
      (∀ (x : E) (r : ℝ) (s : Finset ι), (∀ i ∈ s, |c i|⁻¹ < r) →
        ∑ i ∈ s, ∫⁻ y in ball x r, a i y ∂μ ≤ A * μ (ball x r)) →
      ∀ {f : E → F}, AEMeasurable (fun z ↦ ‖f z‖ₑ) μ →
        ∑' i, ∫⁻ y, a i y * ‖((|c i ^ finrank ℝ E| • Φ.dilate (hc i) : 𝓢(E, 𝕜))
          ⋆[lsmul 𝕜 𝕜, μ] f) y‖ₑ ^ p ∂μ ≤ C * A * ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
  obtain ⟨C, hC⟩ := Φ.exists_eNorm_convolution_dilate_le_mul_maximalFunction (F := F) μ 1
  have hp0 : 0 ≤ p := zero_le_one.trans hp.le
  refine ⟨(2 ^ finrank ℝ E) ^ 2 * (C ^ p * (maximalFunctionConst (finrank ℝ E) p).toNNReal),
    fun {c} hc {a A} ha hA {f} hf ↦ ?_⟩
  refine (μ.isDoubling_two_pow_finrank.tsum_lintegral_mul_le_of_forall_sum_setLIntegral_ball_le
    (t := fun i ↦ |c i|⁻¹) (H := fun x ↦ (C * maximalFunction μ f x) ^ p)
    (fun i ↦ inv_pos.2 (abs_pos.2 (hc i))) ha hA fun i x y hxy ↦ ENNReal.rpow_le_rpow
      (hC (hc i) ?_) hp0).trans ?_
  · rw [← one_div, lt_div_iff₀' (abs_pos.2 (hc i))] at hxy
    exact hxy.le
  calc ((2 ^ finrank ℝ E : ℝ≥0) : ℝ≥0∞) ^ 2 * A * ∫⁻ x, (C * maximalFunction μ f x) ^ p ∂μ
      = ((2 ^ finrank ℝ E : ℝ≥0) : ℝ≥0∞) ^ 2 * A *
          (C ^ p * ∫⁻ x, maximalFunction μ f x ^ p ∂μ) := by
        simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp0]
        rw [lintegral_const_mul _ ((measurable_maximalFunction μ f).pow_const p)]
    _ ≤ ((2 ^ finrank ℝ E : ℝ≥0) : ℝ≥0∞) ^ 2 * A *
          (C ^ p * (maximalFunctionConst (finrank ℝ E) p * ∫⁻ x, ‖f x‖ₑ ^ p ∂μ)) := by
        gcongr
        exact lintegral_rpow_maximalFunction_le μ hf hp
    _ = _ := by
        simp only [ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_rpow_of_nonneg _ hp0,
          ENNReal.coe_toNNReal (maximalFunctionConst_ne_top _ _)]
        ring

end SchwartzMap
