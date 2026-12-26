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

/-!
# Maximal bounds for convolution with dilated Schwartz functions

Let `Φ` be a Schwartz function on a real normed space `E` of finite dimension `n`, and for `c ≠ 0`
write `Φ_c z = |cⁿ| Φ(c z)`. For an additive Haar measure `μ` on `E` and a continuous bilinear
pairing `L : G →L[𝕜] F →L[𝕜] W`, the convolutions `Φ_c ⋆[L, μ] f` are bounded by
`‖L‖ₑ * (C * M f x)`, with one constant `C` for all pairings `L`, at all points `y` with
`|c| d(y, x) ≤ α`, where `M f` is the centred maximal function of `f`.

## Main results

* `SchwartzMap.exists_eNorm_convolution_dilate_le_eNorm_mul_maximalFunction`: the pointwise bound
  for vector-valued Schwartz kernels and an arbitrary continuous bilinear map.
* `SchwartzMap.exists_eNorm_convolution_dilate_le_mul_maximalFunction`: the specialization to
  scalar-valued Schwartz kernels and `lsmul`.

## References

* E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory
  Integrals*, Princeton University Press, 1993, Chapter II, §2.
-/

public section

open MeasureTheory Module Set TauCeti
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

end SchwartzMap
