/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.MellinTransform.Convolution.Young
public import TauCeti.Analysis.MellinTransform.LimitInMean
import TauCeti.Analysis.Fourier.L2Multiplier.Basic
import TauCeti.Analysis.MellinTransform.Fourier
import TauCeti.MeasureTheory.Function.LpSeminorm.AeEq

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
* `MeasureTheory.MemLp.mellinConv_memLp_and_tendsto`: the convolution theorem for
  `f ∈ X²_c` and `g ∈ X_c`.

## References

* C. Bardaro, P. L. Butzer, I. Mantellini and G. Schmeisser, *Mellin Analysis, Transform Theory, and
  Applications*, Birkhäuser, 2025, Theorem 6.12, p. 131, and Proposition 7.6, p. 205.
-/

public section

open Complex Filter MeasureTheory Set Topology
open scoped ENNReal FourierTransform Real

namespace TauCeti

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

/-- **The convolution theorem for the Mellin transform on `X²_c`.** Let `f` be square integrable for
`x ^ (2c - 1) dx` on `(0, ∞)`, let the Mellin transform of `g` converge absolutely at `c`, and let
`F` be the limit in `L²(ℝ)` of the Mellin transforms on `Re s = c` of the truncations of `f` to
`[1 / ρ, ρ]`. Then `f ⋆ g` is square integrable for `x ^ (2c - 1) dx`, with norm at most the product
of the norms of `f` and `g`, and the Mellin transforms of its truncations converge in `L²(ℝ)` to
`τ ↦ F(τ) mellin g (c + τ i)`. -/
theorem _root_.MeasureTheory.MemLp.mellinConv_memLp_and_tendsto {f g : ℝ → ℂ} {c : ℝ} {F : ℝ → ℂ}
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
  set k : ℝ → ℂ := fun v ↦ Real.exp (-v) ^ c • g (Real.exp (-v))
  have hk₁ : Integrable k := hg.integrable_exp_neg_rpow_smul
  have hgm := hg.locallyIntegrableOn.aestronglyMeasurable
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
      hu₂.tendsto_eLpNorm_mellin_truncate_sub_fourier
  have hconv : ⇑(𝓕 (hw.toLp _) : Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume]
      fun ξ ↦ 𝓕 k ξ • (𝓕 (hu₂.toLp u) : Lp ℂ 2 (volume : Measure ℝ)) ξ := by
    revert hw
    rw [funext (exp_neg_rpow_smul_mellinConv f g c)]
    exact hk₁.coeFn_fourier_toLp_convolution hu₂
  have hprod := (Measure.quasiMeasurePreserving_smul volume
    (inv_ne_zero Real.two_pi_pos.ne')).ae_eq_comp hconv
  refine hw.tendsto_eLpNorm_mellin_truncate_sub_fourier.congr fun ρ ↦ eLpNorm_congr_ae ?_
  filter_upwards [hFu, hprod] with τ h₁ h₂
  simp only [Function.comp_apply] at h₂
  rw [h₁, h₂, mellin_eq_fourier_exp_neg g c τ, smul_eq_mul, mul_comm (𝓕 k _)]

end TauCeti
