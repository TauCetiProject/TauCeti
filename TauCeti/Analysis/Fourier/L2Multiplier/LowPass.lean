/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.SchwartzSpace.Cutoff
public import TauCeti.Analysis.Fourier.L2Multiplier.Basic

/-!
# Low-pass truncations of `L²` functions

For a bump function `φ` centred at `0`, the low-pass Schwartz symbols `φ (R⁻¹ •)`
(`ContDiffBump.lowPassSchwartz`) tend to `1` as `R → ∞`, boundedly. The corresponding `L²`
Fourier multipliers therefore converge strongly to the identity on `L²(V; H)`
(`ContDiffBump.tendsto_fourierMultiplierCLM_lowPassSchwartz`). Each of them is convolution with
the `L¹`-normalised dilate of the kernel `𝓕⁻ φ`, whose integral is `φ 0 = 1`, so they form an
approximate identity and also converge in `Lᵖ`, `1 ≤ p < ∞`, on `L² ∩ Lᵖ`
(`ContDiffBump.tendsto_eLpNorm_fourierMultiplierCLM_lowPassSchwartz_sub`). The truncations have
compactly supported, hence integrable, Fourier transforms, so they approximate a function of
`L² ∩ Lᵖ` in both norms by functions on which Fourier integrals converge absolutely.
-/

public section

noncomputable section

open MeasureTheory Filter
open scoped ENNReal FourierTransform SchwartzMap Topology

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

namespace ContDiffBump

open MeasureTheory.Lp

/-- **Low-pass truncations converge in `L²`.** For a bump function `φ` centred at `0`, the
multipliers with the symbols `φ ((n + 1)⁻¹ •)` converge strongly to the identity on `L²`. -/
theorem tendsto_fourierMultiplierCLM_lowPassSchwartz (φ : ContDiffBump (0 : V))
    (f : Lp H 2 (volume : Measure V)) :
    Tendsto (fun n : ℕ ↦ fourierMultiplierCLM H
      ((φ.lowPassSchwartz (Nat.cast_add_one_ne_zero n)).toLp ∞) f) atTop (𝓝 f) := by
  have hae : ∀ᵐ ξ ∂(volume : Measure V), ∀ n : ℕ,
      ((φ.lowPassSchwartz (Nat.cast_add_one_ne_zero n)).toLp ∞ : V → ℂ) ξ =
        φ.lowPassSchwartz (Nat.cast_add_one_ne_zero n) ξ :=
    ae_all_iff.2 fun n ↦
      (φ.lowPassSchwartz (Nat.cast_add_one_ne_zero n)).coeFn_toLp ENNReal.top_ne_zero volume
  refine tendsto_fourierMultiplierCLM_apply_self (C := 1) (.of_forall fun n ↦ ?_) ?_ f
  · filter_upwards [hae] with ξ hξ
    rw [hξ, ContDiffBump.lowPassSchwartz_apply, Complex.norm_real, Real.norm_of_nonneg φ.nonneg]
    exact φ.le_one
  · filter_upwards [hae] with ξ hξ
    simp only [hξ, ContDiffBump.lowPassSchwartz_apply]
    have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ • ξ) atTop (𝓝 0) := by
      have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const ξ
      rw [zero_smul] at h
      simpa only [one_div] using h
    have hφ0 : φ 0 = 1 := φ.one_of_mem_closedBall (Metric.mem_closedBall_self φ.rIn_pos.le)
    simpa only [Function.comp_def, hφ0, Complex.ofReal_one] using
      ((Complex.continuous_ofReal.comp φ.continuous).tendsto 0).comp h0

/-- **Low-pass truncations converge in `Lᵖ`.** For a bump function `φ` centred at `0` and a finite
exponent `p`, the truncations `T_{φ ((n + 1)⁻¹ •)} f` of an `L²` function `f` lying in `Lᵖ`
converge to `f` in `Lᵖ`: they are convolutions of `f` with an approximate identity. -/
theorem tendsto_eLpNorm_fourierMultiplierCLM_lowPassSchwartz_sub (φ : ContDiffBump (0 : V))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {f : Lp H 2 (volume : Measure V)}
    (hf : MemLp f p volume) :
    Tendsto (fun n : ℕ ↦ eLpNorm (⇑(fourierMultiplierCLM H
      ((φ.lowPassSchwartz (Nat.cast_add_one_ne_zero n)).toLp ∞) f) - ⇑f) p volume) atTop
      (𝓝 0) := by
  set k : V → ℂ := 𝓕⁻ (fun ξ ↦ (φ ξ : ℂ))
  have hk1 : 𝓕⁻ (⇑(φ.lowPassSchwartz one_ne_zero)) = k := by
    simp only [k, ContDiffBump.coe_lowPassSchwartz, inv_one, one_smul]
  have hlim := TauCeti.tendsto_eLpNorm_convolution_comp_inv_smul_sub hp φ.integrable_fourierInv hf
  rw [φ.integral_fourierInv, one_smul] at hlim
  have hε : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun n ↦ Set.mem_Ioi.2 (by positivity)⟩
    simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  refine (hlim.comp hε).congr fun n ↦ eLpNorm_congr_ae ?_
  filter_upwards [SchwartzMap.coeFn_fourierMultiplierCLM_toLp_eq_convolution
    (φ.lowPassSchwartz (Nat.cast_add_one_ne_zero n)) f] with x hx
  -- The kernel of `φ ((n + 1)⁻¹ •)` is the `L¹`-normalised dilate of `k` at scale `n + 1`.
  have hkernel : 𝓕⁻ (⇑(φ.lowPassSchwartz (Nat.cast_add_one_ne_zero n))) =
      fun y ↦ ((((n : ℝ) + 1)⁻¹) ^ Module.finrank ℝ V)⁻¹ • k ((((n : ℝ) + 1)⁻¹)⁻¹ • y) := by
    ext y
    rw [φ.fourierInv_lowPassSchwartz_apply (Nat.cast_add_one_pos n), hk1, inv_pow, inv_inv, inv_inv]
  rw [Pi.sub_apply, Pi.sub_apply, hx, hkernel]

end ContDiffBump

