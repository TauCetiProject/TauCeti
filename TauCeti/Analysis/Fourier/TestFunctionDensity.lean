/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import TauCeti.Analysis.Distribution.SchwartzSpace.Cutoff
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.Convolution
import TauCeti.MeasureTheory.Function.Lp.Convolution
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Integral.Dilation

/-!
# Joint density of test functions in `Lᵖ ∩ 𝓕⁻¹(L¹)`

Let `V` be a finite-dimensional real inner product space, `E` a complex Banach space and
`1 ≤ p < ∞`. The inverse Fourier transform `𝓕⁻ v` of an integrable `v : V → E` determines `v`
(`Real.Lp.fourierTransformInvCLM_injective`), so the functions `𝓕⁻ v` lying in `Lᵖ(V; E)` form a
space normed by the *joint norm* `‖v‖₁ + ‖𝓕⁻ v‖_p`. This file proves that smooth compactly
supported functions are dense in it for both descriptions of its elements:

* inverse Fourier transforms of smooth compactly supported data are dense: there is a smooth
  compactly supported `ψ` with `‖v - ψ‖₁ + ‖𝓕⁻ v - 𝓕⁻ ψ‖_p < ε`
  (`MeasureTheory.Integrable.exists_eLpNorm_sub_add_eLpNorm_fourierInv_sub_lt`);
* smooth compactly supported functions are dense: there is a smooth compactly supported `φ` with
  `‖v - 𝓕 φ‖₁ + ‖𝓕⁻ v - φ‖_p < ε`
  (`MeasureTheory.Integrable.exists_eLpNorm_sub_fourier_add_eLpNorm_fourierInv_sub_lt`).

Since smooth compactly supported functions are Schwartz functions, Schwartz functions are dense
as well.

The first statement is proved by two operations on the datum `v`, each of which converges in the
joint norm.

* *Mollification of the datum.* Convolving `v` with the dilations `η_δ = δ⁻ᵈ η (δ⁻¹ •)` of an
  integrable real kernel of integral one converges to `v` in `L¹`. On the other side it multiplies
  `𝓕⁻ v` by `𝓕⁻ η_δ`, which is bounded by `∫ |η|` and tends to `1` pointwise, so dominated
  convergence gives convergence in `Lᵖ` (`MeasureTheory.Integrable.tendsto_fourierInv_comp_inv_smul`
  and `Integrable.tendsto_eLpNorm_convolution_sub_add_eLpNorm_fourierInv_convolution_sub`).
* *Frequency cutoff.* Multiplying `v` by `χ (ε •)`, for a continuous integrable `χ` with integrable
  inverse transform and `χ 0 = 1`, converges to `v` in `L¹` by dominated convergence. On the other
  side it convolves `𝓕⁻ v` with the dilations of the kernel `𝓕⁻ χ`, which has integral `χ 0 = 1`,
  and these form an approximate identity on `Lᵖ`
  (`MeasureTheory.Integrable.tendsto_eLpNorm_smul_sub_add_eLpNorm_fourierInv_smul_sub`).

Mollifying with a smooth compactly supported kernel and then cutting off with a bump function
gives a smooth compactly supported datum. For the second statement, the inverse transform of such
a datum is a Schwartz function. Compactly supported Schwartz functions are dense in the Schwartz
space (`SchwartzMap.dense_hasCompactSupport`), and the Schwartz topology controls both the `Lᵖ`
norm of a function and the `L¹` norm of its Fourier transform.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces, Volume I*,
  Springer, 2016, Section 2.4.
-/

public section

noncomputable section

open Filter MeasureTheory ContinuousLinearMap Module
open scoped Convolution ENNReal NNReal Topology ContDiff FourierTransform RealInnerProductSpace
  SchwartzMap

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {p : ℝ≥0∞} {v : V → E}

namespace MeasureTheory.Integrable

/-- The inverse Fourier transforms of the dilations `η_δ = δ⁻ᵈ η (δ⁻¹ •)` of an integrable real
kernel converge pointwise to `∫ η` as `δ → 0⁺`. -/
theorem tendsto_fourierInv_comp_inv_smul {η : V → ℝ} (hη : Integrable η) (x : V) :
    Tendsto (fun δ : ℝ ↦ 𝓕⁻ (fun ξ ↦ (((δ ^ finrank ℝ V)⁻¹ • η (δ⁻¹ • ξ) : ℝ) : ℂ)) x)
      (𝓝[>] 0) (𝓝 ((∫ ξ, η ξ : ℝ) : ℂ)) := by
  -- The dilations of `η` concentrate at `0`; test them against `ξ ↦ 𝐞 ⟪ξ, x⟫`.
  have hg : Continuous fun ξ : V ↦ ((𝐞 ⟪ξ, x⟫ : Circle) : ℂ) := by fun_prop
  have h := TauCeti.tendsto_integral_comp_inv_smul_smul (μ := volume) hη hg.aestronglyMeasurable
    (C := 1) (ae_of_all _ fun ξ ↦ by simp) hg.continuousAt
  rw [show ((∫ ξ, η ξ : ℝ) : ℂ) = (∫ ξ, η ξ) • ((𝐞 ⟪(0 : V), x⟫ : Circle) : ℂ) by simp]
  refine h.congr fun δ ↦ ?_
  rw [Real.fourierInv_eq]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  simp only [Circle.smul_def, smul_eq_mul, Complex.real_smul]
  push_cast
  ring

/-- **Mollifying an integrable datum converges in the joint norm.** Let `v` be integrable with
`𝓕⁻ v ∈ Lᵖ`, `1 ≤ p < ∞`, and let `η` be an integrable real kernel with `∫ η = 1`. The convolutions
of `v` with the dilations `η_δ = δ⁻ᵈ η (δ⁻¹ •)` converge to `v` in `L¹`, and their inverse Fourier
transforms converge to `𝓕⁻ v` in `Lᵖ`, as `δ → 0⁺`. -/
theorem tendsto_eLpNorm_convolution_sub_add_eLpNorm_fourierInv_convolution_sub
    (hv : Integrable v) (hp : p ≠ ⊤) (hvp : MemLp (𝓕⁻ v) p) {η : V → ℝ} (hη : Integrable η)
    (hη1 : ∫ ξ, η ξ = 1) :
    Tendsto (fun δ : ℝ ↦ eLpNorm ((fun ξ ↦ (δ ^ finrank ℝ V)⁻¹ • η (δ⁻¹ • ξ)) ⋆ v - v) 1 volume +
      eLpNorm (𝓕⁻ ((fun ξ ↦ (δ ^ finrank ℝ V)⁻¹ • η (δ⁻¹ • ξ)) ⋆ v) - 𝓕⁻ v) p volume)
      (𝓝[>] 0) (𝓝 0) := by
  -- In `L¹` this is the approximate identity property of the dilations of `η`.
  have h₁ := TauCeti.tendsto_eLpNorm_convolution_comp_inv_smul_sub (μ := volume) (p := 1)
    ENNReal.one_ne_top hη (memLp_one_iff_integrable.2 hv)
  rw [hη1, one_smul] at h₁
  -- On the Fourier side the convolution acts by multiplication with `m δ = 𝓕⁻ η_δ`.
  obtain ⟨m, hm_def⟩ : ∃ m : ℝ → V → ℂ,
      m = fun δ ↦ 𝓕⁻ (fun ξ ↦ (((δ ^ finrank ℝ V)⁻¹ • η (δ⁻¹ • ξ) : ℝ) : ℂ)) := ⟨_, rfl⟩
  have hmul (δ : ℝ) :
      𝓕⁻ ((fun ξ ↦ (δ ^ finrank ℝ V)⁻¹ • η (δ⁻¹ • ξ)) ⋆ v) = fun x ↦ m δ x • 𝓕⁻ v x := by
    subst hm_def
    exact funext fun x ↦
      Real.fourierInv_convolution_eq (hη.inv_pow_finrank_smul_comp_inv_smul δ) hv x
  have hmc (δ : ℝ) : Continuous (m δ) :=
    hm_def ▸ (hη.inv_pow_finrank_smul_comp_inv_smul δ).ofReal.continuous_fourierInv
  -- The multipliers are bounded by `∫ |η|`.
  have hm (δ : ℝ) (x : V) : ‖m δ x‖ ≤ ∫ ξ, ‖η ξ‖ := by
    subst hm_def
    dsimp only
    rw [Real.fourierInv_eq_fourier_neg]
    refine (Real.norm_fourier_le_integral_norm _ _).trans ?_
    simpa only [Complex.norm_real] using
      TauCeti.integral_norm_inv_pow_finrank_smul_comp_inv_smul_le (μ := volume) η δ
  set C : ℝ≥0 := ⟨1 + ∫ ξ, ‖η ξ‖, by positivity⟩
  have h₂ : Tendsto (fun δ : ℝ ↦ eLpNorm ((fun x ↦ m δ x • 𝓕⁻ v x) - 𝓕⁻ v) p volume)
      (𝓝[>] 0) (𝓝 0) := by
    refine TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto hp (Eventually.of_forall fun δ ↦ ?_) hvp
      (C := C) (Eventually.of_forall fun δ ↦ ae_of_all _ fun x ↦ ?_)
      (ae_of_all _ fun x ↦ ?_)
    · exact ((hmc δ).smul hv.continuous_fourierInv).aestronglyMeasurable
    · have hsub : m δ x • 𝓕⁻ v x - 𝓕⁻ v x = (m δ x - 1) • 𝓕⁻ v x := by rw [sub_smul, one_smul]
      rw [hsub, eNorm_eq_nnNorm, eNorm_eq_nnNorm, ← ENNReal.coe_mul, ENNReal.coe_le_coe,
        ← NNReal.coe_le_coe, NNReal.coe_mul, coe_nnNorm, coe_nnNorm, norm_smul]
      gcongr
      refine (norm_sub_le _ _).trans ?_
      rw [norm_one]
      exact (by linarith [hm δ x] : ‖m δ x‖ + 1 ≤ 1 + ∫ ξ, ‖η ξ‖)
    · have h := (hη.tendsto_fourierInv_comp_inv_smul x).smul_const (𝓕⁻ v x)
      rw [hη1, Complex.ofReal_one, one_smul] at h
      exact hm_def ▸ h
  simpa only [hmul, add_zero] using h₁.add h₂

/-- **A frequency cutoff converges in the joint norm.** Let `v` be integrable with `𝓕⁻ v ∈ Lᵖ`,
`1 ≤ p < ∞`, and let `χ` be continuous and integrable with integrable inverse Fourier transform and
`χ 0 = 1`. The products `χ (ε •) • v` converge to `v` in `L¹`, and their inverse Fourier transforms
converge to `𝓕⁻ v` in `Lᵖ`, as `ε → 0⁺`. -/
theorem tendsto_eLpNorm_smul_sub_add_eLpNorm_fourierInv_smul_sub [Fact (1 ≤ p)] (hv : Integrable v)
    (hp : p ≠ ⊤) (hvp : MemLp (𝓕⁻ v) p) {χ : V → ℂ} (hχ : Continuous χ) (hχi : Integrable χ)
    (hχ' : Integrable (𝓕⁻ χ)) (hχ0 : χ 0 = 1) :
    Tendsto (fun ε : ℝ ↦ eLpNorm ((fun ξ ↦ χ (ε • ξ) • v ξ) - v) 1 volume +
      eLpNorm (𝓕⁻ (fun ξ ↦ χ (ε • ξ) • v ξ) - 𝓕⁻ v) p volume) (𝓝[>] 0) (𝓝 0) := by
  -- Fourier inversion for `χ` and its dilations needs `𝓕`, rather than `𝓕⁻`, to be integrable.
  have hF {f : V → ℂ} (hf : Integrable (𝓕⁻ f)) : Integrable (𝓕 f) := by
    simpa [Real.fourierInv_eq_fourier_neg] using hf.comp_neg
  have hinv : 𝓕 (𝓕⁻ χ) = χ := hχ.fourier_fourierInv_eq hχi (hF hχ')
  -- In `L¹` this is dominated convergence: `χ` is bounded by `∫ ‖𝓕⁻ χ‖`.
  have hχb (ξ : V) : ‖χ ξ‖ ≤ ∫ y, ‖𝓕⁻ χ y‖ := by
    calc ‖χ ξ‖ = ‖𝓕 (𝓕⁻ χ) ξ‖ := by rw [hinv]
      _ ≤ _ := Real.norm_fourier_le_integral_norm _ _
  set C : ℝ≥0 := ⟨1 + ∫ y, ‖𝓕⁻ χ y‖, by positivity⟩
  have h₁ : Tendsto (fun ε : ℝ ↦ eLpNorm ((fun ξ ↦ χ (ε • ξ) • v ξ) - v) 1 volume)
      (𝓝[>] 0) (𝓝 0) := by
    refine TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto ENNReal.one_ne_top
      (Eventually.of_forall fun ε ↦ ?_) (memLp_one_iff_integrable.2 hv) (C := C)
      (Eventually.of_forall fun ε ↦ ae_of_all _ fun ξ ↦ ?_) (ae_of_all _ fun ξ ↦ ?_)
    · exact (hχ.comp (continuous_const_smul ε)).aestronglyMeasurable.smul hv.aestronglyMeasurable
    · have hsub : χ (ε • ξ) • v ξ - v ξ = (χ (ε • ξ) - 1) • v ξ := by rw [sub_smul, one_smul]
      rw [hsub, eNorm_eq_nnNorm, eNorm_eq_nnNorm, ← ENNReal.coe_mul, ENNReal.coe_le_coe,
        ← NNReal.coe_le_coe, NNReal.coe_mul, coe_nnNorm, coe_nnNorm, norm_smul]
      gcongr
      refine (norm_sub_le _ _).trans ?_
      rw [norm_one]
      exact (by linarith [hχb (ε • ξ)] : ‖χ (ε • ξ)‖ + 1 ≤ 1 + ∫ y, ‖𝓕⁻ χ y‖)
    · have hξ : Tendsto (fun ε : ℝ ↦ ε • ξ) (𝓝[>] 0) (𝓝 0) := by
        simpa using ((continuous_id.smul continuous_const).tendsto (0 : ℝ) (f := fun ε : ℝ ↦
          ε • ξ)).mono_left nhdsWithin_le_nhds
      simpa [hχ0] using ((hχ.tendsto 0).comp hξ).smul_const (v ξ)
  -- In `Lᵖ` the cutoff is convolution with the dilations of `𝓕⁻ χ`, an approximate identity.
  have h₂ := TauCeti.tendsto_eLpNorm_convolution_comp_inv_smul_sub (μ := volume) hp hχ' hvp
  have hint : ∫ y, 𝓕⁻ χ y = 1 := by rw [← hχ0, ← congrFun hinv 0, Real.fourier_apply_zero]
  rw [hint, one_smul] at h₂
  have h₂' : Tendsto (fun ε : ℝ ↦ eLpNorm (𝓕⁻ (fun ξ ↦ χ (ε • ξ) • v ξ) - 𝓕⁻ v) p volume)
      (𝓝[>] 0) (𝓝 0) := by
    refine h₂.congr' (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦ ?_)
    -- The dilated kernel is the inverse transform of `χ (ε •)`, whose transform is `χ (ε •)`.
    have hk : (fun y ↦ (ε ^ finrank ℝ V)⁻¹ • 𝓕⁻ χ (ε⁻¹ • y)) = 𝓕⁻ (fun ξ ↦ χ (ε • ξ)) := by
      funext y
      rw [TauCeti.fourierInv_comp_smul, abs_of_pos (by positivity)]
    have hki : Integrable (𝓕⁻ (fun ξ ↦ χ (ε • ξ))) :=
      hk ▸ hχ'.inv_pow_finrank_smul_comp_inv_smul ε
    have hfk : 𝓕 (𝓕⁻ (fun ξ ↦ χ (ε • ξ))) = fun ξ ↦ χ (ε • ξ) :=
      (hχ.comp (continuous_const_smul ε)).fourier_fourierInv_eq (hχi.comp_smul hε.ne') (hF hki)
    congr 1
    funext x
    rw [Pi.sub_apply, Pi.sub_apply, hk, Real.convolution_fourierInv_eq (lsmul ℂ ℂ) hki hv x, hfk]
    simp only [lsmul_apply]
  simpa only [add_zero] using h₁.add h₂'

/-- **Inverse Fourier transforms of test functions are jointly dense.** Let `v : V → E` be
integrable with `𝓕⁻ v ∈ Lᵖ`, `1 ≤ p < ∞`. For every `ε > 0` there is a smooth compactly supported
`ψ` with `‖v - ψ‖₁ + ‖𝓕⁻ v - 𝓕⁻ ψ‖_p < ε`. -/
theorem exists_eLpNorm_sub_add_eLpNorm_fourierInv_sub_lt [Fact (1 ≤ p)]
    (hv : Integrable v) (hp : p ≠ ⊤) (hvp : MemLp (𝓕⁻ v) p) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ ψ : V → E, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      eLpNorm (v - ψ) 1 volume + eLpNorm (𝓕⁻ v - 𝓕⁻ ψ) p volume < ε := by
  -- Each of the two steps below contributes an error `< ε₀ ≤ ε / 2`, with `ε₀` finite.
  set ε₀ := min (ε / 2) 1
  have hε₀ : 0 < ε₀ := lt_min (ENNReal.half_pos hε) one_pos
  let φ : ContDiffBump (0 : V) := ⟨1, 2, one_pos, one_lt_two⟩
  -- First mollify `v` with the dilations of a smooth compactly supported kernel.
  obtain ⟨δ, hδε, hδ⟩ := (((tendsto_eLpNorm_convolution_sub_add_eLpNorm_fourierInv_convolution_sub
    hv hp hvp (φ.integrable_normed (μ := volume)) φ.integral_normed).eventually
      (gt_mem_nhds hε₀)).and self_mem_nhdsWithin).exists
  set η : V → ℝ := fun ξ ↦ (δ ^ finrank ℝ V)⁻¹ • φ.normed volume (δ⁻¹ • ξ)
  set w : V → E := η ⋆ v
  have hwi : Integrable w :=
    (φ.integrable_normed.inv_pow_finrank_smul_comp_inv_smul δ).integrable_convolution
      (lsmul ℝ ℝ) hv
  have hw : ContDiff ℝ ∞ w :=
    ((φ.hasCompactSupport_normed.comp_smul (inv_ne_zero (ne_of_gt hδ))).smul_left
      (f := fun _ ↦ (δ ^ finrank ℝ V)⁻¹)).contDiff_convolution_left (lsmul ℝ ℝ)
      (contDiff_const.smul (φ.contDiff_normed.comp (contDiff_const_smul _))) hv.locallyIntegrable
  have hwp : MemLp (𝓕⁻ w) p := by
    have hd : MemLp (𝓕⁻ w - 𝓕⁻ v) p :=
      ((le_add_self.trans_lt hδε).trans_le (min_le_right _ _)).trans ENNReal.one_lt_top
    simpa using hd.add hvp
  -- Then cut off the frequencies of `w` with a bump function.
  set χ : V → ℂ := fun ξ ↦ (φ ξ : ℂ)
  have hχ : Continuous χ := Complex.continuous_ofReal.comp φ.continuous
  have hχ0 : χ 0 = 1 := by
    simp [χ, φ.one_of_mem_closedBall (Metric.mem_closedBall_self φ.rIn_pos.le)]
  obtain ⟨ε', hε'ε, hε'⟩ := (((tendsto_eLpNorm_smul_sub_add_eLpNorm_fourierInv_smul_sub hwi hp hwp
    hχ (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).ofReal
    φ.integrable_fourierInv hχ0).eventually (gt_mem_nhds hε₀)).and self_mem_nhdsWithin).exists
  rw [eLpNorm_sub_comm w, eLpNorm_sub_comm (𝓕⁻ w)] at hδε
  rw [eLpNorm_sub_comm _ w, eLpNorm_sub_comm _ (𝓕⁻ w)] at hε'ε
  refine ⟨fun ξ ↦ χ (ε' • ξ) • w ξ,
    (Complex.ofRealCLM.contDiff.comp (φ.contDiff.comp (contDiff_const_smul ε'))).smul hw,
    ((φ.hasCompactSupport.comp_smul (ne_of_gt hε')).comp_left Complex.ofReal_zero).smul_right
      (f' := w), ?_⟩
  calc eLpNorm (v - fun ξ ↦ χ (ε' • ξ) • w ξ) 1 volume +
        eLpNorm (𝓕⁻ v - 𝓕⁻ fun ξ ↦ χ (ε' • ξ) • w ξ) p volume
      ≤ (eLpNorm (v - w) 1 volume + eLpNorm (w - fun ξ ↦ χ (ε' • ξ) • w ξ) 1 volume) +
        (eLpNorm (𝓕⁻ v - 𝓕⁻ w) p volume +
          eLpNorm (𝓕⁻ w - 𝓕⁻ fun ξ ↦ χ (ε' • ξ) • w ξ) p volume) := by
        rw [← sub_add_sub_cancel v w, ← sub_add_sub_cancel (𝓕⁻ v) (𝓕⁻ w)]
        exact add_le_add (eLpNorm_add_le le_rfl) (eLpNorm_add_le Fact.out)
    _ = (eLpNorm (v - w) 1 volume + eLpNorm (𝓕⁻ v - 𝓕⁻ w) p volume) +
        (eLpNorm (w - fun ξ ↦ χ (ε' • ξ) • w ξ) 1 volume +
          eLpNorm (𝓕⁻ w - 𝓕⁻ fun ξ ↦ χ (ε' • ξ) • w ξ) p volume) := add_add_add_comm ..
    _ < ε₀ + ε₀ := ENNReal.add_lt_add hδε hε'ε
    _ ≤ ε / 2 + ε / 2 := add_le_add (min_le_left _ _) (min_le_left _ _)
    _ = ε := ENNReal.add_halves ε

/-- **Test functions are jointly dense.** Let `v : V → E` be integrable with `𝓕⁻ v ∈ Lᵖ`,
`1 ≤ p < ∞`. For every `ε > 0` there is a smooth compactly supported `φ` with
`‖v - 𝓕 φ‖₁ + ‖𝓕⁻ v - φ‖_p < ε`. -/
theorem exists_eLpNorm_sub_fourier_add_eLpNorm_fourierInv_sub_lt [Fact (1 ≤ p)]
    (hv : Integrable v) (hp : p ≠ ⊤) (hvp : MemLp (𝓕⁻ v) p) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ φ : V → E, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      eLpNorm (v - 𝓕 φ) 1 volume + eLpNorm (𝓕⁻ v - φ) p volume < ε := by
  obtain ⟨ψ, hψd, hψc, hψε⟩ :=
    hv.exists_eLpNorm_sub_add_eLpNorm_fourierInv_sub_lt hp hvp (ENNReal.half_pos hε).ne'
  -- `ψ` is a Schwartz function, and so is its inverse transform `g₀`, whose transform is `ψ`.
  set s : 𝓢(V, E) := hψc.toSchwartzMap hψd
  have hs : ⇑s = ψ := funext (hψc.toSchwartzMap_toFun hψd)
  set g₀ : 𝓢(V, E) := 𝓕⁻ s
  have hg₀ : ⇑(𝓕 g₀ : 𝓢(V, E)) = ψ := by rw [FourierInvPair.fourier_fourierInv_eq s, hs]
  -- The joint distance to `g₀` is continuous on the Schwartz space.
  have hLp (q : ℝ≥0∞) [Fact (1 ≤ q)] (a : 𝓢(V, E)) :
      ‖SchwartzMap.toLpCLM ℂ E q volume a‖ₑ = eLpNorm a q volume := by
    rw [SchwartzMap.toLpCLM_apply, Lp.eNorm_def, eLpNorm_congr_ae (a.coeFn_toLp q volume)]
  set F : 𝓢(V, E) → ℝ≥0∞ := fun g ↦
    eLpNorm ⇑((𝓕 g : 𝓢(V, E)) - 𝓕 g₀) 1 volume + eLpNorm ⇑(g - g₀) p volume
  have hF : Continuous F := by
    simp only [F, ← hLp]
    exact ((SchwartzMap.toLpCLM ℂ E 1 volume).continuous.comp
      ((SchwartzMap.fourierTransformCLM ℂ).continuous.sub continuous_const)).eNorm.add
      ((SchwartzMap.toLpCLM ℂ E p volume).continuous.comp
        (continuous_id.sub continuous_const)).eNorm
  have hFg₀ : Tendsto F (𝓝 g₀) (𝓝 0) := by
    simpa [F] using hF.tendsto g₀
  -- Some compactly supported Schwartz function is jointly close to `g₀`.
  obtain ⟨g, hgc, hgF⟩ := SchwartzMap.dense_hasCompactSupport.inter_nhds_nonempty
    (hFg₀.eventually (gt_mem_nhds (ENNReal.half_pos hε)))
  refine ⟨g, g.smooth ⊤, hgc, ?_⟩
  have hfg : 𝓕 ⇑g = ⇑(𝓕 g : 𝓢(V, E)) := (SchwartzMap.fourier_coe g).symm
  have hfg₀ : 𝓕⁻ ψ = ⇑g₀ := by rw [← hs, SchwartzMap.fourierInv_coe]
  have hFg : eLpNorm (ψ - 𝓕 ⇑g) 1 volume + eLpNorm (𝓕⁻ ψ - ⇑g) p volume = F g := by
    rw [eLpNorm_sub_comm ψ, eLpNorm_sub_comm (𝓕⁻ ψ), hfg, hfg₀, ← hg₀]
    simp only [F, FunLike.coe_sub]
  calc eLpNorm (v - 𝓕 ⇑g) 1 volume + eLpNorm (𝓕⁻ v - ⇑g) p volume
      ≤ (eLpNorm (v - ψ) 1 volume + eLpNorm (ψ - 𝓕 ⇑g) 1 volume) +
        (eLpNorm (𝓕⁻ v - 𝓕⁻ ψ) p volume + eLpNorm (𝓕⁻ ψ - ⇑g) p volume) := by
        rw [← sub_add_sub_cancel v ψ, ← sub_add_sub_cancel (𝓕⁻ v) (𝓕⁻ ψ)]
        exact add_le_add (eLpNorm_add_le le_rfl) (eLpNorm_add_le Fact.out)
    _ = (eLpNorm (v - ψ) 1 volume + eLpNorm (𝓕⁻ v - 𝓕⁻ ψ) p volume) + F g := by
        rw [← hFg]
        ring
    _ < ε / 2 + ε / 2 := ENNReal.add_lt_add hψε hgF
    _ = ε := ENNReal.add_halves ε

end MeasureTheory.Integrable
