/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.Distribution.SchwartzSpace.Cutoff
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.Convolution
import TauCeti.Analysis.Fourier.Mollifier
import TauCeti.MeasureTheory.Function.Lp.Convolution.Basic
import TauCeti.MeasureTheory.Function.Lp.Convolution.Decay
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Joint density of test functions in `Lᵖ ∩ 𝓕⁻¹(L¹)`

Let `V` be a finite-dimensional real inner product space, `E` a complex Banach space and
`1 ≤ p < ∞`. The inverse Fourier transform `𝓕⁻ v` of an integrable `v : V → E` determines `v`
up to almost-everywhere equality (`Real.Lp.fourierTransformInvCLM_injective`), so the functions
`𝓕⁻ v` lying in `Lᵖ(V; E)` form a space normed by the *joint norm* `‖v‖₁ + ‖𝓕⁻ v‖_p`. This file
proves that smooth compactly supported functions are dense in it for both descriptions of its
elements:

* inverse Fourier transforms of smooth compactly supported data are dense: there is a smooth
  compactly supported `ψ` with `‖v - ψ‖₁ + ‖𝓕⁻ v - 𝓕⁻ ψ‖_p < ε`
  (`exists_contDiff_hasCompactSupport_eLpNorm_sub_add_eLpNorm_fourierInv_sub_lt`);
* smooth compactly supported functions are dense: there is a smooth compactly supported `φ` with
  `‖v - 𝓕 φ‖₁ + ‖𝓕⁻ v - φ‖_p < ε`
  (`exists_contDiff_hasCompactSupport_eLpNorm_sub_fourier_add_eLpNorm_fourierInv_sub_lt`).

For `1 < p < ∞` on a nonzero space, the data may moreover vanish near the zero frequency: there is
a smooth compactly supported `ψ` with `0 ∉ tsupport ψ` and `‖v - ψ‖₁ + ‖𝓕⁻ v - 𝓕⁻ ψ‖_p < ε`, by
`exists_contDiff_hasCompactSupport_zero_notMem_tsupport_eLpNorm_sub_add_eLpNorm_fourierInv_sub_lt`.
This fails for `p = 1`: every `L¹` limit of such inverse transforms has integral zero
(`TauCeti.integral_eq_zero_of_tendsto_eLpNorm_fourierInv_sub`).

All three theorems, and the three convergence lemmas below, are in the namespace
`MeasureTheory.Integrable`, for dot notation on the integrability of `v`.

Since smooth compactly supported functions are Schwartz functions, Schwartz functions are dense
as well. The sequential form is
`exists_schwartzMap_tendsto_eLpNorm_sub_and_fourierInv_sub`. In the spatial picture,
`exists_integrable_fourierInv_approximation` approximates any function in `L¹ ∩ Lᵖ`
simultaneously in both norms by integrable inverse Fourier core functions. These joint
approximations allow integral pairings to pass from Fourier-core tests to simple functions.

The first statement is proved by two operations on the datum `v`, each of which converges in the
joint norm.

* *Mollification of the datum.* Convolving `v` with the dilations `η_δ = δ⁻ᵈ η (δ⁻¹ •)` of an
  integrable real kernel of integral one converges to `v` in `L¹`. On the other side it multiplies
  `𝓕⁻ v` by `𝓕⁻ η_δ`, which is bounded by `∫ |η|` and tends to `1` pointwise, so dominated
  convergence gives convergence in `Lᵖ` (`MeasureTheory.Integrable.tendsto_fourierInv_comp_inv_smul`
  and `Integrable.tendsto_eLpNorm_convolution_sub_add_eLpNorm_fourierInv_convolution_sub`).
* *Frequency cutoff.* Multiplying `v` by `𝓕 k (ε •)`, for an integrable kernel `k` of integral
  one, converges to `v` in `L¹` by dominated convergence, since `𝓕 k` is continuous, bounded by
  `∫ ‖k‖` and equal to `1` at `0`. On the other side it convolves `𝓕⁻ v` with the dilations of `k`,
  and these form an approximate identity on `Lᵖ`
  (`MeasureTheory.Integrable.tendsto_eLpNorm_smul_sub_add_eLpNorm_fourierInv_smul_sub`).

Mollifying with a smooth compactly supported kernel and then cutting off with a bump function
`χ = 𝓕 (𝓕⁻ χ)` gives a smooth compactly supported datum. For the second statement, the inverse
transform of such a datum is a Schwartz function. Compactly supported Schwartz functions are dense
in the Schwartz space (`SchwartzMap.dense_hasCompactSupport`), and the Schwartz topology controls
both the `Lᵖ` norm of a function and the `L¹` norm of its Fourier transform.

For the third statement, subtract from a smooth compactly supported datum `v` its low-frequency
part `χ (R •) • v`, where `χ` equals one near zero. As `R → ∞` this part tends to zero in `L¹` by
dominated convergence and the Riemann–Lebesgue lemma. Its inverse transform is the convolution of
`𝓕⁻ v` with the broad dilation `R⁻ᵈ (𝓕⁻ χ) (R⁻¹ •)`, and convolution with these dilations tends
strongly to zero on `Lᵖ` for `1 < p < ∞`
(`MeasureTheory.Integrable.tendsto_eLpNorm_smul_add_eLpNorm_fourierInv_smul_atTop`).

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

/-- **Mollifying an integrable datum converges in the joint norm.** Let `v` be integrable with
`𝓕⁻ v ∈ Lᵖ` for a finite exponent `p`, and let `η` be an integrable real kernel with `∫ η = 1`.
The convolutions of `v` with the dilations `η_δ = δ⁻ᵈ η (δ⁻¹ •)` converge to `v` in `L¹`, and
their inverse Fourier transforms converge to `𝓕⁻ v` in `Lᵖ`, as `δ → 0⁺`. -/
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
  -- On the Fourier side the convolution multiplies `𝓕⁻ v` by `𝓕⁻ η_δ`, with `η` complex valued.
  have hηc : Integrable fun ξ ↦ (η ξ : ℂ) := hη.ofReal
  have hmul (δ : ℝ) : 𝓕⁻ ((fun ξ ↦ (δ ^ finrank ℝ V)⁻¹ • η (δ⁻¹ • ξ)) ⋆ v) =
      fun x ↦ 𝓕⁻ (fun ξ ↦ (δ ^ finrank ℝ V)⁻¹ • (η (δ⁻¹ • ξ) : ℂ)) x • 𝓕⁻ v x := by
    funext x
    simpa only [Real.fourierInv_eq_fourier_neg, smul_eq_mul, Complex.ofReal_mul,
      Complex.real_smul] using
      Real.fourier_convolution_eq (hη.inv_pow_finrank_smul_comp_inv_smul δ) hv (-x)
  -- These multipliers are bounded by `∫ ‖η‖` and tend to `∫ η = 1`.
  have h₂ : Tendsto (fun δ : ℝ ↦ eLpNorm ((fun x ↦
      𝓕⁻ (fun ξ ↦ (δ ^ finrank ℝ V)⁻¹ • (η (δ⁻¹ • ξ) : ℂ)) x • 𝓕⁻ v x) - 𝓕⁻ v) p volume)
      (𝓝[>] 0) (𝓝 0) := by
    refine TauCeti.tendsto_eLpNorm_smul_sub_of_ae_tendsto_one hp hvp
      (Eventually.of_forall fun δ ↦
        (hηc.inv_pow_finrank_smul_comp_inv_smul δ).continuous_fourierInv.aestronglyMeasurable)
      (C := ∫ ξ, ‖(η ξ : ℂ)‖) (Eventually.of_forall fun δ ↦ ae_of_all _ fun x ↦ ?_)
      (ae_of_all _ fun x ↦ ?_)
    · rw [Real.fourierInv_eq_fourier_neg]
      refine (Real.norm_fourier_le_integral_norm _ _).trans ?_
      simpa only using TauCeti.integral_norm_inv_pow_finrank_smul_comp_inv_smul_le (μ := volume)
        (fun ξ ↦ (η ξ : ℂ)) δ
    · simpa only [integral_complex_ofReal, hη1, Complex.ofReal_one] using
        hηc.tendsto_fourierInv_comp_inv_smul x
  simpa only [hmul, add_zero] using h₁.add h₂

/-- **A frequency cutoff converges in the joint norm.** Let `v` be integrable with `𝓕⁻ v ∈ Lᵖ`,
`1 ≤ p < ∞`, and let `k` be an integrable complex kernel with `∫ k = 1`, so that its Fourier
transform `𝓕 k` is continuous, bounded and equal to `1` at `0`. The products `𝓕 k (ε •) • v`
converge to `v` in `L¹`, and their inverse Fourier transforms converge to `𝓕⁻ v` in `Lᵖ`, as
`ε → 0⁺`. -/
theorem tendsto_eLpNorm_smul_sub_add_eLpNorm_fourierInv_smul_sub [Fact (1 ≤ p)] (hv : Integrable v)
    (hp : p ≠ ⊤) (hvp : MemLp (𝓕⁻ v) p) {k : V → ℂ} (hk : Integrable k) (hk1 : ∫ y, k y = 1) :
    Tendsto (fun ε : ℝ ↦ eLpNorm ((fun ξ ↦ 𝓕 k (ε • ξ) • v ξ) - v) 1 volume +
      eLpNorm (𝓕⁻ (fun ξ ↦ 𝓕 k (ε • ξ) • v ξ) - 𝓕⁻ v) p volume) (𝓝[>] 0) (𝓝 0) := by
  -- In `L¹` the multipliers `𝓕 k (ε •)` are bounded by `∫ ‖k‖` and tend to `𝓕 k 0 = ∫ k = 1`.
  have hlim (ξ : V) : Tendsto (fun ε : ℝ ↦ 𝓕 k (ε • ξ)) (𝓝[>] 0) (𝓝 1) := by
    have h : Tendsto (fun ε : ℝ ↦ 𝓕 k (ε • ξ)) (𝓝[>] 0) (𝓝 (𝓕 k ((0 : ℝ) • ξ))) :=
      ((hk.continuous_fourier.comp (continuous_id.smul continuous_const)).tendsto 0).mono_left
        nhdsWithin_le_nhds
    rwa [zero_smul, Real.fourier_apply_zero, hk1] at h
  have h₁ := TauCeti.tendsto_eLpNorm_smul_sub_of_ae_tendsto_one ENNReal.one_ne_top
    (memLp_one_iff_integrable.2 hv) (c := fun ε ξ ↦ 𝓕 k (ε • ξ))
    (Eventually.of_forall fun ε ↦
      (hk.continuous_fourier.comp (continuous_const_smul ε)).aestronglyMeasurable)
    (Eventually.of_forall fun ε ↦ ae_of_all _ fun ξ ↦ Real.norm_fourier_le_integral_norm k _)
    (ae_of_all _ hlim)
  -- In `Lᵖ` the cutoff is convolution with the dilations of `k`, an approximate identity.
  have h₂ := TauCeti.tendsto_eLpNorm_convolution_comp_inv_smul_sub (μ := volume) hp hk hvp
  rw [hk1, one_smul] at h₂
  have h₂' : Tendsto (fun ε : ℝ ↦ eLpNorm (𝓕⁻ (fun ξ ↦ 𝓕 k (ε • ξ) • v ξ) - 𝓕⁻ v) p volume)
      (𝓝[>] 0) (𝓝 0) := by
    refine h₂.congr' (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦ ?_)
    congr 1
    funext x
    rw [Pi.sub_apply, Pi.sub_apply, Real.convolution_fourierInv_eq (lsmul ℂ ℂ)
      (hk.inv_pow_finrank_smul_comp_inv_smul ε) hv x]
    simp only [lsmul_apply, TauCeti.fourier_inv_pow_finrank_smul_comp_inv_smul k hε]
  simpa only [add_zero] using h₁.add h₂'

/-- **Inverse Fourier transforms of test functions are jointly dense.** Let `v : V → E` be
integrable with `𝓕⁻ v ∈ Lᵖ`, `1 ≤ p < ∞`. For every `ε > 0` there is a smooth compactly supported
`ψ` with `‖v - ψ‖₁ + ‖𝓕⁻ v - 𝓕⁻ ψ‖_p < ε`. -/
theorem exists_contDiff_hasCompactSupport_eLpNorm_sub_add_eLpNorm_fourierInv_sub_lt
    [Fact (1 ≤ p)] (hv : Integrable v) (hp : p ≠ ⊤) (hvp : MemLp (𝓕⁻ v) p) {ε : ℝ≥0∞}
    (hε : ε ≠ 0) :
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
      (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le Fact.out).ne').2
      (((le_add_self.trans_lt hδε).trans_le (min_le_right _ _)).trans ENNReal.one_lt_top)
    simpa using hd.add hvp
  -- Then cut off the frequencies of `w` with the bump function `χ = 𝓕 (𝓕⁻ χ)`, whose inverse
  -- transform is a Schwartz function of integral `χ 0 = 1`.
  set χ : V → ℂ := fun ξ ↦ (φ ξ : ℂ)
  obtain ⟨ε', hε'ε, hε'⟩ := (((tendsto_eLpNorm_smul_sub_add_eLpNorm_fourierInv_smul_sub hwi hp hwp
    φ.integrable_fourierInv φ.integral_fourierInv).eventually (gt_mem_nhds hε₀)).and
      self_mem_nhdsWithin).exists
  rw [φ.fourier_fourierInv] at hε'ε
  rw [eLpNorm_sub_comm w, eLpNorm_sub_comm (𝓕⁻ w)] at hδε
  rw [eLpNorm_sub_comm _ w, eLpNorm_sub_comm _ (𝓕⁻ w)] at hε'ε
  refine ⟨fun ξ ↦ χ (ε' • ξ) • w ξ,
    (Complex.ofRealCLM.contDiff.comp (φ.contDiff.comp (contDiff_const_smul ε'))).smul hw,
    ((φ.hasCompactSupport.comp_smul (ne_of_gt hε')).comp_left Complex.ofReal_zero).smul_right
      (f' := w), ?_⟩
  calc _ ≤ _ := TauCeti.eLpNorm_sub_add_eLpNorm_sub_le le_rfl Fact.out v w _ (𝓕⁻ v) (𝓕⁻ w) _
    _ < ε₀ + ε₀ := ENNReal.add_lt_add hδε hε'ε
    _ ≤ ε / 2 + ε / 2 := add_le_add (min_le_left _ _) (min_le_left _ _)
    _ = ε := ENNReal.add_halves ε

/-- **Removing low frequencies converges in the joint norm.** Let `v` be integrable with
`𝓕⁻ v ∈ Lᵖ`, `1 < p < ∞`, on a nonzero space, and let `k` be an integrable complex kernel. The
products `𝓕 k (R •) • v` tend to zero in `L¹`, and their inverse Fourier transforms tend to zero
in `Lᵖ`, as `R → ∞`. -/
theorem tendsto_eLpNorm_smul_add_eLpNorm_fourierInv_smul_atTop [Nontrivial V] (hv : Integrable v)
    (hp : 1 < p) (hp_top : p ≠ ⊤) (hvp : MemLp (𝓕⁻ v) p) {k : V → ℂ} (hk : Integrable k) :
    Tendsto (fun R : ℝ ↦ eLpNorm (fun ξ ↦ 𝓕 k (R • ξ) • v ξ) 1 volume +
      eLpNorm (𝓕⁻ (fun ξ ↦ 𝓕 k (R • ξ) • v ξ)) p volume) atTop (𝓝 0) := by
  -- In `L¹` the multipliers `𝓕 k (R •)` are bounded by `∫ ‖k‖`, and by the Riemann–Lebesgue
  -- lemma they tend to zero at every `ξ ≠ 0`, hence almost everywhere.
  have hlim (ξ : V) (hξ : ξ ≠ 0) : Tendsto (fun R : ℝ ↦ 𝓕 k (R • ξ)) atTop (𝓝 0) := by
    have hRL : Tendsto (𝓕 k) (cocompact V) (𝓝 0) := by
      convert tendsto_integral_exp_inner_smul_cocompact k using 1
      exact funext (Real.fourier_eq k)
    refine hRL.comp ?_
    rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    simpa only [norm_smul, Real.norm_eq_abs] using
      tendsto_abs_atTop_atTop.atTop_mul_const (norm_pos_iff.2 hξ)
  have h₁ := TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (g := 0) ENNReal.one_ne_top
    (f := fun (R : ℝ) ξ ↦ 𝓕 k (R • ξ) • v ξ)
    (Eventually.of_forall fun R ↦
      (hk.continuous_fourier.comp (continuous_const_smul R)).aestronglyMeasurable.smul
        hv.aestronglyMeasurable)
    (memLp_one_iff_integrable.2 hv) (C := ⟨∫ y, ‖k y‖, integral_nonneg fun _ ↦ norm_nonneg _⟩)
    (Eventually.of_forall fun R ↦ ae_of_all _ fun ξ ↦ by
      rw [Pi.zero_apply, sub_zero, eNorm_smul]
      gcongr
      exact eNorm_le_coe.2 (Real.norm_fourier_le_integral_norm k _))
    ((volume.ae_ne 0).mono fun ξ hξ ↦ by simpa using (hlim ξ hξ).smul_const (v ξ))
  -- In `Lᵖ` the inverse transform is convolution of `𝓕⁻ v` with the broad dilations of `k`.
  have h₂ : Tendsto (fun R : ℝ ↦ eLpNorm (𝓕⁻ (fun ξ ↦ 𝓕 k (R • ξ) • v ξ)) p volume) atTop
      (𝓝 0) := by
    refine (hk.tendsto_eLpNorm_convolution_inv_pow_finrank_smul_comp_inv_smul_atTop hp hp_top
      hvp).congr' ((eventually_gt_atTop 0).mono fun R hR ↦ ?_)
    congr 1
    funext x
    rw [Real.convolution_fourierInv_eq (lsmul ℂ ℂ) (hk.inv_pow_finrank_smul_comp_inv_smul R) hv x]
    simp only [lsmul_apply, TauCeti.fourier_inv_pow_finrank_smul_comp_inv_smul k hR]
  simpa only [Pi.sub_def, Pi.zero_apply, sub_zero, add_zero] using h₁.add h₂

/-- **Test functions are jointly dense.** Let `v : V → E` be integrable with `𝓕⁻ v ∈ Lᵖ`,
`1 ≤ p < ∞`. For every `ε > 0` there is a smooth compactly supported `φ` with
`‖v - 𝓕 φ‖₁ + ‖𝓕⁻ v - φ‖_p < ε`. -/
theorem exists_contDiff_hasCompactSupport_eLpNorm_sub_fourier_add_eLpNorm_fourierInv_sub_lt
    [Fact (1 ≤ p)] (hv : Integrable v) (hp : p ≠ ⊤) (hvp : MemLp (𝓕⁻ v) p) {ε : ℝ≥0∞}
    (hε : ε ≠ 0) :
    ∃ φ : V → E, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      eLpNorm (v - 𝓕 φ) 1 volume + eLpNorm (𝓕⁻ v - φ) p volume < ε := by
  obtain ⟨ψ, hψd, hψc, hψε⟩ :=
    hv.exists_contDiff_hasCompactSupport_eLpNorm_sub_add_eLpNorm_fourierInv_sub_lt hp hvp
      (ENNReal.half_pos hε).ne'
  -- `ψ` is a Schwartz function, and so is its inverse transform `g₀`, whose transform is `ψ`.
  set s : 𝓢(V, E) := hψc.toSchwartzMap hψd
  have hs : ⇑s = ψ := funext (hψc.toSchwartzMap_toFun hψd)
  set g₀ : 𝓢(V, E) := 𝓕⁻ s
  have hg₀ : ⇑(𝓕 g₀ : 𝓢(V, E)) = ψ := by rw [FourierInvPair.fourier_fourierInv_eq s, hs]
  -- The joint distance to `g₀` is continuous on the Schwartz space.
  have hLp (q : ℝ≥0∞) [Fact (1 ≤ q)] (a : 𝓢(V, E)) :
      ‖SchwartzMap.toLpCLM ℂ E q volume a‖ₑ = eLpNorm a q volume :=
    by rw [SchwartzMap.toLpCLM_apply,
      SchwartzMap.toLp_of_ne_zero _ (zero_lt_one.trans_le Fact.out).ne', Lp.eNorm_toLp]
  set F : 𝓢(V, E) → ℝ≥0∞ := fun g ↦
    eLpNorm ⇑((𝓕 g : 𝓢(V, E)) - 𝓕 g₀) 1 volume + eLpNorm ⇑(g - g₀) p volume
  have hF : Continuous F := by
    simp only [F, ← hLp]
    exact ((SchwartzMap.toLpCLM ℂ E 1 volume).continuous.comp
      ((ContinuousFourier.continuous_fourier (E := 𝓢(V, E))).sub continuous_const)).eNorm.add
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
  calc _ ≤ _ := TauCeti.eLpNorm_sub_add_eLpNorm_sub_le le_rfl Fact.out v ψ _ (𝓕⁻ v) (𝓕⁻ ψ) _
    _ = (eLpNorm (v - ψ) 1 volume + eLpNorm (𝓕⁻ v - 𝓕⁻ ψ) p volume) + F g := by rw [hFg]
    _ < ε / 2 + ε / 2 := ENNReal.add_lt_add hψε hgF
    _ = ε := ENNReal.add_halves ε

/-- **Inverse Fourier transforms of test functions vanishing near zero are jointly dense.** Let
`v : V → E` be integrable with `𝓕⁻ v ∈ Lᵖ`, `1 < p < ∞`, on a nonzero space. For every `ε > 0`
there is a smooth compactly supported `ψ` vanishing on a neighbourhood of `0` with
`‖v - ψ‖₁ + ‖𝓕⁻ v - 𝓕⁻ ψ‖_p < ε`. -/
theorem
    exists_contDiff_hasCompactSupport_zero_notMem_tsupport_eLpNorm_sub_add_eLpNorm_fourierInv_sub_lt
    [Nontrivial V] (hv : Integrable v) (hp : 1 < p) (hp_top : p ≠ ⊤) (hvp : MemLp (𝓕⁻ v) p)
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ ψ : V → E, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ 0 ∉ tsupport ψ ∧
      eLpNorm (v - ψ) 1 volume + eLpNorm (𝓕⁻ v - 𝓕⁻ ψ) p volume < ε := by
  have : Fact (1 ≤ p) := ⟨hp.le⟩
  -- First approximate `v` by a smooth compactly supported datum `ψ₀`, a Schwartz function.
  obtain ⟨ψ₀, hψd, hψc, hψε⟩ :=
    hv.exists_contDiff_hasCompactSupport_eLpNorm_sub_add_eLpNorm_fourierInv_sub_lt hp_top hvp
      (ENNReal.half_pos hε).ne'
  have hψi : Integrable ψ₀ := hψd.continuous.integrable_of_hasCompactSupport hψc
  have hψp : MemLp (𝓕⁻ ψ₀) p := by
    rw [← funext (hψc.toSchwartzMap_toFun hψd), ← SchwartzMap.fourierInv_coe]
    exact (𝓕⁻ (hψc.toSchwartzMap hψd) : 𝓢(V, E)).memLp p (zero_lt_one.trans_le Fact.out).ne'
      volume
  -- Then remove its frequencies near zero with the bump function `χ = 𝓕 (𝓕⁻ χ)`, which equals
  -- one on the unit ball.
  let φ : ContDiffBump (0 : V) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨R, hRε, hR⟩ := (((tendsto_eLpNorm_smul_add_eLpNorm_fourierInv_smul_atTop hψi hp hp_top
    hψp φ.integrable_fourierInv).eventually (gt_mem_nhds (ENNReal.half_pos hε))).and
      (eventually_gt_atTop 0)).exists
  rw [φ.fourier_fourierInv] at hRε
  set w : V → E := fun ξ ↦ (φ (R • ξ) : ℂ) • ψ₀ ξ
  have hwd : ContDiff ℝ ∞ w :=
    (Complex.ofRealCLM.contDiff.comp (φ.contDiff.comp (contDiff_const_smul R))).smul hψd
  have hwc : HasCompactSupport w := hψc.smul_left
  refine ⟨ψ₀ - w, hψd.sub hwd, hψc.sub hwc, ?_, ?_⟩
  · -- `w = ψ₀` on the ball of radius `R⁻¹`, where `φ (R •) = 1`.
    rw [notMem_tsupport_iff_eventuallyEq]
    filter_upwards [Metric.ball_mem_nhds (0 : V) (inv_pos.2 hR)] with ξ hξ
    have hφ : φ (R • ξ) = 1 := φ.one_of_mem_closedBall <| by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hR.le]
      have := mem_ball_zero_iff.1 hξ
      calc R * ‖ξ‖ ≤ R * R⁻¹ := by gcongr
        _ = φ.rIn := by simp [φ, hR.ne']
    simp [w, hφ]
  · rw [hψi.fourierInv_sub (hwd.continuous.integrable_of_hasCompactSupport hwc)]
    calc _ ≤ _ := TauCeti.eLpNorm_sub_add_eLpNorm_sub_le le_rfl hp.le v ψ₀ (ψ₀ - w) (𝓕⁻ v)
          (𝓕⁻ ψ₀) (𝓕⁻ ψ₀ - 𝓕⁻ w)
      _ = (eLpNorm (v - ψ₀) 1 volume + eLpNorm (𝓕⁻ v - 𝓕⁻ ψ₀) p volume) +
          (eLpNorm w 1 volume + eLpNorm (𝓕⁻ w) p volume) := by simp only [sub_sub_cancel]
      _ < ε / 2 + ε / 2 := ENNReal.add_lt_add hψε hRε
      _ = ε := ENNReal.add_halves ε

/-- An integrable `Lᵖ` function can be approximated simultaneously in `L¹` and `Lᵖ` by inverse
Fourier transforms of integrable data whose inverse transforms are themselves integrable.
This provides Fourier-core tests for integral duality arguments. -/
theorem exists_integrable_fourierInv_approximation [Fact (1 ≤ p)] {f : V → E}
    (hf : Integrable f) (hfp : MemLp f p) (hp : p ≠ (∞ : ℝ≥0∞)) :
    ∃ v : ℕ → V → E,
      (∀ n, Integrable (v n) ∧ Integrable (𝓕⁻ (v n)) ∧ MemLp (𝓕⁻ (v n)) p) ∧
      Tendsto (fun n ↦ eLpNorm (𝓕⁻ (v n) - f) 1) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ eLpNorm (𝓕⁻ (v n) - f) p) atTop (𝓝 0) := by
  let φ : ContDiffBump (0 : V) := ⟨1, 2, by norm_num, by norm_num⟩
  let k : V → ℂ := 𝓕⁻ (fun ξ ↦ (φ ξ : ℂ))
  have hk : Integrable k := φ.integrable_fourierInv
  have hk1 : ∫ x, k x = 1 := φ.integral_fourierInv
  let δ (n : ℕ) : ℝ := (n + 1 : ℝ)⁻¹
  have hδ (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  have hδlim : Tendsto δ atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall hδ⟩
    exact tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  let ψ (n : ℕ) : V → ℂ := fun ξ ↦ (φ (δ n • ξ) : ℂ)
  have hψ (n : ℕ) : Integrable (ψ n) := by
    simpa only [ContDiffBump.lowPassSchwartz_apply, inv_one, one_smul] using
      ((φ.lowPassSchwartz one_ne_zero).integrable.comp_smul (hδ n).ne')
  let v (n : ℕ) : V → E := fun ξ ↦ ψ n ξ • 𝓕 f ξ
  have hv (n : ℕ) : Integrable (v n) :=
    (lsmul ℂ ℂ).integrable_of_bilin_of_bdd_right (∫ x, ‖f x‖)
      (hψ n) hf.continuous_fourier.aestronglyMeasurable
      (.of_forall fun ξ ↦ Real.norm_fourier_le_integral_norm f ξ)
  let K (n : ℕ) : V → ℂ := fun x ↦ (δ n ^ finrank ℝ V)⁻¹ • k ((δ n)⁻¹ • x)
  have hK (n : ℕ) : Integrable (K n) := hk.inv_pow_finrank_smul_comp_inv_smul (δ n)
  have hψK (n : ℕ) : 𝓕⁻ (ψ n) = K n := by
    ext x
    simpa only [K, k, ψ, abs_of_pos (pow_pos (hδ n) _)] using
      TauCeti.fourierInv_comp_smul (fun ξ : V ↦ (φ ξ : ℂ)) (δ n) x
  have heq (n : ℕ) : 𝓕⁻ (v n) = K n ⋆[lsmul ℂ ℂ] f := by
    rw [← hψK, ← convolution_flip]
    exact (funext fun x ↦ Real.convolution_fourierInv_eq (lsmul ℂ ℂ).flip hf (hψ n) x).symm
  refine ⟨v, fun n ↦ ⟨hv n, ?_, ?_⟩, ?_, ?_⟩
  · rw [heq]
    exact (hK n).integrable_convolution (lsmul ℂ ℂ) hf
  · rw [heq]
    exact (hK n).memLp_convolution (lsmul ℂ ℂ) hfp Fact.out
  · simpa only [heq, hk1, one_smul, K, Function.comp_def] using
      (TauCeti.tendsto_eLpNorm_convolution_comp_inv_smul_sub ENNReal.one_ne_top hk
        (memLp_one_iff_integrable.mpr hf)).comp hδlim
  · simpa only [heq, hk1, one_smul, K, Function.comp_def] using
      (TauCeti.tendsto_eLpNorm_convolution_comp_inv_smul_sub hp hk hfp).comp hδlim

/-- Schwartz data approximate integrable frequency data jointly in `L¹` and in the `Lᵖ` norm
of their inverse Fourier transforms. -/
theorem exists_schwartzMap_tendsto_eLpNorm_sub_and_fourierInv_sub [Fact (1 ≤ p)]
    (hv : Integrable v) (hp : p ≠ (∞ : ℝ≥0∞)) (hvp : MemLp (𝓕⁻ v) p volume) :
    ∃ s : ℕ → 𝓢(V, E),
      Tendsto (fun n ↦ eLpNorm ((s n : V → E) - v) 1 volume) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ eLpNorm (𝓕⁻ (s n : V → E) - 𝓕⁻ v) p volume) atTop (𝓝 0) := by
  have happrox (n : ℕ) : ∃ s : 𝓢(V, E),
      eLpNorm (v - (s : V → E)) 1 volume +
        eLpNorm (𝓕⁻ v - 𝓕⁻ (s : V → E)) p volume < (n + 1 : ℝ≥0∞)⁻¹ := by
    obtain ⟨ψ, hd, hc, hψ⟩ :=
      hv.exists_contDiff_hasCompactSupport_eLpNorm_sub_add_eLpNorm_fourierInv_sub_lt hp hvp
        (ε := (n + 1 : ℝ≥0∞)⁻¹) (by simp)
    refine ⟨hc.toSchwartzMap hd, ?_⟩
    rw [funext (hc.toSchwartzMap_toFun hd)]
    exact hψ
  choose s hs using happrox
  have hlim : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ≥0∞)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
  have hfirst (n : ℕ) : eLpNorm ((s n : V → E) - v) 1 volume ≤ (n + 1 : ℝ≥0∞)⁻¹ := by
    rw [eLpNorm_sub_comm]
    calc eLpNorm (v - (s n : V → E)) 1 volume
        ≤ eLpNorm (v - (s n : V → E)) 1 volume +
          eLpNorm (𝓕⁻ v - 𝓕⁻ (s n : V → E)) p volume := le_self_add
      _ ≤ (n + 1 : ℝ≥0∞)⁻¹ := (hs n).le
  have hsecond (n : ℕ) : eLpNorm (𝓕⁻ (s n : V → E) - 𝓕⁻ v) p volume ≤
      (n + 1 : ℝ≥0∞)⁻¹ := by
    rw [eLpNorm_sub_comm]
    calc eLpNorm (𝓕⁻ v - 𝓕⁻ (s n : V → E)) p volume
        ≤ eLpNorm (v - (s n : V → E)) 1 volume +
          eLpNorm (𝓕⁻ v - 𝓕⁻ (s n : V → E)) p volume := le_add_self
      _ ≤ (n + 1 : ℝ≥0∞)⁻¹ := (hs n).le
  exact ⟨s, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (.of_forall fun _ ↦ zero_le) (.of_forall hfirst),
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (.of_forall fun _ ↦ zero_le) (.of_forall hsecond)⟩

end MeasureTheory.Integrable
