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
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.Inversion
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.Convolution
import TauCeti.Analysis.Fourier.Mollifier
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity
import TauCeti.MeasureTheory.Function.Lp.Convolution
import TauCeti.MeasureTheory.Function.Lp.Dilation
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-!
# Joint density in `Lᵖ ∩ 𝓕⁻¹(L¹)`

Let `V` be a finite-dimensional real inner product space and `X` a complex Banach space. A
function `f ∈ Lᵖ(V; X)` lies in the inverse Fourier image of `L¹` if `f = 𝓕⁻ g` almost everywhere
for an integrable `g`, its *Fourier datum*, which is unique by injectivity of the inverse Fourier
transform on `L¹`. On this space the natural norm is `‖f‖_p + ‖g‖₁`, and this file proves that
smooth compactly supported functions are dense for it, on either side of the Fourier transform:
for `1 ≤ p < ∞` and every `ε > 0`,

* there is an integrable `v` such that `𝓕⁻ v` is smooth and compactly supported, with
  `‖f - 𝓕⁻ v‖_p ≤ ε` and `‖g - v‖₁ ≤ ε`
  (`MeasureTheory.MemLp.exists_fourierInv_contDiff_hasCompactSupport_eLpNorm_sub_le`);
* there is a smooth compactly supported `w` with `‖f - 𝓕⁻ w‖_p ≤ ε` and `‖g - w‖₁ ≤ ε`
  (`MeasureTheory.MemLp.exists_contDiff_hasCompactSupport_eLpNorm_fourierInv_sub_le`);
* if `1 < p` and `V` is nontrivial, `w` can moreover be taken to vanish near the origin
  (`MemLp.exists_contDiff_hasCompactSupport_zero_notMem_tsupport_eLpNorm_fourierInv_sub_le`).
  This fails for `p = 1`: then `∫ 𝓕⁻ w = w 0 = 0`, and the integral is continuous for the `L¹`
  norm, so such `𝓕⁻ w` cannot approximate a function with nonzero integral.

The first two are built from two moves, each of which acts on one side of the transform as a
convolution and on the other as a multiplication:

* convolution with a normalized smooth bump `φ` on one side is multiplication by its Fourier
  transform on the other side. That transform is bounded by one and tends to one pointwise as the
  bump shrinks (`ContDiffBump.norm_fourier_normed_le`, `ContDiffBump.tendsto_fourier_normed`);
* multiplication by a dilated cutoff `χ (s • ·)`, with `χ` smooth, compactly supported and
  `χ 0 = 1`, on one side is convolution with the dilations `s⁻ᵈ k (s⁻¹ • ·)` of the integrable
  kernel `k = 𝓕 χ` or `k = 𝓕⁻ χ`, of integral `χ 0 = 1`, on the other.

The convolutions converge in `Lᵖ` or `L¹` as approximate identities
(`TauCeti.tendsto_eLpNorm_normed_convolution_sub`,
`TauCeti.tendsto_eLpNorm_convolution_comp_inv_smul_sub`), and the multiplications converge by
dominated convergence (`TauCeti.tendsto_eLpNorm_smul_sub_of_tendsto_one`). For the third result,
multiplying a smooth compactly supported datum by `1 - χ (t • ·)` with `t → ∞` removes a shrinking
neighbourhood of the zero frequency. In space this subtracts the convolution with the broad kernel
`𝓕⁻ (χ (t • ·))`, whose `Lᵖ` norm is `t ^ (d / p - d) ‖𝓕⁻ χ‖_p` in dimension `d`, so by Young's
inequality the spatial error tends to zero exactly when `p > 1`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces, Volume I:
  Martingales and Littlewood–Paley Theory*, Section 2.4.
-/

public section

open MeasureTheory ContinuousLinearMap Filter Module
open scoped NNReal Topology Convolution FourierTransform ContDiff

namespace TauCeti

/-- **Dominated convergence for bounded multipliers.** If the multipliers `m i` are bounded by one
and tend to one almost everywhere, then `m i • f → f` in `Lᵠ` for every `f ∈ Lᵠ` with `q < ∞`. -/
theorem tendsto_eLpNorm_smul_sub_of_tendsto_one {α ι 𝕜 X : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] {l : Filter ι}
    [l.IsCountablyGenerated] {q : ENNReal} (hq : q ≠ ⊤) {m : ι → α → 𝕜}
    (hm : ∀ i, AEStronglyMeasurable (m i) μ) (hm₁ : ∀ i x, ‖m i x‖ ≤ 1)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun i ↦ m i x) l (𝓝 1)) {f : α → X} (hf : MemLp f q μ) :
    Tendsto (fun i ↦ eLpNorm (m i • f - f) q μ) l (𝓝 0) := by
  refine tendsto_eLpNorm_sub_of_ae_tendsto hq
    (Eventually.of_forall fun i ↦ (hm i).smul hf.aestronglyMeasurable) hf (C := 2)
    (Eventually.of_forall fun i ↦ ae_of_all _ fun x ↦ ?_)
    (hlim.mono fun x hx ↦ by simpa using hx.smul_const (f x))
  have hm' : ‖m i x‖ₑ ≤ 1 := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_one.2 (hm₁ i x)
  calc ‖(m i • f) x - f x‖ₑ ≤ ‖m i x • f x‖ₑ + ‖f x‖ₑ := eNorm_sub_le
    _ ≤ ‖f x‖ₑ + ‖f x‖ₑ := by
        gcongr
        rw [eNorm_smul]
        exact mul_le_of_le_one_left' hm'
    _ = (2 : ℝ≥0) * ‖f x‖ₑ := by rw [ENNReal.coe_ofNat, two_mul]

section Dilation

variable {E 𝕜 Y : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] [RCLike 𝕜]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedSpace 𝕜 Y] [IsScalarTower ℝ 𝕜 Y]
  [CompleteSpace Y] {p : ENNReal} [Fact (1 ≤ p)]

/-- **Dilations of an integrable kernel form an approximate identity**, read on functions: for an
integrable real or complex kernel `k`, `1 ≤ p < ∞` and `f ∈ Lᵖ`, the convolutions of `f` with the
dilations `k_ε(y) = ε⁻ᵈ k(ε⁻¹ • y)` converge to `(∫ k) • f` in `Lᵖ` as `ε → 0⁺`. This is
`TauCeti.tendsto_addConvolutionL_comp_inv_smul` for the representatives of the `Lᵖ` classes. -/
theorem tendsto_eLpNorm_convolution_comp_inv_smul_sub (hp : p ≠ ⊤) {k : E → 𝕜}
    (hk : Integrable k μ) {f : E → Y} (hf : MemLp f p μ) :
    Tendsto (fun ε : ℝ ↦ eLpNorm ((fun y ↦ (ε ^ finrank ℝ E)⁻¹ • k (ε⁻¹ • y)) ⋆[lsmul 𝕜 𝕜, μ] f -
        (∫ y, k y ∂μ) • f) p μ) (𝓝[>] 0) (𝓝 0) := by
  refine ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1
    (tendsto_addConvolutionL_comp_inv_smul hp hk (hf.toLp f))).congr fun ε ↦ eLpNorm_congr_ae ?_
  filter_upwards [Lp.coeFn_addConvolutionL_toL1_toLp (hk.inv_pow_finrank_smul_comp_inv_smul ε) hf,
    Lp.coeFn_smul (∫ y, k y ∂μ) (hf.toLp f), hf.coeFn_toLp] with x h₁ h₂ h₃
  simp only [Pi.sub_apply, Pi.smul_apply, h₁, h₂, h₃]

end Dilation

end TauCeti

namespace MeasureTheory.MemLp

open TauCeti

variable {V X : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup X]
  [NormedSpace ℂ X]

/-- Normalized bumps of radii `1 / (2 (n + 1)) < 1 / (n + 1)`, shrinking to the origin. -/
private noncomputable def shrinkingBump (n : ℕ) : ContDiffBump (0 : V) :=
  ⟨1 / (2 * (n + 1)), 1 / (n + 1), by positivity,
    one_div_lt_one_div_of_lt (by positivity) (by linarith)⟩

variable [FiniteDimensional ℝ V]

/-- A smooth compactly supported cutoff with values in `[0, 1]`, equal to one near the origin and
to zero outside the ball of radius two. -/
private theorem exists_cutoff : ∃ χ : V → ℂ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
    χ =ᶠ[𝓝 0] 1 ∧ (∀ x, ‖χ x‖ ≤ 1) ∧ (∀ x, ‖1 - χ x‖ ≤ 1) ∧ ∀ x, 2 ≤ ‖x‖ → χ x = 0 := by
  let b : ContDiffBump (0 : V) := ⟨1, 2, one_pos, one_lt_two⟩
  refine ⟨fun x ↦ (b x : ℂ), Complex.ofRealCLM.contDiff.comp b.contDiff,
    b.hasCompactSupport.comp_left Complex.ofReal_zero, ?_, fun x ↦ ?_, fun x ↦ ?_, fun x hx ↦ ?_⟩
  · filter_upwards [b.eventuallyEq_one] with x hx
    simp [hx]
  · rw [Complex.norm_real, Real.norm_of_nonneg b.nonneg]
    exact b.le_one
  · rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.2 b.le_one)]
    linarith [b.nonneg (x := x)]
  · simp [b.zero_of_le_dist (x := x) (by simpa using hx)]

variable [MeasurableSpace V] [BorelSpace V]

omit [NormedSpace ℂ X] in
/-- A function within finite `Lᵠ` distance of an `Lᵠ` function is in `Lᵠ`. -/
private theorem of_eLpNorm_sub_lt_top {q : ENNReal} {f f' : V → X} (hf : MemLp f q volume)
    (h : eLpNorm (f' - f) q volume < ⊤) : MemLp f' q volume := by
  simpa using (memLp_iff.2 h).add hf

omit [NormedSpace ℂ X] in
/-- The two-step triangle inequality used to chain the approximation steps. -/
private theorem eLpNorm_sub_le_of_le_half {q : ENNReal} (hq : 1 ≤ q) {a b c : V → X}
    {ε : ENNReal} (h₁ : eLpNorm (b - a) q volume ≤ ε / 2)
    (h₂ : eLpNorm (c - b) q volume ≤ ε / 2) : eLpNorm (a - c) q volume ≤ ε :=
  calc eLpNorm (a - c) q volume = eLpNorm ((a - b) + (b - c)) q volume := by
        rw [sub_add_sub_cancel]
    _ ≤ eLpNorm (a - b) q volume + eLpNorm (b - c) q volume := eLpNorm_add_le hq
    _ = eLpNorm (b - a) q volume + eLpNorm (c - b) q volume := by
        rw [eLpNorm_sub_comm a b, eLpNorm_sub_comm b c]
    _ ≤ ε / 2 + ε / 2 := add_le_add h₁ h₂
    _ = ε := ENNReal.add_halves ε

/-- A smooth compactly supported function and its two Fourier transforms are integrable, and its
inverse Fourier transform lies in every `Lᵖ`. -/
private theorem integrable_fourier_of_contDiff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {χ : V → E} (hχd : ContDiff ℝ ∞ χ)
    (hχs : HasCompactSupport χ) :
    Integrable (𝓕 χ) ∧ Integrable (𝓕⁻ χ) ∧ ∀ q, MemLp (𝓕⁻ χ) q volume := by
  set χS := hχs.toSchwartzMap hχd
  have hcoe : (χS : V → E) = χ := by
    ext x
    simp [χS]
  have hinv : ((𝓕⁻ χS : SchwartzMap V E) : V → E) = 𝓕⁻ χ := by
    rw [SchwartzMap.fourierInv_coe, hcoe]
  exact ⟨by simpa [SchwartzMap.fourier_coe, hcoe] using (𝓕 χS).integrable,
    hinv ▸ (𝓕⁻ χS).integrable, fun q ↦ hinv ▸ (𝓕⁻ χS).memLp q⟩

variable [CompleteSpace X] {p : ENNReal}

omit [CompleteSpace X] in
/-- Convolution with a real kernel is convolution with the same kernel viewed as complex valued. -/
private theorem real_convolution_eq (k : V → ℝ) (f : V → X) :
    k ⋆[lsmul ℝ ℝ] f = (fun x ↦ (k x : ℂ)) ⋆[lsmul ℂ ℂ] f := by
  ext x
  simp only [convolution_lsmul, Complex.coe_smul]

/-- For a smooth compactly supported `χ`, convolution with `𝓕 χ` in frequency is multiplication by
`χ` in space. -/
private theorem fourierInv_fourier_convolution_eq {χ : V → ℂ} (hχd : ContDiff ℝ ∞ χ)
    (hχs : HasCompactSupport χ) {h : V → X} (hh : Integrable h) :
    𝓕⁻ (𝓕 χ ⋆[lsmul ℂ ℂ] h) = χ • 𝓕⁻ h := by
  have hK := (integrable_fourier_of_contDiff hχd hχs).1
  ext x
  rw [Pi.smul_apply', Real.fourierInv_eq_fourier_neg, Real.fourier_smul_convolution_eq hK hh,
    ← Real.fourierInv_eq_fourier_neg, ← Real.fourierInv_eq_fourier_neg,
    hχd.continuous.fourierInv_fourier_eq (hχd.continuous.integrable_of_hasCompactSupport hχs) hK]

/-- For a smooth compactly supported `χ`, multiplication by `χ` in frequency is convolution with
`𝓕⁻ χ` in space. -/
private theorem fourierInv_smul_eq_convolution {χ : V → ℂ} (hχd : ContDiff ℝ ∞ χ)
    (hχs : HasCompactSupport χ) {h : V → X} (hh : Integrable h) :
    𝓕⁻ (χ • h) = 𝓕⁻ χ ⋆[lsmul ℂ ℂ] 𝓕⁻ h := by
  obtain ⟨hK, hK', -⟩ := integrable_fourier_of_contDiff hχd hχs
  ext x
  rw [Real.convolution_fourierInv_eq _ hK' hh x, hχd.continuous.fourier_fourierInv_eq
    (hχd.continuous.integrable_of_hasCompactSupport hχs) hK]
  -- Both data are `ξ ↦ χ ξ • h ξ`, as `lsmul ℂ ℂ c v = c • v`.
  congr 1

/-- **Mollification in space.** Convolving `𝓕⁻ g` with a small normalized bump `φ` gives a smooth
function which is again an inverse Fourier transform, of `𝓕 φ • g`, and is close to `𝓕⁻ g` in
`Lᵖ`, while its datum is close to `g` in `L¹`. -/
private theorem exists_fourierInv_contDiff_step [Fact (1 ≤ p)] (hp : p ≠ ⊤) {g : V → X}
    (hg : Integrable g) (hF : MemLp (𝓕⁻ g) p volume) {δ : ENNReal} (hδ : δ ≠ 0) :
    ∃ g' : V → X, Integrable g' ∧ ContDiff ℝ ∞ (𝓕⁻ g') ∧
      eLpNorm (𝓕⁻ g' - 𝓕⁻ g) p volume < δ ∧ eLpNorm (g' - g) 1 volume < δ := by
  set φ : ℕ → ContDiffBump (0 : V) := shrinkingBump
  set ψ : ℕ → V → ℂ := fun n x ↦ ((φ n).normed volume x : ℂ)
  have hφ : Tendsto (fun n ↦ (φ n).rOut) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hψ (n : ℕ) : Integrable (ψ n) := (φ n).integrable_normed.ofReal
  -- Convolution with `φ n` in space is multiplication by `𝓕 (ψ n)` in frequency.
  have hid (n : ℕ) :
      (φ n).normed volume ⋆[lsmul ℝ ℝ] 𝓕⁻ g = 𝓕⁻ ((fun ξ ↦ 𝓕 (ψ n) ξ) • g) := by
    ext x
    rw [real_convolution_eq, Real.convolution_fourierInv_eq _ (hψ n) hg x]
    -- Both data are `ξ ↦ 𝓕 (ψ n) ξ • g ξ`, as `lsmul ℂ ℂ c v = c • v`.
    congr 1
  have h₁ := tendsto_eLpNorm_normed_convolution_sub hp hφ hF
  have h₂ := tendsto_eLpNorm_smul_sub_of_tendsto_one ENNReal.one_ne_top
    (m := fun n ξ ↦ 𝓕 (ψ n) ξ) (fun n ↦ (hψ n).continuous_fourier.aestronglyMeasurable)
    (fun n ↦ (φ n).norm_fourier_normed_le) (ae_of_all _ (ContDiffBump.tendsto_fourier_normed hφ))
    (memLp_one_iff_integrable.2 hg)
  obtain ⟨n, hn₁, hn₂⟩ := ((h₁.eventually (gt_mem_nhds hδ.bot_lt)).and
    (h₂.eventually (gt_mem_nhds hδ.bot_lt))).exists
  rw [hid] at hn₁
  refine ⟨(fun ξ ↦ 𝓕 (ψ n) ξ) • g, memLp_one_iff_integrable.1 <|
    (memLp_one_iff_integrable.2 hg).of_eLpNorm_sub_lt_top (hn₂.trans_le le_top), ?_, hn₁, hn₂⟩
  rw [← hid]
  exact (φ n).hasCompactSupport_normed.contDiff_convolution_left _ (φ n).contDiff_normed
    hg.continuous_fourierInv.locallyIntegrable

/-- **Mollification in frequency.** Convolving `g` with a small normalized bump `φ` gives a smooth
datum whose inverse Fourier transform is `𝓕⁻ φ • 𝓕⁻ g`, close to `𝓕⁻ g` in `Lᵖ`, while the
datum is close to `g` in `L¹`. -/
private theorem exists_contDiff_step (hp : p ≠ ⊤) {g : V → X} (hg : Integrable g)
    (hF : MemLp (𝓕⁻ g) p volume) {δ : ENNReal} (hδ : δ ≠ 0) :
    ∃ g' : V → X, Integrable g' ∧ ContDiff ℝ ∞ g' ∧
      eLpNorm (𝓕⁻ g' - 𝓕⁻ g) p volume < δ ∧ eLpNorm (g' - g) 1 volume < δ := by
  set φ : ℕ → ContDiffBump (0 : V) := shrinkingBump
  set ψ : ℕ → V → ℂ := fun n x ↦ ((φ n).normed volume x : ℂ)
  have hφ : Tendsto (fun n ↦ (φ n).rOut) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hψ (n : ℕ) : Integrable (ψ n) := (φ n).integrable_normed.ofReal
  -- Convolution with `φ n` in frequency is multiplication by `𝓕⁻ (ψ n)` in space.
  have hid (n : ℕ) :
      𝓕⁻ ((φ n).normed volume ⋆[lsmul ℝ ℝ] g) = (fun x ↦ 𝓕 (ψ n) (-x)) • 𝓕⁻ g := by
    ext x
    rw [Real.fourierInv_eq_fourier_neg, Real.fourier_convolution_eq (φ n).integrable_normed hg,
      Pi.smul_apply', Real.fourierInv_eq_fourier_neg]
  have h₁ := tendsto_eLpNorm_smul_sub_of_tendsto_one hp (m := fun n x ↦ 𝓕 (ψ n) (-x))
    (fun n ↦ ((hψ n).continuous_fourier.comp continuous_neg).aestronglyMeasurable)
    (fun n x ↦ (φ n).norm_fourier_normed_le (-x))
    (ae_of_all _ fun x ↦ ContDiffBump.tendsto_fourier_normed hφ (-x)) hF
  have h₂ := tendsto_eLpNorm_normed_convolution_sub ENNReal.one_ne_top hφ
    (memLp_one_iff_integrable.2 hg)
  obtain ⟨n, hn₁, hn₂⟩ := ((h₁.eventually (gt_mem_nhds hδ.bot_lt)).and
    (h₂.eventually (gt_mem_nhds hδ.bot_lt))).exists
  rw [← hid] at hn₁
  exact ⟨_, (φ n).integrable_normed.integrable_convolution _ hg,
    (φ n).hasCompactSupport_normed.contDiff_convolution_left _ (φ n).contDiff_normed
      hg.locallyIntegrable, hn₁, hn₂⟩

/-- **Cutoff in space.** Multiplying `𝓕⁻ g` by a dilated cutoff `χ (s • ·)` gives a compactly
supported function which is again an inverse Fourier transform, of the convolution of `g` with
`𝓕 (χ (s • ·))`, and is close to `𝓕⁻ g` in `Lᵖ` for small `s`, while its datum is close to `g` in
`L¹`. Smoothness of `𝓕⁻ g` is preserved. -/
private theorem exists_fourierInv_hasCompactSupport_step (hp : p ≠ ⊤) {g : V → X}
    (hg : Integrable g) (hF : MemLp (𝓕⁻ g) p volume) {δ : ENNReal} (hδ : δ ≠ 0) :
    ∃ g' : V → X, Integrable g' ∧ HasCompactSupport (𝓕⁻ g') ∧
      (ContDiff ℝ ∞ (𝓕⁻ g) → ContDiff ℝ ∞ (𝓕⁻ g')) ∧
      eLpNorm (𝓕⁻ g' - 𝓕⁻ g) p volume < δ ∧ eLpNorm (g' - g) 1 volume < δ := by
  obtain ⟨χ, hχd, hχs, hχ0, hχ1, -, -⟩ := exists_cutoff (V := V)
  have hχc : Continuous χ := hχd.continuous
  have hK : Integrable (𝓕 χ) := (integrable_fourier_of_contDiff hχd hχs).1
  have hK₁ : ∫ y, 𝓕 χ y = 1 := by
    rw [← Real.fourierInv_apply_zero, hχc.fourierInv_fourier_eq
      (hχc.integrable_of_hasCompactSupport hχs) hK, hχ0.eq_of_nhds, Pi.one_apply]
  have hχsd (s : ℝ) : ContDiff ℝ ∞ fun x ↦ χ (s • x) := hχd.comp (contDiff_const_smul s)
  have h₁ := tendsto_eLpNorm_smul_sub_of_tendsto_one hp (l := 𝓝[>] (0 : ℝ))
    (m := fun s x ↦ χ (s • x)) (fun s ↦ (hχsd s).continuous.aestronglyMeasurable)
    (fun s x ↦ hχ1 _) (ae_of_all _ fun x ↦
      ((hχc.comp (continuous_id.smul continuous_const)).tendsto' 0 1
        (by simp [hχ0.eq_of_nhds])).mono_left nhdsWithin_le_nhds) hF
  -- The convolution kernels `𝓕 (χ (s • ·))` are the dilations of `𝓕 χ`.
  have h₂ : Tendsto (fun s : ℝ ↦ eLpNorm (𝓕 (fun x ↦ χ (s • x)) ⋆[lsmul ℂ ℂ] g - g) 1 volume)
      (𝓝[>] 0) (𝓝 0) := by
    refine (tendsto_eLpNorm_convolution_comp_inv_smul_sub ENNReal.one_ne_top hK
      (memLp_one_iff_integrable.2 hg)).congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with s (hs : 0 < s)
    have hdil : 𝓕 (fun x ↦ χ (s • x)) = fun y ↦ (s ^ finrank ℝ V)⁻¹ • 𝓕 χ (s⁻¹ • y) := by
      ext y
      rw [fourier_comp_smul, abs_of_pos (pow_pos hs _)]
    rw [hdil, hK₁, one_smul]
  obtain ⟨s, hs₁, hs₂, hs : 0 < s⟩ := ((h₁.eventually (gt_mem_nhds hδ.bot_lt)).and
    ((h₂.eventually (gt_mem_nhds hδ.bot_lt)).and eventually_mem_nhdsWithin)).exists
  have hid := fourierInv_fourier_convolution_eq (hχsd s) (hχs.comp_smul hs.ne') hg
  have hKs := (integrable_fourier_of_contDiff (hχsd s) (hχs.comp_smul hs.ne')).1
  refine ⟨_, hKs.integrable_convolution _ hg, ?_, fun hd ↦ ?_, ?_, hs₂⟩ <;> rw [hid]
  · exact (hχs.comp_smul hs.ne').smul_right
  · exact (hχsd s).smul hd
  · exact hs₁

/-- **Cutoff in frequency.** Multiplying `g` by a dilated cutoff `χ (s • ·)` gives a compactly
supported datum whose inverse Fourier transform is the convolution of `𝓕⁻ g` with
`𝓕⁻ (χ (s • ·))`, close to `𝓕⁻ g` in `Lᵖ` for small `s`, while the datum is close to `g` in `L¹`.
Smoothness of `g` is preserved. -/
private theorem exists_hasCompactSupport_step [Fact (1 ≤ p)] (hp : p ≠ ⊤) {g : V → X}
    (hg : Integrable g) (hF : MemLp (𝓕⁻ g) p volume) {δ : ENNReal} (hδ : δ ≠ 0) :
    ∃ g' : V → X, Integrable g' ∧ HasCompactSupport g' ∧ (ContDiff ℝ ∞ g → ContDiff ℝ ∞ g') ∧
      eLpNorm (𝓕⁻ g' - 𝓕⁻ g) p volume < δ ∧ eLpNorm (g' - g) 1 volume < δ := by
  obtain ⟨χ, hχd, hχs, hχ0, hχ1, -, -⟩ := exists_cutoff (V := V)
  have hχc : Continuous χ := hχd.continuous
  obtain ⟨hK, hK', -⟩ := integrable_fourier_of_contDiff hχd hχs
  have hK₁ : ∫ y, 𝓕⁻ χ y = 1 := by
    rw [← Real.fourier_apply_zero, hχc.fourier_fourierInv_eq
      (hχc.integrable_of_hasCompactSupport hχs) hK, hχ0.eq_of_nhds, Pi.one_apply]
  have hχsd (s : ℝ) : ContDiff ℝ ∞ fun x ↦ χ (s • x) := hχd.comp (contDiff_const_smul s)
  -- The convolution kernels `𝓕⁻ (χ (s • ·))` are the dilations of `𝓕⁻ χ`.
  have h₁ : Tendsto (fun s : ℝ ↦ eLpNorm (𝓕⁻ (fun x ↦ χ (s • x)) ⋆[lsmul ℂ ℂ] 𝓕⁻ g - 𝓕⁻ g) p
      volume) (𝓝[>] 0) (𝓝 0) := by
    refine (tendsto_eLpNorm_convolution_comp_inv_smul_sub hp hK' hF).congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with s (hs : 0 < s)
    have hdil : 𝓕⁻ (fun x ↦ χ (s • x)) = fun y ↦ (s ^ finrank ℝ V)⁻¹ • 𝓕⁻ χ (s⁻¹ • y) := by
      ext y
      rw [fourierInv_comp_smul, abs_of_pos (pow_pos hs _)]
    rw [hdil, hK₁, one_smul]
  have h₂ := tendsto_eLpNorm_smul_sub_of_tendsto_one ENNReal.one_ne_top (l := 𝓝[>] (0 : ℝ))
    (m := fun s x ↦ χ (s • x)) (fun s ↦ (hχsd s).continuous.aestronglyMeasurable)
    (fun s x ↦ hχ1 _) (ae_of_all _ fun x ↦
      ((hχc.comp (continuous_id.smul continuous_const)).tendsto' 0 1
        (by simp [hχ0.eq_of_nhds])).mono_left nhdsWithin_le_nhds) (memLp_one_iff_integrable.2 hg)
  obtain ⟨s, hs₁, hs₂, hs : 0 < s⟩ := ((h₁.eventually (gt_mem_nhds hδ.bot_lt)).and
    ((h₂.eventually (gt_mem_nhds hδ.bot_lt)).and eventually_mem_nhdsWithin)).exists
  rw [← fourierInv_smul_eq_convolution (hχsd s) (hχs.comp_smul hs.ne') hg] at hs₁
  exact ⟨_, memLp_one_iff_integrable.1 <|
    (memLp_one_iff_integrable.2 hg).of_eLpNorm_sub_lt_top (hs₂.trans_le le_top),
    (hχs.comp_smul hs.ne').smul_right, fun hd ↦ (hχsd s).smul hd, hs₁, hs₂⟩

/-- Multiplying a smooth compactly supported datum `w` by `1 - χ (t • ·)`, for a smooth compactly
supported `χ` and `t > 0`, changes its inverse Fourier transform by the convolution of `𝓕⁻ w` with
the kernel `𝓕⁻ (χ (t • ·))`, of `Lᵖ` norm `t ^ (d / p - d) ‖𝓕⁻ χ‖_p` with `d` the dimension. By
Young's inequality the change has `Lᵖ` norm at most `t ^ (d / p - d) ‖𝓕⁻ χ‖_p ‖𝓕⁻ w‖₁`. -/
private theorem eLpNorm_fourierInv_one_sub_smul_sub_le (hp : 1 ≤ p) {χ : V → ℂ}
    (hχd : ContDiff ℝ ∞ χ) (hχs : HasCompactSupport χ) {w : V → X} (hwd : ContDiff ℝ ∞ w)
    (hwc : HasCompactSupport w) {t : ℝ} (ht : 0 < t) :
    eLpNorm (𝓕⁻ ((fun ξ ↦ 1 - χ (t • ξ)) • w) - 𝓕⁻ w) p volume ≤
      ENNReal.ofReal (t ^ ((finrank ℝ V : ℝ) / p.toReal - finrank ℝ V)) *
        eLpNorm (𝓕⁻ χ) p volume * eLpNorm (𝓕⁻ w) 1 volume := by
  have hw : Integrable w := hwd.continuous.integrable_of_hasCompactSupport hwc
  have hFw : Integrable (𝓕⁻ w) := (integrable_fourier_of_contDiff hwd hwc).2.1
  have hχtd : ContDiff ℝ ∞ fun ξ ↦ χ (t • ξ) := hχd.comp (contDiff_const_smul t)
  have hχw : Integrable ((fun ξ ↦ χ (t • ξ)) • w) :=
    (hχtd.continuous.smul hwd.continuous).integrable_of_hasCompactSupport hwc.smul_left
  have hdiff : 𝓕⁻ ((fun ξ ↦ 1 - χ (t • ξ)) • w) - 𝓕⁻ w = -𝓕⁻ ((fun ξ ↦ χ (t • ξ)) • w) := by
    have hsplit : (fun ξ ↦ 1 - χ (t • ξ)) • w = w - (fun ξ ↦ χ (t • ξ)) • w := by
      ext ξ
      simp [sub_smul]
    have h := (hw.sub hχw).fourierInv_add hχw
    rw [sub_add_cancel] at h
    rw [hsplit, h]
    abel
  have hkernel : 𝓕⁻ (fun ξ ↦ χ (t • ξ)) =
      fun y ↦ t ^ (-(finrank ℝ V : ℝ)) • 𝓕⁻ χ (t⁻¹ • y) := by
    ext y
    rw [fourierInv_comp_smul, abs_of_pos (pow_pos ht _), Real.rpow_neg ht.le, Real.rpow_natCast]
  have hcont : Continuous fun y ↦ t ^ (-(finrank ℝ V : ℝ)) • 𝓕⁻ χ (t⁻¹ • y) := by
    have := (hχd.continuous.integrable_of_hasCompactSupport hχs).continuous_fourierInv
    fun_prop
  have hL : ‖(lsmul ℂ ℂ : ℂ →L[ℂ] X →L[ℂ] X)‖ₑ ≤ 1 := by
    simpa [eNorm_eq_nnNorm] using ENNReal.coe_le_coe.2 opNNNorm_lsmul_le
  rw [hdiff, eLpNorm_neg, fourierInv_smul_eq_convolution hχtd (hχs.comp_smul ht.ne') hw, hkernel,
    ← Measure.eLpNorm_rpow_neg_smul_comp_inv_smul volume (𝓕⁻ χ) ht _ p]
  calc _ ≤ ‖(lsmul ℂ ℂ : ℂ →L[ℂ] X →L[ℂ] X)‖ₑ *
        eLpNorm (fun y ↦ t ^ (-(finrank ℝ V : ℝ)) • 𝓕⁻ χ (t⁻¹ • y)) p volume *
          eLpNorm (𝓕⁻ w) 1 volume :=
        eLpNorm_convolution_le_of_inv_add_inv_eq _ hp le_rfl (by rw [inv_one, add_comm])
          hcont.aestronglyMeasurable hFw.aestronglyMeasurable
    _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_of_le_one_left' hL

/-- **Removing the zero frequency.** For `1 < p` and a smooth compactly supported datum `w`,
multiplying `w` by `1 - χ (t • ·)` for a cutoff `χ` equal to one near the origin gives a smooth
compactly supported datum vanishing near the origin. For large `t` it is close to `w` in `L¹`, and
its inverse Fourier transform is close to `𝓕⁻ w` in `Lᵖ`, since `t ^ (d / p - d) → 0`. This fails at
`p = 1`, where the kernel `𝓕⁻ (χ (t • ·))` keeps its `L¹` norm. -/
private theorem exists_zero_notMem_tsupport_step [Nontrivial V] (hp₁ : 1 < p) (hp : p ≠ ⊤)
    {w : V → X} (hwd : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) {δ : ENNReal} (hδ : δ ≠ 0) :
    ∃ w' : V → X, ContDiff ℝ ∞ w' ∧ HasCompactSupport w' ∧ 0 ∉ tsupport w' ∧
      eLpNorm (𝓕⁻ w' - 𝓕⁻ w) p volume < δ ∧ eLpNorm (w' - w) 1 volume < δ := by
  obtain ⟨χ, hχd, hχs, hχ0, -, hχ1, hχ2⟩ := exists_cutoff (V := V)
  have hχtd (t : ℝ) : ContDiff ℝ ∞ fun ξ ↦ χ (t • ξ) := hχd.comp (contDiff_const_smul t)
  have hw : Integrable w := hwd.continuous.integrable_of_hasCompactSupport hwc
  have hd : (0 : ℝ) < finrank ℝ V := Nat.cast_pos.2 finrank_pos
  have hpr : 1 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp).2 hp₁
  have hspatial : Tendsto (fun t : ℝ ↦ eLpNorm (𝓕⁻ ((fun ξ ↦ 1 - χ (t • ξ)) • w) - 𝓕⁻ w) p
      volume) atTop (𝓝 0) := by
    have h₀ : Tendsto (fun t : ℝ ↦ t ^ ((finrank ℝ V : ℝ) / p.toReal - finrank ℝ V)) atTop
        (𝓝 0) := by
      simpa only [neg_sub] using tendsto_rpow_neg_atTop (sub_pos.2 (div_lt_self hd hpr))
    have hχp := (integrable_fourier_of_contDiff hχd hχs).2.2 p
    have hw₁ := memLp_one_iff_integrable.2 (integrable_fourier_of_contDiff hwd hwc).2.1
    have hlim := ENNReal.Tendsto.mul_const (ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal h₀)
      (Or.inr hχp.eLpNorm_ne_top)) (Or.inr hw₁.eLpNorm_ne_top)
    simp only [ENNReal.ofReal_zero, zero_mul] at hlim
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ ↦ zero_le) ((eventually_gt_atTop 0).mono fun t ↦
        eLpNorm_fourierInv_one_sub_smul_sub_le hp₁.le hχd hχs hwd hwc)
  -- Away from the origin, `χ (t • ξ)` vanishes for large `t`.
  have hfreq := tendsto_eLpNorm_smul_sub_of_tendsto_one ENNReal.one_ne_top (l := atTop)
    (m := fun t ξ ↦ 1 - χ (t • ξ))
    (fun t ↦ (continuous_const.sub (hχtd t).continuous).aestronglyMeasurable) (fun t ξ ↦ hχ1 _)
    ?_ (memLp_one_iff_integrable.2 hw)
  · obtain ⟨t, ht₁, ht₂⟩ := ((hspatial.eventually (gt_mem_nhds hδ.bot_lt)).and
      (hfreq.eventually (gt_mem_nhds hδ.bot_lt))).exists
    refine ⟨(fun ξ ↦ 1 - χ (t • ξ)) • w, (contDiff_const.sub (hχtd t)).smul hwd, hwc.smul_left,
      ?_, ht₁, ht₂⟩
    rw [notMem_tsupport_iff_eventuallyEq]
    filter_upwards [hχ0.comp_tendsto ((continuous_const_smul t).tendsto' 0 0 (smul_zero t))]
      with ξ hξ
    simp only [Function.comp_apply, Pi.one_apply] at hξ
    simp [hξ]
  · filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : V))] with ξ hξ
    have hnξ : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (2 / ‖ξ‖)] with t ht
    have h2 : 2 ≤ ‖t • ξ‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ((by positivity : 0 ≤ 2 / ‖ξ‖).trans ht)]
      exact (div_le_iff₀ hnξ).1 ht
    simp [hχ2 _ h2]

/-- **Smooth compactly supported functions are dense in `Lᵖ ∩ 𝓕⁻¹(L¹)`.** Let `1 ≤ p < ∞` and let
`f ∈ Lᵖ(V; X)` agree almost everywhere with the inverse Fourier transform of an integrable `g`.
For every `ε > 0` there is an integrable `v` whose inverse Fourier transform is smooth and
compactly supported, with `‖f - 𝓕⁻ v‖_p ≤ ε` and `‖g - v‖₁ ≤ ε`. -/
theorem exists_fourierInv_contDiff_hasCompactSupport_eLpNorm_sub_le {f g : V → X}
    (hf : MemLp f p volume) (hp : 1 ≤ p) (hp' : p ≠ ⊤) (hg : Integrable g)
    (hfg : f =ᵐ[volume] 𝓕⁻ g) {ε : ENNReal} (hε : ε ≠ 0) :
    ∃ v : V → X, Integrable v ∧ ContDiff ℝ ∞ (𝓕⁻ v) ∧ HasCompactSupport (𝓕⁻ v) ∧
      eLpNorm (f - 𝓕⁻ v) p volume ≤ ε ∧ eLpNorm (g - v) 1 volume ≤ ε := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  have hF : MemLp (𝓕⁻ g) p volume := hf.ae_eq hfg
  have hε₂ : ε / 2 ≠ 0 := (ENNReal.half_pos hε).ne'
  obtain ⟨g₁, hg₁, hd₁, e₁, e₁'⟩ := exists_fourierInv_contDiff_step hp' hg hF hε₂
  obtain ⟨g₂, hg₂, hc₂, hd₂, e₂, e₂'⟩ := exists_fourierInv_hasCompactSupport_step hp' hg₁
    (hF.of_eLpNorm_sub_lt_top (e₁.trans_le le_top)) hε₂
  refine ⟨g₂, hg₂, hd₂ hd₁, hc₂, ?_, eLpNorm_sub_le_of_le_half le_rfl e₁'.le e₂'.le⟩
  rw [eLpNorm_congr_ae (hfg.sub (EventuallyEq.refl _ _))]
  exact eLpNorm_sub_le_of_le_half hp e₁.le e₂.le

/-- **Inverse Fourier transforms of smooth compactly supported functions are dense in
`Lᵖ ∩ 𝓕⁻¹(L¹)`.** Let `1 ≤ p < ∞` and let `f ∈ Lᵖ(V; X)` agree almost everywhere with the inverse
Fourier transform of an integrable `g`. For every `ε > 0` there is a smooth compactly supported
`w` with `‖f - 𝓕⁻ w‖_p ≤ ε` and `‖g - w‖₁ ≤ ε`. -/
theorem exists_contDiff_hasCompactSupport_eLpNorm_fourierInv_sub_le {f g : V → X}
    (hf : MemLp f p volume) (hp : 1 ≤ p) (hp' : p ≠ ⊤) (hg : Integrable g)
    (hfg : f =ᵐ[volume] 𝓕⁻ g) {ε : ENNReal} (hε : ε ≠ 0) :
    ∃ w : V → X, ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧
      eLpNorm (f - 𝓕⁻ w) p volume ≤ ε ∧ eLpNorm (g - w) 1 volume ≤ ε := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  have hF : MemLp (𝓕⁻ g) p volume := hf.ae_eq hfg
  have hε₂ : ε / 2 ≠ 0 := (ENNReal.half_pos hε).ne'
  obtain ⟨g₁, hg₁, hd₁, e₁, e₁'⟩ := exists_contDiff_step hp' hg hF hε₂
  obtain ⟨g₂, -, hc₂, hd₂, e₂, e₂'⟩ := exists_hasCompactSupport_step hp' hg₁
    (hF.of_eLpNorm_sub_lt_top (e₁.trans_le le_top)) hε₂
  refine ⟨g₂, hd₂ hd₁, hc₂, ?_, eLpNorm_sub_le_of_le_half le_rfl e₁'.le e₂'.le⟩
  rw [eLpNorm_congr_ae (hfg.sub (EventuallyEq.refl _ _))]
  exact eLpNorm_sub_le_of_le_half hp e₁.le e₂.le

/-- **Inverse Fourier transforms of test functions vanishing near the origin are dense in
`Lᵖ ∩ 𝓕⁻¹(L¹)` for `p > 1`.** Let `V` be nontrivial, `1 < p < ∞`, and let `f ∈ Lᵖ(V; X)` agree
almost everywhere with the inverse Fourier transform of an integrable `g`. For every `ε > 0` there
is a smooth compactly supported `w` vanishing on a neighbourhood of the origin with
`‖f - 𝓕⁻ w‖_p ≤ ε` and `‖g - w‖₁ ≤ ε`. -/
theorem exists_contDiff_hasCompactSupport_zero_notMem_tsupport_eLpNorm_fourierInv_sub_le
    [Nontrivial V] {f g : V → X} (hf : MemLp f p volume) (hp : 1 < p) (hp' : p ≠ ⊤)
    (hg : Integrable g) (hfg : f =ᵐ[volume] 𝓕⁻ g) {ε : ENNReal} (hε : ε ≠ 0) :
    ∃ w : V → X, ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧ 0 ∉ tsupport w ∧
      eLpNorm (f - 𝓕⁻ w) p volume ≤ ε ∧ eLpNorm (g - w) 1 volume ≤ ε := by
  have hε₂ : ε / 2 ≠ 0 := (ENNReal.half_pos hε).ne'
  obtain ⟨w₀, hd₀, hc₀, e₀, e₀'⟩ :=
    hf.exists_contDiff_hasCompactSupport_eLpNorm_fourierInv_sub_le hp.le hp' hg hfg hε₂
  obtain ⟨w, hd, hc, h0, e₁, e₁'⟩ := exists_zero_notMem_tsupport_step hp hp' hd₀ hc₀ hε₂
  refine ⟨w, hd, hc, h0, ?_, ?_⟩
  · exact eLpNorm_sub_le_of_le_half hp.le ((eLpNorm_sub_comm _ _ _ _).trans_le e₀) e₁.le
  · exact eLpNorm_sub_le_of_le_half le_rfl ((eLpNorm_sub_comm _ _ _ _).trans_le e₀') e₁'.le

end MeasureTheory.MemLp
