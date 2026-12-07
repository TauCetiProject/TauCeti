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
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.Inversion
import TauCeti.Analysis.Convolution.Basic
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.Convolution
import TauCeti.Analysis.Fourier.Integrable
import TauCeti.Analysis.Fourier.Mollifier
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Basic
import TauCeti.MeasureTheory.Function.Lp.Convolution
import TauCeti.MeasureTheory.Function.Lp.Dilation
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Function.LpSeminorm.TriangleInequality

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
  (`MeasureTheory.MemLp.exists_contDiff_hasCompactSupport_eLpNorm_sub_le`);
* if `1 < p` and `V` is nontrivial, `w` can moreover be taken to vanish near the origin
  (`MemLp.exists_contDiff_hasCompactSupport_zero_notMem_tsupport_eLpNorm_sub_le`).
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

variable [CompleteSpace X] {p : ENNReal}

omit [CompleteSpace X] in
/-- Multiplication by the dilated cutoffs `χ (s • ·)` of a continuous `χ` bounded by one with
`χ 0 = 1` converges to the identity on `Lᵠ` as `s → 0⁺`, for `q < ∞`. -/
private theorem tendsto_eLpNorm_comp_smul_smul_sub {χ : V → ℂ} (hχc : Continuous χ)
    (hχ0 : χ 0 = 1) (hχ1 : ∀ x, ‖χ x‖ ≤ 1) {q : ENNReal} (hq : q ≠ ⊤) {f : V → X}
    (hf : MemLp f q volume) :
    Tendsto (fun s : ℝ ↦ eLpNorm ((fun x ↦ χ (s • x)) • f - f) q volume) (𝓝[>] 0) (𝓝 0) :=
  tendsto_eLpNorm_smul_sub_of_tendsto_one hq (m := fun s x ↦ χ (s • x))
    (fun s ↦ (hχc.comp (continuous_const_smul s)).aestronglyMeasurable) (fun s x ↦ hχ1 _)
    (ae_of_all _ fun x ↦ ((hχc.comp (continuous_id.smul continuous_const)).tendsto' 0 1
      (by simp [hχ0])).mono_left nhdsWithin_le_nhds) hf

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
    rw [convolution_lsmul_ofReal, Real.convolution_fourierInv_eq _ (hψ n) hg x]
    simp only [lsmul_apply, Pi.smul_def']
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
  have hK : Integrable (𝓕 χ) := hχd.integrable_fourier_of_hasCompactSupport hχs
  have hK₁ : ∫ y, 𝓕 χ y = 1 := by
    rw [← Real.fourierInv_apply_zero, hχc.fourierInv_fourier_eq
      (hχc.integrable_of_hasCompactSupport hχs) hK, hχ0.eq_of_nhds, Pi.one_apply]
  have hχsd (s : ℝ) : ContDiff ℝ ∞ fun x ↦ χ (s • x) := hχd.comp (contDiff_const_smul s)
  have h₁ := tendsto_eLpNorm_comp_smul_smul_sub hχc hχ0.eq_of_nhds hχ1 hp hF
  -- The convolution kernels `𝓕 (χ (s • ·))` are the dilations of `𝓕 χ`.
  have h₂ : Tendsto (fun s : ℝ ↦ eLpNorm (𝓕 (fun x ↦ χ (s • x)) ⋆[lsmul ℂ ℂ] g - g) 1 volume)
      (𝓝[>] 0) (𝓝 0) := by
    refine (tendsto_eLpNorm_convolution_comp_inv_smul_sub ENNReal.one_ne_top hK
      (memLp_one_iff_integrable.2 hg)).congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with s (hs : 0 < s)
    rw [fourier_comp_smul_of_pos _ hs, hK₁, one_smul]
  obtain ⟨s, hs₁, hs₂, hs : 0 < s⟩ := ((h₁.eventually (gt_mem_nhds hδ.bot_lt)).and
    ((h₂.eventually (gt_mem_nhds hδ.bot_lt)).and eventually_mem_nhdsWithin)).exists
  have hKs := (hχsd s).integrable_fourier_of_hasCompactSupport (hχs.comp_smul hs.ne')
    (μ := volume)
  have hid := Real.fourierInv_fourier_convolution_eq (hχsd s).continuous
    ((hχsd s).continuous.integrable_of_hasCompactSupport (hχs.comp_smul hs.ne')) hKs hg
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
  have hK : Integrable (𝓕 χ) := hχd.integrable_fourier_of_hasCompactSupport hχs
  have hK' : Integrable (𝓕⁻ χ) := hχd.integrable_fourierInv_of_hasCompactSupport hχs
  have hK₁ : ∫ y, 𝓕⁻ χ y = 1 := by
    rw [← Real.fourier_apply_zero, hχc.fourier_fourierInv_eq
      (hχc.integrable_of_hasCompactSupport hχs) hK, hχ0.eq_of_nhds, Pi.one_apply]
  have hχsd (s : ℝ) : ContDiff ℝ ∞ fun x ↦ χ (s • x) := hχd.comp (contDiff_const_smul s)
  -- The convolution kernels `𝓕⁻ (χ (s • ·))` are the dilations of `𝓕⁻ χ`.
  have h₁ : Tendsto (fun s : ℝ ↦ eLpNorm (𝓕⁻ (fun x ↦ χ (s • x)) ⋆[lsmul ℂ ℂ] 𝓕⁻ g - 𝓕⁻ g) p
      volume) (𝓝[>] 0) (𝓝 0) := by
    refine (tendsto_eLpNorm_convolution_comp_inv_smul_sub hp hK' hF).congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with s (hs : 0 < s)
    rw [fourierInv_comp_smul_of_pos _ hs, hK₁, one_smul]
  have h₂ := tendsto_eLpNorm_comp_smul_smul_sub hχc hχ0.eq_of_nhds hχ1 ENNReal.one_ne_top
    (memLp_one_iff_integrable.2 hg)
  obtain ⟨s, hs₁, hs₂, hs : 0 < s⟩ := ((h₁.eventually (gt_mem_nhds hδ.bot_lt)).and
    ((h₂.eventually (gt_mem_nhds hδ.bot_lt)).and eventually_mem_nhdsWithin)).exists
  rw [← Real.fourierInv_smul_eq_convolution (hχsd s).continuous
    ((hχsd s).continuous.integrable_of_hasCompactSupport (hχs.comp_smul hs.ne'))
    ((hχsd s).integrable_fourier_of_hasCompactSupport (hχs.comp_smul hs.ne')) hg] at hs₁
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
  have hFw : Integrable (𝓕⁻ w) := hwd.integrable_fourierInv_of_hasCompactSupport hwc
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
    rw [fourierInv_comp_smul_of_pos _ ht, Real.rpow_neg ht.le, Real.rpow_natCast]
  have hcont : Continuous fun y ↦ t ^ (-(finrank ℝ V : ℝ)) • 𝓕⁻ χ (t⁻¹ • y) := by
    have := (hχd.continuous.integrable_of_hasCompactSupport hχs).continuous_fourierInv
    fun_prop
  have hL : ‖(lsmul ℂ ℂ : ℂ →L[ℂ] X →L[ℂ] X)‖ₑ ≤ 1 := by
    simpa [eNorm_eq_nnNorm] using ENNReal.coe_le_coe.2 opNNNorm_lsmul_le
  rw [hdiff, eLpNorm_neg, Real.fourierInv_smul_eq_convolution hχtd.continuous
    (hχtd.continuous.integrable_of_hasCompactSupport (hχs.comp_smul ht.ne'))
    (hχtd.integrable_fourier_of_hasCompactSupport (hχs.comp_smul ht.ne')) hw, hkernel,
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
    have hχp := hχd.memLp_fourierInv_of_hasCompactSupport hχs p (μ := volume)
    have hw₁ := hwd.memLp_fourierInv_of_hasCompactSupport hwc 1 (μ := volume)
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
theorem exists_contDiff_hasCompactSupport_eLpNorm_sub_le {f g : V → X}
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
theorem exists_contDiff_hasCompactSupport_zero_notMem_tsupport_eLpNorm_sub_le
    [Nontrivial V] {f g : V → X} (hf : MemLp f p volume) (hp : 1 < p) (hp' : p ≠ ⊤)
    (hg : Integrable g) (hfg : f =ᵐ[volume] 𝓕⁻ g) {ε : ENNReal} (hε : ε ≠ 0) :
    ∃ w : V → X, ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧ 0 ∉ tsupport w ∧
      eLpNorm (f - 𝓕⁻ w) p volume ≤ ε ∧ eLpNorm (g - w) 1 volume ≤ ε := by
  have hε₂ : ε / 2 ≠ 0 := (ENNReal.half_pos hε).ne'
  obtain ⟨w₀, hd₀, hc₀, e₀, e₀'⟩ :=
    hf.exists_contDiff_hasCompactSupport_eLpNorm_sub_le hp.le hp' hg hfg hε₂
  obtain ⟨w, hd, hc, h0, e₁, e₁'⟩ := exists_zero_notMem_tsupport_step hp hp' hd₀ hc₀ hε₂
  refine ⟨w, hd, hc, h0, ?_, ?_⟩
  · exact eLpNorm_sub_le_of_le_half hp.le ((eLpNorm_sub_comm _ _ _ _).trans_le e₀) e₁.le
  · exact eLpNorm_sub_le_of_le_half le_rfl ((eLpNorm_sub_comm _ _ _ _).trans_le e₀') e₁'.le

end MeasureTheory.MemLp
