/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.MellinInversion
public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Group.Convolution
public import TauCeti.Analysis.MellinTransform.Basic
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.ContDiff.Indicator
import TauCeti.Analysis.Fourier.Convolution
import TauCeti.Analysis.MellinInversion
import TauCeti.Analysis.MellinTransform.Fourier
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.MeasureTheory.Group.Convolution.LIntegral

/-!
# Mellin convolution and the Parseval formula (DLMF 2.5.3–2.5.5)

The multiplicative Mellin convolution `mellinConv f g x = ∫₀^∞ f(y) g(x/y) dy/y` has Mellin
transform `𝓜f(s) 𝓜g(s)` wherever both transforms on the right converge absolutely. For
`I(x) = ∫₀^∞ f(t) h(xt) dt`, which is the Mellin convolution of `y ↦ f(1/y)/y` with `h`, this
gives `𝓜I(z) = 𝓜f(1 - z) 𝓜h(z)`. If moreover both transforms converge absolutely on a vertical
line `Re z = c`, their product is integrable along that line, and `I` is continuous at `x > 0`,
Mellin inversion gives the Parseval formula
`I(x) = (2πi)⁻¹ ∫_{c-i∞}^{c+i∞} x^{-z} 𝓜f(1 - z) 𝓜h(z) dz`.

The proofs pass to logarithmic coordinates (`TauCeti.mellinConvergent_iff_integrable_exp_smul`
and `TauCeti.mellin_eq_integral_exp_smul`). The substitution `t = e^{-u}` turns the multiplicative
convolution into an ordinary convolution, so absolute convergence and the product formula come
from `MeasureTheory.Integrable.integrable_convolution` and `MeasureTheory.integral_convolution`,
commutativity on `(0, ∞)` comes from `MeasureTheory.convolution_symm`, and smoothness comes from
`HasCompactSupport.contDiff_convolution_left`. The raw logarithmic-coordinate identity is stated
for continuous real-bilinear maps before imposing convergence.

The file also treats the Mellin transform `∫ t^{-s} dμ(t)` of a measure `μ` on `ℝ`: for `μ`
carried by `[0, ∞)`, it turns the multiplicative convolution `μ ∗ₘ ν` of measures into a product.

## Main definitions

* `TauCeti.mellinConv f g`: the multiplicative Mellin convolution `∫₀^∞ f(y) g(x/y) dy/y`.

## Main results

* `ContinuousLinearMap.integral_inv_smul_bilinear_eq_convolution`: the raw multiplicative integral
  in logarithmic coordinates, without measurability, convergence or completeness hypotheses.
* `TauCeti.mellinConv_exp_neg_eq_convolution`: in logarithmic coordinates `x = e^{-u}` the Mellin
  convolution is an ordinary convolution, with no integrability hypothesis.
* `TauCeti.mellinConv_exp_eq_integral`: the Mellin convolution at `e^s` as an integral over
  the real line.
* `TauCeti.mellinConv_comm_of_pos`: `mellinConv f g x = mellinConv g f x` for `x > 0`, with no
  integrability hypothesis.
* `TauCeti.mellinConv_const_mul_left`, `TauCeti.mellinConv_const_mul_right`: scalar homogeneity in
  each argument; `TauCeti.mellinConv_add_left`, `TauCeti.mellinConv_add_right`: additivity in each
  argument where both component integrals converge.
* `TauCeti.mellinConv_congr`, `TauCeti.mellinConv_congr_ae`: at `x > 0` the convolution only
  depends on the values on `(0, ∞)`, and only on their classes up to null sets there.
* `TauCeti.support_mellinConv_inter_Ioi_subset_Icc`: if `f` and `g` vanish on `(0, ∞)` off
  `[a, b]` and `[c, d]` with `0 ≤ c`, then `mellinConv f g` vanishes on `(0, ∞)` off
  `[a * c, b * d]`.
* `TauCeti.support_mellinConv_subset_Icc`: if `f` vanishes on `(0, ∞)` off `[a, b]` and `g`
  vanishes on all of `ℝ` off `[c, d]` with `0 ≤ c`, then `mellinConv f g` vanishes on all of `ℝ`
  off `[a * c, b * d]`.
* `TauCeti.contDiffOn_mellinConv`, `TauCeti.contDiff_mellinConv`: if `f` is `C^n` on `(0, ∞)` and
  vanishes there off `[a, b]` with `0 < a`, and `g` is Mellin convergent at some exponent, then
  `mellinConv f g` is `C^n` on `(0, ∞)`, and on all of `ℝ` if `g` vanishes off `[c, d]` with
  `0 < c`.
* `TauCeti.hasMellin_integral_inv_smul_bilinear`: if `f` and `g` are Mellin convergent at `s` and
  `L` is a continuous bilinear map, the Mellin transform of `∫₀^∞ L(f(y), g(x/y)) dy/y` is
  `L(𝓜f(s), 𝓜g(s))`, with absolute convergence.
* `TauCeti.hasMellin_mellinConv`: if `f` and `g` are Mellin convergent at `s`, the Mellin
  transform of `mellinConv f g` is `𝓜f(s) 𝓜g(s)`, with absolute convergence.
* `MellinConvergent.integral_inv_smul_bilinear_mellinInv`: if `f` is Mellin convergent at `c`, `G`
  is integrable on the line `Re s = c` and `L` is a continuous bilinear map, then
  `∫₀^∞ L(f(y), (mellinInv c G)(x/y)) dy/y` is the inverse Mellin transform of `L(𝓜f(s), G(s))`
  along that line at every `x > 0`.
* `MellinConvergent.mellinConv_mellinInv`: if `f` is Mellin convergent at `c` and `G` is integrable
  on the line `Re s = c`, then `mellinConv f (mellinInv c G)` is the inverse Mellin transform of
  `𝓜f(s) G(s)` along that line at every `x > 0`.
* `TauCeti.mellinConv_comp_inv_div_eq_integral_mul_comp_mul`:
  `mellinConv (fun y ↦ f y⁻¹ / y) h x = ∫₀^∞ f(t) h(xt) dt`.
* `TauCeti.hasMellin_integral_mul_comp_mul`: if `f` is Mellin convergent at `1 - z` and `h` at
  `z`, the Mellin transform of `∫₀^∞ f(t) h(xt) dt` is `𝓜f(1 - z) 𝓜h(z)` (DLMF 2.5.3–2.5.4).
* `TauCeti.hasMellin_integral_conj_mul_comp_mul`: if `g` is Mellin convergent at `s` and `h` at
  `1 - conj s`, the Mellin transform of `∫₀^∞ conj (h t) g(xt) dt` is `𝓜g(s) conj (𝓜h(1 - conj s))`.
* `TauCeti.support_integral_mul_comp_mul_subset_Icc`: if `f` vanishes on `(0, ∞)` off `[a, b]`,
  `0 < a`, and `h` vanishes on all of `ℝ` off `[c, d]`, `0 ≤ c`, then `∫₀^∞ f(t) h(xt) dt` vanishes
  on all of `ℝ` off `[c / b, d / a]`. `TauCeti.support_integral_conj_mul_comp_mul_subset_Icc` is
  the case of `∫₀^∞ conj (h t) g(xt) dt`.
* `TauCeti.integral_mul_comp_mul_eq_mellinInv`: the Parseval formula (DLMF 2.5.5), under the
  hypotheses above.
* `TauCeti.integral_cpow_neg_mconv`: for `μ` carried by `[0, ∞)`, the Mellin transform
  `∫ z^{-s} d(μ ∗ₘ ν)` of a multiplicative convolution of measures is the product of the transforms
  of `μ` and `ν`. `TauCeti.integrable_rpow_neg_mconv` gives integrability of the real power
  `z ↦ z^{-σ}` against `μ ∗ₘ ν` when `t ↦ t^{-σ}` is integrable for both `μ` and `ν`; when `ν` is
  also carried by `(0, ∞)`, this is absolute convergence of the Mellin transform on `Re s = σ`.

## References

* [DLMF] *NIST Digital Library of Mathematical Functions*, §2.5(i), <https://dlmf.nist.gov/2.5.i>.
* A. Kontorovich, T. Tao et al., *PrimeNumberTheoremAnd*,
  <https://github.com/AlexKontorovich/PrimeNumberTheoremAnd>, file
  `PrimeNumberTheoremAnd/MellinCalculus.lean` at revision
  `a4fb6989b07e9c76b511807ae93e33e25b820e9b` (blueprint §4.3, Definition 4.3.1 and Lemma 4.3.2).

The logarithmic-coordinate identity, the product formulas and the Parseval formula are adapted
from the lean-DLMF project (<https://github.com/bjbraams/lean-DLMF>), files
`DLMFMathlib/Analysis/MellinConvolution.lean` and
`DLMF/AsymptoticApproximations/Mellin/Transforms.lean`. The definition `mellinConv` and the
statements of its commutativity and support bounds follow `MellinConvolution`,
`MellinConvolutionSymmetric` and `support_MellinConvolution_subsets` in the PNT+ file above; the
proofs here go through logarithmic coordinates instead.
-/

public section

open MeasureTheory Complex ComplexConjugate Set Filter
open scoped Topology FourierTransform

/-- Logarithmic coordinates turn the raw multiplicative convolution into ordinary
convolution. No convergence or measurability assumption is needed. -/
theorem ContinuousLinearMap.integral_inv_smul_bilinear_eq_convolution
    {E F G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
    [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]
    (L : E →L[ℝ] F →L[ℝ] G) (f : ℝ → E) (g : ℝ → F) (u : ℝ) :
    (∫ y in Ioi 0, y⁻¹ • L (f y) (g (Real.exp (-u) / y))) =
      convolution (fun v : ℝ => f (Real.exp (-v)))
        (fun v : ℝ => g (Real.exp (-v))) L volume u := by
  rw [← integral_comp_exp]
  simp only [smul_smul, mul_inv_cancel₀ (Real.exp_ne_zero _), one_smul]
  rw [← integral_neg_eq_self]
  unfold convolution
  apply integral_congr_ae (Eventually.of_forall fun v => ?_)
  have harg : Real.exp (-u) / Real.exp (-v) = Real.exp (-(u - v)) := by
    rw [← Real.exp_sub]
    congr 1
    ring
  rw [harg]

namespace TauCeti

/-! ### Multiplicative Mellin convolution -/

/-- The multiplicative Mellin convolution of two complex-valued functions on `(0, ∞)`:
`(mellinConv f g) x = ∫ y in (0, ∞), f y * g (x / y) / y`. -/
noncomputable def mellinConv (f g : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ y in Ioi (0 : ℝ), f y * g (x / y) / y

/-- Definitional unfolding of `mellinConv`. -/
theorem mellinConv_def (f g : ℝ → ℂ) (x : ℝ) :
    mellinConv f g x = ∫ y in Ioi (0 : ℝ), f y * g (x / y) / y := (rfl)

@[simp]
theorem mellinConv_zero_left (g : ℝ → ℂ) (x : ℝ) : mellinConv 0 g x = 0 := by
  simp [mellinConv_def]

@[simp]
theorem mellinConv_zero_right (f : ℝ → ℂ) (x : ℝ) : mellinConv f 0 x = 0 := by
  simp [mellinConv_def]

/-- Left scalar homogeneity of `mellinConv`. -/
theorem mellinConv_const_mul_left (c : ℂ) (f g : ℝ → ℂ) (x : ℝ) :
    mellinConv (fun y ↦ c * f y) g x = c * mellinConv f g x := by
  simp only [mellinConv_def, mul_assoc, mul_div_assoc, integral_const_mul]

/-- Right scalar homogeneity of `mellinConv`. -/
theorem mellinConv_const_mul_right (c : ℂ) (f g : ℝ → ℂ) (x : ℝ) :
    mellinConv f (fun y ↦ c * g y) x = c * mellinConv f g x := by
  rw [mellinConv_def, mellinConv_def, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
  ring

/-- For `x > 0`, `mellinConv f g x` depends on `f` and `g` only through their values on `(0, ∞)`. -/
theorem mellinConv_congr {f₁ f₂ g₁ g₂ : ℝ → ℂ} (hf : EqOn f₁ f₂ (Ioi 0))
    (hg : EqOn g₁ g₂ (Ioi 0)) {x : ℝ} (hx : 0 < x) :
    mellinConv f₁ g₁ x = mellinConv f₂ g₂ x := by
  rw [mellinConv_def, mellinConv_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
  rw [hf hy, hg (div_pos hx hy)]

/-- In logarithmic coordinates `x = e^{-u}` the Mellin convolution is the ordinary convolution of
`v ↦ f (e^{-v})` and `v ↦ g (e^{-v})`, with no integrability hypothesis. -/
theorem mellinConv_exp_neg_eq_convolution (f g : ℝ → ℂ) (u : ℝ) :
    mellinConv f g (Real.exp (-u)) =
      convolution (fun v : ℝ ↦ f (Real.exp (-v))) (fun v : ℝ ↦ g (Real.exp (-v)))
        (ContinuousLinearMap.mul ℝ ℂ) volume u := by
  rw [mellinConv_def, ← ContinuousLinearMap.integral_inv_smul_bilinear_eq_convolution]
  refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
  rw [ContinuousLinearMap.mul_apply', Complex.real_smul]
  push_cast
  ring

/-- For complex functions `f` and `g` and real `s`, the Mellin convolution at `e^s` is
`∫_ℝ f(e^v) g(e^{s-v}) dv`, with no integrability hypothesis. -/
theorem mellinConv_exp_eq_integral (f g : ℝ → ℂ) (s : ℝ) :
    mellinConv f g (Real.exp s) = ∫ v : ℝ, f (Real.exp v) * g (Real.exp (s - v)) := by
  have h := mellinConv_exp_neg_eq_convolution f g (-s)
  rw [neg_neg] at h
  rw [h, convolution_def]
  simp only [ContinuousLinearMap.mul_apply']
  rw [← integral_neg_eq_self (fun v : ℝ ↦ f (Real.exp v) * g (Real.exp (s - v)))]
  refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
  simp [sub_eq_add_neg, add_comm]

/-- Mellin convolution is commutative at positive arguments, with no integrability hypothesis. -/
theorem mellinConv_comm_of_pos (f g : ℝ → ℂ) {x : ℝ} (hx : 0 < x) :
    mellinConv f g x = mellinConv g f x := by
  rw [← Real.exp_log hx, ← neg_neg (Real.log x), mellinConv_exp_neg_eq_convolution,
    mellinConv_exp_neg_eq_convolution,
    convolution_symm (ContinuousLinearMap.mul ℝ ℂ) (by ext a b; simp)]

/-- For `x > 0`, `mellinConv f g x` only depends on `f` and `g` up to null subsets of `(0, ∞)`. -/
theorem mellinConv_congr_ae {f₁ f₂ g₁ g₂ : ℝ → ℂ} (hf : f₁ =ᵐ[volume.restrict (Ioi 0)] f₂)
    (hg : g₁ =ᵐ[volume.restrict (Ioi 0)] g₂) {x : ℝ} (hx : 0 < x) :
    mellinConv f₁ g₁ x = mellinConv f₂ g₂ x := by
  have hleft {f₁ f₂ : ℝ → ℂ} (g : ℝ → ℂ) (hf : f₁ =ᵐ[volume.restrict (Ioi 0)] f₂) :
      mellinConv f₁ g x = mellinConv f₂ g x := by
    rw [mellinConv_def, mellinConv_def]
    refine integral_congr_ae (hf.mono fun y hy ↦ ?_)
    simp only [hy]
  -- Commutativity on `(0, ∞)` moves `g` into the first slot.
  rw [hleft g₁ hf, mellinConv_comm_of_pos _ _ hx, hleft f₂ hg, mellinConv_comm_of_pos _ _ hx]

/-- Left additivity of `mellinConv` where both component integrals converge. -/
theorem mellinConv_add_left {f₁ f₂ g : ℝ → ℂ} {x : ℝ}
    (h₁ : IntegrableOn (fun y : ℝ ↦ f₁ y * g (x / y) / y) (Ioi 0))
    (h₂ : IntegrableOn (fun y : ℝ ↦ f₂ y * g (x / y) / y) (Ioi 0)) :
    mellinConv (f₁ + f₂) g x = mellinConv f₁ g x + mellinConv f₂ g x := by
  rw [mellinConv_def, mellinConv_def, mellinConv_def, ← integral_add h₁ h₂]
  refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
  simp only [Pi.add_apply]
  ring

/-- Right additivity of `mellinConv` where both component integrals converge. -/
theorem mellinConv_add_right {f g₁ g₂ : ℝ → ℂ} {x : ℝ}
    (h₁ : IntegrableOn (fun y : ℝ ↦ f y * g₁ (x / y) / y) (Ioi 0))
    (h₂ : IntegrableOn (fun y : ℝ ↦ f y * g₂ (x / y) / y) (Ioi 0)) :
    mellinConv f (g₁ + g₂) x = mellinConv f g₁ x + mellinConv f g₂ x := by
  rw [mellinConv_def, mellinConv_def, mellinConv_def, ← integral_add h₁ h₂]
  refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
  simp only [Pi.add_apply]
  ring

/-- If `f` vanishes on `(0, ∞)` off `[a, b]` and `g` vanishes on `(0, ∞)` off `[c, d]` with
`0 ≤ c`, then `mellinConv f g` vanishes on `(0, ∞)` off `[a * c, b * d]`. -/
theorem support_mellinConv_inter_Ioi_subset_Icc {f g : ℝ → ℂ} {a b c d : ℝ} (hc : 0 ≤ c)
    (hf : Function.support f ∩ Ioi 0 ⊆ Icc a b) (hg : Function.support g ∩ Ioi 0 ⊆ Icc c d) :
    Function.support (mellinConv f g) ∩ Ioi 0 ⊆ Icc (a * c) (b * d) := by
  rintro x ⟨hx, hx0⟩
  by_contra hx'
  apply hx
  rw [mellinConv_def]
  refine setIntegral_eq_zero_of_forall_eq_zero fun y (hy : 0 < y) ↦ ?_
  by_cases hfy : f y = 0
  · simp [hfy]
  by_cases hgy : g (x / y) = 0
  · simp [hgy]
  exfalso
  have hyab : y ∈ Icc a b := hf ⟨hfy, hy⟩
  have hxycd : x / y ∈ Icc c d := hg ⟨hgy, div_pos hx0 hy⟩
  have hxy : y * (x / y) = x := mul_div_cancel₀ x hy.ne'
  refine hx' ⟨?_, ?_⟩
  · calc a * c ≤ y * c := mul_le_mul_of_nonneg_right hyab.1 hc
      _ ≤ y * (x / y) := mul_le_mul_of_nonneg_left hxycd.1 hy.le
      _ = x := hxy
  · calc x = y * (x / y) := hxy.symm
      _ ≤ y * d := mul_le_mul_of_nonneg_left hxycd.2 hy.le
      _ ≤ b * d := mul_le_mul_of_nonneg_right hyab.2 ((hc.trans hxycd.1).trans hxycd.2)

/-- If `f` vanishes on `(0, ∞)` off `[a, b]` and `g` vanishes off `[c, d]` with `0 ≤ c`, then
`mellinConv f g` vanishes off `[a * c, b * d]`, also at nonpositive arguments. -/
theorem support_mellinConv_subset_Icc {f g : ℝ → ℂ} {a b c d : ℝ} (hc : 0 ≤ c)
    (hf : Function.support f ∩ Ioi 0 ⊆ Icc a b) (hg : Function.support g ⊆ Icc c d) :
    Function.support (mellinConv f g) ⊆ Icc (a * c) (b * d) := by
  intro x hx
  rcases lt_or_ge 0 x with hx0 | hx0
  · exact support_mellinConv_inter_Ioi_subset_Icc hc hf (inter_subset_left.trans hg) ⟨hx, hx0⟩
  -- At `x ≤ 0` some `g (x / y)` with `y > 0` is nonzero, so `x / y ∈ [c, d]` forces `x = 0 = c`.
  by_contra hx'
  refine hx (setIntegral_eq_zero_of_forall_eq_zero fun y (hy : 0 < y) ↦ ?_)
  by_cases hfy : f y = 0
  · simp [hfy]
  have hgxy : g (x / y) = 0 := Function.notMem_support.mp fun h ↦ hx' (by
    obtain ⟨h1, h2⟩ := hg h
    have hxy : x / y = 0 := le_antisymm (div_nonpos_of_nonpos_of_nonneg hx0 hy.le) (hc.trans h1)
    obtain rfl : x = 0 := by simpa [hy.ne'] using hxy
    obtain rfl : c = 0 := le_antisymm (hxy ▸ h1) hc
    exact ⟨by simp, mul_nonneg (hy.trans_le (hf ⟨hfy, hy⟩).2).le (hxy ▸ h2)⟩)
  rw [hgxy, mul_zero, zero_div]

/-! ### Smoothness -/

/-- If `f` is `C^n` on `(0, ∞)` and vanishes there off `[a, b]` with `0 < a`, and `g` is Mellin
convergent at some exponent `s`, then the Mellin convolution `mellinConv f g` is `C^n` on
`(0, ∞)`. -/
theorem contDiffOn_mellinConv {f g : ℝ → ℂ} {n : ℕ∞} {a b : ℝ} (ha : 0 < a)
    (hf : ContDiffOn ℝ n f (Ioi 0)) (hfs : Function.support f ∩ Ioi 0 ⊆ Icc a b) {s : ℂ}
    (hg : MellinConvergent g s) : ContDiffOn ℝ n (mellinConv f g) (Ioi 0) := by
  -- In logarithmic coordinates `f` becomes a compactly supported `C^n` function and `g` a
  -- locally integrable one, so their convolution is `C^n`.
  have hF : ContDiff ℝ n fun v : ℝ ↦ f (Real.exp (-v)) :=
    hf.comp_contDiff (Real.contDiff_exp.comp contDiff_neg) fun v ↦ Real.exp_pos _
  have hFc : HasCompactSupport fun v : ℝ ↦ f (Real.exp (-v)) := by
    refine HasCompactSupport.intro (isCompact_Icc (a := -Real.log b) (b := -Real.log a))
      fun v hv ↦ ?_
    by_contra hFv
    obtain ⟨h1, h2⟩ := hfs ⟨hFv, Real.exp_pos _⟩
    have h1' := Real.log_le_log ha h1
    have h2' := Real.log_le_log (Real.exp_pos _) h2
    rw [Real.log_exp] at h1' h2'
    exact hv ⟨by linarith, by linarith⟩
  have hG : LocallyIntegrable fun v : ℝ ↦ g (Real.exp (-v)) := by
    refine (((mellinConvergent_iff_integrable_exp_smul g s).mp hg).locallyIntegrable
      |>.continuous_smul (g := fun u : ℝ ↦ cexp (s * u)) (by fun_prop)).congr
        (Eventually.of_forall fun u ↦ ?_)
    simp only [smul_smul, ← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero, one_smul]
  have hconv := hFc.contDiff_convolution_left (ContinuousLinearMap.mul ℝ ℂ) hF hG (μ := volume)
  refine ((hconv.comp_contDiffOn Real.contDiffOn_log.neg).mono fun x hx ↦
    (ne_of_gt hx : x ≠ 0)).congr fun x hx ↦ ?_
  rw [Function.comp_apply, ← mellinConv_exp_neg_eq_convolution, neg_neg,
    Real.exp_log (mem_Ioi.mp hx)]

/-- If `f` is `C^n` on `(0, ∞)` and vanishes there off `[a, b]` with `0 < a`, and `g` vanishes
off `[c, d]` with `0 < c` and is Mellin convergent at some exponent `s`, then `mellinConv f g` is
`C^n` on `ℝ`: it is `C^n` on `(0, ∞)` and vanishes off `[a * c, b * d]`. -/
theorem contDiff_mellinConv {f g : ℝ → ℂ} {n : ℕ∞} {a b c d : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hf : ContDiffOn ℝ n f (Ioi 0)) (hfs : Function.support f ∩ Ioi 0 ⊆ Icc a b)
    (hgs : Function.support g ⊆ Icc c d) {s : ℂ} (hg : MellinConvergent g s) :
    ContDiff ℝ n (mellinConv f g) :=
  (contDiffOn_mellinConv ha hf hfs hg).contDiff_of_tsupport_subset isOpen_Ioi <|
    (closure_minimal (support_mellinConv_subset_Icc hc.le hfs hgs) isClosed_Icc).trans
      fun _ hx ↦ (mul_pos ha hc).trans_le hx.1

/-! ### Mellin product formulas -/

/-- The exponential weight distributes over bilinear convolution in logarithmic coordinates. -/
theorem _root_.ContinuousLinearMap.cexp_smul_integral_inv_smul_eq_convolution
    {E F G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
    [NormedSpace ℂ E] [NormedSpace ℂ F] [NormedSpace ℂ G]
    (L : E →L[ℂ] F →L[ℂ] G) (f : ℝ → E) (g : ℝ → F) (s : ℂ) :
    (fun u : ℝ ↦ cexp (-s * u) •
      ∫ y in Ioi 0, y⁻¹ • L (f y) (g (Real.exp (-u) / y))) =
      convolution (fun v : ℝ ↦ cexp (-s * v) • f (Real.exp (-v)))
        (fun v : ℝ ↦ cexp (-s * v) • g (Real.exp (-v))) L volume := by
  funext u
  have h := ContinuousLinearMap.integral_inv_smul_bilinear_eq_convolution
    (L.bilinearRestrictScalars ℝ ℝ) f g u
  simp only [ContinuousLinearMap.bilinearRestrictScalars_apply,
    ContinuousLinearMap.coe_restrictScalars'] at h
  rw [h, convolution_def, convolution_def, ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
  have he : cexp (-s * u) = cexp (-s * ((u - v : ℝ) : ℂ)) * cexp (-s * v) := by
    rw [← Complex.exp_add]
    push_cast
    ring_nf
  rw [he]
  simp [mul_smul]

open scoped Convolution in
open ContinuousLinearMap (lsmul) in
/-- In the variable `v = -log x`, the Mellin convolution with the weight `x ^ c` is the convolution
on `ℝ` of the two functions with the same weight. No integrability is needed. -/
theorem exp_neg_rpow_smul_mellinConv (f g : ℝ → ℂ) (c v : ℝ) :
    Real.exp (-v) ^ c • mellinConv f g (Real.exp (-v)) =
      ((fun u ↦ Real.exp (-u) ^ c • g (Real.exp (-u))) ⋆[lsmul ℂ ℂ, volume]
        fun u ↦ Real.exp (-u) ^ c • f (Real.exp (-u))) v := by
  rw [mellinConv_comm_of_pos f g (Real.exp_pos _)]
  have he (u : ℝ) : cexp (-(c : ℂ) * u) = (Real.exp (-u) ^ c : ℝ) := by
    rw [← Real.exp_mul, ofReal_exp]
    push_cast
    ring_nf
  simpa only [he, Complex.coe_smul, mellinConv_def, ContinuousLinearMap.lsmul_apply,
    smul_eq_mul, real_smul, ofReal_inv, div_eq_inv_mul] using
    congrFun ((lsmul ℂ ℂ).cexp_smul_integral_inv_smul_eq_convolution g f c) v

/-- The Mellin transform of the multiplicative convolution `x ↦ ∫₀^∞ L(f(y), g(x/y)) dy/y` along a
continuous bilinear map `L` is `L(𝓜f(s), 𝓜g(s))`, with absolute convergence. -/
theorem hasMellin_integral_inv_smul_bilinear {E F G : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [NormedAddCommGroup G] [NormedSpace ℂ E] [NormedSpace ℂ F]
    [NormedSpace ℂ G] [CompleteSpace E] [CompleteSpace F] [CompleteSpace G]
    (L : E →L[ℂ] F →L[ℂ] G) {f : ℝ → E} {g : ℝ → F} {s : ℂ}
    (hf : MellinConvergent f s) (hg : MellinConvergent g s) :
    HasMellin (fun x : ℝ ↦ ∫ y in Ioi 0, y⁻¹ • L (f y) (g (x / y))) s
      (L (mellin f s) (mellin g s)) := by
  have hfi := (mellinConvergent_iff_integrable_exp_smul f s).mp hf
  have hgi := (mellinConvergent_iff_integrable_exp_smul g s).mp hg
  have hfun := L.cexp_smul_integral_inv_smul_eq_convolution f g s
  refine ⟨(mellinConvergent_iff_integrable_exp_smul _ _).mpr ?_, ?_⟩
  · rw [hfun]
    exact hfi.integrable_convolution L hgi
  · rw [mellin_eq_integral_exp_smul, hfun, integral_convolution L hfi hgi,
      ← mellin_eq_integral_exp_smul, ← mellin_eq_integral_exp_smul]

/-- The Mellin transform of the multiplicative convolution `mellinConv f g` is the product of the
Mellin transforms, with absolute convergence. -/
theorem hasMellin_mellinConv {f g : ℝ → ℂ} {s : ℂ}
    (hf : MellinConvergent f s) (hg : MellinConvergent g s) :
    HasMellin (mellinConv f g) s (mellin f s * mellin g s) := by
  refine (hasMellin_congr fun x _ ↦ ?_).mpr
    (hasMellin_integral_inv_smul_bilinear (ContinuousLinearMap.mul ℂ ℂ) hf hg)
  simp only [mellinConv_def, ContinuousLinearMap.mul_apply', real_smul, ofReal_inv,
    div_eq_inv_mul]

/-- **Bilinear Mellin convolution with an inverse Mellin transform.** Let `L` be a continuous
bilinear map. If `f` is Mellin convergent at the real point `c` and `G` is integrable on the
vertical line `Re s = c`, then for `x > 0` the multiplicative convolution along `L` of `f` with the
inverse Mellin transform of `G` along that line is the inverse Mellin transform of
`s ↦ L(𝓜f(s), G(s))`. The identity holds at every `x > 0`, with no continuity assumption on `f` or
on the convolution. -/
theorem _root_.MellinConvergent.integral_inv_smul_bilinear_mellinInv {E F H : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup H] [NormedSpace ℂ E]
    [NormedSpace ℂ F] [NormedSpace ℂ H] [CompleteSpace E] [CompleteSpace F]
    (L : E →L[ℂ] F →L[ℂ] H) {f : ℝ → E} {G : ℂ → F} {c x : ℝ}
    (hf : MellinConvergent f c) (hG : VerticalIntegrable G c) (hx : 0 < x) :
    ∫ y in Ioi 0, y⁻¹ • L (f y) (mellinInv c G (x / y)) =
      mellinInv c (fun s ↦ L (mellin f s) (G s)) x := by
  -- In logarithmic coordinates this is `Real.convolution_fourierInv_eq` for
  -- `v ↦ e^{-cv} f(e^{-v})`.
  obtain ⟨u, rfl⟩ : ∃ u, x = Real.exp (-u) := ⟨-Real.log x, by rw [neg_neg, Real.exp_log hx]⟩
  have hmellin (ξ : ℝ) : mellin f (c + 2 * Real.pi * ξ * I) =
      𝓕 (fun v : ℝ ↦ Real.exp (-c * v) • f (Real.exp (-v))) ξ := by
    rw [mellin_eq_fourier]
    simp [Real.pi_ne_zero]
  have hF : Integrable fun v : ℝ ↦ Real.exp (-c * v) • f (Real.exp (-v)) :=
    (mellinConvergent_ofReal_iff_integrable_exp_smul f c).mp hf
  have hconv := Real.convolution_fourierInv_eq L hF hG.integrable_two_pi_mul u
  have hlog := ContinuousLinearMap.integral_inv_smul_bilinear_eq_convolution
    (L.bilinearRestrictScalars ℝ ℝ) f (mellinInv c G) u
  simp only [ContinuousLinearMap.bilinearRestrictScalars_apply,
    ContinuousLinearMap.coe_restrictScalars'] at hlog
  rw [hlog, mellinInv_exp_neg_eq_fourierInv]
  simp only [hmellin]
  rw [← hconv, convolution_def, convolution_def, ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
  have he : Real.exp (c * (u - v)) = Real.exp (c * u) * Real.exp (-c * v) := by
    rw [← Real.exp_add]
    ring_nf
  simp only [mellinInv_exp_neg_eq_fourierInv, he]
  simp [mul_smul]

/-- **Mellin convolution with an inverse Mellin transform.** If `f` is Mellin convergent at the
real point `c` and `G` is integrable on the vertical line `Re s = c`, then for `x > 0` the Mellin
convolution of `f` with the inverse Mellin transform of `G` along that line is the inverse Mellin
transform of `s ↦ 𝓜f(s) G(s)`. The identity holds at every `x > 0`, with no continuity assumption
on `f` or on the convolution. -/
theorem _root_.MellinConvergent.mellinConv_mellinInv {f : ℝ → ℂ} {G : ℂ → ℂ} {c x : ℝ}
    (hf : MellinConvergent f c) (hG : VerticalIntegrable G c) (hx : 0 < x) :
    mellinConv f (mellinInv c G) x = mellinInv c (fun s ↦ mellin f s * G s) x := by
  have h := hf.integral_inv_smul_bilinear_mellinInv (ContinuousLinearMap.mul ℂ ℂ) hG hx
  simpa only [mellinConv_def, ContinuousLinearMap.mul_apply', real_smul, ofReal_inv,
    div_eq_inv_mul] using h

/-- The substitution `y = 1/t` turns `mellinConv (fun y ↦ f y⁻¹ / y) h x` into
`∫₀^∞ f(t) h(xt) dt`. -/
theorem mellinConv_comp_inv_div_eq_integral_mul_comp_mul (f h : ℝ → ℂ) (x : ℝ) :
    mellinConv (fun y ↦ f y⁻¹ / y) h x = ∫ t in Ioi 0, f t * h (x * t) := by
  rw [mellinConv_def]
  have he := mellin_comp_inv (fun y => f y * h (x * y)) (-1 : ℂ)
  have hleft : mellin (fun y => f y⁻¹ * h (x * y⁻¹)) (-1) =
      ∫ y in Ioi (0 : ℝ), f y⁻¹ / y * h (x / y) / y := by
    unfold mellin
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y _
    dsimp only
    rw [show (-1 : ℂ) - 1 = -(2 : ℂ) by norm_num, cpow_neg, cpow_two]
    simp only [smul_eq_mul]
    rw [div_eq_mul_inv x y]
    field_simp
  rw [hleft] at he
  simpa only [neg_neg, mellin, sub_self, cpow_zero, one_smul] using he

/-- DLMF 2.5.3–2.5.4: if `𝓜f(1 - z)` and `𝓜h(z)` converge absolutely, then
`I(x) = ∫₀^∞ f(t) h(xt) dt` has the absolutely convergent Mellin transform
`𝓜I(z) = 𝓜f(1 - z) 𝓜h(z)`. -/
theorem hasMellin_integral_mul_comp_mul {f h : ℝ → ℂ} {z : ℂ} (hf : MellinConvergent f (1 - z))
    (hh : MellinConvergent h z) :
    HasMellin (fun x => ∫ t in Ioi 0, f t * h (x * t)) z (mellin f (1 - z) * mellin h z) := by
  have hk : MellinConvergent (fun y : ℝ => f y⁻¹ / y) z := by
    simpa only [smul_eq_mul, div_eq_inv_mul] using mellinConvergent_inv_smul_comp_inv hf
  have he := hasMellin_mellinConv hk hh
  rw [funext (mellinConv_comp_inv_div_eq_integral_mul_comp_mul f h)] at he
  have hmel : mellin (fun y : ℝ => f y⁻¹ / y) z = mellin f (1 - z) := by
    simpa only [smul_eq_mul, div_eq_inv_mul] using mellin_inv_smul_comp_inv f z
  rwa [hmel] at he

/-- The Mellin transform of the autocorrelation `x ↦ ∫₀^∞ conj (h t) g(xt) dt` of `g` against
`h`: if `𝓜g(s)` and `𝓜h(1 - conj s)` converge absolutely, it is
`𝓜g(s) conj (𝓜h(1 - conj s))`, with absolute convergence. -/
theorem hasMellin_integral_conj_mul_comp_mul {g h : ℝ → ℂ} {s : ℂ} (hg : MellinConvergent g s)
    (hh : MellinConvergent h (1 - conj s)) :
    HasMellin (fun x ↦ ∫ t in Ioi 0, conj (h t) * g (x * t)) s
      (mellin g s * conj (mellin h (1 - conj s))) := by
  have hc : MellinConvergent (fun t ↦ conj (h t)) (1 - s) := by
    rwa [mellinConvergent_conj_iff, map_sub, map_one]
  have hm := hasMellin_integral_mul_comp_mul hc hg
  rwa [mellin_conj, map_sub, map_one, mul_comm] at hm

/-- If `f` vanishes on `(0, ∞)` off `[a, b]` with `0 < a` and `h` vanishes off `[c, d]` with
`0 ≤ c`, then `x ↦ ∫₀^∞ f(t) h(xt) dt` vanishes on all of `ℝ` off `[c / b, d / a]`. -/
theorem support_integral_mul_comp_mul_subset_Icc {f h : ℝ → ℂ} {a b c d : ℝ}
    (ha : 0 < a) (hc : 0 ≤ c) (hf : Function.support f ∩ Ioi 0 ⊆ Icc a b)
    (hh : Function.support h ⊆ Icc c d) :
    Function.support (fun x ↦ ∫ t in Ioi 0, f t * h (x * t)) ⊆ Icc (c / b) (d / a) := by
  have hk : Function.support (fun y : ℝ ↦ f y⁻¹ / y) ∩ Ioi 0 ⊆ Icc b⁻¹ a⁻¹ := by
    rintro y ⟨hy, hy₀⟩
    obtain ⟨hl, hu⟩ := hf ⟨(div_ne_zero_iff.mp hy).1, inv_pos.mpr hy₀⟩
    exact ⟨(inv_le_comm₀ hy₀ (ha.trans_le (hl.trans hu))).mp hu, (le_inv_comm₀ ha hy₀).mp hl⟩
  have H := support_mellinConv_subset_Icc hc hk hh
  rwa [funext (mellinConv_comp_inv_div_eq_integral_mul_comp_mul f h), inv_mul_eq_div,
    inv_mul_eq_div] at H

/-- If `h` vanishes on `(0, ∞)` off `[a, b]` with `0 < a` and `g` vanishes off `[c, d]` with
`0 ≤ c`, the cross-correlation `x ↦ ∫₀^∞ conj (h t) g(xt) dt` of `g` against `h` vanishes off
`[c / b, d / a]`. -/
theorem support_integral_conj_mul_comp_mul_subset_Icc {g h : ℝ → ℂ} {a b c d : ℝ}
    (ha : 0 < a) (hc : 0 ≤ c) (hh : Function.support h ∩ Ioi 0 ⊆ Icc a b)
    (hg : Function.support g ⊆ Icc c d) :
    Function.support (fun x ↦ ∫ t in Ioi 0, conj (h t) * g (x * t)) ⊆ Icc (c / b) (d / a) :=
  support_integral_mul_comp_mul_subset_Icc ha hc (fun _ ht ↦ hh ⟨by simpa using ht.1, ht.2⟩) hg

/-- DLMF 2.5.5, the Parseval formula: if `𝓜f(1 - z)` and `𝓜h(z)` converge absolutely on the line
`Re z = c`, their product is integrable along that line, and `I(x) = ∫₀^∞ f(t) h(xt) dt` is
continuous at `x > 0`, then `I(x) = (2πi)⁻¹ ∫_{c-i∞}^{c+i∞} x^{-z} 𝓜f(1 - z) 𝓜h(z) dz`. -/
theorem integral_mul_comp_mul_eq_mellinInv {f h : ℝ → ℂ} {c x : ℝ} (hx : 0 < x)
    (hconv : ∀ z : ℂ, z.re = c → MellinConvergent f (1 - z) ∧ MellinConvergent h z)
    (hint : VerticalIntegrable (fun z => mellin f (1 - z) * mellin h z) c)
    (hcont : ContinuousAt (fun x => ∫ t in Ioi 0, f t * h (x * t)) x) :
    (∫ t in Ioi 0, f t * h (x * t)) =
      mellinInv c (fun z => mellin f (1 - z) * mellin h z) x := by
  set Iv : ℝ → ℂ := fun x => ∫ t in Ioi 0, f t * h (x * t) with hIv
  have hline : ∀ y : ℝ, mellin Iv ((c : ℂ) + y * I) =
      mellin f (1 - ((c : ℂ) + y * I)) * mellin h ((c : ℂ) + y * I) := fun y => by
    have hz := hconv ((c : ℂ) + y * I) (by simp)
    exact (hasMellin_integral_mul_comp_mul hz.1 hz.2).2
  have hIc : MellinConvergent Iv (c : ℂ) := by
    have hz := hconv (c : ℂ) (by simp)
    exact (hasMellin_integral_mul_comp_mul hz.1 hz.2).1
  have hV : VerticalIntegrable (mellin Iv) c := by
    unfold VerticalIntegrable at hint ⊢
    simp only [hline]
    exact hint
  calc (∫ t in Ioi 0, f t * h (x * t)) = Iv x := by rw [hIv]
    _ = mellinInv c (mellin Iv) x := (mellinInv_mellin_eq c Iv hx hIc hV hcont).symm
    _ = _ := by
      unfold mellinInv
      simp only [hline]

/-! ### Multiplicative convolution of measures -/

/-- If the real power `t ↦ t ^ (-σ)` (`Real.rpow`) is integrable for `μ` and for `ν`, and `μ` is
carried by `[0, ∞)`, then `z ↦ z ^ (-σ)` is integrable for `μ ∗ₘ ν`. This is the real power, not
the complex power `z^{-s}`; when `ν` is also carried by `(0, ∞)`, it is the absolute convergence of
the Mellin transform `∫ z^{-s} d(μ ∗ₘ ν)(z)` on `Re s = σ`. -/
theorem integrable_rpow_neg_mconv {σ : ℝ} {μ ν : Measure ℝ} (hμ : μ (Iio 0) = 0)
    (hμσ : Integrable (fun t ↦ t ^ (-σ)) μ) (hνσ : Integrable (fun t ↦ t ^ (-σ)) ν) :
    Integrable (fun z ↦ z ^ (-σ)) (μ ∗ₘ ν) := by
  by_cases hν : SFinite ν
  swap
  · simp [Measure.mconv_eq_zero_of_not_sfinite_right μ hν]
  rw [Measure.mconv, integrable_map_measure (by fun_prop) (by fun_prop)]
  refine (hμσ.mul_prod hνσ).congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (measure_eq_zero_iff_ae_notMem.mp hμ)]
    with p hp
  rw [Function.comp_apply, Real.mul_rpow_of_nonneg_left (not_lt.mp hp)]

/-- **The Mellin transform of a multiplicative convolution.** For s-finite measures `μ`, `ν` on `ℝ`
with `μ` carried by `[0, ∞)`, and every `s : ℂ`,
`∫ z^{-s} d(μ ∗ₘ ν)(z) = ∫ t^{-s} dμ(t) · ∫ t^{-s} dν(t)`. No convergence is assumed. -/
theorem integral_cpow_neg_mconv {μ ν : Measure ℝ} [SFinite μ] [SFinite ν] (hμ : μ (Iio 0) = 0)
    (s : ℂ) :
    ∫ z, (z : ℂ) ^ (-s) ∂(μ ∗ₘ ν) = (∫ t, (t : ℂ) ^ (-s) ∂μ) * ∫ t, (t : ℂ) ^ (-s) ∂ν := by
  rw [Measure.mconv, integral_map (by fun_prop)
    (measurable_ofReal.pow_const (-s)).aestronglyMeasurable, ← integral_prod_mul]
  refine integral_congr_ae ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (measure_eq_zero_iff_ae_notMem.mp hμ)]
    with p hp
  rw [ofReal_mul, ofReal_mul_cpow (not_lt.mp hp)]

end TauCeti
