/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Analysis.Convex.Basic
public import TauCeti.Analysis.MellinTransform.Convolution.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.MellinTransform.Analytic
import TauCeti.Analysis.MellinTransform.StripBounds

/-!
# Mellin moments and convolution on a strip

The Mellin moment of a real kernel `k` at order `p` is `m(p) = ∫_{(0,∞)} u^{-p} k(u) du/u`,
the real part of the Mellin transform of `k` at `-p`. This is the sign convention of
Bingham–Goldie–Teugels.
A measurable kernel is in a Mellin strip about `p` if its Mellin transform converges absolutely
at two orders on either side of `p`. For such a kernel, which may change sign, the logarithmic
kernel `K(s) = e^{-p s} k(e^s)` is integrable against `e^{h |s|}` for some `h > 0`, and `m` is
the Laplace transform of `K` and is continuous near `p`. If moreover `k ≥ 0` on `(0, ∞)` and
`m(p) > 0`, then `m` is strictly convex near `p`. In logarithmic coordinates the weighted real
Mellin convolution becomes an additive convolution.

## Main definitions

* `TauCeti.mellinMoment`, `TauCeti.realMellinConv`, `TauCeti.mellinLogKernel`,
  `TauCeti.IsMellinStrip`: real moments, real convolution, logarithmic kernels and strips.

## Main statements

* `TauCeti.mellinMoment_eq_integral`, `TauCeti.realMellinConv_eq_integral`,
  `TauCeti.measurable_realMellinConv`: real integral formulae and measurability.
* `TauCeti.IsMellinStrip.exists_continuousOn_mellinMoment`: exponential integrability, continuity
  and the Laplace representation for signed kernels.
* `TauCeti.IsMellinStrip.differentiableAt_mellinMoment`,
  `TauCeti.IsMellinStrip.exists_strictConvexOn_mellinMoment`: differentiability, and strict
  convexity for a nonnegative kernel with positive moment.
* `TauCeti.exp_mul_realMellinConv_exp_eq_convolution`: the weighted convolution in logarithmic
  coordinates.
* `TauCeti.mellinMoment_indicator_Ici_one`: the indicator of `[1, ∞)` has moment `1/p` for
  `p > 0`.

## References

* N. H. Bingham, C. M. Goldie and J. L. Teugels, *Regular Variation*, Cambridge University
  Press, 1987, §4.1 and Theorem 4.1.6.
-/

public section

noncomputable section

open MeasureTheory Complex ComplexConjugate Set Filter
open scoped Topology Convolution

namespace TauCeti

/-- The Mellin moment `∫_{(0,∞)} u^{-p} k(u) du/u` of the real kernel `k` at the real order
`p`. It is the real part of Mathlib's `mellin` at `-p`, since Mathlib weights the integral by
`u^{s-1}`, whereas the moment weights it by `u^{-p-1}`. -/
def mellinMoment (k : ℝ → ℝ) (p : ℝ) : ℝ :=
  (mellin (fun t ↦ (k t : ℂ)) (-(p : ℂ))).re

/-- The real Mellin convolution `∫_{(0,∞)} k(u) f(x/u) du/u` of the real kernel `k` and the
real function `f`, evaluated at `x`: the real part of `mellinConv` of their complex embeddings. -/
def realMellinConv (k f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (mellinConv (fun t ↦ (k t : ℂ)) (fun t ↦ (f t : ℂ)) x).re

/-- The weighted logarithmic kernel `K(s) = e^{-p s} k(e^s)` of the real kernel `k` at order
`p`, obtained by substituting `u = e^s`, so that `s ∈ ℝ` and `u > 0`. -/
def mellinLogKernel (k : ℝ → ℝ) (p s : ℝ) : ℝ :=
  Real.exp (-p * s) * k (Real.exp s)

/-- The real kernel `k` is in a Mellin strip about the order `p` if `k` is measurable and, for
some radius `h > 0`, its Mellin transform converges absolutely at `- (p - h)` and `- (p + h)`.
The kernel may change sign. This condition controls the moment near `p`. -/
def IsMellinStrip (k : ℝ → ℝ) (p : ℝ) : Prop :=
  Measurable k ∧ ∃ h > (0 : ℝ),
    MellinConvergent (fun t ↦ (k t : ℂ)) (-((p - h : ℝ) : ℂ)) ∧
      MellinConvergent (fun t ↦ (k t : ℂ)) (-((p + h : ℝ) : ℂ))

/-- The Mellin moment of `k` at order `p` is the real part of its Mellin transform at `-p`. -/
theorem mellinMoment_def (k : ℝ → ℝ) (p : ℝ) :
    mellinMoment k p = (mellin (fun t ↦ (k t : ℂ)) (-(p : ℂ))).re :=
  (rfl) -- Definitional unfolding.

/-- The real Mellin convolution of `k` and `f` at `x` is the real part of their complex
Mellin convolution at `x`. -/
theorem realMellinConv_def (k f : ℝ → ℝ) (x : ℝ) :
    realMellinConv k f x = (mellinConv (fun t ↦ (k t : ℂ)) (fun t ↦ (f t : ℂ)) x).re :=
  (rfl) -- Definitional unfolding.

/-- The logarithmic kernel of `k` at order `p` and point `s` is `e^{-p s} k(e^s)`. -/
@[simp]
theorem mellinLogKernel_apply (k : ℝ → ℝ) (p s : ℝ) :
    mellinLogKernel k p s = Real.exp (-p * s) * k (Real.exp s) :=
  (rfl) -- Definitional unfolding.

/-- `k` is in a Mellin strip about `p` exactly when it is measurable and Mellin convergent at
the negated endpoints of some symmetric interval of positive radius about `p`. -/
theorem isMellinStrip_iff {k : ℝ → ℝ} {p : ℝ} :
    IsMellinStrip k p ↔
      Measurable k ∧ ∃ h > (0 : ℝ),
        MellinConvergent (fun t ↦ (k t : ℂ)) (-((p - h : ℝ) : ℂ)) ∧
          MellinConvergent (fun t ↦ (k t : ℂ)) (-((p + h : ℝ) : ℂ)) :=
  (Iff.rfl) -- Definitional unfolding.

/-- A kernel `k` in a Mellin strip about `p` is measurable. -/
theorem IsMellinStrip.measurable {k : ℝ → ℝ} {p : ℝ} (hs : IsMellinStrip k p) :
    Measurable k :=
  (isMellinStrip_iff.1 hs).1

/-- The Mellin moment of a real kernel `k` at order `p` is `∫_{(0,∞)} t^{-p-1} k(t) dt`.
The extra `-1` in the exponent comes from the multiplicative measure `dt/t`. Both sides are
zero if the integral diverges. -/
theorem mellinMoment_eq_integral (k : ℝ → ℝ) (p : ℝ) :
    mellinMoment k p = ∫ t in Ioi (0 : ℝ), t ^ (-p - 1) * k t := by
  rw [mellinMoment_def, mellin]
  have hfun : (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (-(p : ℂ) - 1) • (k t : ℂ)) =
      ∫ t in Ioi (0 : ℝ), ((t ^ (-p - 1) * k t : ℝ) : ℂ) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    rw [smul_eq_mul, ofReal_mul, ofReal_cpow ht.le, ofReal_sub, ofReal_neg, ofReal_one]
  rw [hfun, integral_complex_ofReal, ofReal_re]

/-- The real Mellin convolution of `k` and `f` at `x` is `∫_{(0,∞)} k(u) f(x/u) / u du`,
where division by `u` gives the multiplicative measure. Both sides are zero if the integral
diverges. -/
theorem realMellinConv_eq_integral (k f : ℝ → ℝ) (x : ℝ) :
    realMellinConv k f x = ∫ u in Ioi (0 : ℝ), k u * f (x / u) / u := by
  rw [realMellinConv_def, mellinConv_def]
  have hfun : (fun u : ℝ ↦ (k u : ℂ) * (f (x / u) : ℂ) / u) =
      fun u : ℝ ↦ ((k u * f (x / u) / u : ℝ) : ℂ) := by
    ext u
    rw [ofReal_div, ofReal_mul]
  rw [hfun, integral_complex_ofReal, ofReal_re]

/-- If the real functions `k` and `f` are measurable, then their real Mellin convolution is
measurable on all of `ℝ`, including where the integral diverges and takes the value zero. -/
theorem measurable_realMellinConv {k f : ℝ → ℝ} (hk : Measurable k) (hf : Measurable f) :
    Measurable (realMellinConv k f) := by
  have hfun : realMellinConv k f =
      fun x ↦ ∫ u in Ioi (0 : ℝ), k u * f (x / u) / u :=
    funext (realMellinConv_eq_integral k f)
  rw [hfun]
  refine StronglyMeasurable.measurable ?_
  refine StronglyMeasurable.integral_prod_right (ν := volume.restrict (Ioi 0)) ?_
  refine Measurable.stronglyMeasurable ?_
  fun_prop

/-- If `k` is measurable, then its logarithmic kernel at any order `p` is measurable. -/
theorem measurable_mellinLogKernel {k : ℝ → ℝ} (hk : Measurable k) (p : ℝ) :
    Measurable (mellinLogKernel k p) := by
  rw [funext (mellinLogKernel_apply k p)]
  fun_prop

private theorem cexp_neg_smul_ofReal_eq_mellinLogKernel (k : ℝ → ℝ) (q s : ℝ) :
    cexp (-(q : ℂ) * s) • (k (Real.exp s) : ℂ) = (mellinLogKernel k q s : ℂ) := by
  rw [smul_eq_mul, mellinLogKernel_apply, ofReal_mul, ofReal_exp, ofReal_mul, ofReal_neg]

/-- The Mellin transform of a real kernel `k` at `-q` is the integral of its logarithmic kernel
at `q`, viewed in `ℂ`. No convergence is required. -/
theorem mellin_ofReal_neg_eq_integral_mellinLogKernel (k : ℝ → ℝ) (q : ℝ) :
    mellin (fun t ↦ (k t : ℂ)) (-(q : ℂ)) =
      ((∫ s : ℝ, mellinLogKernel k q s : ℝ) : ℂ) := by
  rw [mellin_eq_integral_exp_pos_smul, ← integral_complex_ofReal]
  exact congrArg (fun g : ℝ → ℂ ↦ ∫ s : ℝ, g s)
    (funext (cexp_neg_smul_ofReal_eq_mellinLogKernel k q))

/-- The Mellin transform of a real kernel `k` at `-q` converges absolutely exactly when its
logarithmic kernel at `q` is integrable on `ℝ`. -/
theorem mellinConvergent_neg_iff_integrable_mellinLogKernel (k : ℝ → ℝ) (q : ℝ) :
    MellinConvergent (fun t ↦ (k t : ℂ)) (-(q : ℂ)) ↔ Integrable (mellinLogKernel k q) := by
  rw [mellinConvergent_iff_integrable_exp_pos_smul,
    funext (cexp_neg_smul_ofReal_eq_mellinLogKernel k q)]
  exact (Integrable.iff_ofReal (𝕜 := ℂ)).symm

/-- The Mellin moment of `k` at order `q` is the integral of its logarithmic kernel at `q`,
with no convergence hypothesis. -/
theorem mellinMoment_eq_integral_mellinLogKernel (k : ℝ → ℝ) (q : ℝ) :
    mellinMoment k q = ∫ s : ℝ, mellinLogKernel k q s := by
  rw [mellinMoment_def, mellin_ofReal_neg_eq_integral_mellinLogKernel, ofReal_re]

/-- The complex embedding of the Mellin moment of a real kernel `k` at order `p` is the Mellin
transform of `k` at `-p`. Both sides are zero if the integral diverges. -/
theorem ofReal_mellinMoment (k : ℝ → ℝ) (p : ℝ) :
    (mellinMoment k p : ℂ) = mellin (fun t ↦ (k t : ℂ)) (-(p : ℂ)) := by
  rw [mellinMoment_eq_integral_mellinLogKernel, mellin_ofReal_neg_eq_integral_mellinLogKernel]

/-- The complex embedding of the real Mellin convolution of `k` and `f` at `x` is the Mellin
convolution of their complex embeddings. Both sides are zero if the integral diverges. -/
theorem ofReal_realMellinConv (k f : ℝ → ℝ) (x : ℝ) :
    (realMellinConv k f x : ℂ) =
      mellinConv (fun t ↦ (k t : ℂ)) (fun t ↦ (f t : ℂ)) x := by
  -- Conjugation fixes the complex embeddings, hence their Mellin convolution at `x`.
  have hc : conj (mellinConv (fun t ↦ (k t : ℂ)) (fun t ↦ (f t : ℂ)) x) =
      mellinConv (fun t ↦ (k t : ℂ)) (fun t ↦ (f t : ℂ)) x := by
    rw [mellinConv_def, ← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    simp only [map_div₀, map_mul, conj_ofReal]
  rw [realMellinConv_def]
  exact conj_eq_iff_re.mp hc

/-- Shifting the order of the logarithmic kernel of `k` from `p` to `p + r` multiplies the
kernel by `e^{-r s}`. -/
theorem mellinLogKernel_add (k : ℝ → ℝ) (p r s : ℝ) :
    mellinLogKernel k (p + r) s = Real.exp (-r * s) * mellinLogKernel k p s := by
  simp only [mellinLogKernel_apply]
  rw [← mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- For a real kernel `k`, orders `p` and displacement `r`, the moment at `p + r` is the
integral of the logarithmic kernel at `p` weighted by `e^{-r s}`. No convergence is required. -/
theorem mellinMoment_add_eq_integral (k : ℝ → ℝ) (p r : ℝ) :
    mellinMoment k (p + r) = ∫ s : ℝ, Real.exp (-r * s) * mellinLogKernel k p s := by
  simp only [mellinMoment_eq_integral_mellinLogKernel, mellinLogKernel_add]

private theorem mellinMoment_repr (k : ℝ → ℝ) (p x : ℝ) :
    mellinMoment k x = ∫ s : ℝ, Real.exp (-(x - p) * s) * mellinLogKernel k p s := by
  simpa only [add_sub_cancel] using mellinMoment_add_eq_integral k p (x - p)

private theorem neg_mul_le_mul_abs {r s h : ℝ} (hr : |r| ≤ h) : -r * s ≤ h * |s| :=
  calc -r * s ≤ |(-r) * s| := le_abs_self _
    _ = |r| * |s| := by rw [abs_mul, abs_neg]
    _ ≤ h * |s| := mul_le_mul_of_nonneg_right hr (abs_nonneg _)

private theorem IsMellinStrip.exists_majorant {k : ℝ → ℝ} {p : ℝ} (hs : IsMellinStrip k p) :
    ∃ h > (0 : ℝ),
      Integrable (fun s : ℝ ↦ Real.exp (h * |s|) * |mellinLogKernel k p s|) := by
  obtain ⟨hk, h, hh, hL, hR⟩ := isMellinStrip_iff.1 hs
  have hL' := (mellinConvergent_neg_iff_integrable_mellinLogKernel k (p - h)).1 hL
  have hR' := (mellinConvergent_neg_iff_integrable_mellinLogKernel k (p + h)).1 hR
  refine ⟨h, hh, Integrable.mono' (hL'.norm.add hR'.norm) ?_ ?_⟩
  · exact (by fun_prop : Continuous fun s : ℝ ↦ Real.exp (h * |s|)).aestronglyMeasurable.mul
      (continuous_abs.comp_aestronglyMeasurable
        (measurable_mellinLogKernel hk p).aestronglyMeasurable)
  · filter_upwards with s
    simp only [mellinLogKernel_apply, Pi.add_apply, Real.norm_eq_abs, abs_mul, Real.abs_exp,
      abs_abs]
    rw [← mul_assoc, ← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [← Real.exp_add]
    rcases le_total 0 s with hs0 | hs0
    · rw [abs_of_nonneg hs0, show h * s + -p * s = -(p - h) * s by ring]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
    · rw [abs_of_nonpos hs0, show h * -s + -p * s = -(p + h) * s by ring]
      exact le_add_of_nonneg_left (Real.exp_pos _).le

private theorem norm_laplace_le {k : ℝ → ℝ} {p h r : ℝ} (hr : |r| ≤ h) (s : ℝ) :
    ‖Real.exp (-r * s) * mellinLogKernel k p s‖ ≤
      Real.exp (h * |s|) * |mellinLogKernel k p s| := by
  rw [Real.norm_eq_abs, abs_mul, Real.abs_exp]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_mul_le_mul_abs hr)) (abs_nonneg _)

private theorem laplace_aestronglyMeasurable {k : ℝ → ℝ} (hk : Measurable k) (p r : ℝ) :
    AEStronglyMeasurable (fun s : ℝ ↦ Real.exp (-r * s) * mellinLogKernel k p s) :=
  (by fun_prop : Continuous fun s : ℝ ↦ Real.exp (-r * s)).aestronglyMeasurable.mul
    ((measurable_mellinLogKernel hk p).aestronglyMeasurable)

private theorem abs_sub_le_of_mem_Icc {p h q : ℝ} (hq : q ∈ Icc (p - h) (p + h)) :
    |q - p| ≤ h :=
  abs_le.2 ⟨by linarith [hq.1], by linarith [hq.2]⟩

private theorem integrable_laplace_of_majorant {k : ℝ → ℝ} {p h r : ℝ} (hk : Measurable k)
    (hmaj : Integrable (fun s : ℝ ↦ Real.exp (h * |s|) * |mellinLogKernel k p s|))
    (hr : |r| ≤ h) : Integrable (fun s : ℝ ↦ Real.exp (-r * s) * mellinLogKernel k p s) :=
  hmaj.mono' (laplace_aestronglyMeasurable hk p r) (Eventually.of_forall (norm_laplace_le hr))

/-- If `k` is in a Mellin strip about `p`, then its logarithmic kernel at `p` is integrable. -/
theorem IsMellinStrip.integrable_mellinLogKernel {k : ℝ → ℝ} {p : ℝ}
    (hs : IsMellinStrip k p) : Integrable (mellinLogKernel k p) := by
  obtain ⟨h, hh, hmaj⟩ := hs.exists_majorant
  have h0 := integrable_laplace_of_majorant (r := 0) hs.measurable hmaj
    (by simpa only [abs_zero] using hh.le)
  have hfun : (fun s : ℝ ↦ Real.exp (-0 * s) * mellinLogKernel k p s) =
      mellinLogKernel k p := by
    funext s
    simp only [neg_zero, zero_mul, Real.exp_zero, one_mul]
  exact hfun ▸ h0

/-- If the measurable real kernel `k` is in a Mellin strip about `p`, there is `h > 0` such
that `e^{h |s|} |K(s)|` is integrable, where `K` is the logarithmic kernel of `k` at `p`.
The moment is continuous on `[p - h, p + h]`, and for every displacement `r` with `|r| ≤ h`
the Mellin transform at `- (p + r)` converges absolutely and the moment at `p + r` is
`∫ e^{-r s} K(s) ds`. The kernel `k` may change sign. -/
theorem IsMellinStrip.exists_continuousOn_mellinMoment {k : ℝ → ℝ} {p : ℝ}
    (hs : IsMellinStrip k p) :
    ∃ h > (0 : ℝ),
      Integrable (fun s : ℝ ↦ Real.exp (h * |s|) * |mellinLogKernel k p s|) ∧
        ContinuousOn (mellinMoment k) (Icc (p - h) (p + h)) ∧
          ∀ r ∈ Icc (-h) h,
            MellinConvergent (fun t ↦ (k t : ℂ)) (-((p + r : ℝ) : ℂ)) ∧
              mellinMoment k (p + r) =
                ∫ s : ℝ, Real.exp (-r * s) * mellinLogKernel k p s := by
  obtain ⟨h, hh, hmaj⟩ := hs.exists_majorant
  have hk := hs.measurable
  refine ⟨h, hh, hmaj, ?_, fun r hr ↦ ⟨?_, mellinMoment_add_eq_integral k p r⟩⟩
  · refine ContinuousOn.congr (f := fun q ↦
      ∫ s : ℝ, Real.exp (-(q - p) * s) * mellinLogKernel k p s) ?_
      (fun q _ ↦ mellinMoment_repr k p q)
    refine continuousOn_of_dominated
      (bound := fun s ↦ Real.exp (h * |s|) * |mellinLogKernel k p s|)
      (fun q _ ↦ laplace_aestronglyMeasurable hk p (q - p)) ?_ hmaj ?_
    · intro q hq
      exact Eventually.of_forall (norm_laplace_le (abs_sub_le_of_mem_Icc hq))
    · filter_upwards with s
      fun_prop
  · rw [mellinConvergent_neg_iff_integrable_mellinLogKernel,
      funext (mellinLogKernel_add k p r)]
    exact integrable_laplace_of_majorant hk hmaj (abs_le.2 hr)

/-- If `k` is in a Mellin strip about `p`, then the Mellin moment of `k` is differentiable
at `p`. This holds for kernels of either sign. -/
theorem IsMellinStrip.differentiableAt_mellinMoment {k : ℝ → ℝ} {p : ℝ}
    (hs : IsMellinStrip k p) : DifferentiableAt ℝ (mellinMoment k) p := by
  obtain ⟨_, h, hh, hL, hR⟩ := isMellinStrip_iff.1 hs
  have hc : ∀ σ ∈ Ioo (-(p + h)) (-(p - h)),
      MellinConvergent (fun t ↦ (k t : ℂ)) σ := by
    intro σ hσ
    refine MellinConvergent.of_re_mem_Icc (a := -(p + h)) (b := -(p - h)) ?_ ?_ ?_
    · simpa using hR
    · simpa using hL
    · simpa using Ioo_subset_Icc_self hσ
  have hp : (-(p : ℂ)).re ∈ Ioo (-(p + h)) (-(p - h)) := by
    simp only [neg_re, ofReal_re, mem_Ioo]
    constructor <;> linarith
  have hd := (hasDerivAt_mellin hc hp).differentiableAt.restrictScalars ℝ
  rw [funext (mellinMoment_def k)]
  exact Complex.reCLM.differentiableAt.comp p
    (DifferentiableAt.comp (g := mellin fun t ↦ (k t : ℂ)) (f := fun q : ℝ ↦ -(q : ℂ))
      p hd (by fun_prop))

/-- If the real kernel `k` is nonnegative on `(0, ∞)`, then for every order `p` its logarithmic
kernel is nonnegative at every real point `s`. -/
theorem mellinLogKernel_nonneg {k : ℝ → ℝ} {p : ℝ} (hk : ∀ u > 0, 0 ≤ k u) (s : ℝ) :
    0 ≤ mellinLogKernel k p s := by
  rw [mellinLogKernel_apply]
  exact mul_nonneg (Real.exp_pos _).le (hk _ (Real.exp_pos s))

private theorem strictConvexOn_of_majorant {k : ℝ → ℝ} {p h : ℝ}
    (hk : Measurable k) (hnn : ∀ u > 0, 0 ≤ k u)
    (hmaj : Integrable (fun s : ℝ ↦ Real.exp (h * |s|) * |mellinLogKernel k p s|))
    (hsupp : 0 < volume (Function.support (mellinLogKernel k p))) :
    StrictConvexOn ℝ (Ioo (p - h) (p + h)) (mellinMoment k) := by
  have hK := mellinLogKernel_nonneg (p := p) hnn
  refine ⟨convex_Ioo _ _, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  simp only [smul_eq_mul]
  have hz : a*x + b*y ∈ Ioo (p-h) (p+h) := by
    simpa only [smul_eq_mul] using convex_Ioo (p-h) (p+h) hx hy ha.le hb.le hab
  have hint : ∀ z ∈ Ioo (p - h) (p + h),
      Integrable (fun s ↦ Real.exp (-(z - p) * s) * mellinLogKernel k p s) :=
    fun z hz ↦ integrable_laplace_of_majorant hk hmaj
      (abs_sub_le_of_mem_Icc (Ioo_subset_Icc_self hz))
  have hcomb := ((hint x hx).const_mul a).add ((hint y hy).const_mul b)
  set d : ℝ → ℝ := fun s ↦
    (a * (Real.exp (-(x - p) * s) * mellinLogKernel k p s) +
      b * (Real.exp (-(y - p) * s) * mellinLogKernel k p s)) -
      Real.exp (-(a * x + b * y - p) * s) * mellinLogKernel k p s
  have hdiff : Integrable d := hcomb.sub (hint _ hz)
  have harg : ∀ s, a * (-(x - p) * s) + b * (-(y - p) * s) =
      -(a * x + b * y - p) * s := fun s ↦ by linear_combination (p * s) * hab
  have hd : ∀ s, 0 ≤ d s := by
    intro s
    have hc := strictConvexOn_exp.convexOn.2 (mem_univ (-(x - p) * s))
      (mem_univ (-(y - p) * s)) ha.le hb.le hab
    simp only [smul_eq_mul, harg] at hc
    dsimp [d]
    nlinarith [mul_le_mul_of_nonneg_right hc (hK s)]
  have hsub : Set.diff (Function.support (mellinLogKernel k p)) {0} ⊆ Function.support d := by
    intro s hsK
    have hs0 : s ≠ 0 := hsK.2
    have hsK' : mellinLogKernel k p s ≠ 0 := hsK.1
    have hc := strictConvexOn_exp.2 (mem_univ (-(x - p) * s)) (mem_univ (-(y - p) * s))
      (fun heq ↦ hxy <| mul_right_cancel₀ hs0 (by linarith)) ha hb hab
    simp only [smul_eq_mul, harg] at hc
    have hlt := mul_lt_mul_of_pos_right hc (lt_of_le_of_ne (hK s) hsK'.symm)
    apply Function.mem_support.2
    dsimp [d]
    nlinarith
  have hpos : 0 < ∫ s, d s := by
    rw [integral_pos_iff_support_of_nonneg hd hdiff]
    rw [← measure_sdiff_null (s := Function.support (mellinLogKernel k p))
      (t := {0}) (measure_singleton 0)] at hsupp
    exact hsupp.trans_le (measure_mono hsub)
  have hd_eq : ∫ s, d s =
      (∫ s, a * (Real.exp (-(x - p) * s) * mellinLogKernel k p s) +
        b * (Real.exp (-(y - p) * s) * mellinLogKernel k p s)) -
      ∫ s, Real.exp (-(a * x + b * y - p) * s) * mellinLogKernel k p s :=
    integral_sub hcomb (hint _ hz)
  rw [hd_eq] at hpos
  rw [mellinMoment_repr k p x, mellinMoment_repr k p y,
    mellinMoment_repr k p (a * x + b * y), ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((hint x hx).const_mul a) ((hint y hy).const_mul b)]
  simpa only [Pi.add_apply] using sub_pos.1 hpos

/-- If `k` is in a Mellin strip about `p`, `k` is nonnegative on `(0, ∞)`, and the Mellin
moment of `k` at `p` is positive, then the moment is strictly convex on an open symmetric
interval about `p` of some radius `h > 0`. -/
theorem IsMellinStrip.exists_strictConvexOn_mellinMoment {k : ℝ → ℝ} {p : ℝ}
    (hs : IsMellinStrip k p) (hk : ∀ u > 0, 0 ≤ k u) (hp : 0 < mellinMoment k p) :
    ∃ h > (0 : ℝ), StrictConvexOn ℝ (Ioo (p - h) (p + h)) (mellinMoment k) := by
  obtain ⟨h, hh, hmaj⟩ := hs.exists_majorant
  have hKint : Integrable (mellinLogKernel k p) := hs.integrable_mellinLogKernel
  have hsupp : 0 < volume (Function.support (mellinLogKernel k p)) := by
    rw [← integral_pos_iff_support_of_nonneg (mellinLogKernel_nonneg hk) hKint,
      ← mellinMoment_eq_integral_mellinLogKernel]
    exact hp
  exact ⟨h, hh, strictConvexOn_of_majorant hs.measurable hk hmaj hsupp⟩

/-- For real functions `k` and `f`, order `p` and logarithmic point `s`, the real Mellin
convolution at `e^s`, multiplied by `e^{-p s}`, equals the additive convolution of the
logarithmic kernels of `k` and `f` at `p`. No convergence hypothesis is needed. -/
theorem exp_mul_realMellinConv_exp_eq_convolution (k f : ℝ → ℝ) (p s : ℝ) :
    Real.exp (-p * s) * realMellinConv k f (Real.exp s) =
      (mellinLogKernel k p ⋆ mellinLogKernel f p) s := by
  have hfun : (fun v : ℝ ↦ (k (Real.exp v) : ℂ) * (f (Real.exp (s - v)) : ℂ)) =
      fun v : ℝ ↦ ((k (Real.exp v) * f (Real.exp (s - v)) : ℝ) : ℂ) := by
    ext v
    rw [ofReal_mul]
  rw [realMellinConv_def, mellinConv_exp_eq_integral, hfun, integral_complex_ofReal, ofReal_re,
    convolution_def, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, mellinLogKernel_apply]
  rw [mul_mul_mul_comm, ← Real.exp_add]
  congr 2
  ring

/-- For every positive order `p`, the indicator of `[1, ∞)` is in a Mellin strip about `p`. -/
theorem isMellinStrip_indicator_Ici_one {p : ℝ} (hp : 0 < p) :
    IsMellinStrip ((Ici (1 : ℝ)).indicator fun _ ↦ (1 : ℝ)) p :=
  isMellinStrip_iff.2 ⟨measurable_const.indicator measurableSet_Ici, p / 2, half_pos hp,
    (hasMellin_indicator_Ici_one (by linarith)).1,
    (hasMellin_indicator_Ici_one (by linarith)).1⟩

/-- For every positive order `p`, the Mellin moment of the indicator of `[1, ∞)` is `1/p`. -/
theorem mellinMoment_indicator_Ici_one {p : ℝ} (hp : 0 < p) :
    mellinMoment ((Ici (1 : ℝ)).indicator fun _ ↦ (1 : ℝ)) p = 1 / p := by
  rw [mellinMoment_def, (hasMellin_indicator_Ici_one hp).2]
  simp

end TauCeti
