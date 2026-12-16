/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convolution
public import TauCeti.Analysis.LaplaceTransform.Basic
public import TauCeti.Probability.Distributions.Levy.Basic
import Mathlib.Analysis.Fourier.Convolution
import TauCeti.Analysis.Complex.ParametricIntegralHolomorphy
import TauCeti.Analysis.Complex.RealIdentity
import TauCeti.Analysis.Fourier.IntegrableUniqueness
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.Probability.Distributions.Levy.Transforms

/-!
# The first-passage kernel and its Laplace transform

For complex `a` the first-passage kernel is

`ψ_a(t) = a / (2√π) · t^{-3/2} · exp (-a² / (4t))`, `t > 0`.

For real `a > 0` it is the density of the first passage time to the level `a` of a Brownian motion
with variance `2t` at time `t`, which is the Lévy law with location `0` and scale `a² / 2`.

In the sector `Re a² > 0`, `Re a > 0`, that is `|arg a| < π / 4`, its Laplace transform converges
absolutely for `Re s ≥ 0` and is `exp (-a √s)`, with the principal square root; at `s = 0` this is
`∫₀^∞ ψ_a = 1`. These exponentials multiply, so the kernels form a semigroup under convolution on
`(0, ∞)`: `ψ_a ∗ ψ_b = ψ_{a+b}`.

The transform is computed first for real `a, s > 0`, from the moment-generating function of the
Lévy law. Writing `a = √w`, the transform is holomorphic in `w` and in `s` on the right half-plane,
and the identity theorem is applied in each variable; the line `Re s = 0` follows by continuity.
On that line the transform is a Fourier transform, and the semigroup law follows from the
uniqueness of the Fourier transform, since both sides are continuous.

## Main definitions and results

* `TauCeti.firstPassageKernel`: the kernel `ψ_a`, for complex `a`.
* `TauCeti.firstPassageKernel_ofReal_eq_levyPDFReal`: for real `a ≥ 0` and `t ≥ 0` it is the
  density of the Lévy law with location `0` and scale `a² / 2`.
* `TauCeti.continuousOn_firstPassageKernel`: for `Re a² > 0` it is continuous on `[0, ∞)`, with
  value `0` at `0`.
* `TauCeti.hasLaplace_firstPassageKernel`: the Laplace transform of `ψ_a` is `exp (-a √s)`,
  for `Re s ≥ 0`.
* `TauCeti.posConvolution_firstPassageKernel`: `ψ_a ∗ ψ_b = ψ_{a+b}` on `(0, ∞)`.

## References

* G. Doetsch, *Introduction to the Theory and Application of the Laplace Transformation*, Springer
  (1974), §11, (3), pp. 56–57, and the table of transforms, p. 320, no. 49.
* The transform at real `a` and the semigroup law are also in B. Braams, `lean-SFIT`
  (<https://github.com/bjbraams/lean-SFIT>), files `SFIT/Laplace/HeatKernel.lean` and
  `SFIT/Laplace/HeatConvolution.lean`, from which the statements here are adapted.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped FourierTransform Real Topology

namespace TauCeti

/-! ### The kernel -/

/-- The first-passage kernel `ψ_a(t) = a / (2√π) · t^{-3/2} · exp (-a² / (4t))`, for complex `a`.
Only its values at `t > 0` are meaningful; at `t = 0` it is `0`. -/
def firstPassageKernel (a : ℂ) (t : ℝ) : ℂ :=
  a / (2 * (√π : ℂ)) * (t : ℂ) ^ (-(3 / 2 : ℂ)) * cexp (-a ^ 2 / (4 * t))

/-- The defining formula of the first-passage kernel. -/
theorem firstPassageKernel_def (a : ℂ) (t : ℝ) :
    firstPassageKernel a t =
      a / (2 * (√π : ℂ)) * (t : ℂ) ^ (-(3 / 2 : ℂ)) * cexp (-a ^ 2 / (4 * t)) :=
  (rfl)

/-- The first-passage kernel of level `0` vanishes. -/
@[simp]
theorem firstPassageKernel_zero_left (t : ℝ) : firstPassageKernel 0 t = 0 := by
  simp [firstPassageKernel_def]

/-- The first-passage kernel vanishes at time `0`. -/
@[simp]
theorem firstPassageKernel_zero_right (a : ℂ) : firstPassageKernel a 0 = 0 := by
  simp [firstPassageKernel_def, zero_cpow]

/-- For real `a` and `t ≥ 0` the first-passage kernel is real. -/
theorem firstPassageKernel_ofReal (a : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    firstPassageKernel a t =
      ((a / (2 * √π) * t ^ (-(3 / 2 : ℝ)) * Real.exp (-a ^ 2 / (4 * t)) : ℝ) : ℂ) := by
  rw [firstPassageKernel_def]
  push_cast [ofReal_cpow ht]
  with_reducible rfl

/-- For real `a ≥ 0` the first-passage kernel is, on `[0, ∞)`, the density of the Lévy law with
location `0` and scale `a² / 2`. -/
theorem firstPassageKernel_ofReal_eq_levyPDFReal {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) :
    firstPassageKernel a t = Probability.levyPDFReal 0 (a ^ 2 / 2) t := by
  rcases ht.eq_or_lt with rfl | ht
  · simp
  have hsqrt : √(a ^ 2 / 2 / (2 * π)) = a / (2 * √π) := by
    rw [show a ^ 2 / 2 / (2 * π) = (a / 2) ^ 2 / π by ring, Real.sqrt_div (sq_nonneg _),
      Real.sqrt_sq (by positivity), div_div]
  have hexp : -(a ^ 2 / 2) / (2 * t) = -a ^ 2 / (4 * t) := by ring
  rw [firstPassageKernel_ofReal a ht.le, Probability.levyPDFReal_of_lt ht, hsqrt, sub_zero, hexp]

/-- `|t^{-3/2} e^{-w / (4t)}| = t^{-3/2} e^{-(Re w) / (4t)}` for `t ≥ 0`. -/
private theorem norm_cpow_mul_cexp (w : ℂ) {t : ℝ} (ht : 0 ≤ t) :
    ‖(t : ℂ) ^ (-(3 / 2 : ℂ)) * cexp (-w / (4 * t))‖ =
      t ^ (-(3 / 2 : ℝ)) * Real.exp (-w.re / (4 * t)) := by
  rcases ht.eq_or_lt with rfl | ht
  · norm_num
  have hre : (-w / (4 * t)).re = -w.re / (4 * t) := by
    rw [← neg_re, ← div_ofReal_re]
    push_cast
    with_reducible rfl
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ht, norm_exp, hre]
  norm_num

/-- The modulus of the first-passage kernel at `t ≥ 0`. -/
theorem norm_firstPassageKernel (a : ℂ) {t : ℝ} (ht : 0 ≤ t) :
    ‖firstPassageKernel a t‖ =
      ‖a‖ / (2 * √π) * t ^ (-(3 / 2 : ℝ)) * Real.exp (-(a ^ 2).re / (4 * t)) := by
  rw [firstPassageKernel_def, mul_assoc, norm_mul, norm_cpow_mul_cexp _ ht, norm_div, norm_mul,
    norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg π), norm_ofNat, mul_assoc]

/-- If `Re a² > 0` then `|ψ_a(t)| ≤ C √t` on `[0, ∞)`. -/
private theorem exists_norm_firstPassageKernel_le {a : ℂ} (ha : 0 < (a ^ 2).re) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → ‖firstPassageKernel a t‖ ≤ C * t ^ (1 / 2 : ℝ) := by
  set c := (a ^ 2).re
  refine ⟨‖a‖ / (2 * √π) * (32 / c ^ 2), by positivity, fun t ht ↦ ?_⟩
  rcases ht.eq_or_lt with rfl | ht
  · simp
  have hexp : Real.exp (-c / (4 * t)) ≤ 32 / c ^ 2 * t ^ 2 := by
    calc Real.exp (-c / (4 * t)) = (Real.exp (c / (4 * t)))⁻¹ := by rw [neg_div, Real.exp_neg]
      _ ≤ ((c / (4 * t)) ^ 2 / (2 : ℕ).factorial)⁻¹ := by
        gcongr
        exact Real.pow_div_factorial_le_exp _ (by positivity) 2
      _ = 32 / c ^ 2 * t ^ 2 := by
        rw [Nat.factorial_two]
        field_simp
        norm_num
  have hpow : t ^ (-(3 / 2 : ℝ)) * t ^ 2 = t ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_two, ← Real.rpow_add ht]
    norm_num
  calc ‖firstPassageKernel a t‖
      = ‖a‖ / (2 * √π) * t ^ (-(3 / 2 : ℝ)) * Real.exp (-c / (4 * t)) :=
        norm_firstPassageKernel a ht.le
    _ ≤ ‖a‖ / (2 * √π) * t ^ (-(3 / 2 : ℝ)) * (32 / c ^ 2 * t ^ 2) := by gcongr
    _ = ‖a‖ / (2 * √π) * (32 / c ^ 2) * (t ^ (-(3 / 2 : ℝ)) * t ^ 2) := by ring
    _ = ‖a‖ / (2 * √π) * (32 / c ^ 2) * t ^ (1 / 2 : ℝ) := by rw [hpow]

/-- If `Re a² > 0` then `ψ_a` is bounded on `[0, ∞)`. -/
private theorem exists_norm_firstPassageKernel_le_const {a : ℂ} (ha : 0 < (a ^ 2).re) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → ‖firstPassageKernel a t‖ ≤ C := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_firstPassageKernel_le ha
  refine ⟨max C (‖a‖ / (2 * √π)), hC0.trans (le_max_left _ _), fun t ht ↦ ?_⟩
  rcases le_total t 1 with ht1 | ht1
  · exact ((hC t ht).trans (mul_le_of_le_one_right hC0
      (Real.rpow_le_one ht ht1 (by norm_num)))).trans (le_max_left _ _)
  · have hexp : Real.exp (-(a ^ 2).re / (4 * t)) ≤ 1 := Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (by positivity))
    have hpow : t ^ (-(3 / 2 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht1 (by norm_num)
    rw [norm_firstPassageKernel a ht]
    exact ((mul_le_of_le_one_right (by positivity) hexp).trans
      (mul_le_of_le_one_right (by positivity) hpow)).trans (le_max_right _ _)

/-- For `Re a² > 0` the first-passage kernel is continuous on `[0, ∞)`; its value at `0` is `0`. -/
theorem continuousOn_firstPassageKernel {a : ℂ} (ha : 0 < (a ^ 2).re) :
    ContinuousOn (firstPassageKernel a) (Ici 0) := by
  intro t ht
  rcases (mem_Ici.mp ht).eq_or_lt with rfl | ht
  · obtain ⟨C, -, hC⟩ := exists_norm_firstPassageKernel_le ha
    have hlim : Tendsto (fun t : ℝ ↦ C * t ^ (1 / 2 : ℝ)) (𝓝[≥] 0) (𝓝 0) := by
      have h := ((Real.continuous_rpow_const (q := 1 / 2) (by norm_num)).tendsto 0).const_mul C
      rw [Real.zero_rpow (by norm_num), mul_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    rw [ContinuousWithinAt, firstPassageKernel_zero_right]
    exact squeeze_zero_norm' (eventually_mem_nhdsWithin.mono hC) hlim
  · have h0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
    have hpow : ContinuousAt (fun t : ℝ ↦ (t : ℂ) ^ (-(3 / 2 : ℂ))) t :=
      continuous_ofReal.continuousAt.cpow continuousAt_const (ofReal_mem_slitPlane.mpr ht)
    have hexp : ContinuousAt (fun t : ℝ ↦ cexp (-a ^ 2 / (4 * t))) t := by
      fun_prop (disch := simp [h0])
    rw [funext (firstPassageKernel_def a)]
    exact ((continuousAt_const.mul hpow).mul hexp).continuousWithinAt

/-! ### The Laplace transform -/

/-- The integrand `e^{-st} t^{-3/2} e^{-w / (4t)}` of the transform, as a function of `t`, is
measurable on `(0, ∞)`. -/
private theorem aestronglyMeasurable_integrand (s w : ℂ) :
    AEStronglyMeasurable
      (fun t : ℝ ↦ cexp (-s * t) • ((t : ℂ) ^ (-(3 / 2 : ℂ)) * cexp (-w / (4 * t))))
      (volume.restrict (Ioi 0)) :=
  Measurable.aestronglyMeasurable (by fun_prop)

/-- The majorant `t^{-3/2} e^{-c / (4t)}` of the integrand of the transform, for `0 ≤ Re s` and
`c ≤ Re w`. -/
private theorem norm_integrand_le {s w : ℂ} {c t : ℝ} (hs : 0 ≤ s.re) (hw : c ≤ w.re)
    (ht : 0 ≤ t) :
    ‖cexp (-s * t) • ((t : ℂ) ^ (-(3 / 2 : ℂ)) * cexp (-w / (4 * t)))‖ ≤
      t ^ (-(3 / 2 : ℝ)) * Real.exp (-c / (4 * t)) := by
  have hexp : ‖cexp (-s * t)‖ ≤ 1 := by
    rw [norm_exp, Real.exp_le_one_iff]
    simpa using mul_nonneg hs ht
  rw [norm_smul, norm_cpow_mul_cexp w ht]
  refine (mul_le_of_le_one_left (by positivity) hexp).trans ?_
  gcongr

/-- The majorant `t^{-3/2} e^{-c / (4t)}` is integrable on `(0, ∞)` for `c > 0`: it is a multiple
of a Lévy density. -/
private theorem integrable_majorant {c : ℝ} (hc : 0 < c) :
    Integrable (fun t : ℝ ↦ t ^ (-(3 / 2 : ℝ)) * Real.exp (-c / (4 * t)))
      (volume.restrict (Ioi 0)) := by
  have hdens : Integrable (Probability.levyPDFReal 0 (c / 2)) :=
    .of_integral_ne_zero (by simp [Probability.integral_levyPDFReal_eq_one (half_pos hc)])
  have : √(c / 2 / (2 * π)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  refine IntegrableOn.congr_fun (hdens.integrableOn.const_mul (√(c / 2 / (2 * π)))⁻¹)
    (fun t ht ↦ ?_) measurableSet_Ioi
  have hexp : -(c / 2) / (2 * t) = -c / (4 * t) := by ring
  simp only [Probability.levyPDFReal_of_lt (mem_Ioi.mp ht), sub_zero, hexp]
  field_simp

/-- For `Re s ≥ 0` and `Re w > 0` the transform of `t^{-3/2} e^{-w / (4t)}` converges absolutely
at `s`. -/
private theorem integrable_integrand {s w : ℂ} (hs : 0 ≤ s.re) (hw : 0 < w.re) :
    Integrable (fun t : ℝ ↦ cexp (-s * t) • ((t : ℂ) ^ (-(3 / 2 : ℂ)) * cexp (-w / (4 * t))))
      (volume.restrict (Ioi 0)) :=
  (integrable_majorant hw).mono' (aestronglyMeasurable_integrand s w)
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ ht ↦ norm_integrand_le hs le_rfl (le_of_lt ht))

/-- The transform of `t^{-3/2} e^{-w / (4t)}` at `s`, normalized by `√w / (2√π)`. -/
private def normalizedTransform (s w : ℂ) : ℂ :=
  w ^ (1 / 2 : ℂ) / (2 * (√π : ℂ)) *
    ∫ t in Ioi (0 : ℝ), cexp (-s * t) • ((t : ℂ) ^ (-(3 / 2 : ℂ)) * cexp (-w / (4 * t)))

/-- The moment-generating function of the Lévy law gives the transform at real `s ≥ 0` and
`w > 0`. -/
private theorem normalizedTransform_ofReal {s w : ℝ} (hs : 0 ≤ s) (hw : 0 < w) :
    normalizedTransform s w = cexp (-((w : ℂ) ^ (1 / 2 : ℂ) * (s : ℂ) ^ (1 / 2 : ℂ))) := by
  have hsqrt {x : ℝ} (hx : 0 ≤ x) : (x : ℂ) ^ (1 / 2 : ℂ) = (√x : ℂ) := by
    rw [Real.sqrt_eq_rpow, ofReal_cpow hx]
    norm_num
  have hmgf := Probability.mgf_id_levyMeasure (half_pos hw) 0 (neg_nonpos.mpr hs)
  rw [ProbabilityTheory.mgf, Probability.levyMeasure_eq_withDensity,
    funext (Probability.levyPDF_eq_ofReal 0 (w / 2)), MeasureTheory.integral_withDensity_ofReal
      (Probability.measurable_levyPDFReal 0 (w / 2)).aemeasurable
      (ae_of_all _ (Probability.levyPDFReal_nonneg 0 (w / 2))),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi 0) fun t ht ↦ by
      rw [Probability.levyPDFReal_of_le (notMem_Ioi.mp ht), zero_smul]] at hmgf
  have hval : -2 * (w / 2) * -s = w * s := by ring
  rw [zero_mul, zero_sub, hval, Real.sqrt_mul hw.le] at hmgf
  rw [hsqrt hs, hsqrt hw.le, ← ofReal_mul, ← ofReal_neg, ← ofReal_exp, ← hmgf,
    ← integral_complex_ofReal, normalizedTransform, hsqrt hw.le, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  have h := firstPassageKernel_ofReal_eq_levyPDFReal (Real.sqrt_nonneg w) ht.le
  rw [Real.sq_sqrt hw.le, firstPassageKernel_def, ← ofReal_pow, Real.sq_sqrt hw.le] at h
  simp only [smul_eq_mul, id_eq, ofReal_mul, ← h, ofReal_exp, ofReal_neg]
  ring

/-- The transform for `Re s > 0`, by analytic continuation in `w` and then in `s`. -/
private theorem eqOn_normalizedTransform {w : ℂ} (hw : 0 < w.re) :
    EqOn (fun s ↦ normalizedTransform s w)
      (fun s ↦ cexp (-(w ^ (1 / 2 : ℂ) * s ^ (1 / 2 : ℂ)))) {s | 0 < s.re} := by
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const continuous_re
  have hconn : IsPreconnected {z : ℂ | 0 < z.re} := (convex_halfSpace_re_gt 0).isPreconnected
  have hone : ((1 : ℝ) : ℂ) ∈ {z : ℂ | 0 < z.re} := by simp
  have hpos : ∀ᶠ t : ℝ in 𝓝[≠] 1, 0 < t :=
    eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds one_pos)
  have hroot : DifferentiableOn ℂ (fun z : ℂ ↦ z ^ (1 / 2 : ℂ)) {z | 0 < z.re} :=
    differentiableOn_id.cpow_const fun z hz ↦ Or.inl hz
  have hright {t : ℝ} (ht : 0 < t) :
      DifferentiableOn ℂ (normalizedTransform t) {w | 0 < w.re} := by
    refine (hroot.div_const _).mul (analyticOnNhd_integral_of_dominated hopen
      (fun w _ ↦ aestronglyMeasurable_integrand t w) (fun w (hw : 0 < w.re) ↦ ?_)
      (Eventually.of_forall fun u ↦ by fun_prop)).differentiableOn
    refine ⟨{z | w.re / 2 < z.re}, (isOpen_lt continuous_const continuous_re).mem_nhds
      (half_lt_self hw), _, integrable_majorant (half_pos hw), ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu z hz
    exact norm_integrand_le (by simpa using ht.le) (le_of_lt hz) (le_of_lt hu)
  have hleft : DifferentiableOn ℂ (fun s ↦ normalizedTransform s w) {s | 0 < s.re} :=
    (differentiableOn_of_hasLaplace_re_gt fun _ hs ↦
      (integrable_integrand (le_of_lt hs) hw).hasLaplace).const_mul _
  -- continuation in `w` at a fixed real `s > 0`, then in `s`
  have hreal {t : ℝ} (ht : 0 < t) : normalizedTransform t w =
      cexp (-(w ^ (1 / 2 : ℂ) * (t : ℂ) ^ (1 / 2 : ℂ))) :=
    (hright ht).eqOn_of_frequently_ofReal_eq (hroot.mul_const _).neg.cexp hopen hconn hone
      (hpos.mono fun _ hu ↦ normalizedTransform_ofReal ht.le hu).frequently hw
  exact hleft.eqOn_of_frequently_ofReal_eq (hroot.const_mul _).neg.cexp hopen hconn hone
    (hpos.mono fun _ hu ↦ hreal hu).frequently

/-- The transform for `Re s ≥ 0`, by continuity up to the line `Re s = 0`. -/
private theorem normalizedTransform_eq {s w : ℂ} (hs : 0 ≤ s.re) (hw : 0 < w.re) :
    normalizedTransform s w = cexp (-(w ^ (1 / 2 : ℂ) * s ^ (1 / 2 : ℂ))) := by
  have hleft : ContinuousOn (fun s ↦ normalizedTransform s w) {s | 0 ≤ s.re} := by
    refine (continuousOn_setIntegral_cexp_neg_mul_smul ?_).const_mul _
    simpa [IntegrableOn] using integrable_integrand (s := 0) le_rfl hw
  have hright : ContinuousOn (fun s : ℂ ↦ cexp (-(w ^ (1 / 2 : ℂ) * s ^ (1 / 2 : ℂ))))
      {s | 0 ≤ s.re} := fun s hs ↦
    ((continuousAt_cpow_const_of_re_pos (Or.inl hs) (by norm_num)).const_mul _).neg.cexp
      |>.continuousWithinAt
  exact EqOn.of_subset_closure (eqOn_normalizedTransform hw) hleft hright
    (ofPred_subset_ofPred.mpr fun _ hs ↦ hs.le) (closure_setOfPred_lt_re 0).ge hs

/-- **The Laplace transform of the first-passage kernel.** For `Re a² > 0`, `Re a > 0` and
`Re s ≥ 0` the transform of `ψ_a` converges absolutely at `s` and equals `exp (-a √s)`, with the
principal square root. In particular `∫₀^∞ ψ_a = 1`. -/
theorem hasLaplace_firstPassageKernel {a s : ℂ} (ha : 0 < (a ^ 2).re) (ha' : 0 < a.re)
    (hs : 0 ≤ s.re) :
    HasLaplace (firstPassageKernel a) s (cexp (-(a * s ^ (1 / 2 : ℂ)))) := by
  have hroot : (a ^ 2) ^ (1 / 2 : ℂ) = a := by
    have h := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl ha'))
    simpa using pow_cpow_nat_inv (x := a) (n := 2) (by simpa using h.1) (by simpa using h.2.le)
  have hfun (t : ℝ) : cexp (-s * t) • firstPassageKernel a t = a / (2 * (√π : ℂ)) *
      (cexp (-s * t) • ((t : ℂ) ^ (-(3 / 2 : ℂ)) * cexp (-a ^ 2 / (4 * t)))) := by
    simp only [firstPassageKernel_def, smul_eq_mul]
    ring
  refine HasLaplace.intro ?_ ?_
  · simpa only [hfun] using (integrable_integrand hs ha).const_mul _
  · have h := normalizedTransform_eq hs ha
    rw [normalizedTransform, hroot] at h
    simpa only [hfun, integral_const_mul] using h

/-! ### The convolution semigroup -/

/-- For `Re a² > 0` the extension of `ψ_a` by `0` to the line is continuous. -/
private theorem continuous_indicator_firstPassageKernel {a : ℂ} (ha : 0 < (a ^ 2).re) :
    Continuous (indicator (Ioi 0) (firstPassageKernel a)) :=
  continuous_indicator (by simp) (by simpa using continuousOn_firstPassageKernel ha)

private theorem integrable_indicator_firstPassageKernel {a : ℂ} (ha : 0 < (a ^ 2).re) :
    Integrable (indicator (Ioi 0) (firstPassageKernel a)) := by
  refine (integrable_indicator_iff measurableSet_Ioi).mpr ?_
  rw [IntegrableOn, funext (firstPassageKernel_def a)]
  simpa [mul_assoc] using (integrable_integrand (s := 0) le_rfl ha).const_mul (a / (2 * (√π : ℂ)))

private theorem bddAbove_norm_indicator_firstPassageKernel {a : ℂ} (ha : 0 < (a ^ 2).re) :
    BddAbove (range fun t ↦ ‖indicator (Ioi 0) (firstPassageKernel a) t‖) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_firstPassageKernel_le_const ha
  refine ⟨C, forall_mem_range.mpr fun t ↦ ?_⟩
  by_cases ht : t ∈ Ioi 0
  · simpa only [indicator_of_mem ht] using hC t (le_of_lt ht)
  · simpa only [indicator_of_notMem ht, norm_zero] using hC0

/-- The Fourier transform of `ψ_a`, extended by `0`, is its Laplace transform on `Re s = 0`. -/
private theorem fourier_indicator_firstPassageKernel {a : ℂ} (ha : 0 < (a ^ 2).re)
    (ha' : 0 < a.re) (ξ : ℝ) :
    𝓕 (indicator (Ioi 0) (firstPassageKernel a)) ξ =
      cexp (-(a * (2 * π * ξ * I) ^ (1 / 2 : ℂ))) := by
  rw [← (hasLaplace_firstPassageKernel ha ha' (s := 2 * π * ξ * I) (by simp)).integral_eq,
    Real.fourier_real_eq_integral_exp_smul, ← integral_indicator measurableSet_Ioi]
  congr 1 with t
  by_cases ht : t ∈ Ioi 0
  · rw [indicator_of_mem ht, indicator_of_mem ht]
    congr 2
    push_cast
    ring
  · rw [indicator_of_notMem ht, indicator_of_notMem ht, smul_zero]

/-- **The convolution semigroup of first-passage kernels.** For `a` and `b` in the sector
`Re z² > 0`, `Re z > 0`, which contains the positive reals, `ψ_a ∗ ψ_b = ψ_{a+b}` on `[0, ∞)`;
at `0` both sides are `0`. -/
theorem posConvolution_firstPassageKernel {a b : ℂ} (ha : 0 < (a ^ 2).re) (ha' : 0 < a.re)
    (hb : 0 < (b ^ 2).re) (hb' : 0 < b.re) {t : ℝ} (ht : 0 ≤ t) :
    posConvolution (firstPassageKernel a) (firstPassageKernel b)
        (ContinuousLinearMap.mul ℝ ℂ) volume t = firstPassageKernel (a + b) t := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [posConvolution]
  have hab' : 0 < (a + b).re := add_pos ha' hb'
  -- the sector is `|Im z| < Re z`, so it is closed under addition
  have hab : 0 < ((a + b) ^ 2).re := by
    have hre (z : ℂ) : (z ^ 2).re = z.re ^ 2 - z.im ^ 2 := by simp [sq]
    have ha₁ := abs_lt.mp (abs_lt_of_sq_lt_sq (sub_pos.mp (hre a ▸ ha)) ha'.le)
    have hb₁ := abs_lt.mp (abs_lt_of_sq_lt_sq (sub_pos.mp (hre b ▸ hb)) hb'.le)
    rw [hre, sub_pos]
    refine sq_lt_sq' ?_ ?_ <;> rw [add_re, add_im] <;> linarith
  have hia := integrable_indicator_firstPassageKernel ha
  have hib := integrable_indicator_firstPassageKernel hb
  -- both sides, extended by `0`, are continuous and integrable with the same Fourier transform
  have hconv : convolution (indicator (Ioi 0) (firstPassageKernel a))
      (indicator (Ioi 0) (firstPassageKernel b)) (ContinuousLinearMap.mul ℂ ℂ) =
      indicator (Ioi 0) (firstPassageKernel (a + b)) := by
    refine (Continuous.ae_eq_iff_eq volume
      ((bddAbove_norm_indicator_firstPassageKernel hb).continuous_convolution_right_of_integrable
        _ hia (continuous_indicator_firstPassageKernel hb))
      (continuous_indicator_firstPassageKernel hab)).mp
      ((hia.integrable_convolution _ hib).ae_eq_of_fourier_eq
        (integrable_indicator_firstPassageKernel hab) (funext fun ξ ↦ ?_))
    rw [Real.fourier_mul_convolution_eq hia hib, fourier_indicator_firstPassageKernel ha ha',
      fourier_indicator_firstPassageKernel hb hb', fourier_indicator_firstPassageKernel hab hab',
      ← Complex.exp_add]
    congr 1
    ring
  have h := congrFun hconv t
  rw [indicator_of_mem ht] at h
  rw [posConvolution_eq_convolution_indicator _ _ _ volume]
  simpa only [convolution_def, ContinuousLinearMap.mul_apply'] using h

end TauCeti
