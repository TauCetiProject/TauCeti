/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.SpectralIntegral
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Maximal real and imaginary spectral components

For a measurable complex symbol, its maximal spectral domain is the intersection
of the real and imaginary component domains. Its spectral integral equals the
real-component integral plus `I` times the imaginary-component integral on this
full common domain. These identities determine the domain and action when
separating a complex spectral integral into its real and imaginary components.

## Main results

* `spectralIntegral_domain_re_inf_im`: equality of the maximal component domains.
* `spectralIntegral_eq_re_add_I_smul_im`: equality of the entire partial maps.
* `spectralIntegral_apply_re_add_I_smul_im`: the corresponding identity on every
  vector in the original spectral domain.

## References

* K. Schmüdgen, *Unbounded Self-adjoint Operators on Hilbert Space*, Chapter 4.
-/

public noncomputable section

open MeasureTheory Filter

namespace TauCeti.ProjValMeasure

variable {X H : Type*} [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [MeasurableSpace X] in
private theorem ofReal_re_add_I_smul_ofReal_im (f : X → ℂ) :
    (fun t => ((f t).re : ℂ)) + Complex.I • (fun t => ((f t).im : ℂ)) = f := by
  funext t
  simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm Complex.I] using
    Complex.re_add_im (f t)

/-- Every vector in the original spectral domain belongs to the real component domain. -/
theorem mem_spectralIntegral_re_domain (P : ProjValMeasure X H) {f : X → ℂ}
    (hf : Measurable f) (x : H) (hx : x ∈ (P.spectralIntegral f hf).domain) :
    x ∈ (P.spectralIntegral (fun t => ((f t).re : ℂ))
      ((Complex.measurable_re.comp hf).complex_ofReal)).domain := by
  exact P.spectralIntegral_domain_le_of_ae_norm_le hf
    ((Complex.measurable_re.comp hf).complex_ofReal) (a := 0) (b := 1)
    (Eventually.of_forall fun t => by simpa using Complex.abs_re_le_norm (f t)) hx

/-- Every vector in the original spectral domain belongs to the imaginary component domain. -/
theorem mem_spectralIntegral_im_domain (P : ProjValMeasure X H) {f : X → ℂ}
    (hf : Measurable f) (x : H) (hx : x ∈ (P.spectralIntegral f hf).domain) :
    x ∈ (P.spectralIntegral (fun t => ((f t).im : ℂ))
      ((Complex.measurable_im.comp hf).complex_ofReal)).domain := by
  exact P.spectralIntegral_domain_le_of_ae_norm_le hf
    ((Complex.measurable_im.comp hf).complex_ofReal) (a := 0) (b := 1)
    (Eventually.of_forall fun t => by simpa using Complex.abs_im_le_norm (f t)) hx

/-- The original maximal domain equals the intersection of the two component domains. -/
theorem spectralIntegral_domain_re_inf_im (P : ProjValMeasure X H) {f : X → ℂ}
    (hf : Measurable f) :
    (P.spectralIntegral f hf).domain =
      (P.spectralIntegral (fun t => ((f t).re : ℂ))
        ((Complex.measurable_re.comp hf).complex_ofReal)).domain ⊓
      (P.spectralIntegral (fun t => ((f t).im : ℂ))
        ((Complex.measurable_im.comp hf).complex_ofReal)).domain := by
  ext x
  simp only [Submodule.mem_inf]
  constructor
  · intro hx
    exact ⟨P.mem_spectralIntegral_re_domain hf x hx,
      P.mem_spectralIntegral_im_domain hf x hx⟩
  · intro hx
    apply (P.mem_spectralIntegral_domain_iff_memLp hf x).2
    have hrlp := (P.mem_spectralIntegral_domain_iff_memLp
      ((Complex.measurable_re.comp hf).complex_ofReal) x).1 hx.1
    have hslp := (P.mem_spectralIntegral_domain_iff_memLp
      ((Complex.measurable_im.comp hf).complex_ofReal) x).1 hx.2
    apply memLp_re_im_iff.mp
    constructor
    · simpa only [Function.comp_apply, RCLike.re_to_complex, Complex.ofReal_re] using hrlp.re
    · simpa only [Function.comp_apply, RCLike.re_to_complex, RCLike.im_to_complex,
        Complex.ofReal_re] using hslp.re

/-- The spectral integral is its real component plus `I` times its imaginary component,
on the full common domain of the components. -/
theorem spectralIntegral_eq_re_add_I_smul_im (P : ProjValMeasure X H) {f : X → ℂ}
    (hf : Measurable f) :
    P.spectralIntegral f hf =
      P.spectralIntegral (fun t => ((f t).re : ℂ))
        ((Complex.measurable_re.comp hf).complex_ofReal) +
      Complex.I • P.spectralIntegral (fun t => ((f t).im : ℂ))
        ((Complex.measurable_im.comp hf).complex_ofReal) := by
  let r : X → ℂ := fun t => ((f t).re : ℂ)
  let s : X → ℂ := fun t => ((f t).im : ℂ)
  have hr : Measurable r := (Complex.measurable_re.comp hf).complex_ofReal
  have hs : Measurable s := (Complex.measurable_im.comp hf).complex_ofReal
  have heq : P.spectralIntegral (r + Complex.I • s) (hr.add (hs.const_smul Complex.I)) =
      P.spectralIntegral f hf :=
    P.spectralIntegral_congr_ae _ hf
      (Eventually.of_forall fun t => congrFun (ofReal_re_add_I_smul_ofReal_im f) t)
  have hle : P.spectralIntegral r hr + Complex.I • P.spectralIntegral s hs ≤
      P.spectralIntegral f hf := by
    have h := P.add_le_spectralIntegral_add hr (hs.const_smul Complex.I)
    rw [P.spectralIntegral_smul (c := Complex.I) Complex.I_ne_zero hs] at h
    exact h.trans (le_of_eq heq)
  symm
  apply LinearPMap.eq_of_le_of_domain_eq hle
  rw [LinearPMap.add_domain, LinearPMap.smul_domain]
  exact (P.spectralIntegral_domain_re_inf_im hf).symm

/-- On every vector in the original spectral domain, the integral is its real-component
value plus `I` times its imaginary-component value; the vector belongs to both component
domains. -/
theorem spectralIntegral_apply_re_add_I_smul_im (P : ProjValMeasure X H) {f : X → ℂ}
    (hf : Measurable f) (x : (P.spectralIntegral f hf).domain) :
    P.spectralIntegral f hf x =
      P.spectralIntegral (fun t => ((f t).re : ℂ))
        ((Complex.measurable_re.comp hf).complex_ofReal)
        ⟨x, P.mem_spectralIntegral_re_domain hf x x.property⟩ +
      Complex.I • P.spectralIntegral (fun t => ((f t).im : ℂ))
        ((Complex.measurable_im.comp hf).complex_ofReal)
        ⟨x, P.mem_spectralIntegral_im_domain hf x x.property⟩ := by
  let R := P.spectralIntegral (fun t => ((f t).re : ℂ))
    ((Complex.measurable_re.comp hf).complex_ofReal)
  let S := P.spectralIntegral (fun t => ((f t).im : ℂ))
    ((Complex.measurable_im.comp hf).complex_ofReal)
  have hx : (x : H) ∈ (R + Complex.I • S).domain := by
    rw [LinearPMap.add_domain, LinearPMap.smul_domain]
    exact ⟨P.mem_spectralIntegral_re_domain hf x x.property,
      P.mem_spectralIntegral_im_domain hf x x.property⟩
  have hval : (R + Complex.I • S) ⟨x, hx⟩ = P.spectralIntegral f hf x :=
    LinearPMap.apply_comp_inclusion
      (le_of_eq (P.spectralIntegral_eq_re_add_I_smul_im hf).symm) ⟨x, hx⟩
  rw [LinearPMap.add_apply, LinearPMap.smul_apply] at hval
  exact hval.symm

end TauCeti.ProjValMeasure
