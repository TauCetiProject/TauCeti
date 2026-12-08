/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.SpectralIntegral

/-!
# Maximal real and imaginary spectral components

The original maximal spectral domain is exactly the intersection of the
real and imaginary component domains. Reconstruct the entire partial map
on this natural sum domain before evaluating its original action.

## References

* K. Schmüdgen, *Unbounded Self-adjoint Operators on Hilbert Space*, Chapter 4.
-/

public noncomputable section

open MeasureTheory Filter

namespace TauCeti.ProjValMeasure

variable {X H : Type*} [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Original-domain admission to the real spectral component. -/
theorem mem_spectralIntegral_re_domain (P : ProjValMeasure X H) {f : X → ℂ}
    (hf : Measurable f) (x : H) (hx : x ∈ (P.spectralIntegral f hf).domain) :
    x ∈ (P.spectralIntegral (fun t => ((f t).re : ℂ))
      (Complex.continuous_ofReal.measurable.comp
        (Complex.continuous_re.measurable.comp hf))).domain := by
  have hr : Measurable (fun t => ((f t).re : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (Complex.continuous_re.measurable.comp hf)
  apply (P.mem_spectralIntegral_domain_iff_memLp hr x).2
  exact ((P.mem_spectralIntegral_domain_iff_memLp hf x).1 hx).of_le
    hr.aestronglyMeasurable (Eventually.of_forall fun t => by
      simpa only [Complex.norm_real, Real.norm_eq_abs] using Complex.abs_re_le_norm (f t))

/-- Original-domain admission to the imaginary spectral component. -/
theorem mem_spectralIntegral_im_domain (P : ProjValMeasure X H) {f : X → ℂ}
    (hf : Measurable f) (x : H) (hx : x ∈ (P.spectralIntegral f hf).domain) :
    x ∈ (P.spectralIntegral (fun t => ((f t).im : ℂ))
      (Complex.continuous_ofReal.measurable.comp
        (Complex.continuous_im.measurable.comp hf))).domain := by
  have hs : Measurable (fun t => ((f t).im : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (Complex.continuous_im.measurable.comp hf)
  apply (P.mem_spectralIntegral_domain_iff_memLp hs x).2
  exact ((P.mem_spectralIntegral_domain_iff_memLp hf x).1 hx).of_le
    hs.aestronglyMeasurable (Eventually.of_forall fun t => by
      simpa only [Complex.norm_real, Real.norm_eq_abs] using Complex.abs_im_le_norm (f t))

/-- The original maximal domain equals the intersection of the two component domains. -/
theorem spectralIntegral_domain_re_inf_im (P : ProjValMeasure X H) {f : X → ℂ}
    (hf : Measurable f) :
    (P.spectralIntegral f hf).domain =
      (P.spectralIntegral (fun t => ((f t).re : ℂ))
        (Complex.continuous_ofReal.measurable.comp
          (Complex.continuous_re.measurable.comp hf))).domain ⊓
      (P.spectralIntegral (fun t => ((f t).im : ℂ))
        (Complex.continuous_ofReal.measurable.comp
          (Complex.continuous_im.measurable.comp hf))).domain := by
  let r : X → ℂ := fun t => ((f t).re : ℂ)
  let s : X → ℂ := fun t => ((f t).im : ℂ)
  have hr : Measurable r :=
    Complex.continuous_ofReal.measurable.comp (Complex.continuous_re.measurable.comp hf)
  have hs : Measurable s :=
    Complex.continuous_ofReal.measurable.comp (Complex.continuous_im.measurable.comp hf)
  have hsum : r + Complex.I • s = f := by
    funext t
    simpa only [r, s, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm Complex.I] using
      Complex.re_add_im (f t)
  ext x
  change x ∈ (P.spectralIntegral f hf).domain ↔
    x ∈ (P.spectralIntegral r hr).domain ∧ x ∈ (P.spectralIntegral s hs).domain
  constructor
  · intro hx
    exact ⟨P.mem_spectralIntegral_re_domain hf x hx,
      P.mem_spectralIntegral_im_domain hf x hx⟩
  · intro hx
    apply (P.mem_spectralIntegral_domain_iff_memLp hf x).2
    have hrlp := (P.mem_spectralIntegral_domain_iff_memLp hr x).1 hx.1
    have hslp := (P.mem_spectralIntegral_domain_iff_memLp hs x).1 hx.2
    have hsumlp := hrlp.add (hslp.const_smul Complex.I)
    simpa only [hsum] using hsumlp

/-- Reconstruct the entire original partial map on the natural component sum domain. -/
theorem spectralIntegral_eq_re_add_I_smul_im (P : ProjValMeasure X H) {f : X → ℂ}
    (hf : Measurable f) :
    P.spectralIntegral f hf =
      P.spectralIntegral (fun t => ((f t).re : ℂ))
        (Complex.continuous_ofReal.measurable.comp
          (Complex.continuous_re.measurable.comp hf)) +
      Complex.I • P.spectralIntegral (fun t => ((f t).im : ℂ))
        (Complex.continuous_ofReal.measurable.comp
          (Complex.continuous_im.measurable.comp hf)) := by
  let r : X → ℂ := fun t => ((f t).re : ℂ)
  let s : X → ℂ := fun t => ((f t).im : ℂ)
  have hr : Measurable r :=
    Complex.continuous_ofReal.measurable.comp (Complex.continuous_re.measurable.comp hf)
  have hs : Measurable s :=
    Complex.continuous_ofReal.measurable.comp (Complex.continuous_im.measurable.comp hf)
  have hsum : r + Complex.I • s = f := by
    funext t
    simpa only [r, s, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm Complex.I] using
      Complex.re_add_im (f t)
  have hle : P.spectralIntegral r hr + Complex.I • P.spectralIntegral s hs ≤
      P.spectralIntegral f hf := by
    have h := P.add_le_spectralIntegral_add hr (hs.const_smul Complex.I)
    rw [P.spectralIntegral_smul (c := Complex.I) Complex.I_ne_zero hs] at h
    simpa only [hsum] using h
  symm
  apply LinearPMap.eq_of_le_of_domain_eq hle
  rw [LinearPMap.add_domain, LinearPMap.smul_domain]
  exact (P.spectralIntegral_domain_re_inf_im hf).symm

/-- Evaluate the reconstructed original action only after component-domain admission. -/
theorem spectralIntegral_apply_re_add_I_smul_im (P : ProjValMeasure X H) {f : X → ℂ}
    (hf : Measurable f) (x : (P.spectralIntegral f hf).domain) :
    P.spectralIntegral f hf x =
      P.spectralIntegral (fun t => ((f t).re : ℂ))
        (Complex.continuous_ofReal.measurable.comp
          (Complex.continuous_re.measurable.comp hf))
        ⟨x, P.mem_spectralIntegral_re_domain hf x x.property⟩ +
      Complex.I • P.spectralIntegral (fun t => ((f t).im : ℂ))
        (Complex.continuous_ofReal.measurable.comp
          (Complex.continuous_im.measurable.comp hf))
        ⟨x, P.mem_spectralIntegral_im_domain hf x x.property⟩ := by
  let R := P.spectralIntegral (fun t => ((f t).re : ℂ))
    (Complex.continuous_ofReal.measurable.comp (Complex.continuous_re.measurable.comp hf))
  let S := P.spectralIntegral (fun t => ((f t).im : ℂ))
    (Complex.continuous_ofReal.measurable.comp (Complex.continuous_im.measurable.comp hf))
  have hx : (x : H) ∈ (R + Complex.I • S).domain := by
    rw [LinearPMap.add_domain, LinearPMap.smul_domain]
    exact ⟨P.mem_spectralIntegral_re_domain hf x x.property,
      P.mem_spectralIntegral_im_domain hf x x.property⟩
  have hval : (R + Complex.I • S) ⟨x, hx⟩ = P.spectralIntegral f hf x :=
    (le_of_eq (P.spectralIntegral_eq_re_add_I_smul_im hf).symm).2 rfl
  rw [LinearPMap.add_apply, LinearPMap.smul_apply] at hval
  exact hval.symm

end TauCeti.ProjValMeasure
