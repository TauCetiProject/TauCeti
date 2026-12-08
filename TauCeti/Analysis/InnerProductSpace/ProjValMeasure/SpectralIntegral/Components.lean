/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.SpectralIntegral
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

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

private theorem measurable_ofReal_re_comp {f : X → ℂ} (hf : Measurable f) :
    Measurable (fun t => ((f t).re : ℂ)) :=
  Complex.continuous_ofReal.measurable.comp (Complex.continuous_re.measurable.comp hf)

private theorem measurable_ofReal_im_comp {f : X → ℂ} (hf : Measurable f) :
    Measurable (fun t => ((f t).im : ℂ)) :=
  Complex.continuous_ofReal.measurable.comp (Complex.continuous_im.measurable.comp hf)

omit [MeasurableSpace X] in
private theorem ofReal_re_add_I_smul_ofReal_im (f : X → ℂ) :
    (fun t => ((f t).re : ℂ)) + Complex.I • (fun t => ((f t).im : ℂ)) = f := by
  funext t
  simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm Complex.I] using
    Complex.re_add_im (f t)

/-- Original-domain admission to the real spectral component. -/
theorem mem_spectralIntegral_re_domain (P : ProjValMeasure X H) {f : X → ℂ}
    (hf : Measurable f) (x : H) (hx : x ∈ (P.spectralIntegral f hf).domain) :
    x ∈ (P.spectralIntegral (fun t => ((f t).re : ℂ))
      (Complex.continuous_ofReal.measurable.comp
          (Complex.continuous_re.measurable.comp hf))).domain := by
  apply (P.mem_spectralIntegral_domain_iff_memLp (measurable_ofReal_re_comp hf) x).2
  exact ((P.mem_spectralIntegral_domain_iff_memLp hf x).1 hx).re.ofReal

/-- Original-domain admission to the imaginary spectral component. -/
theorem mem_spectralIntegral_im_domain (P : ProjValMeasure X H) {f : X → ℂ}
    (hf : Measurable f) (x : H) (hx : x ∈ (P.spectralIntegral f hf).domain) :
    x ∈ (P.spectralIntegral (fun t => ((f t).im : ℂ))
      (Complex.continuous_ofReal.measurable.comp
          (Complex.continuous_im.measurable.comp hf))).domain := by
  apply (P.mem_spectralIntegral_domain_iff_memLp (measurable_ofReal_im_comp hf) x).2
  exact ((P.mem_spectralIntegral_domain_iff_memLp hf x).1 hx).im.ofReal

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
  ext x
  simp only [Submodule.mem_inf]
  constructor
  · intro hx
    exact ⟨P.mem_spectralIntegral_re_domain hf x hx,
      P.mem_spectralIntegral_im_domain hf x hx⟩
  · intro hx
    apply (P.mem_spectralIntegral_domain_iff_memLp hf x).2
    have hrlp := (P.mem_spectralIntegral_domain_iff_memLp
      (measurable_ofReal_re_comp hf) x).1 hx.1
    have hslp := (P.mem_spectralIntegral_domain_iff_memLp
      (measurable_ofReal_im_comp hf) x).1 hx.2
    exact memLp_re_im_iff.mp ⟨hrlp.re, hslp.re⟩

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
  have hr : Measurable r := measurable_ofReal_re_comp hf
  have hs : Measurable s := measurable_ofReal_im_comp hf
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
    (measurable_ofReal_re_comp hf)
  let S := P.spectralIntegral (fun t => ((f t).im : ℂ))
    (measurable_ofReal_im_comp hf)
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
