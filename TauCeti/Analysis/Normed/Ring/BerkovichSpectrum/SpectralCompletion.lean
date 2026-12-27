/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Ring.BerkovichSpectrum
public import TauCeti.Analysis.Normed.Ring.SpectralCompletion

import TauCeti.Analysis.Normed.Ring.BerkovichSpectrum.GelfandTransform

/-!
# The Berkovich spectrum of the uniform completion

Let `A` be a seminormed commutative ring. This file proves that the uniform completion
`TauCeti.SpectralCompletion A`, the separated completion of `A` for its spectral seminorm, has the
same Berkovich spectrum as `A`. The kernel of `A → SpectralCompletion A` consists of the elements at
which every point of the spectrum vanishes. Neither completeness of `A` nor a condition on `‖1‖` is
assumed.

## Main definitions

* `TauCeti.WithSpectralSeminorm.spectrumHomeomorph`: the ring `A` with its spectral seminorm has the
  spectrum of `A`.
* `TauCeti.SpectralCompletion.spectrumHomeomorph`: the homeomorphism
  `Spectrum (SpectralCompletion A) ≃ₜ Spectrum A`.

## Main results

* `TauCeti.SpectralCompletion.of_eq_zero_iff`: the kernel of `TauCeti.SpectralCompletion.of`.
* `TauCeti.SpectralCompletion.spectrumHomeomorph_comap_map`: naturality of the homeomorphism of
  spectra.

## References

* V. G. Berkovich, *Spectral Theory and Analytic Geometry over Non-Archimedean Fields*,
  Mathematical Surveys and Monographs 33, AMS, 1990, §1.3.
* P. Scholze, *Berkovich Motives*, Proposition 2.21.
-/

public section

namespace TauCeti

namespace WithSpectralSeminorm

variable {A : Type*} [SeminormedCommRing A]

/-- The seminormed rings `A` and `WithSpectralSeminorm A` have the same Berkovich spectrum. -/
noncomputable def spectrumHomeomorph : Spectrum (WithSpectralSeminorm A) ≃ₜ Spectrum A where
  toFun := Spectrum.comap _ isBounded_equiv_symm
  invFun x := ⟨x.toMulRingSeminorm.comp (equiv A : WithSpectralSeminorm A →+* A), fun a ↦ by
    simpa [norm_eq_gelfandRadius] using x.apply_le_smoothingFun a.ofSpectral⟩
  left_inv x := Spectrum.ext fun a ↦ by simp
  right_inv x := Spectrum.ext fun a ↦ by simp
  continuous_toFun := ContinuousMap.continuous _
  continuous_invFun := Spectrum.continuous_iff.mpr fun a ↦ by
    simpa using Spectrum.continuous_eval a.ofSpectral

@[simp]
theorem spectrumHomeomorph_apply (x : Spectrum (WithSpectralSeminorm A)) (a : A) :
    spectrumHomeomorph x a = x (toSpectral a) := by
  simp [spectrumHomeomorph]

@[simp]
theorem spectrumHomeomorph_symm_apply (x : Spectrum A) (a : WithSpectralSeminorm A) :
    spectrumHomeomorph.symm x a = x a.ofSpectral := by
  simp [spectrumHomeomorph]

end WithSpectralSeminorm

namespace SpectralCompletion

variable {A B : Type*} [SeminormedCommRing A] [SeminormedCommRing B]

/-- An element of `A` vanishes in the uniform completion exactly when every point of the Berkovich
spectrum vanishes at it. -/
theorem of_eq_zero_iff {a : A} : of a = 0 ↔ ∀ x : Spectrum A, x a = 0 := by
  have h : ‖of a‖ = ‖Spectrum.gelfandTransform a‖ := by
    rw [norm_of, ← smoothingFun_normRingSeminorm, Spectrum.norm_gelfandTransform]
  rw [← norm_eq_zero, h, norm_eq_zero, Spectrum.gelfandTransform_eq_zero_iff]

/-- **Uniform completion does not change the Berkovich spectrum**: restriction along
`of : A →+* SpectralCompletion A` is a homeomorphism. -/
noncomputable def spectrumHomeomorph : Spectrum (SpectralCompletion A) ≃ₜ Spectrum A :=
  Spectrum.completionHomeomorph.trans WithSpectralSeminorm.spectrumHomeomorph

@[simp]
theorem spectrumHomeomorph_apply (x : Spectrum (SpectralCompletion A)) (a : A) :
    spectrumHomeomorph x a = x (of a) := by
  simp [spectrumHomeomorph, of_apply]

/-- The homeomorphism of spectra is the pullback along `of`. -/
theorem coe_spectrumHomeomorph :
    ⇑(spectrumHomeomorph (A := A)) = Spectrum.comap of isBounded_of :=
  funext fun x ↦ Spectrum.ext fun a ↦ by simp

@[simp]
theorem spectrumHomeomorph_symm_apply_of (x : Spectrum A) (a : A) :
    spectrumHomeomorph.symm x (of a) = x a := by
  rw [← spectrumHomeomorph_apply, Homeomorph.apply_symm_apply]

/-- The homeomorphism of spectra is natural in bounded ring homomorphisms. -/
theorem spectrumHomeomorph_comap_map (f : A →+* B) (hf : f.IsBounded)
    (x : Spectrum (SpectralCompletion B)) :
    spectrumHomeomorph (Spectrum.comap (map f hf) (isBounded_map f hf) x) =
      Spectrum.comap f hf (spectrumHomeomorph x) :=
  Spectrum.ext fun a ↦ by simp

end SpectralCompletion

end TauCeti
