/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Ring.BerkovichSpectrum
public import TauCeti.Analysis.Normed.Unbundled.SmoothingSeminorm

import TauCeti.Analysis.Normed.Algebra.GelfandRadius
import TauCeti.Analysis.Normed.Ring.BerkovichSpectrum.GelfandTransform

/-!
# The uniform completion of a seminormed commutative ring

A seminormed ring is *uniform* if its norm is power-multiplicative, `‖a ^ n‖ = ‖a‖ ^ n` for
`n ≥ 1`. For a commutative seminormed ring `A`, the spectral seminorm
`gelfandRadius a = lim ‖a ^ n‖ ^ (1 / n)` is a power-multiplicative ring seminorm bounded by the
norm. The separated completion of `A` for it is the *uniform completion*
`TauCeti.SpectralCompletion A`, a uniform Banach ring.

It is universal among the bounded ring homomorphisms from `A` to uniform Banach rings, and such
homomorphisms are automatically contractive. The map `A → SpectralCompletion A` need not be
injective: its kernel consists of the elements at which every point of the Berkovich spectrum
vanishes. It nevertheless induces a homeomorphism of Berkovich spectra. Neither completeness of
`A` nor a condition on `‖1‖` is assumed.

## Main definitions

* `TauCeti.WithSpectralSeminorm A`: the ring `A` with its spectral seminorm.
* `TauCeti.SpectralCompletion A`: the separated completion of `A` for its spectral seminorm, with
  the ring homomorphism `TauCeti.SpectralCompletion.of : A →+* SpectralCompletion A`.
* `TauCeti.SpectralCompletion.lift`: the extension of a bounded ring homomorphism from `A` to a
  uniform Banach ring.
* `TauCeti.SpectralCompletion.map`: functoriality in bounded ring homomorphisms.
* `TauCeti.SpectralCompletion.spectrumHomeomorph`: the homeomorphism
  `Spectrum (SpectralCompletion A) ≃ₜ Spectrum A`.

## Main results

* `TauCeti.SpectralCompletion.isPowMul_norm`: the uniform completion is uniform.
* `TauCeti.SpectralCompletion.norm_of`: the norm of the image of `a` is `gelfandRadius a`.
* `TauCeti.SpectralCompletion.of_eq_zero_iff`: the kernel of `of`.
* `TauCeti.SpectralCompletion.lift_of`, `TauCeti.SpectralCompletion.norm_lift_le`,
  `TauCeti.SpectralCompletion.eq_lift`: the universal property.
* `TauCeti.SpectralCompletion.spectrumHomeomorph_comap_map`: naturality of the homeomorphism of
  spectra.

## References

* V. G. Berkovich, *Spectral Theory and Analytic Geometry over Non-Archimedean Fields*,
  Mathematical Surveys and Monographs 33, AMS, 1990, §1.3.
* P. Scholze, *Berkovich Motives*, Definitions 2.19–2.20 and Proposition 2.21.
-/

public section

open UniformSpace

namespace TauCeti

/-- The ring `A` equipped with its spectral seminorm `gelfandRadius`, a seminormed commutative ring
whose norm is power-multiplicative. Its separated completion is `TauCeti.SpectralCompletion A`. -/
structure WithSpectralSeminorm (A : Type*) where
  /-- Regard an element of `A` as an element of `TauCeti.WithSpectralSeminorm A`. -/
  toSpectral ::
  /-- The underlying element of `A`. -/
  ofSpectral : A

namespace WithSpectralSeminorm

section Ring

variable (A : Type*) [CommRing A]

/-- The ring structure of `A`. -/
instance : CommRing (WithSpectralSeminorm A) :=
  Equiv.commRing { toFun := ofSpectral, invFun := toSpectral }

/-- The ring isomorphism between `A` with its spectral seminorm and `A`. -/
def equiv : WithSpectralSeminorm A ≃+* A where
  toFun := ofSpectral
  invFun := toSpectral
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

variable {A}

@[simp]
theorem equiv_apply (a : WithSpectralSeminorm A) : equiv A a = a.ofSpectral :=
  (rfl)

@[simp]
theorem equiv_symm_apply (a : A) : (equiv A).symm a = toSpectral a :=
  (rfl)

end Ring

variable (A : Type*) [SeminormedCommRing A]

/-- The spectral seminorm of `A`. -/
noncomputable instance : SeminormedCommRing (WithSpectralSeminorm A) :=
  letI := (normRingSeminorm A).smoothing.toSeminormedRing
  { SeminormedRing.induced (WithSpectralSeminorm A) A (equiv A) with
    mul_comm := mul_comm }

variable {A}

/-- The norm of `WithSpectralSeminorm A` is the spectral seminorm of `A`. -/
theorem norm_eq_gelfandRadius (a : WithSpectralSeminorm A) : ‖a‖ = gelfandRadius a.ofSpectral := by
  -- The norm is induced along `equiv A` from the smoothing of the norm of `A`.
  have h : ‖a‖ = (normRingSeminorm A).smoothing a.ofSpectral := rfl
  rw [h, RingSeminorm.smoothing_apply, smoothingFun_normRingSeminorm]

/-- The spectral seminorm of `a : A`, as the norm of `toSpectral a`. -/
@[simp]
theorem norm_toSpectral (a : A) : ‖toSpectral a‖ = gelfandRadius a :=
  norm_eq_gelfandRadius _

/-- The spectral seminorm is power-multiplicative. -/
theorem isPowMul_norm : IsPowMul (norm : WithSpectralSeminorm A → ℝ) := fun a n hn ↦ by
  have h : (a ^ n).ofSpectral = a.ofSpectral ^ n := map_pow (equiv A) a n
  rw [norm_eq_gelfandRadius, norm_eq_gelfandRadius, h,
    gelfandRadius_pow_of_ne_zero _ (Nat.one_le_iff_ne_zero.mp hn)]

/-- The spectral seminorm is bounded by the norm. -/
theorem isBounded_equiv_symm : ((equiv A).symm : A →+* WithSpectralSeminorm A).IsBounded :=
  ⟨1, one_pos, fun a ↦ by simpa using gelfandRadius_le_norm a⟩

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

/-- The **uniform completion** of a seminormed commutative ring `A`: the separated completion of
`A` for its spectral seminorm. It is a complete normed commutative ring with power-multiplicative
norm (`TauCeti.SpectralCompletion.isPowMul_norm`). -/
abbrev SpectralCompletion (A : Type*) [SeminormedCommRing A] : Type _ :=
  Completion (WithSpectralSeminorm A)

namespace SpectralCompletion

variable {A B C D : Type*} [SeminormedCommRing A] [SeminormedCommRing B] [SeminormedCommRing C]

/-- The norm of the uniform completion is power-multiplicative. -/
theorem isPowMul_norm : IsPowMul (norm : SpectralCompletion A → ℝ) :=
  WithSpectralSeminorm.isPowMul_norm.completion

/-- The canonical ring homomorphism from `A` to its uniform completion. -/
noncomputable def of : A →+* SpectralCompletion A :=
  Completion.coeRingHom.comp ((WithSpectralSeminorm.equiv A).symm : A →+* WithSpectralSeminorm A)

/-- The canonical homomorphism is the coercion to the completion. -/
theorem of_apply (a : A) : of a = (WithSpectralSeminorm.toSpectral a : SpectralCompletion A) :=
  (rfl)

/-- The norm of the image of `a` in the uniform completion is the spectral seminorm of `a`. -/
@[simp]
theorem norm_of (a : A) : ‖of a‖ = gelfandRadius a := by
  rw [of_apply, Completion.norm_coe, WithSpectralSeminorm.norm_toSpectral]

/-- The canonical homomorphism to the uniform completion is contractive. -/
theorem norm_of_le (a : A) : ‖of a‖ ≤ ‖a‖ :=
  (norm_of a).trans_le (gelfandRadius_le_norm a)

/-- The canonical homomorphism to the uniform completion is bounded. -/
theorem isBounded_of : (of : A →+* SpectralCompletion A).IsBounded :=
  ⟨1, one_pos, fun a ↦ by simpa only [one_mul] using norm_of_le a⟩

/-- The image of `A` is dense in its uniform completion. -/
theorem denseRange_of : DenseRange (of : A → SpectralCompletion A) :=
  Completion.denseRange_coe.comp (WithSpectralSeminorm.equiv A).symm.surjective.denseRange
    (Completion.continuous_coe _)

/-- An element of `A` vanishes in the uniform completion exactly when every point of the Berkovich
spectrum vanishes at it. -/
theorem of_eq_zero_iff {a : A} : of a = 0 ↔ ∀ x : Spectrum A, x a = 0 := by
  rw [← Spectrum.gelfandTransform_eq_zero_iff, ← norm_eq_zero, norm_of,
    ← smoothingFun_normRingSeminorm, ← Spectrum.norm_gelfandTransform, norm_eq_zero]

/-- If the norm of `A` is power-multiplicative, the homomorphism to the uniform completion is an
isometry. -/
theorem isometry_of (h : IsPowMul (norm : A → ℝ)) : Isometry (of : A → SpectralCompletion A) :=
  AddMonoidHomClass.isometry_of_norm of fun a ↦ by rw [norm_of, h.gelfandRadius_eq_norm]

/-- Two continuous ring homomorphisms from the uniform completion to a Hausdorff ring that agree on
`A` are equal. -/
theorem ringHom_ext [Semiring D] [TopologicalSpace D] [T2Space D] {g h : SpectralCompletion A →+* D}
    (hg : Continuous g) (hh : Continuous h) (H : g.comp of = h.comp of) : g = h :=
  DFunLike.coe_injective <| denseRange_of.equalizer hg hh <| funext fun a ↦ DFunLike.congr_fun H a

section Lift

variable [NormedRing D]

private theorem continuous_comp_equiv {f : A →+* D} (hf : f.IsBounded)
    (hD : IsPowMul (norm : D → ℝ)) :
    Continuous (f.comp (WithSpectralSeminorm.equiv A : WithSpectralSeminorm A →+* A)) :=
  AddMonoidHomClass.continuous_of_bound _ 1 fun a ↦ by
    rw [one_mul, ← hD.gelfandRadius_eq_norm, WithSpectralSeminorm.norm_eq_gelfandRadius]
    exact hf.gelfandRadius_map_le a.ofSpectral

variable [CompleteSpace D]

/-- **The universal property of the uniform completion.** A bounded ring homomorphism from `A` to a
complete normed ring with power-multiplicative norm extends to the uniform completion. -/
noncomputable def lift (f : A →+* D) (hf : f.IsBounded) (hD : IsPowMul (norm : D → ℝ)) :
    SpectralCompletion A →+* D :=
  Completion.extensionHom _ (continuous_comp_equiv hf hD)

variable {f : A →+* D} (hf : f.IsBounded) (hD : IsPowMul (norm : D → ℝ))

@[simp]
theorem lift_of (a : A) : lift f hf hD (of a) = f a := by
  rw [lift, of_apply, Completion.extensionHom_coe]
  simp

@[simp]
theorem lift_comp_of : (lift f hf hD).comp of = f :=
  RingHom.ext (lift_of hf hD)

/-- The extension to the uniform completion is continuous. -/
theorem continuous_lift : Continuous (lift f hf hD) :=
  Completion.continuous_extension

/-- The extension to the uniform completion is contractive. -/
theorem norm_lift_le (x : SpectralCompletion A) : ‖lift f hf hD x‖ ≤ ‖x‖ := by
  refine denseRange_of.induction_on x
    (isClosed_le (continuous_lift hf hD).norm continuous_norm) fun a ↦ ?_
  rw [lift_of, norm_of, ← hD.gelfandRadius_eq_norm]
  exact hf.gelfandRadius_map_le a

/-- The extension to the uniform completion is bounded. -/
theorem isBounded_lift : (lift f hf hD).IsBounded :=
  ⟨1, one_pos, fun x ↦ by simpa only [one_mul] using norm_lift_le hf hD x⟩

/-- The extension to the uniform completion is the only continuous one. -/
theorem eq_lift {g : SpectralCompletion A →+* D} (hg : Continuous g) (h : g.comp of = f) :
    g = lift f hf hD :=
  ringHom_ext hg (continuous_lift hf hD) (h.trans (lift_comp_of hf hD).symm)

end Lift

/-- The ring homomorphism of uniform completions induced by a bounded ring homomorphism. -/
noncomputable def map (f : A →+* B) (hf : f.IsBounded) :
    SpectralCompletion A →+* SpectralCompletion B :=
  lift (of.comp f) (isBounded_of.comp hf) isPowMul_norm

@[simp]
theorem map_of (f : A →+* B) (hf : f.IsBounded) (a : A) : map f hf (of a) = of (f a) :=
  lift_of _ _ a

/-- The induced homomorphism of uniform completions is contractive. -/
theorem norm_map_le (f : A →+* B) (hf : f.IsBounded) (x : SpectralCompletion A) :
    ‖map f hf x‖ ≤ ‖x‖ :=
  norm_lift_le _ _ x

/-- The induced homomorphism of uniform completions is bounded. -/
theorem isBounded_map (f : A →+* B) (hf : f.IsBounded) : (map f hf).IsBounded :=
  isBounded_lift _ _

/-- The induced homomorphism of uniform completions is continuous. -/
theorem continuous_map (f : A →+* B) (hf : f.IsBounded) : Continuous (map f hf) :=
  continuous_lift _ _

@[simp]
theorem map_id : map (RingHom.id A) RingHom.isBounded_id = RingHom.id (SpectralCompletion A) :=
  ringHom_ext (continuous_map _ _) continuous_id <| RingHom.ext fun a ↦ by simp

theorem map_comp (g : B →+* C) (f : A →+* B) (hg : g.IsBounded) (hf : f.IsBounded) :
    map (g.comp f) (hg.comp hf) = (map g hg).comp (map f hf) :=
  ringHom_ext (continuous_map _ _) ((continuous_map g hg).comp (continuous_map f hf)) <|
    RingHom.ext fun a ↦ by simp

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
