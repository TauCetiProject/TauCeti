/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Spectrum.Quasispectrum
public import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.CStarAlgebra.Unitization
import TauCeti.Algebra.Algebra.Spectrum

/-!
# Spectral permanence for nonunital C⋆-algebras

Mathlib's `StarSubalgebra.spectrum_eq` says that the spectrum of an element of a closed unital star
subalgebra `S` of a unital C⋆-algebra `A` is the same in `S` as in `A`. This file proves the
corresponding statement when neither algebra need have a unit, and when `S` may have a unit that is
not the unit of `A`. The spectrum is then replaced by the quasispectrum, which is the spectrum in
the unitization (`Unitization.quasispectrum_eq_spectrum_inr`).

The statements are given for injective `⋆`-homomorphisms, for every element of the domain (Mathlib's
`IsSelfAdjoint.map_quasispectrum_real` covers self-adjoint elements), and for scalars `R` such as
`ℝ≥0`, `ℝ` and `ℂ`.

If `A` is unital, combining `NonUnitalStarSubalgebra.quasispectrum_eq` with
`quasispectrum_eq_spectrum_union_zero` computes the quasispectrum in `S` as `spectrum ℂ a ∪ {0}`,
with the spectrum taken in `A`. The spectra themselves can differ when `S` has a unit other than
that of `A`: the unit `p` of a nonzero corner `p A p` with `p ≠ 1` has spectrum `{1}` in the corner
and `{0, 1}` in `A`.

## Main results

* `StarAlgHom.isLocalHom_of_injective`: an injective unital `⋆`-homomorphism of C⋆-algebras
  reflects units, and hence preserves spectra (`StarAlgHom.spectrum_apply_eq_of_injective`).
* `NonUnitalStarAlgHom.isQuasiregular_apply_iff_of_injective`: an injective `⋆`-homomorphism of
  C⋆-algebras reflects quasiregularity, and hence preserves quasispectra
  (`NonUnitalStarAlgHom.quasispectrum_apply_eq_of_injective`).
* `NonUnitalStarSubalgebra.quasispectrum_eq`: spectral permanence for a closed star subalgebra, and
  `NonUnitalStarSubalgebra.spectrum_inr_eq`, its form in terms of the two unitizations.

## References

* G. J. Murphy, *C⋆-Algebras and Operator Theory*, Theorem 2.1.11, for the unital case.
-/

public section

namespace StarAlgHom

variable {F A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
  [FunLike F A B] [AlgHomClass F ℂ A B] [StarHomClass F A B]

/-- An injective unital `⋆`-homomorphism of C⋆-algebras reflects units. -/
theorem isLocalHom_of_injective (φ : F) (hφ : Function.Injective φ) : IsLocalHom φ where
  map_nonunit a ha := by
    let ψ : A →⋆ₐ[ℂ] B := .ofClass φ
    have : IsClosed (ψ.range : Set B) :=
      (NonUnitalStarAlgHom.isometry φ hφ).isClosedEmbedding.isClosed_range
    let e := StarAlgEquiv.ofInjective ψ hφ
    exact (isUnit_map_iff e a).1 (ψ.range.coe_isUnit.1 ha)

/-- **Spectral permanence** along an injective unital `⋆`-homomorphism of C⋆-algebras. -/
theorem spectrum_apply_eq_of_injective {R : Type*} [CommSemiring R] [Algebra R ℂ] [Algebra R A]
    [Algebra R B] [IsScalarTower R ℂ A] [IsScalarTower R ℂ B] (φ : F)
    (hφ : Function.Injective φ) (a : A) : spectrum R (φ a) = spectrum R a :=
  have : IsLocalHom ((.ofClass φ : A →⋆ₐ[ℂ] B).restrictScalars R) :=
    ⟨(isLocalHom_of_injective φ hφ).map_nonunit⟩
  AlgHom.spectrum_apply_eq ((.ofClass φ : A →⋆ₐ[ℂ] B).restrictScalars R) a

end StarAlgHom

namespace NonUnitalStarAlgHom

variable {F A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  [FunLike F A B] [NonUnitalAlgHomClass F ℂ A B] [StarHomClass F A B]

/-- An injective `⋆`-homomorphism of C⋆-algebras, not necessarily unital, preserves and reflects
quasiregularity. -/
theorem isQuasiregular_apply_iff_of_injective (φ : F) (hφ : Function.Injective φ) {a : A} :
    IsQuasiregular (φ a) ↔ IsQuasiregular a := by
  let ψ : A →⋆ₙₐ[ℂ] B := .ofClass φ
  have := StarAlgHom.isLocalHom_of_injective _ (Unitization.starMap_injective (φ := ψ) hφ)
  rw [isQuasiregular_iff_isUnit' ℂ, isQuasiregular_iff_isUnit' ℂ,
    ← isUnit_map_iff (Unitization.starMap ψ)]
  simp [ψ]

/-- **Spectral permanence** along an injective `⋆`-homomorphism of C⋆-algebras, not necessarily
unital. -/
theorem quasispectrum_apply_eq_of_injective {R : Type*} [CommSemiring R] [Module R ℂ] [Module R A]
    [Module R B] [IsScalarTower R ℂ A] [IsScalarTower R ℂ B] (φ : F)
    (hφ : Function.Injective φ) (a : A) : quasispectrum R (φ a) = quasispectrum R a := by
  refine (NonUnitalAlgHom.quasispectrum_apply_subset' ℂ φ a).antisymm fun r hr hu h ↦ hr hu ?_
  rw [← isQuasiregular_apply_iff_of_injective φ hφ]
  rw [Units.smul_def, ← smul_one_smul ℂ] at h ⊢
  rwa [map_neg, map_smul]

end NonUnitalStarAlgHom

namespace NonUnitalStarSubalgebra

variable {A : Type*} [NonUnitalCStarAlgebra A] (S : NonUnitalStarSubalgebra ℂ A)
  [IsClosed (S : Set A)]

/-- An element of a closed star subalgebra `S` of a C⋆-algebra `A` is quasiregular in `A` if and
only if it is quasiregular in `S`. -/
theorem isQuasiregular_coe_iff {a : S} : IsQuasiregular (a : A) ↔ IsQuasiregular a :=
  NonUnitalStarAlgHom.isQuasiregular_apply_iff_of_injective
    (NonUnitalStarSubalgebraClass.subtype S) Subtype.val_injective

/-- **Spectral permanence** for a closed star subalgebra `S` of a C⋆-algebra `A`, neither of them
necessarily unital: the quasispectrum of an element of `S` is the same in `S` as in `A`. -/
theorem quasispectrum_eq {R : Type*} [CommSemiring R] [Module R ℂ] [Module R A]
    [IsScalarTower R ℂ A] {a : S} : quasispectrum R a = quasispectrum R (a : A) :=
  (NonUnitalStarAlgHom.quasispectrum_apply_eq_of_injective
    (NonUnitalStarSubalgebraClass.subtype S) Subtype.val_injective a).symm

/-- **Spectral permanence** for a closed star subalgebra `S` of a C⋆-algebra `A`, in terms of
unitizations: an element of `S` has the same spectrum in the unitization of `S` as in the
unitization of `A`. -/
theorem spectrum_inr_eq {a : S} :
    spectrum ℂ (a : Unitization ℂ S) = spectrum ℂ ((a : A) : Unitization ℂ A) := by
  rw [← Unitization.quasispectrum_eq_spectrum_inr, ← Unitization.quasispectrum_eq_spectrum_inr,
    S.quasispectrum_eq]

end NonUnitalStarSubalgebra
