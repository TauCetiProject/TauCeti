/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitHecke.LocalRep
public import TauCeti.RepresentationTheory.Coinduced.Pairing
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.DefiniteQuotient

/-!
# An invariant inner product on algebraic modular forms

Let `V` be a definite space over a CM field (all signs `1`), and `ρ` a representation of `G_∞` on
`W` whose coefficient representation `γ ↦ ρ((x⁻¹ γ x)_∞)` preserves a positive definite hermitian
form `B`. Then the algebraic modular forms of coefficients `ρ` carry a positive definite hermitian
form invariant under right translation by `G_f`: the class integral
`⟨φ, φ'⟩ = I_{Γ_{V,f}, K₀}(g ↦ B(φ(g), φ'(g)))` at the level `K₀` of integral points.

Invariance under all of `G_f`, not only under the level, is what makes the Hecke operators of a
double coset `K g K` and of the inverse double coset `K g⁻¹ K` adjoint for this form, which is
used to obtain a basis of joint Hecke eigenforms.

## Main definitions and results

* `TauCeti.FramedHermitianSpace.algebraicModularFormsPairing`: the pairing, with
  `isInvariantSesqForm_algebraicModularFormsPairing`, `isSymm_algebraicModularFormsPairing` and
  `algebraicModularFormsPairing_self_eq_zero_iff` and `re_algebraicModularFormsPairing_self_pos`.
* `TauCeti.FramedHermitianSpace.isInvariantSesqForm_algebraicModularFormsPairing_atSplitPlace`:
  the pairing is invariant under `GL_n(E_w)` at a split place `w`, acting through
  `Representation.atSplitPlace`.

## Provenance

Adapted from `New.Space.exists_isUnitary_formTranslation` in
[grh-lean’s Hecke eigenform file at `72fead1`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/AutomorphicForms/HeckeEigenforms.lean)
(Apache 2.0, Copyright 2026 Anthropic, PBC), for an arbitrary coefficient representation with an
invariant positive definite form.
`isInvariantSesqForm_algebraicModularFormsPairing_atSplitPlace` is adapted from
`New.isUnitary_localFormRep` in
[grh-lean’s local form types file at `72fead1`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/GaloisRep/LocalGlobal/LocalFormTypes.lean).
-/

public section

open NumberField Representation

namespace TauCeti.FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {𝕜 W : Type*} [CommRing 𝕜] [StarRing 𝕜] [Module ℚ 𝕜] [AddCommMonoid W]
  [Module 𝕜 W]
  (V : FramedHermitianSpace E (1 : ι → ℤˣ))
  (ρ : Representation 𝕜 (infiniteAdelicUnitaryGroup E (1 : ι → ℤˣ)) W)
  {B : W →ₗ⋆[𝕜] W →ₗ[𝕜] 𝕜}

variable (B) in
/-- **The invariant pairing of algebraic modular forms**
`⟨φ, φ'⟩ = I_{Γ_{V,f}, K₀}(g ↦ B(φ(g), φ'(g)))` of a definite space, for a form `B` on `W`
invariant under the coefficient representation of `ρ`. -/
noncomputable def algebraicModularFormsPairing (hB : IsInvariantSesqForm (V.coefficientRep ρ) B) :
    (V.algebraicModularForms ρ).toSubmodule →ₗ⋆[𝕜]
      (V.algebraicModularForms ρ).toSubmodule →ₗ[𝕜] 𝕜 :=
  coindPairing B _ (V.algebraicModularForms_def ρ).le
    (by simpa only [finiteRationalPoints_def] using
      (isUnitaryLevel_integralAdelicUnitaryGroup E ι).hasFiniteType_finiteRationalPoints V) hB

variable {V ρ} (hB : IsInvariantSesqForm (V.coefficientRep ρ) B)

/-- The pairing of algebraic modular forms is the class integral of the pointwise pairing. -/
@[simp]
theorem algebraicModularFormsPairing_apply (f f' : (V.algebraicModularForms ρ).toSubmodule) :
    V.algebraicModularFormsPairing ρ B hB f f' =
      classIntegral V.finiteRationalEmbedding.range (integralAdelicUnitaryGroup E ι)
        fun g ↦ B ((f : coindV V.finiteRationalEmbedding (V.coefficientRep ρ)).val g)
          ((f' : coindV V.finiteRationalEmbedding (V.coefficientRep ρ)).val g) :=
  coindPairing_apply ..

/-- The pairing of algebraic modular forms is invariant under right translation by `G_f`. -/
theorem isInvariantSesqForm_algebraicModularFormsPairing :
    IsInvariantSesqForm (V.algebraicModularForms ρ).toRepresentation
      (V.algebraicModularFormsPairing ρ B hB) :=
  isInvariantSesqForm_coindPairing ..

/-- The pairing of algebraic modular forms is hermitian when `B` is. -/
theorem isSymm_algebraicModularFormsPairing (hBs : B.IsSymm) :
    (V.algebraicModularFormsPairing ρ B hB).IsSymm :=
  isSymm_coindPairing _ _ _ hB hBs

/-- **The diagonal vanishing test**: if `p (B w w) > 0` for every `w ≠ 0`, for an additive map `p`
to an ordered `ℚ`-module, then `⟨f, f⟩ = 0` exactly when `f = 0`. -/
theorem algebraicModularFormsPairing_self_eq_zero_iff {A : Type*} [AddCommGroup A] [Module ℚ A]
    [PartialOrder A] [IsOrderedAddMonoid A] [PosSMulStrictMono ℚ A] (p : 𝕜 →+ A)
    (hBpos : ∀ w, w ≠ 0 → 0 < p (B w w)) {f : (V.algebraicModularForms ρ).toSubmodule} :
    V.algebraicModularFormsPairing ρ B hB f f = 0 ↔ f = 0 :=
  Representation.coindPairing_self_eq_zero_iff _ _ _ hB p hBpos

/-- **The pairing of algebraic modular forms is positive definite** when `B` is. -/
theorem re_algebraicModularFormsPairing_self_pos {𝕜 : Type*} [RCLike 𝕜] [Module 𝕜 W]
    {ρ : Representation 𝕜 (infiniteAdelicUnitaryGroup E (1 : ι → ℤˣ)) W}
    {B : W →ₗ⋆[𝕜] W →ₗ[𝕜] 𝕜} (hB : IsInvariantSesqForm (V.coefficientRep ρ) B)
    (hBpos : ∀ w, w ≠ 0 → 0 < RCLike.re (B w w))
    {f : (V.algebraicModularForms ρ).toSubmodule} (hf : f ≠ 0) :
    0 < RCLike.re (V.algebraicModularFormsPairing ρ B hB f f) :=
  Representation.re_coindPairing_self_pos _ _ _ hB hBpos hf

end TauCeti.FramedHermitianSpace

namespace TauCeti.FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {𝕜 W : Type*} [CommRing 𝕜]
  [StarRing 𝕜] [Module ℚ 𝕜] [AddCommMonoid W] [Module 𝕜 W]
  {V : FramedHermitianSpace E (1 : Fin n → ℤˣ)}
  {ρ : Representation 𝕜 (infiniteAdelicUnitaryGroup E (1 : Fin n → ℤˣ)) W}
  {B : W →ₗ⋆[𝕜] W →ₗ[𝕜] 𝕜}

/-- The `G_f`-invariant pairing on algebraic modular forms is invariant under `GL_n(E_w)` acting
through the local representation at a split place `w`. -/
theorem isInvariantSesqForm_algebraicModularFormsPairing_atSplitPlace
    (hB : IsInvariantSesqForm (V.coefficientRep ρ) B)
    (w : IsDedekindDomain.HeightOneSpectrum (𝓞 E)) (hw : w.conjPlace ≠ w) :
    IsInvariantSesqForm ((V.algebraicModularForms ρ).toRepresentation.atSplitPlace w hw)
      (V.algebraicModularFormsPairing ρ B hB) :=
  (isInvariantSesqForm_algebraicModularFormsPairing hB).atSplitPlace w hw

end TauCeti.FramedHermitianSpace
