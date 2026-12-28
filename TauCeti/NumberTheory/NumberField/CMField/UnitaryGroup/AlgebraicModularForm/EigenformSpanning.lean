/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.InvariantForm
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitHecke.Polynomial.Basic
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.FiniteDimensional
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.DefiniteQuotient
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitHecke.Polynomial.Spanning

/-!
# Spanning of algebraic modular forms by joint Hecke eigenvectors

Let `V` be a definite space over a CM field and `ρ` a representation of `G_∞` whose coefficient
representation preserves a positive definite form. The algebraic modular forms of coefficients `ρ`
then carry a positive definite form invariant under right translation by `G_f`
(`TauCeti.FramedHermitianSpace.algebraicModularFormsPairing`), so the Hecke operators at split
places act on spaces of forms by commuting normal operators. Hence the finite-dimensional spaces
that are stable under these operators away from a set `S` of places are spanned by their forms
spherical off `S` (`Representation.IsSphericalOff`), which are joint eigenvectors of the operators
at the split places away from `S`. When `S` is finite, these are split Hecke eigenforms
(`Representation.IsSphericalOff.isSplitHeckeEigenform`).

## Main results

* `TauCeti.FramedHermitianSpace.span_isSphericalOff_eq_of_le_algebraicModularForms`: a
  finite-dimensional Hecke-stable space of forms, fixed by the elements of `K₀` trivial on `S`, is
  spanned by its forms spherical off `S`.
* `TauCeti.FramedHermitianSpace.span_isSphericalOff_algebraicModularFormsOfLevel_eq`: this applies
  to the forms of a level that contains the elements of `K₀` trivial on `S`.

## Attribution

Adapted from `New.le_span_isSphericalOff` in
`src/Lib/Adelic/AutomorphicForms/HeckeEigenforms.lean` of
<https://github.com/leanprover-community/riemann-hypothesis> at commit `bc0e48a9c6` (Apache 2.0),
which descends from grh-lean (<https://github.com/lsernau/grh-lean>, Apache 2.0, Copyright 2026
Anthropic, PBC). There the coefficients are the Weyl module of
a weight.
-/

public section

open IsDedekindDomain NumberField Submodule TauCeti.finiteAdelicUnitaryGroup
open Representation

namespace TauCeti.FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {W : Type*}
  [AddCommGroup W] [Module ℂ W] (V : FramedHermitianSpace E (1 : Fin n → ℤˣ))
  {ρ : Representation ℂ (infiniteAdelicUnitaryGroup E (1 : Fin n → ℤˣ)) W}
  {B : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ}

local notation "τ" => coind V.finiteRationalEmbedding (V.coefficientRep ρ)

/-- **Hecke-stable spaces of algebraic modular forms are spanned by forms spherical off `S`.** Let
`V` be a definite space and let the coefficient representation preserve a positive definite form
`B` on `W`. Let `M` be a finite-dimensional space of algebraic modular forms fixed by the elements
of `K₀` trivial on a set `S` of finite places, and stable under `T_{w,j}` for every split `w` with
`w` and `conj w` outside `S` and every `j`. Then `M` is spanned by its forms that are spherical off
`S` for some system of Hecke polynomials. -/
theorem span_isSphericalOff_eq_of_le_algebraicModularForms
    (hB : IsInvariantSesqForm (V.coefficientRep ρ) B) (hBpos : ∀ w, w ≠ 0 → 0 < (B w w).re)
    {S : Set (HeightOneSpectrum (𝓞 E))}
    {M : Submodule ℂ (coindV V.finiteRationalEmbedding (V.coefficientRep ρ))}
    [FiniteDimensional ℂ M] (hM : M ≤ (V.algebraicModularForms ρ).toSubmodule)
    (hfix : ∀ g ∈ integralAdelicUnitaryGroup E (Fin n) ⊓ supportedOn E (Fin n) Sᶜ,
      ∀ φ ∈ M, τ g φ = φ)
    (hT : ∀ w (hw : w.conjPlace ≠ w), w ∉ S → w.conjPlace ∉ S → ∀ j, ∀ φ ∈ M,
      (τ).splitHeckeOperator w hw j φ ∈ M) :
    span ℂ {φ | φ ∈ M ∧ ∃ P, (τ).IsSphericalOff S φ P} = M := by
  refine le_antisymm (span_le.2 fun φ hφ ↦ hφ.1) ?_
  -- the invariant pairing lives on the space `N` of all algebraic modular forms
  set N := V.algebraicModularForms ρ
  set L := N.toSubmodule.subtype
  have hL (g) (φ : N.toSubmodule) : L (N.toRepresentation g φ) = τ g (L φ) :=
    N.coe_toRepresentation_apply g φ
  have : Module.Finite ℂ (M.comap L) := .equiv (comapSubtypeEquivOfLe hM).symm
  have h_span := span_isSphericalOff_eq (S := S)
    (V.isInvariantSesqForm_algebraicModularFormsPairing hB) (M.comap L)
    (fun φ _ hφ ↦ by
      by_contra h
      simpa [hφ] using V.re_algebraicModularFormsPairing_self_pos hB hBpos h)
    (fun g hg φ hφ ↦ N.toSubmodule.injective_subtype <|
      (hL g φ).trans (hfix g hg _ (mem_comap.1 hφ)))
    fun w hw hwS hwcS j φ hφ ↦ by
      rw [mem_comap, map_splitHeckeOperator_apply hw L fun _ ↦ hL _]
      exact hT w hw hwS hwcS j _ (mem_comap.1 hφ)
  calc M = (M.comap L).map L := by rw [map_comap_subtype, inf_eq_right.2 hM]
    _ ≤ _ := by
      rw [← h_span, map_span_le]
      rintro φ ⟨hφ, P, hP⟩
      exact subset_span ⟨hφ, P, hP.map L N.toSubmodule.injective_subtype hL⟩

/-- **Algebraic modular forms of a level are spanned by those spherical off `S`.** Let `V` be a
definite space, `W` finite-dimensional with a positive definite form preserved by the coefficient
representation, and `K` a level that contains the elements of `K₀` trivial on a set `S` of finite
places. Then the forms of level `K` are spanned by those that are spherical off `S` for some system
of Hecke polynomials. -/
theorem span_isSphericalOff_algebraicModularFormsOfLevel_eq [FiniteDimensional ℂ W]
    (hB : IsInvariantSesqForm (V.coefficientRep ρ) B) (hBpos : ∀ w, w ≠ 0 → 0 < (B w w).re)
    {S : Set (HeightOneSpectrum (𝓞 E))} {K : Subgroup (finiteAdelicUnitaryGroup E (Fin n))}
    (hK : IsUnitaryLevel K)
    (hKS : integralAdelicUnitaryGroup E (Fin n) ⊓ supportedOn E (Fin n) Sᶜ ≤ K) :
    span ℂ {φ | φ ∈ V.algebraicModularFormsOfLevel ρ K 1 ∧ ∃ P, (τ).IsSphericalOff S φ P} =
      V.algebraicModularFormsOfLevel ρ K 1 := by
  have := (hK.hasFiniteType_finiteRationalPoints V).finite_doubleCoset
  have h_eq := V.algebraicModularFormsOfLevel_one_of_isOpen ρ hK.isOpen
  refine V.span_isSphericalOff_eq_of_le_algebraicModularForms hB hBpos
    ((V.algebraicModularFormsOfLevel_def ρ).trans_le inf_le_left) (fun g hg φ hφ ↦ ?_)
    fun w hw hwS hwcS j φ hφ ↦ ?_
  · exact mem_weightSpace_comp_subgroup_subtype_one_iff.1 (h_eq.le hφ) g (hKS hg)
  · rw [h_eq] at hφ ⊢
    refine splitHeckeOperator_apply_mem_weightSpace hw ?_
      (hK.le_integralAdelicUnitaryGroup.trans (integralAdelicUnitaryGroup_le_integralOn _)) hφ j
    exact weightSpace_le_splitSphericalVectors hw hwS hwcS <|
      mem_weightSpace_comp_subgroup_subtype_one_iff.2 fun g hg ↦
        mem_weightSpace_comp_subgroup_subtype_one_iff.1 hφ g (hKS hg)

end TauCeti.FramedHermitianSpace
