/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitHecke.Polynomial.Basic

/-!
# Algebraic modular forms along a map of coefficients

Let `V` be a hermitian space with an adelic frame and `f : ρ → ρ'` an intertwining map of
representations of `G_∞`. Postcomposition `φ ↦ f ∘ φ` carries the algebraic modular forms of
coefficients `ρ` to those of coefficients `ρ'`, compatibly with right translation by `G_f`: it is
Mathlib's `Representation.coindMap` for the map of coefficient representations, restricted to
smooth vectors. It carries forms of level `(K, χ)` to forms of level `(K, χ)`. When `f` is
injective, so is this map, and it carries a form that is spherical off `S` with Hecke polynomials
`Q` to a form with the same property.

## Main definitions

* `TauCeti.FramedHermitianSpace.algebraicModularFormsMap`: `φ ↦ f ∘ φ` on algebraic modular forms.

## Main results

* `TauCeti.FramedHermitianSpace.algebraicModularFormsMap_injective`: injective when `f` is.
* `TauCeti.FramedHermitianSpace.coindMap_mem_algebraicModularFormsOfLevel`: `f ∘ ψ` has level
  `(K, χ)` when `ψ` has.
* `TauCeti.FramedHermitianSpace.isSphericalOff_algebraicModularFormsMap`: for injective `f`, `f ∘ ψ`
  is spherical off `S` with the Hecke polynomials of `ψ`.

## Attribution

The transport of eigenforms is adapted from the change of coefficients in
`New.GaloisRep.exists_rep_of_free_weight`, in `src/Lib/GaloisRep/Main/SplitCase.lean` of
https://github.com/leanprover-community/riemann-hypothesis at revision `bc0e48a9c6` (Apache 2.0,
descended from grh-lean).
-/

public section

noncomputable section

open NumberField Representation IsDedekindDomain

namespace TauCeti.FramedHermitianSpace

section Map

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {s : ι → ℤˣ} (V : FramedHermitianSpace E s)
  {A W W' : Type*} [CommSemiring A] [AddCommMonoid W] [Module A W] [AddCommMonoid W']
  [Module A W'] {ρ : Representation A (infiniteAdelicUnitaryGroup E s) W}
  {ρ' : Representation A (infiniteAdelicUnitaryGroup E s) W'}

/-- Postcomposition with a map of coefficients keeps the algebraic modular forms. -/
theorem coindMap_mem_algebraicModularForms (f : ρ.IntertwiningMap ρ')
    {φ : coindV V.finiteRationalEmbedding (V.coefficientRep ρ)}
    (hφ : φ ∈ V.algebraicModularForms ρ) :
    coindMap V.finiteRationalEmbedding (V.coefficientRepMap f) φ ∈ V.algebraicModularForms ρ' := by
  rw [algebraicModularForms_def] at hφ ⊢
  exact IntertwiningMap.apply_mem_smoothVectors _ hφ

/-- **Algebraic modular forms along a map of coefficients**: postcomposition `φ ↦ f ∘ φ`, the map
`Representation.coindMap` of coinduced representations on the smooth vectors. -/
def algebraicModularFormsMap (f : ρ.IntertwiningMap ρ') :
    (V.algebraicModularForms ρ).toRepresentation.IntertwiningMap
      (V.algebraicModularForms ρ').toRepresentation :=
  ((coindMap V.finiteRationalEmbedding (V.coefficientRepMap f)).comp
    (V.algebraicModularForms ρ).subtype).codRestrict (V.algebraicModularForms ρ')
      fun φ ↦ by simpa using V.coindMap_mem_algebraicModularForms f φ.property

/-- As a coinduced function, the image of a form `φ` is `coindMap` of `φ`. -/
theorem algebraicModularFormsMap_apply_val (f : ρ.IntertwiningMap ρ')
    (φ : (V.algebraicModularForms ρ).toSubmodule) :
    (V.algebraicModularFormsMap f φ).val =
      coindMap V.finiteRationalEmbedding (V.coefficientRepMap f) φ.val := by
  simp [algebraicModularFormsMap]

/-- The value of the image of a form `φ` at `g` is `f (φ g)`. -/
@[simp]
theorem algebraicModularFormsMap_apply_val_val (f : ρ.IntertwiningMap ρ')
    (φ : (V.algebraicModularForms ρ).toSubmodule) (g : finiteAdelicUnitaryGroup E ι) :
    (V.algebraicModularFormsMap f φ).val.val g = f (φ.val.val g) := by
  simp [algebraicModularFormsMap]

/-- Postcomposition with an injective map of coefficients is injective. -/
theorem algebraicModularFormsMap_injective {f : ρ.IntertwiningMap ρ'}
    (hf : Function.Injective f) : Function.Injective (V.algebraicModularFormsMap f) :=
  fun φ ψ h ↦ Subtype.ext (Subtype.ext (funext fun g ↦ hf (by
    rw [← algebraicModularFormsMap_apply_val_val, ← algebraicModularFormsMap_apply_val_val, h])))

/-- **Forms of a level along a map of coefficients**: if `ψ` is a form of level `(K, χ)`, so is
`f ∘ ψ`. -/
theorem coindMap_mem_algebraicModularFormsOfLevel (f : ρ.IntertwiningMap ρ')
    {K : Subgroup (finiteAdelicUnitaryGroup E ι)} {χ : K →* A}
    {ψ : coindV V.finiteRationalEmbedding (V.coefficientRep ρ)}
    (hψ : ψ ∈ V.algebraicModularFormsOfLevel ρ K χ) :
    coindMap V.finiteRationalEmbedding (V.coefficientRepMap f) ψ ∈
      V.algebraicModularFormsOfLevel ρ' K χ := by
  rw [mem_algebraicModularFormsOfLevel_iff] at hψ ⊢
  exact ⟨V.coindMap_mem_algebraicModularForms f hψ.1, fun k g ↦ by simp [hψ.2 k g]⟩

end Map

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {s : Fin n → ℤˣ}
  (V : FramedHermitianSpace E s) {A W W' : Type*} [CommRing A] [AddCommMonoid W] [Module A W]
  [AddCommMonoid W'] [Module A W'] {ρ : Representation A (infiniteAdelicUnitaryGroup E s) W}
  {ρ' : Representation A (infiniteAdelicUnitaryGroup E s) W'}

/-- **Spherical forms along an injective map of coefficients.** If an algebraic modular form `ψ` of
coefficients `ρ` is spherical off `S` with Hecke polynomials `Q` in the coinduced representation,
then, for an injective intertwining map `f : ρ → ρ'`, the form `f ∘ ψ` of coefficients `ρ'` is
spherical off `S` with Hecke polynomials `Q`. By `algebraicModularFormsMap_apply_val` and
`coindMap_mem_algebraicModularFormsOfLevel`, it has the levels of `ψ`. -/
theorem isSphericalOff_algebraicModularFormsMap {f : ρ.IntertwiningMap ρ'}
    (hf : Function.Injective f) {ψ : (V.algebraicModularForms ρ).toSubmodule}
    {S : Set (HeightOneSpectrum (𝓞 E))} {Q : HeightOneSpectrum (𝓞 E) → Polynomial A}
    (hQ : (coind V.finiteRationalEmbedding (V.coefficientRep ρ)).IsSphericalOff S ψ.val Q) :
    (V.algebraicModularForms ρ').toRepresentation.IsSphericalOff S
      (V.algebraicModularFormsMap f ψ) Q :=
  (IsSphericalOff.of_map (ρ := (V.algebraicModularForms ρ).toRepresentation)
    (V.algebraicModularForms ρ).toSubmodule.subtype Subtype.val_injective
    (fun g y ↦ (V.algebraicModularForms ρ).coe_toRepresentation_apply g y) hQ).map
    (V.algebraicModularFormsMap f).toLinearMap (V.algebraicModularFormsMap_injective hf)
    fun g y ↦ IntertwiningMap.isIntertwining _ _ (V.algebraicModularFormsMap f) g y

end TauCeti.FramedHermitianSpace
