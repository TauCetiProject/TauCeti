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
smooth vectors. When `f` is injective, so is this map, and it carries a form of level `(K, χ)` that
is spherical off `S` with Hecke polynomials `Q` to a form with the same properties.

## Main definitions

* `TauCeti.FramedHermitianSpace.coefficientRepMap`: `f` as a map of coefficient representations.
* `TauCeti.FramedHermitianSpace.algebraicModularFormsMap`: `φ ↦ f ∘ φ` on algebraic modular forms.

## Main results

* `TauCeti.FramedHermitianSpace.algebraicModularFormsMap_injective`: injective when `f` is.
* `TauCeti.FramedHermitianSpace.exists_form_of_mem_algebraicModularFormsOfLevel`: a spherical form
  of level `(K, χ)` gives one of coefficients `ρ'` along an injective `f`.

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
  {A W W' : Type*} [CommRing A] [AddCommGroup W] [Module A W] [AddCommGroup W'] [Module A W']
  {ρ : Representation A (infiniteAdelicUnitaryGroup E s) W}
  {ρ' : Representation A (infiniteAdelicUnitaryGroup E s) W'}

/-- An intertwining map of representations of `G_∞` intertwines the coefficient representations. -/
def coefficientRepMap (f : ρ.IntertwiningMap ρ') :
    (V.coefficientRep ρ).IntertwiningMap (V.coefficientRep ρ') where
  __ := f.toLinearMap
  isIntertwining' γ := by
    simpa only [coefficientRep_apply] using f.isIntertwining' (V.infiniteRationalEmbedding γ)

@[simp]
theorem coefficientRepMap_apply (f : ρ.IntertwiningMap ρ') (w : W) :
    V.coefficientRepMap f w = f w :=
  (rfl)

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
      (V.algebraicModularForms ρ').toRepresentation where
  toFun φ := ⟨coindMap V.finiteRationalEmbedding (V.coefficientRepMap f) φ.val,
    V.coindMap_mem_algebraicModularForms f φ.property⟩
  map_add' φ ψ := Subtype.ext (map_add _ φ.val ψ.val)
  map_smul' c φ := Subtype.ext (map_smul _ c φ.val)
  isIntertwining' g := LinearMap.ext fun φ ↦ Subtype.ext <| by
    simp only [LinearMap.coe_comp, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply,
      Subrepresentation.coe_toRepresentation_apply]
    exact IntertwiningMap.isIntertwining _ _ _ g φ.val

@[simp]
theorem algebraicModularFormsMap_apply_val_val (f : ρ.IntertwiningMap ρ')
    (φ : (V.algebraicModularForms ρ).toSubmodule) (g : finiteAdelicUnitaryGroup E ι) :
    (V.algebraicModularFormsMap f φ).val.val g = f (φ.val.val g) :=
  (rfl)

/-- Postcomposition with an injective map of coefficients is injective. -/
theorem algebraicModularFormsMap_injective {f : ρ.IntertwiningMap ρ'}
    (hf : Function.Injective f) : Function.Injective (V.algebraicModularFormsMap f) :=
  fun φ ψ h ↦ Subtype.ext (Subtype.ext (funext fun g ↦ hf (by
    rw [← algebraicModularFormsMap_apply_val_val, ← algebraicModularFormsMap_apply_val_val, h])))

end Map

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {s : Fin n → ℤˣ}
  (V : FramedHermitianSpace E s) {A W W' : Type*} [CommRing A] [AddCommGroup W] [Module A W]
  [AddCommGroup W'] [Module A W'] {ρ : Representation A (infiniteAdelicUnitaryGroup E s) W}
  {ρ' : Representation A (infiniteAdelicUnitaryGroup E s) W'}

/-- **Eigenforms of a level along an injective map of coefficients.** A form of level `(K, χ)` that
is spherical off `S` with Hecke polynomials `Q` in the coinduced representation gives, along an
injective intertwining map `f : ρ → ρ'`, an algebraic modular form of coefficients `ρ'` on which
`K` acts by `χ` and which is spherical off `S` with Hecke polynomials `Q`. -/
theorem exists_form_of_mem_algebraicModularFormsOfLevel {f : ρ.IntertwiningMap ρ'}
    (hf : Function.Injective f) {K : Subgroup (finiteAdelicUnitaryGroup E (Fin n))} (χ : K →* A)
    {ψ : coindV V.finiteRationalEmbedding (V.coefficientRep ρ)}
    (hψ : ψ ∈ V.algebraicModularFormsOfLevel ρ K χ) {S : Set (HeightOneSpectrum (𝓞 E))}
    {Q : HeightOneSpectrum (𝓞 E) → Polynomial A}
    (hQ : (coind V.finiteRationalEmbedding (V.coefficientRep ρ)).IsSphericalOff S ψ Q) :
    ∃ g : (V.algebraicModularForms ρ').toSubmodule,
      (∀ k : K, (V.algebraicModularForms ρ').toRepresentation k g = χ k • g) ∧
      (V.algebraicModularForms ρ').toRepresentation.IsSphericalOff S g Q := by
  have hlevel := (V.mem_algebraicModularFormsOfLevel_iff ρ).1 hψ
  set N := V.algebraicModularForms ρ
  set F := V.algebraicModularFormsMap f
  let ψ' : N.toSubmodule := ⟨ψ, hlevel.1⟩
  have hK (k : K) : N.toRepresentation k ψ' = χ k • ψ' :=
    Subtype.ext (Subtype.ext (funext fun x ↦ by
      simp [Subrepresentation.coe_toRepresentation_apply, coe_coind_apply, ψ', hlevel.2 k x]))
  refine ⟨F ψ', fun k ↦ ?_, ?_⟩
  · rw [← IntertwiningMap.isIntertwining _ _ F, hK, map_smul]
  · exact (IsSphericalOff.of_map (ρ := N.toRepresentation)
      (ρ' := coind V.finiteRationalEmbedding (V.coefficientRep ρ)) N.toSubmodule.subtype
      Subtype.val_injective
      (fun g y ↦ N.coe_toRepresentation_apply g y) hQ).map F.toLinearMap
      (V.algebraicModularFormsMap_injective hf) (fun g y ↦ IntertwiningMap.isIntertwining _ _ F g y)

end TauCeti.FramedHermitianSpace
