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
coefficients `ρ` to those of coefficients `ρ'`, compatibly with right translation by `G_f`
(`TauCeti.FramedHermitianSpace.algebraicModularFormsMap`). This map is functorial in `f` and
carries forms of level `(K, χ)` to forms of level `(K, χ)`. When `f` is injective, so is this map,
and it carries a form that is spherical off `S` with Hecke polynomials `Q` to a form with the same
property.

## Main results

* `TauCeti.FramedHermitianSpace.algebraicModularFormsMap_id`,
  `TauCeti.FramedHermitianSpace.algebraicModularFormsMap_comp`: functoriality in `f`.
* `TauCeti.FramedHermitianSpace.algebraicModularFormsMap_injective`: injective when `f` is.
* `TauCeti.FramedHermitianSpace.coindMap_mem_algebraicModularFormsOfLevel`: `f ∘ ψ` has level
  `(K, χ)` when `ψ` has.
* `TauCeti.FramedHermitianSpace.algebraicModularFormsOfLevelEquiv`: an equivalence of
  coefficients induces a linear equivalence of spaces of level forms.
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

/-- The value of the image of a form `φ` at `g` is `f (φ g)`. -/
@[simp]
theorem algebraicModularFormsMap_apply_val_val (f : ρ.IntertwiningMap ρ')
    (φ : (V.algebraicModularForms ρ).toSubmodule) (g : finiteAdelicUnitaryGroup E ι) :
    (V.algebraicModularFormsMap f φ).val.val g = f (φ.val.val g) := by
  simp [algebraicModularFormsMap_apply_val]

variable (ρ) in
/-- Postcomposition with the identity of the coefficients is the identity. -/
@[simp]
theorem algebraicModularFormsMap_id :
    V.algebraicModularFormsMap (.id ρ) = .id (V.algebraicModularForms ρ).toRepresentation := by
  ext φ g
  simp

/-- Postcomposition with a composite of maps of coefficients is the composite of the
postcompositions. -/
theorem algebraicModularFormsMap_comp {W'' : Type*} [AddCommMonoid W''] [Module A W'']
    {ρ'' : Representation A (infiniteAdelicUnitaryGroup E s) W''} (g : ρ'.IntertwiningMap ρ'')
    (f : ρ.IntertwiningMap ρ') :
    V.algebraicModularFormsMap (g.comp f) =
      (V.algebraicModularFormsMap g).comp (V.algebraicModularFormsMap f) := by
  ext φ x
  simp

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
  exact ⟨V.algebraicModularFormsMap_apply_val f ⟨ψ, hψ.1⟩ ▸ Subtype.property _,
    fun k g ↦ by simp [hψ.2 k g]⟩

/-- **Forms of a level along an equivalence of coefficients**: an equivalence `e : ρ ≃ ρ'` of
representations of `G_∞` induces a linear equivalence between the algebraic modular forms of level
`(K, χ)` with coefficients `ρ` and those with coefficients `ρ'`, acting pointwise by `e`. -/
def algebraicModularFormsOfLevelEquiv (e : ρ.Equiv ρ')
    (K : Subgroup (finiteAdelicUnitaryGroup E ι)) (χ : K →* A) :
    V.algebraicModularFormsOfLevel ρ K χ ≃ₗ[A] V.algebraicModularFormsOfLevel ρ' K χ where
  toFun φ := ⟨coindMap V.finiteRationalEmbedding (V.coefficientRepMap e.toIntertwiningMap) φ.val,
    V.coindMap_mem_algebraicModularFormsOfLevel e.toIntertwiningMap φ.property⟩
  invFun φ := ⟨coindMap V.finiteRationalEmbedding (V.coefficientRepMap e.symm.toIntertwiningMap)
    φ.val, V.coindMap_mem_algebraicModularFormsOfLevel e.symm.toIntertwiningMap φ.property⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)
  left_inv φ := Subtype.ext (Subtype.ext (funext fun g ↦ by simp))
  right_inv φ := Subtype.ext (Subtype.ext (funext fun g ↦ by simp))

/-- The image of a form `φ` under `algebraicModularFormsOfLevelEquiv e` evaluates at `g` to
`e (φ g)`. -/
@[simp]
theorem algebraicModularFormsOfLevelEquiv_apply_val_val (e : ρ.Equiv ρ')
    {K : Subgroup (finiteAdelicUnitaryGroup E ι)} {χ : K →* A}
    (φ : V.algebraicModularFormsOfLevel ρ K χ) (g : finiteAdelicUnitaryGroup E ι) :
    (V.algebraicModularFormsOfLevelEquiv e K χ φ).val.val g = e (φ.val.val g) := by
  simp [algebraicModularFormsOfLevelEquiv]

/-- The inverse of `algebraicModularFormsOfLevelEquiv e` evaluates at `g` to `e.symm (φ g)`. -/
@[simp]
theorem algebraicModularFormsOfLevelEquiv_symm_apply_val_val (e : ρ.Equiv ρ')
    {K : Subgroup (finiteAdelicUnitaryGroup E ι)} {χ : K →* A}
    (φ : V.algebraicModularFormsOfLevel ρ' K χ) (g : finiteAdelicUnitaryGroup E ι) :
    ((V.algebraicModularFormsOfLevelEquiv e K χ).symm φ).val.val g = e.symm (φ.val.val g) := by
  simp [algebraicModularFormsOfLevelEquiv]

end Map

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {s : Fin n → ℤˣ}
  (V : FramedHermitianSpace E s) {A W W' : Type*} [CommRing A] [AddCommMonoid W] [Module A W]
  [AddCommMonoid W'] [Module A W'] {ρ : Representation A (infiniteAdelicUnitaryGroup E s) W}
  {ρ' : Representation A (infiniteAdelicUnitaryGroup E s) W'}

/-- **Spherical forms along an injective map of coefficients.** If an algebraic modular form `ψ` of
coefficients `ρ` is spherical off `S` with Hecke polynomials `Q`, then, for an injective
intertwining map `f : ρ → ρ'`, so is the form `f ∘ ψ` of coefficients `ρ'`. Both are stated in the
coinduced representations; `Subrepresentation.isSphericalOff_toRepresentation_iff` translates to
the representations on algebraic modular forms. By `algebraicModularFormsMap_apply_val` and
`coindMap_mem_algebraicModularFormsOfLevel`, `f ∘ ψ` has the levels of `ψ`. -/
theorem isSphericalOff_algebraicModularFormsMap {f : ρ.IntertwiningMap ρ'}
    (hf : Function.Injective f) {ψ : (V.algebraicModularForms ρ).toSubmodule}
    {S : Set (HeightOneSpectrum (𝓞 E))} {Q : HeightOneSpectrum (𝓞 E) → Polynomial A}
    (hQ : (coind V.finiteRationalEmbedding (V.coefficientRep ρ)).IsSphericalOff S ψ.val Q) :
    (coind V.finiteRationalEmbedding (V.coefficientRep ρ')).IsSphericalOff S
      (V.algebraicModularFormsMap f ψ).val Q := by
  rw [← Subrepresentation.isSphericalOff_toRepresentation_iff] at hQ ⊢
  exact hQ.map (V.algebraicModularFormsMap f).toLinearMap (V.algebraicModularFormsMap_injective hf)
    fun g y ↦ IntertwiningMap.isIntertwining _ _ (V.algebraicModularFormsMap f) g y

end TauCeti.FramedHermitianSpace
