/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.OrthogonalSum.Reindex

/-!
# Reindexing algebraic modular forms

Let `V` be a hermitian space with an adelic frame over a CM field, of signs `s` on `ι`, let
`e : ι ≃ κ`, and let `V′` be the space `V.reindex e`, with its signs rewritten as `t`.
Precomposition with the inverse of the reindexing `G_f(ι) ≃ₜ* G_f(κ)` identifies the algebraic
modular forms on `V` with those on `V′`, where the coefficients `ρ` on `V′`
correspond to their restriction `ρ'` along the reindexing `G_∞(s) ≃ₜ* G_∞(t)` on `V`. It carries
the level `(K, χ)` to its preimage under the inverse reindexing, and it is compatible with the
scalar functions `φ_L`.

The space `V′`, the coefficients `ρ'`, and the level `(K', χ')` are variables, related to the
reindexed objects by equalities, so that they can be given in any form, for instance as the
standard space.

## Main definitions

* `TauCeti.FramedHermitianSpace.coindVReindexEquiv`: the linear equivalence
  `φ ↦ (g ↦ φ(e⁻¹ g))` of coinduced functions.
* `TauCeti.FramedHermitianSpace.algebraicModularFormsOfLevelReindexEquiv`: its restriction to the
  algebraic modular forms of a level and character.

## Main results

* `TauCeti.FramedHermitianSpace.coindVReindexEquiv_mem_algebraicModularForms_iff`,
  `TauCeti.FramedHermitianSpace.coindVReindexEquiv_mem_algebraicModularFormsOfLevel_iff`:
  reindexing identifies the algebraic modular forms, and those of a level and character.
* `TauCeti.FramedHermitianSpace.adelicFunction_coindVReindexEquiv`: the scalar functions of a
  reindexed form.
-/

public section
noncomputable section

open NumberField Representation

namespace TauCeti.FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι κ : Type*} [Fintype ι]
  [DecidableEq ι] [Fintype κ] [DecidableEq κ] {s : ι → ℤˣ} {t : κ → ℤˣ}
  {V : FramedHermitianSpace E s} {V' : FramedHermitianSpace E t}
  {A W : Type*} [CommSemiring A] [AddCommMonoid W] [Module A W]
  {ρ : Representation A (infiniteAdelicUnitaryGroup E t) W}
  {ρ' : Representation A (infiniteAdelicUnitaryGroup E s) W}
  (e : ι ≃ κ) (h : s ∘ e.symm = t) (hV : (V.reindex e).castSigns h = V')
  (hρ : ρ.comp (infiniteAdelicUnitaryGroup.reindexEquiv E e h).toMonoidHom = ρ')

include hV hρ in
/-- A function on `G_f(κ)` is coinduced for `V′` exactly when its reindexing is coinduced for `V`:
the rational points of `V′` are the reindexed rational points of `V`. -/
private theorem mem_coindV_iff_comp_reindexEquiv {f : finiteAdelicUnitaryGroup E κ → W} :
    f ∈ coindV V'.finiteRationalEmbedding (V'.coefficientRep ρ) ↔
      f ∘ finiteAdelicUnitaryGroup.reindexEquiv E e ∈
        coindV V.finiteRationalEmbedding (V.coefficientRep ρ') := by
  subst h hV hρ
  have hr (γ : adelicUnitaryGroup E s) : adelicUnitaryGroup.reindexEquiv E e s γ =
      adelicUnitaryGroup.reindexEquivOfEq E e rfl γ := Subtype.ext (by simp)
  rw [mem_coindV_finiteRationalEmbedding_iff, mem_coindV_finiteRationalEmbedding_iff,
    castSigns_rfl, rationalPoints_reindex]
  simp only [Subgroup.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    (finiteAdelicUnitaryGroup.reindexEquiv E e).surjective.forall, MulEquiv.toMonoidHom_eq_coe,
    MonoidHom.coe_ofClass, hr, adelicUnitaryGroup.finitePart_reindexEquivOfEq,
    adelicUnitaryGroup.infinitePart_reindexEquivOfEq, ← map_mul, Function.comp_apply,
    MonoidHom.comp_apply, ContinuousMulEquiv.toMulEquiv_eq_coe, ContinuousMulEquiv.coe_toMulEquiv]

/-- **Reindexing coinduced functions**: the linear equivalence sending a coinduced function `φ` on
`V` to the coinduced function `g ↦ φ(e⁻¹ g)` on the reindexed space `V′`. -/
def coindVReindexEquiv :
    coindV V.finiteRationalEmbedding (V.coefficientRep ρ') ≃ₗ[A]
      coindV V'.finiteRationalEmbedding (V'.coefficientRep ρ) :=
  (LinearEquiv.funCongrLeft A W
    (finiteAdelicUnitaryGroup.reindexEquiv E e).symm.toEquiv).ofSubmodules _ _ <| by
      ext f
      rw [Submodule.mem_map_equiv, mem_coindV_iff_comp_reindexEquiv e h hV hρ]
      rfl

/-- The reindexing of `φ` is `g ↦ φ(e⁻¹ g)`. -/
@[simp]
theorem coindVReindexEquiv_apply (φ : coindV V.finiteRationalEmbedding (V.coefficientRep ρ'))
    (g : finiteAdelicUnitaryGroup E κ) :
    (coindVReindexEquiv e h hV hρ φ).val g =
      φ.val ((finiteAdelicUnitaryGroup.reindexEquiv E e).symm g) :=
  (rfl)

/-- The inverse reindexing of `φ` is `g ↦ φ(e g)`. -/
@[simp]
theorem coindVReindexEquiv_symm_apply
    (φ : coindV V'.finiteRationalEmbedding (V'.coefficientRep ρ))
    (g : finiteAdelicUnitaryGroup E ι) :
    ((coindVReindexEquiv e h hV hρ).symm φ).val g =
      φ.val (finiteAdelicUnitaryGroup.reindexEquiv E e g) :=
  (rfl)

/-- **Reindexing identifies the algebraic modular forms** on `V` and on the reindexed space. -/
@[simp]
theorem coindVReindexEquiv_mem_algebraicModularForms_iff
    {φ : coindV V.finiteRationalEmbedding (V.coefficientRep ρ')} :
    coindVReindexEquiv e h hV hρ φ ∈ V'.algebraicModularForms ρ ↔
      φ ∈ V.algebraicModularForms ρ' := by
  rw [mem_algebraicModularForms_iff_isOpen, mem_algebraicModularForms_iff_isOpen,
    ← (finiteAdelicUnitaryGroup.reindexEquiv E e).symm.toHomeomorph.isOpen_preimage]
  refine iff_of_eq (congrArg IsOpen (Set.ext fun u ↦ ?_))
  simp only [Set.mem_preimage, SetLike.mem_coe, mem_rightTranslationStabilizer,
    coindVReindexEquiv_apply, map_mul]
  exact ((finiteAdelicUnitaryGroup.reindexEquiv E e).symm.surjective.forall
    (p := fun g ↦ φ.val (g * (finiteAdelicUnitaryGroup.reindexEquiv E e).symm u) = φ.val g)).symm

variable {K : Subgroup (finiteAdelicUnitaryGroup E ι)} {χ : K →* A}
  {K' : Subgroup (finiteAdelicUnitaryGroup E κ)} {χ' : K' →* A}
  (hK : ∀ k, (finiteAdelicUnitaryGroup.reindexEquiv E e).symm k ∈ K ↔ k ∈ K')
  (hχ : ∀ k : K', χ ⟨(finiteAdelicUnitaryGroup.reindexEquiv E e).symm k, (hK k).2 k.prop⟩ = χ' k)

include hχ in
/-- **Reindexing identifies the forms of a level and character**: the reindexing of `φ` has the
level `(K', χ')`, the preimage of `(K, χ)` under the inverse reindexing, exactly when `φ` has the
level `(K, χ)`. -/
theorem coindVReindexEquiv_mem_algebraicModularFormsOfLevel_iff
    {φ : coindV V.finiteRationalEmbedding (V.coefficientRep ρ')} :
    coindVReindexEquiv e h hV hρ φ ∈ V'.algebraicModularFormsOfLevel ρ K' χ' ↔
      φ ∈ V.algebraicModularFormsOfLevel ρ' K χ := by
  rw [mem_algebraicModularFormsOfLevel_iff, mem_algebraicModularFormsOfLevel_iff,
    coindVReindexEquiv_mem_algebraicModularForms_iff]
  refine and_congr_right fun _ ↦ ⟨fun H k g ↦ ?_, fun H k g ↦ ?_⟩
  · have hk : finiteAdelicUnitaryGroup.reindexEquiv E e k ∈ K' := (hK _).1 (by simp)
    simpa [← hχ] using H ⟨_, hk⟩ (finiteAdelicUnitaryGroup.reindexEquiv E e g)
  · simpa [← hχ] using H ⟨_, (hK k).2 k.prop⟩ ((finiteAdelicUnitaryGroup.reindexEquiv E e).symm g)

/-- **Reindexing forms of a level and character**: the linear equivalence `φ ↦ (g ↦ φ(e⁻¹ g))` from
the forms of level `(K, χ)` on `V` to the forms on the reindexed space `V′` of level `(K', χ')`, the
preimage of `(K, χ)` under the inverse reindexing. -/
def algebraicModularFormsOfLevelReindexEquiv :
    V.algebraicModularFormsOfLevel ρ' K χ ≃ₗ[A] V'.algebraicModularFormsOfLevel ρ K' χ' :=
  (coindVReindexEquiv e h hV hρ).ofSubmodules _ _ <| by
    ext φ
    rw [Submodule.mem_map_equiv,
      ← coindVReindexEquiv_mem_algebraicModularFormsOfLevel_iff e h hV hρ hK hχ,
      LinearEquiv.apply_symm_apply]

/-- As a coinduced function, the reindexing of a form `φ` is `coindVReindexEquiv` of `φ`. -/
@[simp]
theorem coe_algebraicModularFormsOfLevelReindexEquiv
    (φ : V.algebraicModularFormsOfLevel ρ' K χ) :
    (algebraicModularFormsOfLevelReindexEquiv e h hV hρ hK hχ φ).val =
      coindVReindexEquiv e h hV hρ φ.val :=
  (rfl)

/-- As a coinduced function, the inverse reindexing of a form `φ` is the inverse of
`coindVReindexEquiv` at `φ`. -/
@[simp]
theorem coe_algebraicModularFormsOfLevelReindexEquiv_symm
    (φ : V'.algebraicModularFormsOfLevel ρ K' χ') :
    ((algebraicModularFormsOfLevelReindexEquiv e h hV hρ hK hχ).symm φ).val =
      (coindVReindexEquiv e h hV hρ).symm φ.val :=
  (rfl)

/-- **The scalar functions of a reindexed form**: at a reindexed adelic point, the scalar function
of the reindexing of `φ` is that of `φ` at the original point. -/
theorem adelicFunction_coindVReindexEquiv (L : W →ₗ[A] A)
    (φ : coindV V.finiteRationalEmbedding (V.coefficientRep ρ')) (g : adelicUnitaryGroup E s) :
    adelicFunction ρ L (coindVReindexEquiv e h hV hρ φ).val
        (adelicUnitaryGroup.reindexEquivOfEq E e h g) =
      adelicFunction ρ' L φ.val g := by
  rw [adelicFunction_apply, adelicFunction_apply, adelicUnitaryGroup.infinitePart_reindexEquivOfEq,
    adelicUnitaryGroup.finitePart_reindexEquivOfEq, coindVReindexEquiv_apply,
    ContinuousMulEquiv.symm_apply_apply, ← map_inv]
  exact congrArg (fun σ : Representation A (infiniteAdelicUnitaryGroup E s) W ↦
    L (σ _ (φ.val _))) hρ

end TauCeti.FramedHermitianSpace
