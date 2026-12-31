/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.CategoryTheory.Sites.Sheafification
public import Mathlib.RingTheory.Ideal.Quotient.Operations

import Mathlib.CategoryTheory.ConcreteCategory.EpiMono

/-!
# The quotient of a presheaf of commutative rings by section ideals

Let `F : Cᵒᵖ ⥤ CommRingCat.{u}` be a presheaf of commutative rings on a category `C` and let
`I : ∀ U : Cᵒᵖ, Ideal (F.obj U)` be a family of ideals compatible with restriction, i.e.,
`I U ≤ (I V).comap (F.map f).hom` for every morphism `f : U ⟶ V` in `Cᵒᵖ`. The quotient rings
`F.obj U ⧸ I U` assemble into a presheaf `TauCeti.CategoryTheory.Presheaf.quotientPresheaf F I hI`
equipped with a pointwise surjective projection `toQuotientPresheaf F I hI`. Given a Grothendieck
topology `J` on `C` admitting sheafification of `CommRingCat.{u}`-valued presheaves, its
sheafification is `TauCeti.CategoryTheory.Presheaf.quotientSheaf F I hI J`.

This common construction underlies both quotients of a sheaf of commutative rings by an ideal sheaf
(`SheafOfModules.Submodule.quotient`) and quotients of a presheaf of commutative rings by a natural
number (`TopCat.Presheaf.quotientNatSheaf`).

## Main definitions

* `TauCeti.CategoryTheory.Presheaf.quotientPresheaf`: the presheaf `U ↦ F(U) ⧸ I(U)`.
* `TauCeti.CategoryTheory.Presheaf.toQuotientPresheaf`: the projection `F ⟶ quotientPresheaf`.
* `TauCeti.CategoryTheory.Presheaf.quotientPresheafLift`: universal property of the quotient
  presheaf.
* `TauCeti.CategoryTheory.Presheaf.quotientSheaf`: sheafification of `quotientPresheaf`.
* `TauCeti.CategoryTheory.Presheaf.toQuotientSheaf`: the projection `F ⟶ (quotientSheaf).obj`.
* `TauCeti.CategoryTheory.Presheaf.quotientSheafLift`: universal property of the quotient sheaf.

## Main results

* `TauCeti.CategoryTheory.Presheaf.toQuotientPresheaf_app_surjective`: the presheaf projection is
  surjective on every object.
* `TauCeti.CategoryTheory.Presheaf.epi_toQuotientPresheaf`: the presheaf projection is an
  epimorphism.
* `TauCeti.CategoryTheory.Presheaf.toQuotientPresheaf_comp_quotientPresheafLift` and
  `TauCeti.CategoryTheory.Presheaf.quotientPresheaf_hom_ext`: factorization and uniqueness for
  `quotientPresheaf`.
* `TauCeti.CategoryTheory.Presheaf.le_ker_toQuotientSheaf_app`: the sheaf projection kills `I U`.
* `TauCeti.CategoryTheory.Presheaf.toQuotientSheaf_comp_quotientSheafLift_hom` and
  `TauCeti.CategoryTheory.Presheaf.quotientSheaf_hom_ext`: factorization and uniqueness for
  `quotientSheaf`.
-/

public section

universe v₁ u₁ u

open CategoryTheory Opposite

namespace TauCeti.CategoryTheory.Presheaf

variable {C : Type u₁} [Category.{v₁} C] (F : Cᵒᵖ ⥤ CommRingCat.{u})
  (I : ∀ U : Cᵒᵖ, Ideal (F.obj U))
  (hI : ∀ {U V : Cᵒᵖ} (f : U ⟶ V), I U ≤ (I V).comap (F.map f).hom)

/-! ### The quotient presheaf -/

/-- The presheaf of quotient rings `U ↦ F(U) ⧸ I(U)` for a restriction-compatible family of ideals
`I`. Exposed so consumers can work directly with the quotient ring carrier. -/
@[expose] noncomputable def quotientPresheaf : Cᵒᵖ ⥤ CommRingCat.{u} where
  obj U := CommRingCat.of (F.obj U ⧸ I U)
  map {U V} f := CommRingCat.ofHom (Ideal.quotientMap (I V) (F.map f).hom (hI f))
  map_id U := by
    apply CommRingCat.hom_ext
    apply Ideal.Quotient.ringHom_ext
    ext x
    simp
  map_comp f g := by
    apply CommRingCat.hom_ext
    apply Ideal.Quotient.ringHom_ext
    ext x
    simp

/-- The restriction map of `quotientPresheaf` sends the class of `s` to the class of
`F.map f s`. -/
@[simp]
theorem quotientPresheaf_map_mk {U V : Cᵒᵖ} (f : U ⟶ V) (s : F.obj U) :
    (quotientPresheaf F I hI).map f (Ideal.Quotient.mk (I U) s) =
      Ideal.Quotient.mk (I V) (F.map f s) :=
  (rfl)

/-- The projection `F ⟶ quotientPresheaf F I hI`, given sectionwise by the quotient map. -/
noncomputable def toQuotientPresheaf : F ⟶ quotientPresheaf F I hI where
  app U := CommRingCat.ofHom (Ideal.Quotient.mk (I U))
  naturality _ _ _ := by
    ext x
    rfl

/-- On each object, `toQuotientPresheaf` is the quotient map modulo `I U`. -/
@[simp]
theorem toQuotientPresheaf_app_apply (U : Cᵒᵖ) (s : F.obj U) :
    (toQuotientPresheaf F I hI).app U s = Ideal.Quotient.mk (I U) s :=
  (rfl)

/-- The projection onto the quotient presheaf is surjective on every ring of sections. -/
theorem toQuotientPresheaf_app_surjective (U : Cᵒᵖ) :
    Function.Surjective ((toQuotientPresheaf F I hI).app U) :=
  Ideal.Quotient.mk_surjective

/-- The projection onto the quotient presheaf is an epimorphism of presheaves. -/
instance epi_toQuotientPresheaf : Epi (toQuotientPresheaf F I hI) :=
  have : ∀ U, Epi ((toQuotientPresheaf F I hI).app U) := fun U ↦
    ConcreteCategory.epi_of_surjective _ (toQuotientPresheaf_app_surjective F I hI U)
  NatTrans.epi_of_epi_app _

/-- Universal property of `quotientPresheaf`: a morphism `ψ : F ⟶ G` killing `I U` on every object
`U` factors through `toQuotientPresheaf F I hI`. -/
noncomputable def quotientPresheafLift {G : Cᵒᵖ ⥤ CommRingCat.{u}} (ψ : F ⟶ G)
    (hψ : ∀ U, I U ≤ RingHom.ker (ψ.app U).hom) :
    quotientPresheaf F I hI ⟶ G where
  app U := CommRingCat.ofHom (Ideal.Quotient.lift (I U) (ψ.app U).hom (hψ U))
  naturality _ _ f := by
    apply CommRingCat.hom_ext
    apply Ideal.Quotient.ringHom_ext
    ext x
    exact ψ.naturality_apply f x

/-- On each object, `quotientPresheafLift` sends the class of `s` to `ψ.app U s`. -/
@[simp]
theorem quotientPresheafLift_app_mk {G : Cᵒᵖ ⥤ CommRingCat.{u}} (ψ : F ⟶ G)
    (hψ : ∀ U, I U ≤ RingHom.ker (ψ.app U).hom) (U : Cᵒᵖ) (s : F.obj U) :
    (quotientPresheafLift F I hI ψ hψ).app U (Ideal.Quotient.mk (I U) s) = ψ.app U s :=
  (rfl)

/-- `quotientPresheafLift` factors the given morphism through `toQuotientPresheaf`. -/
@[reassoc (attr := simp)]
theorem toQuotientPresheaf_comp_quotientPresheafLift {G : Cᵒᵖ ⥤ CommRingCat.{u}} (ψ : F ⟶ G)
    (hψ : ∀ U, I U ≤ RingHom.ker (ψ.app U).hom) :
    toQuotientPresheaf F I hI ≫ quotientPresheafLift F I hI ψ hψ = ψ := by
  ext U x
  rfl

/-- Morphisms out of `quotientPresheaf F I hI` are determined by precomposition with
`toQuotientPresheaf F I hI`. -/
theorem quotientPresheaf_hom_ext {G : Cᵒᵖ ⥤ CommRingCat.{u}}
    {α β : quotientPresheaf F I hI ⟶ G}
    (h : toQuotientPresheaf F I hI ≫ α = toQuotientPresheaf F I hI ≫ β) :
    α = β :=
  (cancel_epi (toQuotientPresheaf F I hI)).mp h

/-! ### The quotient sheaf -/

variable (J : GrothendieckTopology C) [HasWeakSheafify J CommRingCat.{u}]

/-- The quotient sheaf `F ⧸ I`, defined as the sheafification of `U ↦ F(U) ⧸ I(U)`. -/
noncomputable abbrev quotientSheaf : Sheaf J CommRingCat.{u} :=
  (presheafToSheaf J CommRingCat.{u}).obj (quotientPresheaf F I hI)

/-- The canonical projection `F ⟶ (quotientSheaf F I hI J).obj`. -/
noncomputable def toQuotientSheaf : F ⟶ (quotientSheaf F I hI J).obj :=
  toQuotientPresheaf F I hI ≫ CategoryTheory.toSheafify J (quotientPresheaf F I hI)

/-- `toQuotientSheaf` factors through the quotient presheaf and sheafification. -/
theorem toQuotientSheaf_def :
    toQuotientSheaf F I hI J =
      toQuotientPresheaf F I hI ≫ CategoryTheory.toSheafify J (quotientPresheaf F I hI) :=
  (rfl)

/-- The projection `toQuotientSheaf` kills the section ideals `I U`. -/
theorem le_ker_toQuotientSheaf_app (U : Cᵒᵖ) :
    I U ≤ RingHom.ker ((toQuotientSheaf F I hI J).app U).hom := by
  intro s hs
  have h0 : (toQuotientPresheaf F I hI).app U s = 0 := by
    rw [toQuotientPresheaf_app_apply]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hs
  rw [RingHom.mem_ker, toQuotientSheaf_def, NatTrans.comp_app, CommRingCat.comp_apply, h0, map_zero]

/-- Universal property of `quotientSheaf`: a morphism `ψ : F ⟶ S.obj` into a sheaf killing `I U` on
every object `U` factors through `toQuotientSheaf F I hI J`. -/
noncomputable def quotientSheafLift {S : Sheaf J CommRingCat.{u}} (ψ : F ⟶ S.obj)
    (hψ : ∀ U, I U ≤ RingHom.ker (ψ.app U).hom) :
    quotientSheaf F I hI J ⟶ S :=
  ⟨CategoryTheory.sheafifyLift J (quotientPresheafLift F I hI ψ hψ) S.property⟩

/-- `quotientSheafLift` factors the given morphism through `toQuotientSheaf`. -/
@[reassoc (attr := simp)]
theorem toQuotientSheaf_comp_quotientSheafLift_hom {S : Sheaf J CommRingCat.{u}} (ψ : F ⟶ S.obj)
    (hψ : ∀ U, I U ≤ RingHom.ker (ψ.app U).hom) :
    toQuotientSheaf F I hI J ≫ (quotientSheafLift F I hI J ψ hψ).hom = ψ := by
  rw [toQuotientSheaf_def, Category.assoc, quotientSheafLift,
    CategoryTheory.toSheafify_sheafifyLift, toQuotientPresheaf_comp_quotientPresheafLift]

/-- Morphisms out of `quotientSheaf F I hI J` into a sheaf are determined by precomposition with
`toQuotientSheaf F I hI J`. -/
theorem quotientSheaf_hom_ext {S : Sheaf J CommRingCat.{u}}
    {α β : quotientSheaf F I hI J ⟶ S}
    (h : toQuotientSheaf F I hI J ≫ α.hom = toQuotientSheaf F I hI J ≫ β.hom) :
    α = β := by
  refine ObjectProperty.hom_ext _ (CategoryTheory.sheafify_hom_ext J α.hom β.hom S.property ?_)
  refine quotientPresheaf_hom_ext F I hI ?_
  simpa only [toQuotientSheaf_def, Category.assoc] using h

end TauCeti.CategoryTheory.Presheaf
