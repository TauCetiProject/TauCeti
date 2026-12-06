/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Limits.FunctorCategory.Shapes.FiberPower
public import TauCeti.CategoryTheory.Limits.Shapes.WidePushout.Basic

/-!
# Corepresentability of fibre powers via wide pushouts

When `J` is nonempty, the `J`-fold fibre powers of `coyoneda.map φ.op` and `uliftCoyoneda.map φ.op`
are corepresented by the wide pushout of `J` copies of `φ`, compatibly with index reindexing.

## Main definitions

* `TauCeti.CategoryTheory.Limits.fiberPowerCorepresentableBy`: corepresentation of
  `fiberPower (coyoneda.map φ.op) J` by the wide pushout of `J` copies of `φ`.
* `TauCeti.CategoryTheory.Limits.fiberPowerUliftCorepresentableBy`: corepresentation of
  `fiberPower (uliftCoyoneda.map φ.op) J` by the wide pushout of `J` copies of `φ`.

## Main results

* `TauCeti.CategoryTheory.Limits.multiequalizer_ι_fiberPowerCorepresentableBy_homEquiv`,
  `TauCeti.CategoryTheory.Limits.ι_fiberPowerCorepresentableBy_homEquiv_symm`,
  `TauCeti.CategoryTheory.Limits.multiequalizer_ι_fiberPowerUliftCorepresentableBy_homEquiv`,
  `TauCeti.CategoryTheory.Limits.ι_fiberPowerUliftCorepresentableBy_homEquiv_symm`: evaluation of
  the corepresentation equivalences on legs.
* `TauCeti.CategoryTheory.Limits.fiberPowerCorepresentableBy_homEquiv_widePushoutReindex_comp`,
  `TauCeti.CategoryTheory.Limits.fiberPowerUliftCorepresentableBy_homEquiv_widePushoutReindex_comp`:
  compatibility of both corepresentations with wide-pushout reindexing.

## References

* Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), files
  `src/Lib/Cohomology/Etale/Basic.lean` (`New.Variety.cech`, `New.Variety.cech.proj`) and
  `src/Lib/PadicComparison/Descent/AlmostDescent.lean` (`New.Variety.exists_repr_cech`).
-/

public section

open CategoryTheory CategoryTheory.Limits

universe u v w w'

namespace TauCeti.CategoryTheory.Limits

variable {C : Type u} [Category.{v} C]

section ConstantCopies

variable {B X : C} (φ : B ⟶ X) (J : Type w) [Nonempty J]
  [HasWidePushout B (fun _ : J ↦ X) (fun _ ↦ φ)]

/-- The `J`-fold fibre power of `coyoneda.map φ.op` is corepresented by the wide pushout of `J`
copies of `φ`. -/
noncomputable def fiberPowerCorepresentableBy :
    (fiberPower (coyoneda.map φ.op) J).CorepresentableBy
      (widePushout B (fun _ : J ↦ X) (fun _ ↦ φ)) where
  homEquiv {A} := (widePushoutHomEquiv (fun _ : J ↦ φ) A).trans
    (fiberPowerObjEquiv (coyoneda.map φ.op) J A).symm
  homEquiv_comp f g := (fiberPowerObjEquiv (coyoneda.map φ.op) J _).injective <|
    Subtype.ext <| funext fun j ↦ by
      rw [Equiv.trans_apply, Equiv.apply_symm_apply, fiberPowerObjEquiv_map_val,
        Equiv.trans_apply, Equiv.apply_symm_apply, widePushoutHomEquiv_apply_coe,
        widePushoutHomEquiv_apply_coe]
      exact (Category.assoc _ _ _).symm

@[simp] theorem multiequalizer_ι_fiberPowerCorepresentableBy_homEquiv {A : C}
    (g : widePushout B (fun _ : J ↦ X) (fun _ ↦ φ) ⟶ A) (j : J) :
    (Multiequalizer.ι (fiberPowerIndex (coyoneda.map φ.op) J) j).app A
        ((fiberPowerCorepresentableBy φ J).homEquiv g) =
      ULift.up (WidePushout.ι (fun _ : J ↦ φ) j ≫ g) := by
  simp only [fiberPowerCorepresentableBy, Equiv.trans_apply,
    multiequalizer_ι_fiberPowerObjEquiv_symm, widePushoutHomEquiv_apply_coe]
  rfl

@[reassoc (attr := simp)] theorem ι_fiberPowerCorepresentableBy_homEquiv_symm {A : C}
    (e : (fiberPower (coyoneda.map φ.op) J).obj A) (j : J) :
    WidePushout.ι (fun _ : J ↦ φ) j ≫ (fiberPowerCorepresentableBy φ J).homEquiv.symm e =
      ((Multiequalizer.ι (fiberPowerIndex (coyoneda.map φ.op) J) j).app A e).down := by
  simp only [fiberPowerCorepresentableBy, Equiv.symm_trans_apply, Equiv.symm_symm,
    ι_widePushoutHomEquiv_symm, fiberPowerObjEquiv_apply_val]

/-- The `J`-fold fibre power of `uliftCoyoneda.map φ.op` is corepresented by the wide pushout of
`J` copies of `φ`. -/
noncomputable def fiberPowerUliftCorepresentableBy :
    (fiberPower (uliftCoyoneda.{w'}.map φ.op) J).CorepresentableBy
      (widePushout B (fun _ : J ↦ X) (fun _ ↦ φ)) where
  homEquiv {A} := (widePushoutHomEquiv (fun _ : J ↦ φ) A).trans <|
    ((Equiv.piCongrRight fun _ : J ↦ Equiv.ulift.{w'}.symm).subtypeEquiv fun _ ↦
      forall₂_congr fun _ _ ↦ ULift.up_injective.eq_iff.symm).trans
    (fiberPowerObjEquiv (uliftCoyoneda.{w'}.map φ.op) J A).symm
  homEquiv_comp f g := (fiberPowerObjEquiv (uliftCoyoneda.{w'}.map φ.op) J _).injective <|
    Subtype.ext <| funext fun j ↦ by
      rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.apply_symm_apply, fiberPowerObjEquiv_map_val,
        Equiv.trans_apply, Equiv.trans_apply, Equiv.apply_symm_apply]
      dsimp only [Equiv.subtypeEquiv, Equiv.piCongrRight, Equiv.coe_fn_mk, Pi.map,
        Equiv.ulift_symm_apply]
      rw [widePushoutHomEquiv_apply_coe, widePushoutHomEquiv_apply_coe]
      exact ULift.ext (Category.assoc _ _ _).symm

@[simp] theorem multiequalizer_ι_fiberPowerUliftCorepresentableBy_homEquiv {A : C}
    (g : widePushout B (fun _ : J ↦ X) (fun _ ↦ φ) ⟶ A) (j : J) :
    (Multiequalizer.ι (fiberPowerIndex (uliftCoyoneda.{w'}.map φ.op) J) j).app A
        ((fiberPowerUliftCorepresentableBy.{u, v, w, w'} φ J).homEquiv g) =
      ULift.up (ULift.up (WidePushout.ι (fun _ : J ↦ φ) j ≫ g)) := by
  simp only [fiberPowerUliftCorepresentableBy, Equiv.trans_apply,
    multiequalizer_ι_fiberPowerObjEquiv_symm]
  exact congr_arg ULift.up (congr_arg ULift.up (widePushoutHomEquiv_apply_coe ..))

@[reassoc (attr := simp)] theorem ι_fiberPowerUliftCorepresentableBy_homEquiv_symm {A : C}
    (e : (fiberPower (uliftCoyoneda.{w'}.map φ.op) J).obj A) (j : J) :
    WidePushout.ι (fun _ : J ↦ φ) j ≫
      (fiberPowerUliftCorepresentableBy.{u, v, w, w'} φ J).homEquiv.symm e =
        ((Multiequalizer.ι (fiberPowerIndex (uliftCoyoneda.{w'}.map φ.op) J) j).app A
          e).down.down := by
  simp only [fiberPowerUliftCorepresentableBy, Equiv.symm_trans_apply, Equiv.symm_symm,
    ι_widePushoutHomEquiv_symm]
  dsimp only [Equiv.subtypeEquiv, Equiv.piCongrRight, Equiv.symm, Equiv.coe_fn_mk, Pi.map,
    Equiv.ulift]
  exact congr_arg ULift.down (fiberPowerObjEquiv_apply_val ..)

end ConstantCopies

section ReindexCompat

variable {B X : C} (φ : B ⟶ X) {J J' : Type w} [Nonempty J] [Nonempty J']
  [HasWidePushout B (fun _ : J ↦ X) (fun _ ↦ φ)] [HasWidePushout B (fun _ : J' ↦ X) (fun _ ↦ φ)]

/-- Under `fiberPowerCorepresentableBy`, precomposition with `widePushoutReindex φ σ` corresponds to
reindexing along `σ`. -/
theorem fiberPowerCorepresentableBy_homEquiv_widePushoutReindex_comp
    (σ : J' → J) {A : C} (g : widePushout B (fun _ : J ↦ X) (fun _ ↦ φ) ⟶ A) :
    (fiberPowerCorepresentableBy φ J').homEquiv (widePushoutReindex φ σ ≫ g) =
      (fiberPower.reindex (coyoneda.map φ.op) σ).app A
        ((fiberPowerCorepresentableBy φ J).homEquiv g) := by
  refine (fiberPowerObjEquiv (coyoneda.map φ.op) J' A).injective (Subtype.ext (funext fun j' ↦ ?_))
  rw [fiberPowerObjEquiv_apply_val, fiberPowerObjEquiv_apply_val,
    multiequalizer_ι_fiberPowerCorepresentableBy_homEquiv]
  have h := congr_arg (fun γ ↦ (γ.app A ((fiberPowerCorepresentableBy φ J).homEquiv g)).down)
    (fiberPower.reindex_ι (coyoneda.map φ.op) σ j')
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply] at h
  exact (ι_widePushoutReindex_assoc φ σ j' g).trans
    ((congr_arg ULift.down
      (multiequalizer_ι_fiberPowerCorepresentableBy_homEquiv φ J g (σ j'))).symm.trans h.symm)

/-- Under `fiberPowerUliftCorepresentableBy`, precomposition with `widePushoutReindex φ σ`
corresponds to reindexing along `σ`. -/
theorem fiberPowerUliftCorepresentableBy_homEquiv_widePushoutReindex_comp
    (σ : J' → J) {A : C} (g : widePushout B (fun _ : J ↦ X) (fun _ ↦ φ) ⟶ A) :
    (fiberPowerUliftCorepresentableBy.{u, v, w, w'} φ J').homEquiv (widePushoutReindex φ σ ≫ g) =
      (fiberPower.reindex (uliftCoyoneda.{w'}.map φ.op) σ).app A
        ((fiberPowerUliftCorepresentableBy.{u, v, w, w'} φ J).homEquiv g) := by
  refine (fiberPowerObjEquiv (uliftCoyoneda.{w'}.map φ.op) J' A).injective
    (Subtype.ext (funext fun j' ↦ ?_))
  rw [fiberPowerObjEquiv_apply_val, fiberPowerObjEquiv_apply_val,
    multiequalizer_ι_fiberPowerUliftCorepresentableBy_homEquiv]
  have h := congr_arg
    (fun γ ↦ (γ.app A ((fiberPowerUliftCorepresentableBy.{u, v, w, w'} φ J).homEquiv g)).down)
    (fiberPower.reindex_ι (uliftCoyoneda.{w'}.map φ.op) σ j')
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply] at h
  exact (congr_arg ULift.up (ι_widePushoutReindex_assoc φ σ j' g)).trans
    ((congr_arg ULift.down
      (multiequalizer_ι_fiberPowerUliftCorepresentableBy_homEquiv.{u, v, w, w'} φ J g
        (σ j'))).symm.trans h.symm)

end ReindexCompat

end TauCeti.CategoryTheory.Limits
