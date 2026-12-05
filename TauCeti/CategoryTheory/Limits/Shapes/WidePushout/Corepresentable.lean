/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Yoneda
public import TauCeti.CategoryTheory.Limits.Shapes.FiberPower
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

* `TauCeti.CategoryTheory.Limits.val_fiberPowerCorepresentableBy_homEquiv`,
  `TauCeti.CategoryTheory.Limits.ι_fiberPowerCorepresentableBy_homEquiv_symm`,
  `TauCeti.CategoryTheory.Limits.val_fiberPowerUliftCorepresentableBy_homEquiv`,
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
    { toFun e := fiberPower.mk (coyoneda.map φ.op) J e.val e.property
      invFun e := ⟨fiberPower.val e, fiberPower.val_condition e⟩
      left_inv _ := Subtype.ext (funext fun _ ↦ fiberPower.val_mk ..)
      right_inv _ := fiberPower.ext fun _ ↦ fiberPower.val_mk .. }
  homEquiv_comp _ _ := fiberPower.ext fun _ ↦ by
    simp [widePushoutHomEquiv_apply_coe]

@[simp] theorem val_fiberPowerCorepresentableBy_homEquiv {A : C}
    (g : widePushout B (fun _ : J ↦ X) (fun _ ↦ φ) ⟶ A) (j : J) :
    fiberPower.val ((fiberPowerCorepresentableBy φ J).homEquiv g) j =
      WidePushout.ι (fun _ : J ↦ φ) j ≫ g := by
  simp [fiberPowerCorepresentableBy]

@[reassoc (attr := simp)] theorem ι_fiberPowerCorepresentableBy_homEquiv_symm {A : C}
    (e : (fiberPower (coyoneda.map φ.op) J).obj A) (j : J) :
    WidePushout.ι (fun _ : J ↦ φ) j ≫ (fiberPowerCorepresentableBy φ J).homEquiv.symm e =
      fiberPower.val e j :=
  ι_widePushoutHomEquiv_symm ..

/-- The `J`-fold fibre power of `uliftCoyoneda.map φ.op` is corepresented by the wide pushout of
`J` copies of `φ`. -/
noncomputable def fiberPowerUliftCorepresentableBy :
    (fiberPower (uliftCoyoneda.{w'}.map φ.op) J).CorepresentableBy
      (widePushout B (fun _ : J ↦ X) (fun _ ↦ φ)) where
  homEquiv {A} := (widePushoutHomEquiv (fun _ : J ↦ φ) A).trans
    { toFun e := fiberPower.mk (uliftCoyoneda.{w'}.map φ.op) J
        (fun j ↦ ⟨e.val j⟩) (fun i j ↦ congr_arg ULift.up (e.property i j))
      invFun e := ⟨fun j ↦ (fiberPower.val e j).down,
        fun i j ↦ congr_arg ULift.down (fiberPower.val_condition e i j)⟩
      left_inv _ := Subtype.ext (funext fun _ ↦ by simp)
      right_inv _ := fiberPower.ext fun _ ↦ by simp }
  homEquiv_comp _ _ := fiberPower.ext fun _ ↦ by
    simp [widePushoutHomEquiv_apply_coe]

@[simp] theorem val_fiberPowerUliftCorepresentableBy_homEquiv {A : C}
    (g : widePushout B (fun _ : J ↦ X) (fun _ ↦ φ) ⟶ A) (j : J) :
    fiberPower.val ((fiberPowerUliftCorepresentableBy.{u, v, w, w'} φ J).homEquiv g) j =
      ULift.up (WidePushout.ι (fun _ : J ↦ φ) j ≫ g) := by
  simp [fiberPowerUliftCorepresentableBy]

@[reassoc (attr := simp)] theorem ι_fiberPowerUliftCorepresentableBy_homEquiv_symm {A : C}
    (e : (fiberPower (uliftCoyoneda.{w'}.map φ.op) J).obj A) (j : J) :
    WidePushout.ι (fun _ : J ↦ φ) j ≫
      (fiberPowerUliftCorepresentableBy.{u, v, w, w'} φ J).homEquiv.symm e =
        (fiberPower.val e j).down := by
  simp [fiberPowerUliftCorepresentableBy]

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
        ((fiberPowerCorepresentableBy φ J).homEquiv g) :=
  fiberPower.ext fun j' ↦ by simp

/-- Under `fiberPowerUliftCorepresentableBy`, precomposition with `widePushoutReindex φ σ`
corresponds to reindexing along `σ`. -/
theorem fiberPowerUliftCorepresentableBy_homEquiv_widePushoutReindex_comp
    (σ : J' → J) {A : C} (g : widePushout B (fun _ : J ↦ X) (fun _ ↦ φ) ⟶ A) :
    (fiberPowerUliftCorepresentableBy.{u, v, w, w'} φ J').homEquiv (widePushoutReindex φ σ ≫ g) =
      (fiberPower.reindex (uliftCoyoneda.{w'}.map φ.op) σ).app A
        ((fiberPowerUliftCorepresentableBy.{u, v, w, w'} φ J).homEquiv g) :=
  fiberPower.ext fun j' ↦ by simp

end ReindexCompat

end TauCeti.CategoryTheory.Limits
