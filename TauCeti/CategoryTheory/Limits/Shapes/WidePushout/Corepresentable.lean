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

When `J` is nonempty and `p : E ⟶ Y` is compatible with corepresentations `E.CorepresentableBy X`
and `Y.CorepresentableBy B` along `φ : B ⟶ X`, the `J`-fold fibre power `fiberPower p J` is
corepresented by the wide pushout of `J` copies of `φ`
(`TauCeti.CategoryTheory.Limits.fiberPowerCorepresentableByOfCorepresentableBy`), compatibly with
index reindexing. Specializing to `coyoneda` and `uliftCoyoneda` yields
`TauCeti.CategoryTheory.Limits.fiberPowerCorepresentableBy` and
`TauCeti.CategoryTheory.Limits.fiberPowerUliftCorepresentableBy`.

## Main definitions

* `TauCeti.CategoryTheory.Limits.fiberPowerCorepresentableByOfCorepresentableBy`: corepresentation
  of `fiberPower p J` by `widePushout B (fun _ ↦ X) (fun _ ↦ φ)` for any compatible
  corepresentations of `E` and `Y`.
* `TauCeti.CategoryTheory.Limits.fiberPowerCorepresentableBy`: specialization to
  `coyoneda.map φ.op`.
* `TauCeti.CategoryTheory.Limits.fiberPowerUliftCorepresentableBy`: specialization to
  `uliftCoyoneda.map φ.op`.

## Main results

* `fiberPowerCorepresentableByOfCorepresentableBy_homEquiv_apply`,
  `multiequalizer_ι_fiberPowerCorepresentableByOfCorepresentableBy_homEquiv`,
  `ι_fiberPowerCorepresentableByOfCorepresentableBy_homEquiv_symm`:
  characterization and leg evaluation of the general corepresentation equivalence and its inverse.
* `fiberPowerCorepresentableByOfCorepresentableBy_homEquiv_widePushoutReindex_comp`:
  compatibility of the general corepresentation with wide-pushout reindexing.
* `coyoneda_map_corepresentableBy_homEquiv`, `uliftCoyoneda_map_corepresentableBy_homEquiv`:
  compatibility of `coyoneda.map` and `uliftCoyoneda.map` with canonical corepresentations.
* `multiequalizer_ι_fiberPowerCorepresentableBy_homEquiv`,
  `ι_fiberPowerCorepresentableBy_homEquiv_symm`,
  `multiequalizer_ι_fiberPowerUliftCorepresentableBy_homEquiv`,
  `ι_fiberPowerUliftCorepresentableBy_homEquiv_symm`,
  `fiberPowerCorepresentableBy_homEquiv_widePushoutReindex_comp`,
  `fiberPowerUliftCorepresentableBy_homEquiv_widePushoutReindex_comp`:
  leg evaluation and reindex compatibility for the `coyoneda` and `uliftCoyoneda` specializations.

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

section General

variable {E Y : C ⥤ Type w'} {p : E ⟶ Y} {B X : C} {φ : B ⟶ X}
  (hE : E.CorepresentableBy X) (hY : Y.CorepresentableBy B)
  (hp : ∀ {A : C} (g : X ⟶ A), p.app A (hE.homEquiv g) = hY.homEquiv (φ ≫ g))

/-- The object-level equivalence between morphisms out of the wide pushout of `J` copies of `φ`
and sections of `fiberPower p J`. -/
noncomputable def fiberPowerWidePushoutHomEquiv (J : Type w) [Nonempty J]
    [HasWidePushout B (fun _ : J ↦ X) (fun _ ↦ φ)] (A : C) :
    (widePushout B (fun _ : J ↦ X) (fun _ ↦ φ) ⟶ A) ≃ (fiberPower p J).obj A :=
  (widePushoutHomEquiv (fun _ : J ↦ φ) A).trans <|
    ((Equiv.piCongrRight fun _ : J ↦ hE.homEquiv (Y := A)).subtypeEquiv fun _ ↦
      forall₂_congr fun _ _ ↦ by
        simp only [Equiv.piCongrRight_apply, Pi.map_apply, hp]
        exact hY.homEquiv.injective.eq_iff.symm).trans
    (fiberPowerObjEquiv p J A).symm

/-- The `j`-th multiequalizer projection of `fiberPowerWidePushoutHomEquiv hE hY hp J A g` is
`ULift.up (hE.homEquiv (WidePushout.ι _ j ≫ g))`. -/
@[simp] theorem multiequalizer_ι_fiberPowerWidePushoutHomEquiv (J : Type w) [Nonempty J]
    [HasWidePushout B (fun _ : J ↦ X) (fun _ ↦ φ)] (A : C)
    (g : widePushout B (fun _ : J ↦ X) (fun _ ↦ φ) ⟶ A) (j : J) :
    (Multiequalizer.ι (fiberPowerIndex p J) j).app A
        (fiberPowerWidePushoutHomEquiv hE hY hp J A g) =
      ULift.up (hE.homEquiv (WidePushout.ι (fun _ : J ↦ φ) j ≫ g)) := by
  simp only [fiberPowerWidePushoutHomEquiv, Equiv.trans_apply,
    multiequalizer_ι_fiberPowerObjEquiv_symm, Equiv.subtypeEquiv_apply, Equiv.piCongrRight_apply,
    Pi.map_apply, widePushoutHomEquiv_apply_coe]
  -- Both sides are `ULift.up (hE.homEquiv (WidePushout.ι _ j ≫ g))`.
  rfl

/-- If `E.CorepresentableBy X` and `Y.CorepresentableBy B` are compatible with `p : E ⟶ Y` along
`φ : B ⟶ X`, then for nonempty `J` the `J`-fold fibre power `fiberPower p J` is corepresented by
the wide pushout of `J` copies of `φ`. -/
noncomputable def fiberPowerCorepresentableByOfCorepresentableBy (J : Type w) [Nonempty J]
    [HasWidePushout B (fun _ : J ↦ X) (fun _ ↦ φ)] :
    (fiberPower p J).CorepresentableBy (widePushout B (fun _ : J ↦ X) (fun _ ↦ φ)) where
  homEquiv {A} := fiberPowerWidePushoutHomEquiv hE hY hp J A
  homEquiv_comp f g := fiberPower.obj_ext fun j ↦ by
    have hnat := NatTrans.naturality_apply (Multiequalizer.ι (fiberPowerIndex p J) j) f
      (fiberPowerWidePushoutHomEquiv hE hY hp J _ g)
    simp only [multiequalizer_ι_fiberPowerWidePushoutHomEquiv, hE.homEquiv_comp, Functor.map_comp,
      ConcreteCategory.comp_apply] at hnat ⊢
    exact hnat.symm

/-- The corepresentation equivalence sends `g` to the fibre-power element whose `j`-th component
is `hE.homEquiv (WidePushout.ι _ j ≫ g)`. -/
theorem fiberPowerCorepresentableByOfCorepresentableBy_homEquiv_apply
    (J : Type w) [Nonempty J] [HasWidePushout B (fun _ : J ↦ X) (fun _ ↦ φ)] {A : C}
    (g : widePushout B (fun _ : J ↦ X) (fun _ ↦ φ) ⟶ A) :
    (fiberPowerCorepresentableByOfCorepresentableBy hE hY hp J).homEquiv g =
      (fiberPowerObjEquiv p J A).symm
        ⟨fun j ↦ hE.homEquiv (WidePushout.ι (fun _ : J ↦ φ) j ≫ g),
          fun j₁ j₂ ↦ by simp only [hp, WidePushout.arrow_ι_assoc (arrows := fun _ : J ↦ φ)]⟩ := by
  refine fiberPower.obj_ext fun j ↦ ?_
  rw [multiequalizer_ι_fiberPowerObjEquiv_symm]
  exact multiequalizer_ι_fiberPowerWidePushoutHomEquiv hE hY hp J A g j

/-- The `j`-th component of the corepresenting section of `g` is
`ULift.up (hE.homEquiv (WidePushout.ι _ j ≫ g))`. -/
@[simp] theorem multiequalizer_ι_fiberPowerCorepresentableByOfCorepresentableBy_homEquiv
    (J : Type w) [Nonempty J] [HasWidePushout B (fun _ : J ↦ X) (fun _ ↦ φ)] {A : C}
    (g : widePushout B (fun _ : J ↦ X) (fun _ ↦ φ) ⟶ A) (j : J) :
    (Multiequalizer.ι (fiberPowerIndex p J) j).app A
        ((fiberPowerCorepresentableByOfCorepresentableBy hE hY hp J).homEquiv g) =
      ULift.up (hE.homEquiv (WidePushout.ι (fun _ : J ↦ φ) j ≫ g)) := by
  rw [fiberPowerCorepresentableByOfCorepresentableBy_homEquiv_apply,
    multiequalizer_ι_fiberPowerObjEquiv_symm]

/-- Composing `WidePushout.ι _ j` with the inverse of the corepresentation equivalence recovers
`hE.homEquiv.symm` of the `j`-th projection of `e`. -/
@[reassoc (attr := simp)]
theorem ι_fiberPowerCorepresentableByOfCorepresentableBy_homEquiv_symm
    (J : Type w) [Nonempty J] [HasWidePushout B (fun _ : J ↦ X) (fun _ ↦ φ)] {A : C}
    (e : (fiberPower p J).obj A) (j : J) :
    WidePushout.ι (fun _ : J ↦ φ) j ≫
        (fiberPowerCorepresentableByOfCorepresentableBy hE hY hp J).homEquiv.symm e =
      hE.homEquiv.symm ((Multiequalizer.ι (fiberPowerIndex p J) j).app A e).down := by
  have h := multiequalizer_ι_fiberPowerCorepresentableByOfCorepresentableBy_homEquiv hE hY hp J
    ((fiberPowerCorepresentableByOfCorepresentableBy hE hY hp J).homEquiv.symm e) j
  rw [Equiv.apply_symm_apply] at h
  exact hE.homEquiv.injective (by simpa using (congrArg ULift.down h).symm)

/-- Under `fiberPowerCorepresentableByOfCorepresentableBy`, precomposition with
`widePushoutReindex φ σ` corresponds to reindexing along `σ`. -/
theorem fiberPowerCorepresentableByOfCorepresentableBy_homEquiv_widePushoutReindex_comp
    {J J' : Type w} [Nonempty J] [Nonempty J']
    [HasWidePushout B (fun _ : J ↦ X) (fun _ ↦ φ)]
    [HasWidePushout B (fun _ : J' ↦ X) (fun _ ↦ φ)]
    (σ : J' → J) {A : C} (g : widePushout B (fun _ : J ↦ X) (fun _ ↦ φ) ⟶ A) :
    (fiberPowerCorepresentableByOfCorepresentableBy hE hY hp J').homEquiv
        (widePushoutReindex φ σ ≫ g) =
      (fiberPower.reindex p σ).app A
        ((fiberPowerCorepresentableByOfCorepresentableBy hE hY hp J).homEquiv g) := by
  refine fiberPower.obj_ext fun j' ↦ ?_
  rw [← NatTrans.comp_app_apply, fiberPower.reindex_ι]
  exact (multiequalizer_ι_fiberPowerCorepresentableByOfCorepresentableBy_homEquiv hE hY hp J'
      (widePushoutReindex φ σ ≫ g) j').trans <|
    (congrArg (fun k ↦ ULift.up (hE.homEquiv k)) (ι_widePushoutReindex_assoc φ σ j' g)).trans
      (multiequalizer_ι_fiberPowerCorepresentableByOfCorepresentableBy_homEquiv hE hY hp J
        g (σ j')).symm

end General

section ConstantCopies

/-- Compatibility of `coyoneda.map φ.op` with the canonical corepresentations of `coyoneda`. -/
theorem coyoneda_map_corepresentableBy_homEquiv {B X A : C} (φ : B ⟶ X) (g : X ⟶ A) :
    (coyoneda.map φ.op).app A ((Functor.CorepresentableBy.coyoneda (Opposite.op X)).homEquiv g) =
      (Functor.CorepresentableBy.coyoneda (Opposite.op B)).homEquiv (φ ≫ g) := by
  simp [Functor.CorepresentableBy.coyoneda_homEquiv]

/-- Compatibility of `uliftCoyoneda.map φ.op` with the canonical corepresentations of
`uliftCoyoneda`. -/
theorem uliftCoyoneda_map_corepresentableBy_homEquiv {B X A : C} (φ : B ⟶ X) (g : X ⟶ A) :
    (uliftCoyoneda.{w'}.map φ.op).app A
        ((Functor.corepresentableByUliftFunctorEquiv.{w'}.symm
          (Functor.CorepresentableBy.coyoneda (Opposite.op X))).homEquiv g) =
      (Functor.corepresentableByUliftFunctorEquiv.{w'}.symm
        (Functor.CorepresentableBy.coyoneda (Opposite.op B))).homEquiv (φ ≫ g) := by
  simp [Functor.CorepresentableBy.coyoneda_homEquiv]

variable {B X : C} (φ : B ⟶ X) (J : Type w) [Nonempty J]
  [HasWidePushout B (fun _ : J ↦ X) (fun _ ↦ φ)]

/-- The `J`-fold fibre power of `coyoneda.map φ.op` is corepresented by the wide pushout of `J`
copies of `φ`. -/
noncomputable def fiberPowerCorepresentableBy :
    (fiberPower (coyoneda.map φ.op) J).CorepresentableBy
      (widePushout B (fun _ : J ↦ X) (fun _ ↦ φ)) :=
  fiberPowerCorepresentableByOfCorepresentableBy
    (Functor.CorepresentableBy.coyoneda (Opposite.op X))
    (Functor.CorepresentableBy.coyoneda (Opposite.op B))
    (coyoneda_map_corepresentableBy_homEquiv φ) J

/-- The `j`-th component of the corepresenting section of `g` for `coyoneda.map φ.op` is
`ULift.up (WidePushout.ι _ j ≫ g)`. -/
@[simp] theorem multiequalizer_ι_fiberPowerCorepresentableBy_homEquiv {A : C}
    (g : widePushout B (fun _ : J ↦ X) (fun _ ↦ φ) ⟶ A) (j : J) :
    (Multiequalizer.ι (fiberPowerIndex (coyoneda.map φ.op) J) j).app A
        ((fiberPowerCorepresentableBy φ J).homEquiv g) =
      ULift.up (WidePushout.ι (fun _ : J ↦ φ) j ≫ g) :=
  multiequalizer_ι_fiberPowerCorepresentableByOfCorepresentableBy_homEquiv
    (Functor.CorepresentableBy.coyoneda (Opposite.op X))
    (Functor.CorepresentableBy.coyoneda (Opposite.op B))
    (coyoneda_map_corepresentableBy_homEquiv φ) J g j

/-- Composing `WidePushout.ι _ j` with the inverse of `fiberPowerCorepresentableBy` recovers the
`j`-th projection of `e`. -/
@[reassoc (attr := simp)] theorem ι_fiberPowerCorepresentableBy_homEquiv_symm {A : C}
    (e : (fiberPower (coyoneda.map φ.op) J).obj A) (j : J) :
    WidePushout.ι (fun _ : J ↦ φ) j ≫ (fiberPowerCorepresentableBy φ J).homEquiv.symm e =
      ((Multiequalizer.ι (fiberPowerIndex (coyoneda.map φ.op) J) j).app A e).down :=
  ι_fiberPowerCorepresentableByOfCorepresentableBy_homEquiv_symm
    (Functor.CorepresentableBy.coyoneda (Opposite.op X))
    (Functor.CorepresentableBy.coyoneda (Opposite.op B))
    (coyoneda_map_corepresentableBy_homEquiv φ) J e j

/-- The `J`-fold fibre power of `uliftCoyoneda.map φ.op` is corepresented by the wide pushout of
`J` copies of `φ`. -/
noncomputable def fiberPowerUliftCorepresentableBy :
    (fiberPower (uliftCoyoneda.{w'}.map φ.op) J).CorepresentableBy
      (widePushout B (fun _ : J ↦ X) (fun _ ↦ φ)) :=
  fiberPowerCorepresentableByOfCorepresentableBy
    (Functor.corepresentableByUliftFunctorEquiv.{w'}.symm
      (Functor.CorepresentableBy.coyoneda (Opposite.op X)))
    (Functor.corepresentableByUliftFunctorEquiv.{w'}.symm
      (Functor.CorepresentableBy.coyoneda (Opposite.op B)))
    (uliftCoyoneda_map_corepresentableBy_homEquiv.{u, v, w'} φ) J

/-- The `j`-th component of the corepresenting section of `g` for `uliftCoyoneda.map φ.op` is
`ULift.up (ULift.up (WidePushout.ι _ j ≫ g))`. -/
@[simp] theorem multiequalizer_ι_fiberPowerUliftCorepresentableBy_homEquiv {A : C}
    (g : widePushout B (fun _ : J ↦ X) (fun _ ↦ φ) ⟶ A) (j : J) :
    (Multiequalizer.ι (fiberPowerIndex (uliftCoyoneda.{w'}.map φ.op) J) j).app A
        ((fiberPowerUliftCorepresentableBy.{u, v, w, w'} φ J).homEquiv g) =
      ULift.up (ULift.up (WidePushout.ι (fun _ : J ↦ φ) j ≫ g)) :=
  multiequalizer_ι_fiberPowerCorepresentableByOfCorepresentableBy_homEquiv
    (Functor.corepresentableByUliftFunctorEquiv.{w'}.symm
      (Functor.CorepresentableBy.coyoneda (Opposite.op X)))
    (Functor.corepresentableByUliftFunctorEquiv.{w'}.symm
      (Functor.CorepresentableBy.coyoneda (Opposite.op B)))
    (uliftCoyoneda_map_corepresentableBy_homEquiv.{u, v, w'} φ) J g j

/-- Composing `WidePushout.ι _ j` with the inverse of `fiberPowerUliftCorepresentableBy` recovers
the unlifted `j`-th projection of `e`. -/
@[reassoc (attr := simp)] theorem ι_fiberPowerUliftCorepresentableBy_homEquiv_symm {A : C}
    (e : (fiberPower (uliftCoyoneda.{w'}.map φ.op) J).obj A) (j : J) :
    WidePushout.ι (fun _ : J ↦ φ) j ≫
      (fiberPowerUliftCorepresentableBy.{u, v, w, w'} φ J).homEquiv.symm e =
        ((Multiequalizer.ι (fiberPowerIndex (uliftCoyoneda.{w'}.map φ.op) J) j).app A
          e).down.down :=
  ι_fiberPowerCorepresentableByOfCorepresentableBy_homEquiv_symm
    (Functor.corepresentableByUliftFunctorEquiv.{w'}.symm
      (Functor.CorepresentableBy.coyoneda (Opposite.op X)))
    (Functor.corepresentableByUliftFunctorEquiv.{w'}.symm
      (Functor.CorepresentableBy.coyoneda (Opposite.op B)))
    (uliftCoyoneda_map_corepresentableBy_homEquiv.{u, v, w'} φ) J e j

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
  fiberPowerCorepresentableByOfCorepresentableBy_homEquiv_widePushoutReindex_comp
    (Functor.CorepresentableBy.coyoneda (Opposite.op X))
    (Functor.CorepresentableBy.coyoneda (Opposite.op B))
    (coyoneda_map_corepresentableBy_homEquiv φ) σ g

/-- Under `fiberPowerUliftCorepresentableBy`, precomposition with `widePushoutReindex φ σ`
corresponds to reindexing along `σ`. -/
theorem fiberPowerUliftCorepresentableBy_homEquiv_widePushoutReindex_comp
    (σ : J' → J) {A : C} (g : widePushout B (fun _ : J ↦ X) (fun _ ↦ φ) ⟶ A) :
    (fiberPowerUliftCorepresentableBy.{u, v, w, w'} φ J').homEquiv (widePushoutReindex φ σ ≫ g) =
      (fiberPower.reindex (uliftCoyoneda.{w'}.map φ.op) σ).app A
        ((fiberPowerUliftCorepresentableBy.{u, v, w, w'} φ J).homEquiv g) :=
  fiberPowerCorepresentableByOfCorepresentableBy_homEquiv_widePushoutReindex_comp
    (Functor.corepresentableByUliftFunctorEquiv.{w'}.symm
      (Functor.CorepresentableBy.coyoneda (Opposite.op X)))
    (Functor.corepresentableByUliftFunctorEquiv.{w'}.symm
      (Functor.CorepresentableBy.coyoneda (Opposite.op B)))
    (uliftCoyoneda_map_corepresentableBy_homEquiv.{u, v, w'} φ) σ g

end ReindexCompat

end TauCeti.CategoryTheory.Limits
