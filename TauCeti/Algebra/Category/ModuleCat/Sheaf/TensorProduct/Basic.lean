/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal

/-!
# Tensor products of sheaves of modules

Given a site `(C, J)` carrying a sheaf of commutative rings `R`, and two sheaves of
`R`-modules `M`, `N`, we construct their tensor product `M ⊗ N` as a sheaf of modules:
sectionwise one tensors the modules of sections over the rings of sections, and the
resulting presheaf of modules is sheafified. Mathlib already provides the sectionwise
symmetric monoidal structure on presheaves of modules over a presheaf of commutative
rings (`PresheafOfModules.Monoidal`, contributed at the AIM workshop "Formalising algebraic
geometry" of June 24–28, 2024, https://aimath.org/pastworkshops/alggeominlean.html); here
that structure is transported to presheaves of modules over the sheaf of rings underlying
`R` and combined with Mathlib's sheafification adjunction for presheaves of modules
(`PresheafOfModules.sheafification`). Nothing here is specific to schemes.

## Main declarations

* `SheafOfModules.tensorProduct R M N` is the sheafified tensor product of two sheaves of
  `R`-modules;
* `SheafOfModules.tensorProductIso R M N` is its defining identification with the
  sheafification of the sectionwise tensor product of the underlying presheaves of modules;
* `SheafOfModules.tensorProductCongrLeft/right` transport an isomorphism of one argument
  through the tensor product, as the sheafification of the sectionwise map
  (`SheafOfModules.tensorProductCongrLeft_hom` and `SheafOfModules.tensorProductCongrRight_hom`;
  on the class of a pure tensor of sections,
  `SheafOfModules.tensorProductCongrLeft_hom_val_app_tmul` and
  `SheafOfModules.tensorProductCongrRight_hom_val_app_tmul`),
  functorially, and transports through the two arguments commute
  (`SheafOfModules.tensorProductCongrLeft_trans_tensorProductCongrRight`);
* `SheafOfModules.tensorProductUnitIsoLeft/right` identify `R ⊗ M` and `M ⊗ R` with `M`; they
  send the class of `r ⊗ m`, or of `m ⊗ r`, to `r • m`
  (`SheafOfModules.tensorProductUnitIsoLeft_hom_val_app_tmul` and
  `SheafOfModules.tensorProductUnitIsoRight_hom_val_app_tmul`);
* `SheafOfModules.tensorProductComm` provides symmetry.

The site-level construction remains available on a scheme as
`SheafOfModules.tensorProduct X.sheaf`; the canonical tensor notation `M ⊗ N` and symmetric
monoidal structure on `X.Modules` are in
`TauCeti/AlgebraicGeometry/Modules/Tensor/Product.lean`.
-/

public section

open CategoryTheory Category Limits MonoidalCategory Opposite

namespace TauCeti

universe u v₁ u₁

noncomputable section

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
variable [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
variable (R : Sheaf J CommRingCat.{u})

namespace SheafOfModules

/-- The monoidal category structure on presheaves of modules over the sheaf of rings
underlying a sheaf of commutative rings, obtained from Mathlib's monoidal structure on
presheaves of modules over a presheaf of commutative rings. -/
instance instMonoidalPresheafOfModulesRingCatSheaf :
    MonoidalCategory (PresheafOfModules.{u} (ringCatSheaf R).obj) :=
  inferInstanceAs (MonoidalCategory (PresheafOfModules.{u}
    (R.obj ⋙ forget₂ CommRingCat RingCat.{u})))

/-- The symmetric category structure on presheaves of modules over the sheaf of rings
underlying a sheaf of commutative rings, obtained from Mathlib's symmetric structure on
presheaves of modules over a presheaf of commutative rings. -/
instance instSymmetricPresheafOfModulesRingCatSheaf :
    SymmetricCategory (PresheafOfModules.{u} (ringCatSheaf R).obj) :=
  inferInstanceAs (SymmetricCategory (PresheafOfModules.{u}
    (R.obj ⋙ forget₂ CommRingCat RingCat.{u})))

/-- The functor of sheafified tensor products with a fixed second argument:
it sends `M` to `M ⊗ N`. -/
def tensorProductRightFunctor (N : SheafOfModules.{u} (ringCatSheaf R)) :
    SheafOfModules.{u} (ringCatSheaf R) ⥤ SheafOfModules.{u} (ringCatSheaf R) :=
  (SheafOfModules.forget (ringCatSheaf R)).comp
    ((MonoidalCategory.tensorRight (C := PresheafOfModules.{u} (ringCatSheaf R).obj)
      N.val).comp (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)))

/-- The functor of sheafified tensor products with a fixed first argument:
it sends `N` to `M ⊗ N`. -/
def tensorProductLeftFunctor (M : SheafOfModules.{u} (ringCatSheaf R)) :
    SheafOfModules.{u} (ringCatSheaf R) ⥤ SheafOfModules.{u} (ringCatSheaf R) :=
  (SheafOfModules.forget (ringCatSheaf R)).comp
    ((MonoidalCategory.tensorLeft (C := PresheafOfModules.{u} (ringCatSheaf R).obj)
      M.val).comp (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)))

/-- The tensor product of two sheaves of `R`-modules: the sectionwise tensor product of
the underlying presheaves of modules, sheafified. -/
def tensorProduct (M N : SheafOfModules.{u} (ringCatSheaf R)) :
    SheafOfModules.{u} (ringCatSheaf R) :=
  (tensorProductRightFunctor R N).obj M

@[simp]
lemma tensorProduct_val (M N : SheafOfModules.{u} (ringCatSheaf R)) :
    (tensorProduct R M N).val =
      ((PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).obj
        (M.val ⊗ N.val)).val := by
  simp only [tensorProduct, tensorProductRightFunctor]
  rfl

/-- The defining identification of the tensor product with the sheafification of the
sectionwise tensor product of the underlying presheaves of modules. -/
def tensorProductIso (M N : SheafOfModules.{u} (ringCatSheaf R)) :
    tensorProduct R M N ≅
      (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).obj (M.val ⊗ N.val) :=
  Iso.refl _

/-- An isomorphism of the first argument transports through the tensor product. -/
def tensorProductCongrLeft {M M' N : SheafOfModules.{u} (ringCatSheaf R)} (e : M ≅ M') :
    tensorProduct R M N ≅ tensorProduct R M' N :=
  (tensorProductRightFunctor R N).mapIso e

/-- An isomorphism of the second argument transports through the tensor product. -/
def tensorProductCongrRight {M N N' : SheafOfModules.{u} (ringCatSheaf R)} (e : N ≅ N') :
    tensorProduct R M N ≅ tensorProduct R M N' :=
  (tensorProductLeftFunctor R M).mapIso e

/-- Transport through the first argument is the sheafification of the sectionwise map. -/
lemma tensorProductCongrLeft_hom {M M' N : SheafOfModules.{u} (ringCatSheaf R)} (e : M ≅ M') :
    (tensorProductCongrLeft R (N := N) e).hom =
      (tensorProductIso R M N).hom ≫
        (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).map (e.hom.val ▷ N.val) ≫
          (tensorProductIso R M' N).inv := by
  simp only [tensorProductCongrLeft, tensorProductIso, tensorProductRightFunctor, Iso.refl_hom,
    Functor.mapIso_hom, Functor.comp_map, SheafOfModules.forget_map]
  -- `tensorProduct R M N` is by definition the sheafification of `M.val ⊗ N.val`.
  exact (Category.comp_id _).symm.trans (Category.id_comp _).symm

/-- Transport through the second argument is the sheafification of the sectionwise map. -/
lemma tensorProductCongrRight_hom {M N N' : SheafOfModules.{u} (ringCatSheaf R)} (e : N ≅ N') :
    (tensorProductCongrRight R (M := M) e).hom =
      (tensorProductIso R M N).hom ≫
        (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).map (M.val ◁ e.hom.val) ≫
          (tensorProductIso R M N').inv := by
  simp only [tensorProductCongrRight, tensorProductIso, tensorProductLeftFunctor, Iso.refl_hom,
    Functor.mapIso_hom, Functor.comp_map, SheafOfModules.forget_map]
  -- `tensorProduct R M N` is by definition the sheafification of `M.val ⊗ N.val`.
  exact (Category.comp_id _).symm.trans (Category.id_comp _).symm

/-- Transport through the first argument sends the class of a pure tensor `m ⊗ n` of sections over
`W`, the image of `m ⊗ n` under the sheafification unit, to the class of `e m ⊗ n`. -/
lemma tensorProductCongrLeft_hom_val_app_tmul {M M' N : SheafOfModules.{u} (ringCatSheaf R)}
    (e : M ≅ M') (W : Cᵒᵖ) (m : M.val.obj W) (n : N.val.obj W) :
    (tensorProductCongrLeft R (N := N) e).hom.val.app W
        ((tensorProductIso R M N).inv.val.app W
          (((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj)).unit.app
            (M.val ⊗ N.val)).app W (m ⊗ₜ[R.obj.obj W] n))) =
      (tensorProductIso R M' N).inv.val.app W
        (((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj)).unit.app
          (M'.val ⊗ N.val)).app W (e.hom.val.app W m ⊗ₜ[R.obj.obj W] n)) :=
  -- Both sides unfold to the naturality square of the sheafification unit at `e.hom.val ▷ N.val`.
  (congrArg (fun g ↦ g.app W (m ⊗ₜ[R.obj.obj W] n))
    ((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj)).unit.naturality
      (e.hom.val ▷ N.val))).symm

/-- Transport through the second argument sends the class of a pure tensor `m ⊗ n` of sections
over `W`, the image of `m ⊗ n` under the sheafification unit, to the class of `m ⊗ e n`. -/
lemma tensorProductCongrRight_hom_val_app_tmul {M N N' : SheafOfModules.{u} (ringCatSheaf R)}
    (e : N ≅ N') (W : Cᵒᵖ) (m : M.val.obj W) (n : N.val.obj W) :
    (tensorProductCongrRight R (M := M) e).hom.val.app W
        ((tensorProductIso R M N).inv.val.app W
          (((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj)).unit.app
            (M.val ⊗ N.val)).app W (m ⊗ₜ[R.obj.obj W] n))) =
      (tensorProductIso R M N').inv.val.app W
        (((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj)).unit.app
          (M.val ⊗ N'.val)).app W (m ⊗ₜ[R.obj.obj W] e.hom.val.app W n)) :=
  -- Both sides unfold to the naturality square of the sheafification unit at `M.val ◁ e.hom.val`.
  (congrArg (fun g ↦ g.app W (m ⊗ₜ[R.obj.obj W] n))
    ((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj)).unit.naturality
      (M.val ◁ e.hom.val))).symm

/-- Tensoring with the sheaf of rings itself (on the left) does nothing. -/
def tensorProductUnitIsoLeft (M : SheafOfModules.{u} (ringCatSheaf R)) :
    tensorProduct R (_root_.SheafOfModules.unit (ringCatSheaf R)) M ≅ M :=
  (tensorProductIso R _ M).symm ≪≫
    (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).mapIso (λ_ M.val) ≪≫
      sheafificationIso (ringCatSheaf R) M

/-- Tensoring with the sheaf of rings itself (on the right) does nothing. -/
def tensorProductUnitIsoRight (M : SheafOfModules.{u} (ringCatSheaf R)) :
    tensorProduct R M (_root_.SheafOfModules.unit (ringCatSheaf R)) ≅ M :=
  (tensorProductIso R M _).symm ≪≫
    (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).mapIso (ρ_ M.val) ≪≫
      sheafificationIso (ringCatSheaf R) M

/-- The isomorphism `R ⊗ M ≅ M` sends the class of a pure tensor `r ⊗ m` of sections over `W`,
the image of `r ⊗ m` under the sheafification unit, to `r • m`. -/
lemma tensorProductUnitIsoLeft_hom_val_app_tmul (M : SheafOfModules.{u} (ringCatSheaf R))
    (W : Cᵒᵖ) (r : R.obj.obj W) (m : M.val.obj W) :
    (tensorProductUnitIsoLeft R M).hom.val.app W
        ((tensorProductIso R _ M).inv.val.app W
          (((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj)).unit.app
            ((_root_.SheafOfModules.unit (ringCatSheaf R)).val ⊗ M.val)).app W
              (r ⊗ₜ[R.obj.obj W] m))) =
      r • m := by
  have h := congrArg (fun g ↦ g.app W (r ⊗ₜ[R.obj.obj W] m))
    (unit_comp_val_sheafification_map_comp_sheafificationIso_hom (λ_ M.val).hom)
  exact h.trans (ModuleCat.MonoidalCategory.leftUnitor_hom_apply r m)

/-- The isomorphism `M ⊗ R ≅ M` sends the class of a pure tensor `m ⊗ r` of sections over `W`,
the image of `m ⊗ r` under the sheafification unit, to `r • m`. -/
lemma tensorProductUnitIsoRight_hom_val_app_tmul (M : SheafOfModules.{u} (ringCatSheaf R))
    (W : Cᵒᵖ) (m : M.val.obj W) (r : R.obj.obj W) :
    (tensorProductUnitIsoRight R M).hom.val.app W
        ((tensorProductIso R M _).inv.val.app W
          (((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj)).unit.app
            (M.val ⊗ (_root_.SheafOfModules.unit (ringCatSheaf R)).val)).app W
              (m ⊗ₜ[R.obj.obj W] r))) =
      r • m := by
  have h := congrArg (fun g ↦ g.app W (m ⊗ₜ[R.obj.obj W] r))
    (unit_comp_val_sheafification_map_comp_sheafificationIso_hom (ρ_ M.val).hom)
  exact h.trans (ModuleCat.MonoidalCategory.rightUnitor_hom_apply (R := R.obj.obj W) m r)

/-- Symmetry of the tensor product of sheaves of `R`-modules. -/
def tensorProductComm (M N : SheafOfModules.{u} (ringCatSheaf R)) :
    tensorProduct R M N ≅ tensorProduct R N M :=
  (tensorProductIso R M N).symm ≪≫
    (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).mapIso (β_ M.val N.val) ≪≫
      tensorProductIso R N M

/-- Transport through the first argument sends the identity to the identity. -/
@[simp]
lemma tensorProductCongrLeft_refl (M N : SheafOfModules.{u} (ringCatSheaf R)) :
    tensorProductCongrLeft R (N := N) (Iso.refl M) = Iso.refl _ :=
  Functor.mapIso_refl _ _

/-- Transport through the first argument respects composition. -/
@[simp]
lemma tensorProductCongrLeft_trans {M M' M'' N : SheafOfModules.{u} (ringCatSheaf R)}
    (e : M ≅ M') (e' : M' ≅ M'') :
    tensorProductCongrLeft R (N := N) (e ≪≫ e') =
      tensorProductCongrLeft R e ≪≫ tensorProductCongrLeft R e' :=
  Functor.mapIso_trans _ _ _

/-- Transport through the second argument sends the identity to the identity. -/
@[simp]
lemma tensorProductCongrRight_refl (M N : SheafOfModules.{u} (ringCatSheaf R)) :
    tensorProductCongrRight R (M := M) (Iso.refl N) = Iso.refl _ :=
  Functor.mapIso_refl _ _

/-- Transport through the second argument respects composition. -/
@[simp]
lemma tensorProductCongrRight_trans {M N N' N'' : SheafOfModules.{u} (ringCatSheaf R)}
    (e : N ≅ N') (e' : N' ≅ N'') :
    tensorProductCongrRight R (M := M) (e ≪≫ e') =
      tensorProductCongrRight R e ≪≫ tensorProductCongrRight R e' :=
  Functor.mapIso_trans _ _ _

/-- Transports through the two arguments commute. -/
lemma tensorProductCongrLeft_trans_tensorProductCongrRight
    {M M' N N' : SheafOfModules.{u} (ringCatSheaf R)} (e : M ≅ M') (f : N ≅ N') :
    tensorProductCongrLeft R e ≪≫ tensorProductCongrRight R f =
      tensorProductCongrRight R f ≪≫ tensorProductCongrLeft R e := by
  ext1
  -- By definition both transports are sheafifications of whiskerings of the underlying
  -- presheaves of modules, which commute by `whisker_exchange`.
  exact ((PresheafOfModules.sheafification _).map_comp _ _).symm.trans
    (((PresheafOfModules.sheafification _).congr_map
      (whisker_exchange e.hom.val f.hom.val).symm).trans
    ((PresheafOfModules.sheafification _).map_comp _ _))

end SheafOfModules

end

end TauCeti
