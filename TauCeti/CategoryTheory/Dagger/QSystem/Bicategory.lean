/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Dagger.QSystem.Bimod.RelTensor
public import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor

/-!
# The bicategory of Q-systems

Let `C` be a dagger monoidal category with unitary splittings. Q-systems in `C`, dagger Frobenius
bimodules between them and morphisms of bimodules form a bicategory `TauCeti.QSystem C`. The
composite of a `P`-`Q`-bimodule and a `Q`-`R`-bimodule is their relative tensor product
(`Bimod.relTensor`), and the identity of `Q` is its regular bimodule.

When Mathlib's bicategory of monoid objects and bimodules `Bimod.monBicategory` is defined, that is
when `C` has coequalizers preserved by tensoring, forgetting the dagger Frobenius property is a
pseudofunctor to it. So the associators and unitors constructed from the splittings are those of
the coequalizers.

## Main declarations

* `TauCeti.QSystem`: the type of Q-systems in a dagger monoidal category.
* `TauCeti.QSystem.instBicategory`: the bicategory of Q-systems.
* `TauCeti.QSystem.toMonBicategory`: the pseudofunctor to `Bimod.monBicategory`, which is fully
  faithful on Hom categories (`TauCeti.QSystem.fullyFaithfulToMonBicategoryMapFunctor`).

## References

* Q. Chen, R. Hernández Palomares, C. Jones and D. Penneys, *Q-system completion for
  C*-2-categories*, arXiv:2105.12010, Section 3.
-/

public section

universe v u

open CategoryTheory Limits
open MonoidalCategory (tensorLeft tensorRight)

namespace TauCeti

/-- The type of Q-systems in a dagger monoidal category: monoid objects with the property
`TauCeti.IsQSystem`. The 1-morphisms of its bicategory structure are bimodules; morphisms of monoid
objects between Q-systems which preserve the involutions are the morphisms of
`TauCeti.DaggerFrobenius`. -/
@[ext]
structure QSystem (C : Type u) [Category.{v} C] [MonoidalCategory C] [DaggerCategory C] where
  /-- The underlying monoid object. -/
  toMon : Mon C
  /-- The underlying monoid object is a Q-system. -/
  [isQSystem : IsQSystem toMon.X]

namespace QSystem

attribute [instance] isQSystem

open Bimod

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [DaggerCategory C]
  [DaggerMonoidalCategory C] [HasUnitarySplittings C]

/-- The bicategory of Q-systems, dagger Frobenius bimodules and morphisms of bimodules in a dagger
monoidal category with unitary splittings. Composition of 1-morphisms is the relative tensor
product. -/
noncomputable instance instBicategory : Bicategory (QSystem C) where
  Hom P Q := ObjectProperty.FullSubcategory (DaggerFrobeniusBimod (P := P.toMon) (Q := Q.toMon))
  id P := ⟨regular P.toMon, inferInstance⟩
  comp M N := ⟨relTensor M.obj N.obj, inferInstance⟩
  homCategory _ _ := inferInstance
  whiskerLeft M _ _ g := ObjectProperty.homMk (relWhiskerLeft M.obj g.hom)
  whiskerRight f N := ObjectProperty.homMk (relWhiskerRight N.obj f.hom)
  associator M N K := ObjectProperty.isoMk _ (relAssociator M.obj N.obj K.obj)
  leftUnitor M := ObjectProperty.isoMk _ (relLeftUnitor M.obj)
  rightUnitor M := ObjectProperty.isoMk _ (relRightUnitor M.obj)
  whiskerLeft_id M N := ObjectProperty.hom_ext _ (relWhiskerLeft_id M.obj N.obj)
  whiskerLeft_comp _ _ _ _ g h := ObjectProperty.hom_ext _ (relWhiskerLeft_comp g.hom h.hom)
  id_whiskerLeft g := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact ObjectProperty.hom_ext _ (relWhiskerLeft_comp_relLeftUnitor_hom g.hom)
  comp_whiskerLeft _ _ _ _ h := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact ObjectProperty.hom_ext _ (relWhiskerLeft_comp_relAssociator_hom h.hom)
  id_whiskerRight M N := ObjectProperty.hom_ext _ (relWhiskerRight_id M.obj N.obj)
  comp_whiskerRight f g _ := ObjectProperty.hom_ext _ (relWhiskerRight_comp f.hom g.hom)
  whiskerRight_id f := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact ObjectProperty.hom_ext _ (relWhiskerRight_comp_relRightUnitor_hom f.hom)
  whiskerRight_comp f _ _ := by
    rw [Iso.eq_inv_comp]
    exact ObjectProperty.hom_ext _
      (relWhiskerRight_relWhiskerRight_comp_relAssociator_hom f.hom).symm
  whisker_assoc _ _ _ g _ := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact ObjectProperty.hom_ext _ (relWhiskerRight_relWhiskerLeft_comp_relAssociator_hom g.hom)
  whisker_exchange f g := ObjectProperty.hom_ext _ (relWhisker_exchange f.hom g.hom)
  pentagon M N K L :=
    ObjectProperty.hom_ext _ (relAssociator_pentagon M.obj N.obj K.obj L.obj)
  triangle M N := ObjectProperty.hom_ext _ (relAssociator_triangle M.obj N.obj)

variable {C} {P Q R S : QSystem C}

/-- The underlying bimodule of an identity 1-morphism is the regular bimodule. -/
@[simp]
theorem id_obj (P : QSystem C) : (𝟙 P : P ⟶ P).obj = regular P.toMon := (rfl)

/-- The underlying bimodule of a composite of 1-morphisms is the relative tensor product. -/
@[simp]
theorem comp_obj (M : P ⟶ Q) (N : Q ⟶ R) : (M ≫ N).obj = relTensor M.obj N.obj := (rfl)

/-- Two 2-morphisms are equal when their underlying morphisms of bimodules are. -/
@[ext]
theorem hom_ext {M N : P ⟶ Q} {f g : M ⟶ N} (h : f.hom = g.hom) : f = g :=
  ObjectProperty.hom_ext _ h

/-- The morphism of bimodules underlying an identity 2-morphism is the identity. -/
@[simp]
theorem id_hom (M : P ⟶ Q) : (𝟙 M : M ⟶ M).hom = 𝟙 M.obj := (rfl)

/-- The morphism of bimodules underlying a composite of 2-morphisms is the composite. -/
@[simp, reassoc]
theorem comp_hom {M N K : P ⟶ Q} (f : M ⟶ N) (g : N ⟶ K) : (f ≫ g).hom = f.hom ≫ g.hom := (rfl)

open Bicategory

/-- Whiskering on the left in `TauCeti.QSystem C` is that of the relative tensor product. -/
@[simp]
theorem whiskerLeft_hom (M : P ⟶ Q) {N N' : Q ⟶ R} (g : N ⟶ N') :
    (M ◁ g).hom = relWhiskerLeft M.obj g.hom := (rfl)

/-- Whiskering on the right in `TauCeti.QSystem C` is that of the relative tensor product. -/
@[simp]
theorem whiskerRight_hom {M M' : P ⟶ Q} (f : M ⟶ M') (N : Q ⟶ R) :
    (f ▷ N).hom = relWhiskerRight N.obj f.hom := (rfl)

/-- The associator in `TauCeti.QSystem C` is that of the relative tensor product. -/
@[simp]
theorem associator_hom_hom (M : P ⟶ Q) (N : Q ⟶ R) (K : R ⟶ S) :
    (α_ M N K).hom.hom = (relAssociator M.obj N.obj K.obj).hom := (rfl)

/-- The inverse associator in `TauCeti.QSystem C` is that of the relative tensor product. -/
@[simp]
theorem associator_inv_hom (M : P ⟶ Q) (N : Q ⟶ R) (K : R ⟶ S) :
    (α_ M N K).inv.hom = (relAssociator M.obj N.obj K.obj).inv := (rfl)

/-- The left unitor in `TauCeti.QSystem C` is that of the relative tensor product. -/
@[simp]
theorem leftUnitor_hom_hom (M : P ⟶ Q) : (λ_ M).hom.hom = (relLeftUnitor M.obj).hom := (rfl)

/-- The inverse left unitor in `TauCeti.QSystem C` is that of the relative tensor product. -/
@[simp]
theorem leftUnitor_inv_hom (M : P ⟶ Q) : (λ_ M).inv.hom = (relLeftUnitor M.obj).inv := (rfl)

/-- The right unitor in `TauCeti.QSystem C` is that of the relative tensor product. -/
@[simp]
theorem rightUnitor_hom_hom (M : P ⟶ Q) : (ρ_ M).hom.hom = (relRightUnitor M.obj).hom := (rfl)

/-- The inverse right unitor in `TauCeti.QSystem C` is that of the relative tensor product. -/
@[simp]
theorem rightUnitor_inv_hom (M : P ⟶ Q) : (ρ_ M).inv.hom = (relRightUnitor M.obj).inv := (rfl)

/-! ### The pseudofunctor to monoids and bimodules -/

section ToMonBicategory

variable (C) [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

attribute [local instance] Bimod.monBicategory

/-- Forgetting the dagger Frobenius property is a pseudofunctor from the bicategory of Q-systems to
Mathlib's bicategory of monoid objects and bimodules. On 1-morphisms and 2-morphisms it is the
inclusion of the full subcategory of dagger Frobenius bimodules. -/
-- On both sides the whiskerings, the associators and the unitors are rewritten with the lemmas that
-- describe them. The proofs then apply the comparison lemmas of `Bimod/RelTensor.lean`, which are
-- about morphisms of bimodules: composition in `Bimod.monBicategory` is by definition that of
-- bimodules, for 1-morphisms (`Bimod.monBicategory_comp`) and for 2-morphisms.
@[expose, simps! obj map map₂ mapId mapComp]
noncomputable def toMonBicategory : QSystem C ⥤ᵖ Mon C where
  obj P := P.toMon
  map M := M.obj
  map₂ f := f.hom
  map₂_id _ := rfl
  map₂_comp _ _ := rfl
  mapId _ := Iso.refl _
  mapComp M N := relTensorIso M.obj N.obj
  map₂_whisker_left _ _ _ g := by
    rw [whiskerLeft_hom, Bimod.monBicategory_whiskerLeft]
    exact (Iso.inv_comp_eq _).1 (whiskerLeft_comp_relTensorIso_inv g.hom).symm
  map₂_whisker_right f _ := by
    rw [whiskerRight_hom, Bimod.monBicategory_whiskerRight]
    exact (Iso.inv_comp_eq _).1 (whiskerRight_comp_relTensorIso_inv f.hom).symm
  map₂_associator M N K := by
    rw [associator_hom_hom, Bimod.monBicategory_associator_hom]
    exact (Iso.inv_comp_eq _).1 ((Iso.inv_comp_eq
      (whiskerRightIso (B := Mon C) (relTensorIso M.obj N.obj) K.obj)).1
        (whiskerRight_relTensorIso_inv_comp_relAssociator_hom M.obj N.obj K.obj))
  map₂_left_unitor N := by
    rw [leftUnitor_hom_hom, Iso.refl_hom, id_whiskerRight, Category.id_comp,
      Bimod.monBicategory_leftUnitor_hom]
    exact (congrArg Iso.hom (relTensorIso_trans_leftUnitorBimod N.obj)).symm
  map₂_right_unitor M := by
    rw [rightUnitor_hom_hom, Iso.refl_hom, whiskerLeft_id, Category.id_comp,
      Bimod.monBicategory_rightUnitor_hom]
    exact (congrArg Iso.hom (relTensorIso_trans_rightUnitorBimod M.obj)).symm

/-- The pseudofunctor `TauCeti.QSystem.toMonBicategory` is fully faithful on each Hom category. -/
noncomputable def fullyFaithfulToMonBicategoryMapFunctor (P Q : QSystem C) :
    ((toMonBicategory C).mapFunctor P Q).FullyFaithful :=
  -- By definition `mapFunctor P Q` sends `M` to `M.obj` and `f` to `f.hom`: it is the inclusion `ι`
  -- of the full subcategory of dagger Frobenius bimodules.
  ObjectProperty.fullyFaithfulι _

end ToMonBicategory

end QSystem

end TauCeti
