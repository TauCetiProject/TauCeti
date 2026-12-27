/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Bimod
public import Mathlib.CategoryTheory.Monoidal.Opposite.Mon
public import TauCeti.CategoryTheory.Monoidal.Mod.Bimodule

/-!
# Bimodules and one-sided modules

Let `A` and `B` be monoid objects in a monoidal category `C`. Right `B`-modules in `C` are encoded
as left modules over the monoid object `mop B.X` of the monoidal opposite `Cᴹᵒᵖ`, that is, as
objects of `Mod Cᴹᵒᵖ (mop B.X)`: an action `mop B.X ⊗ mop M ⟶ mop M` in `Cᴹᵒᵖ` is an action
`M ⊗ B.X ⟶ M` in `C`. No braiding is needed, and none is used.

For arbitrary `A` and `B`, `Bimod.toRightMod` forgets the left action of an `A`-`B`-bimodule,
complementing `Bimod.toLeftMod`, and the regular bimodule is the regular module on either side.
These declarations live here rather than next to `Bimod.toLeftMod`, because the right-hand side
needs `Cᴹᵒᵖ` and its monoid objects, which that widely imported file does not import.

This file then identifies one-sided modules with bimodules over the trivial monoid, whose action on
any bimodule is forced to be a unitor (`Bimod.actLeft_eq_leftUnitor`,
`Bimod.actRight_eq_rightUnitor`):

```text
Bimod A 𝟙 ≌ Mod C A.X,      Bimod 𝟙 B ≌ Mod Cᴹᵒᵖ (mop B.X),      Bimod 𝟙 𝟙 ≌ C.
```

These equivalences are the comparison through which the relative tensor products of Mathlib's
bicategory of bimodules, `Bimod.tensorBimod`, can be transported to one-sided modules when `C` has
coequalizers preserved by tensoring on either side: the tensor product over `A` of a right
`A`-module with an `A`-`B`-bimodule is then a right `B`-module, and the tensor product over `A` of a
right `A`-module with a left `A`-module an object of `C`. This file does not construct that
transport.

The trivial monoid is written `Mon.mk (𝟙_ C)`, which is `Mon.trivial C` by definition, so that its
carrier is reducibly `𝟙_ C` and the unitors are its actions on the nose.

## Main definitions

* `Bimod.toRightMod`: forget the left action of an `A`-`B`-bimodule, retaining its right
  `B`-module as an object of `Mod Cᴹᵒᵖ (mop B.X)`; it complements `Bimod.toLeftMod`.
* `Bimod.toLeftModRegularIso` and `Bimod.toRightModRegularIso`: the regular bimodule is the
  regular left module and the regular right module.
* `Bimod.ofLeftMod` and `Bimod.ofRightMod`: a left (resp. right) module as a bimodule on which the
  trivial monoid acts on the other side by the right (resp. left) unitor.
* `Bimod.leftModEquivalence`: `Bimod A (Mon.mk (𝟙_ C)) ≌ Mod C A.X`.
* `Bimod.rightModEquivalence`: `Bimod (Mon.mk (𝟙_ C)) B ≌ Mod Cᴹᵒᵖ (mop B.X)`.
* `Bimod.ofObj` and `Bimod.trivialEquivalence`: `Bimod (Mon.mk (𝟙_ C)) (Mon.mk (𝟙_ C)) ≌ C`.

## References

* P. Etingof, S. Gelaki, D. Nikshych and V. Ostrik, *Tensor Categories*, Mathematical Surveys and
  Monographs 205, AMS, 2015, Sections 7.8 and 7.11.
-/

public section

universe v u

open CategoryTheory MonoidalCategory MonObj MonoidalOpposite

namespace Bimod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section General

variable (A B : Mon C)

/-- Forget the left action of a bimodule, retaining its right `B`-module as a left module over
`mop B.X` in the monoidal opposite. -/
-- The axioms are the bimodule's right-action axioms read through `unmop`: whiskering, associators
-- and the unit and multiplication of `mopMonObj` in `Cᴹᵒᵖ` are defined as the `mop` of the
-- corresponding `C`-side morphisms, so both sides agree by definition. A `simp` proof through
-- `unmop_whiskerRight` and `MonObj.mopMonObj_mul_unmop` fails: after `unmop`, the source of `μ`
-- is `unmop (mop B.X ⊗ mop B.X)`, which matches the lemma's `unmop (mop (B.X ⊗ B.X))` only up
-- to unfolding the tensor product of `Cᴹᵒᵖ`, beyond reducible transparency.
abbrev toRightMod : Bimod A B ⥤ Mod Cᴹᵒᵖ (mop B.X) where
  obj M :=
    { X := mop M.X
      mod :=
        { smul := M.actRight.mop
          one_smul := Quiver.Hom.unmop_inj M.actRight_one
          mul_smul := Quiver.Hom.unmop_inj M.right_assoc } }
  map f := Mod.Hom.mk' f.hom.mop (Quiver.Hom.unmop_inj f.right_act_hom)

@[simp]
theorem toRightMod_obj_X (M : Bimod A B) : ((toRightMod A B).obj M).X = mop M.X := (rfl)

/-- The action of `mop B.X` is the right action of the bimodule. -/
@[simp]
theorem toRightMod_smul (M : Bimod A B) :
    ((toRightMod A B).obj M).mod.smul = M.actRight.mop := (rfl)

/-- The regular bimodule, viewed as a left module, is the regular left module. -/
def toLeftModRegularIso :
    (Bimod.toLeftMod A A).obj (regular A) ≅ Mod.regular A.X :=
  -- Both modules are `A.X` acting on itself by `μ`.
  Iso.refl _

@[simp]
theorem toLeftModRegularIso_hom_hom :
    (toLeftModRegularIso A).hom.hom = eqToHom (Mod.regular_X A.X).symm := (rfl)

@[simp]
theorem toLeftModRegularIso_inv_hom :
    (toLeftModRegularIso A).inv.hom = eqToHom (Mod.regular_X A.X) := (rfl)

/-- The regular bimodule, viewed as a right module, is the regular right module. -/
def toRightModRegularIso :
    (toRightMod B B).obj (regular B) ≅ Mod.regular (mop B.X) :=
  -- Both modules are `mop B.X` acting on itself by `μ.mop`, the multiplication of `mop B.X`.
  Iso.refl _

@[simp]
theorem toRightModRegularIso_hom_hom :
    (toRightModRegularIso B).hom.hom = eqToHom (Mod.regular_X (mop B.X)).symm := (rfl)

@[simp]
theorem toRightModRegularIso_inv_hom :
    (toRightModRegularIso B).inv.hom = eqToHom (Mod.regular_X (mop B.X)) := (rfl)

end General

section Trivial

/-- The left action of the trivial monoid on a bimodule is the left unitor. -/
@[simp]
theorem actLeft_eq_leftUnitor {B : Mon C} (M : Bimod (Mon.mk (𝟙_ C)) B) :
    M.actLeft = (λ_ M.X).hom := by
  simpa [-one_actLeft] using M.one_actLeft

/-- The right action of the trivial monoid on a bimodule is the right unitor. -/
@[simp]
theorem actRight_eq_rightUnitor {A : Mon C} (M : Bimod A (Mon.mk (𝟙_ C))) :
    M.actRight = (ρ_ M.X).hom := by
  simpa [-actRight_one] using M.actRight_one

end Trivial

section LeftMod

variable (A : Mon C)

/-- A left `A`-module as an `A`-bimodule over the trivial monoid on the right, which acts by the
right unitor. -/
abbrev ofLeftMod : Mod C A.X ⥤ Bimod A (Mon.mk (𝟙_ C)) where
  obj M :=
    { X := M.X
      actLeft := γ[A.X, M.X]
      one_actLeft := ModObj.one_smul_self A.X M.X
      left_assoc := ModObj.mul_smul_self A.X M.X
      actRight := (ρ_ M.X).hom
      actRight_one := by simp
      right_assoc := by simp [unitors_equal]
      middle_assoc := by simp }
  map f :=
    { hom := f.hom
      left_act_hom := IsModHom.smul_hom (f := f.hom)
      right_act_hom := by simp }

@[simp]
theorem ofLeftMod_obj_X (M : Mod C A.X) : ((ofLeftMod A).obj M).X = M.X := (rfl)

@[simp]
theorem ofLeftMod_obj_actLeft (M : Mod C A.X) :
    ((ofLeftMod A).obj M).actLeft = γ[A.X, M.X] := (rfl)

@[simp]
theorem ofLeftMod_obj_actRight (M : Mod C A.X) :
    ((ofLeftMod A).obj M).actRight = (ρ_ M.X).hom := (rfl)

@[simp]
theorem ofLeftMod_map_hom {M N : Mod C A.X} (f : M ⟶ N) : ((ofLeftMod A).map f).hom = f.hom :=
  (rfl)

/-- Bimodules over `A` and the trivial monoid are left `A`-modules. -/
@[expose] def leftModEquivalence : Bimod A (Mon.mk (𝟙_ C)) ≌ Mod C A.X where
  functor := Bimod.toLeftMod A (Mon.mk (𝟙_ C))
  inverse := ofLeftMod A
  unitIso := NatIso.ofComponents
    (fun M ↦ isoOfIso (Iso.refl M.X) (by dsimp; simp) (by simp))
  counitIso := NatIso.ofComponents (fun M ↦ Iso.refl _) (fun f ↦ by ext; dsimp; simp)

@[simp]
theorem leftModEquivalence_functor :
    (leftModEquivalence A).functor = Bimod.toLeftMod A (Mon.mk (𝟙_ C)) := (rfl)

@[simp]
theorem leftModEquivalence_inverse : (leftModEquivalence A).inverse = ofLeftMod A := (rfl)

@[simp]
theorem leftModEquivalence_unitIso_hom_app_hom (M : Bimod A (Mon.mk (𝟙_ C))) :
    ((leftModEquivalence A).unitIso.hom.app M).hom = 𝟙 M.X := (rfl)

@[simp]
theorem leftModEquivalence_unitIso_inv_app_hom (M : Bimod A (Mon.mk (𝟙_ C))) :
    ((leftModEquivalence A).unitIso.inv.app M).hom = 𝟙 M.X := (rfl)

@[simp]
theorem leftModEquivalence_counitIso_hom_app_hom (M : Mod C A.X) :
    ((leftModEquivalence A).counitIso.hom.app M).hom = 𝟙 M.X := (rfl)

@[simp]
theorem leftModEquivalence_counitIso_inv_app_hom (M : Mod C A.X) :
    ((leftModEquivalence A).counitIso.inv.app M).hom = 𝟙 M.X := (rfl)

end LeftMod

section RightMod

variable (B : Mon C)

/-- A right `B`-module, given as a left module over `mop B.X` in the monoidal opposite, as a
bimodule over the trivial monoid on the left, which acts by the left unitor. -/
-- As for `Bimod.toRightMod`, the right-action axioms are the module axioms of `M` read through
-- `mop`, by definition of the monoidal structure of `Cᴹᵒᵖ` and of `mopMonObj`. A `simp` proof
-- fails: `simp` turns the goal into `η.mop ▷ M.X ≫ γ = (λ_ M.X).hom`, but Mathlib's simp lemmas for
-- `mopMonObj` only rewrite `η.unmop` and `μ.unmop`, so nothing rewrites `η[mop B.X]` in the
-- module axiom of `M` to `η.mop`.
abbrev ofRightMod : Mod Cᴹᵒᵖ (mop B.X) ⥤ Bimod (Mon.mk (𝟙_ C)) B where
  obj M :=
    { X := unmop M.X
      actLeft := (λ_ (unmop M.X)).hom
      actRight := γ[mop B.X, M.X].unmop
      one_actLeft := by simp
      left_assoc := by simp
      actRight_one := Quiver.Hom.mop_inj (ModObj.one_smul_self (mop B.X) M.X)
      right_assoc := Quiver.Hom.mop_inj (ModObj.mul_smul_self (mop B.X) M.X)
      middle_assoc := by simp }
  map f :=
    { hom := f.hom.unmop
      left_act_hom := by simp
      right_act_hom := Quiver.Hom.mop_inj (IsModHom.smul_hom (f := f.hom)) }

@[simp]
theorem ofRightMod_obj_X (M : Mod Cᴹᵒᵖ (mop B.X)) :
    ((ofRightMod B).obj M).X = unmop M.X := (rfl)

@[simp]
theorem ofRightMod_obj_actLeft (M : Mod Cᴹᵒᵖ (mop B.X)) :
    ((ofRightMod B).obj M).actLeft = (λ_ (unmop M.X)).hom := (rfl)

@[simp]
theorem ofRightMod_obj_actRight (M : Mod Cᴹᵒᵖ (mop B.X)) :
    ((ofRightMod B).obj M).actRight = γ[mop B.X, M.X].unmop := (rfl)

@[simp]
theorem ofRightMod_map_hom {M N : Mod Cᴹᵒᵖ (mop B.X)} (f : M ⟶ N) :
    ((ofRightMod B).map f).hom = f.hom.unmop := (rfl)

/-- Bimodules over the trivial monoid and `B` are right `B`-modules. -/
@[expose] def rightModEquivalence : Bimod (Mon.mk (𝟙_ C)) B ≌ Mod Cᴹᵒᵖ (mop B.X) where
  functor := toRightMod (Mon.mk (𝟙_ C)) B
  inverse := ofRightMod B
  unitIso := NatIso.ofComponents
    (fun M ↦ isoOfIso (Iso.refl M.X) (by simp) (by dsimp; simp))
  -- Both components are identities, so naturality is `comp_id` against `id_comp` on underlying
  -- morphisms. `simp` leaves the goal unsolved: it does not reduce the composite of `Mod.Hom.mk'`
  -- with the identity of the structure-literal module produced by `toRightMod ⋙ ofRightMod`.
  counitIso := NatIso.ofComponents (fun M ↦ Iso.refl _) (fun f ↦ by
    ext
    exact (Category.comp_id _).trans (Category.id_comp _).symm)

@[simp]
theorem rightModEquivalence_functor :
    (rightModEquivalence B).functor = toRightMod (Mon.mk (𝟙_ C)) B := (rfl)

@[simp]
theorem rightModEquivalence_inverse : (rightModEquivalence B).inverse = ofRightMod B := (rfl)

@[simp]
theorem rightModEquivalence_unitIso_hom_app_hom (M : Bimod (Mon.mk (𝟙_ C)) B) :
    ((rightModEquivalence B).unitIso.hom.app M).hom = 𝟙 M.X := (rfl)

@[simp]
theorem rightModEquivalence_unitIso_inv_app_hom (M : Bimod (Mon.mk (𝟙_ C)) B) :
    ((rightModEquivalence B).unitIso.inv.app M).hom = 𝟙 M.X := (rfl)

@[simp]
theorem rightModEquivalence_counitIso_hom_app_hom (M : Mod Cᴹᵒᵖ (mop B.X)) :
    ((rightModEquivalence B).counitIso.hom.app M).hom = 𝟙 M.X := (rfl)

@[simp]
theorem rightModEquivalence_counitIso_inv_app_hom (M : Mod Cᴹᵒᵖ (mop B.X)) :
    ((rightModEquivalence B).counitIso.inv.app M).hom = 𝟙 M.X := (rfl)

end RightMod

section Unit

variable (C)

/-- An object of `C` as a bimodule over the trivial monoid, acting by the unitors. -/
abbrev ofObj : C ⥤ Bimod (Mon.mk (𝟙_ C)) (Mon.mk (𝟙_ C)) where
  obj X :=
    { X := X
      actLeft := (λ_ X).hom
      actRight := (ρ_ X).hom
      one_actLeft := by simp
      left_assoc := by simp
      actRight_one := by simp
      right_assoc := by simp [unitors_equal]
      middle_assoc := by simp }
  map f :=
    { hom := f
      left_act_hom := by simp
      right_act_hom := by simp }

@[simp]
theorem ofObj_obj_X (X : C) : ((ofObj C).obj X).X = X := (rfl)

@[simp]
theorem ofObj_obj_actLeft (X : C) : ((ofObj C).obj X).actLeft = (λ_ X).hom := (rfl)

@[simp]
theorem ofObj_obj_actRight (X : C) : ((ofObj C).obj X).actRight = (ρ_ X).hom := (rfl)

@[simp]
theorem ofObj_map_hom {X Y : C} (f : X ⟶ Y) : ((ofObj C).map f).hom = f := (rfl)

/-- Bimodules over the trivial monoid are the objects of `C`. -/
@[expose] def trivialEquivalence : Bimod (Mon.mk (𝟙_ C)) (Mon.mk (𝟙_ C)) ≌ C where
  functor := forget (Mon.mk (𝟙_ C)) (B := Mon.mk (𝟙_ C))
  inverse := ofObj C
  unitIso := NatIso.ofComponents
    (fun M ↦ isoOfIso (Iso.refl M.X) (by simp [forget])
      (by simp [forget])) (fun f ↦ by
      -- As in `rightModEquivalence`: the components are identities, and `simp` does not reduce
      -- the underlying morphism of `isoOfIso (Iso.refl _)`, so naturality is checked directly.
      ext
      exact (Category.comp_id _).trans (Category.id_comp _).symm)
  counitIso := NatIso.ofComponents (fun X ↦ Iso.refl X) (fun f ↦ by simp [forget])
  -- Both components are identities of the underlying object.
  functor_unitIso_comp _ := Category.comp_id (𝟙 _)

@[simp]
theorem trivialEquivalence_functor :
    (trivialEquivalence C).functor = forget (Mon.mk (𝟙_ C)) (B := Mon.mk (𝟙_ C)) := (rfl)

@[simp]
theorem trivialEquivalence_inverse : (trivialEquivalence C).inverse = ofObj C := (rfl)

@[simp]
theorem trivialEquivalence_unitIso_hom_app_hom (M : Bimod (Mon.mk (𝟙_ C)) (Mon.mk (𝟙_ C))) :
    ((trivialEquivalence C).unitIso.hom.app M).hom = 𝟙 M.X := (rfl)

@[simp]
theorem trivialEquivalence_unitIso_inv_app_hom (M : Bimod (Mon.mk (𝟙_ C)) (Mon.mk (𝟙_ C))) :
    ((trivialEquivalence C).unitIso.inv.app M).hom = 𝟙 M.X := (rfl)

@[simp]
theorem trivialEquivalence_counitIso_hom_app (X : C) :
    (trivialEquivalence C).counitIso.hom.app X = 𝟙 X := (rfl)

@[simp]
theorem trivialEquivalence_counitIso_inv_app (X : C) :
    (trivialEquivalence C).counitIso.inv.app X = 𝟙 X := (rfl)

end Unit

end Bimod
