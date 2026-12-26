/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Groupoid
public import TauCeti.CategoryTheory.Monoidal.Braided.Functor
public import TauCeti.CategoryTheory.Monoidal.Rigid.Functor

/-!
# Monoidal transformations out of a rigid category are invertible

Let `F` and `G` be strong monoidal functors from `C` to `D`, and let `τ : F ⟶ G` be a monoidal
natural transformation. If `X` has a dual in `C`, then the component `τ_X` is an isomorphism: its
inverse is the mate of the component of `τ` at the dual, taken with respect to the images of the
duality of `X` under `F` and `G`. Hence every monoidal natural transformation between strong
monoidal functors out of a rigid category is a natural isomorphism, and strong monoidal functors
out of a rigid category form a groupoid. No hypothesis on `D` is needed.

For a rigid category of representations and two fibre functors, this says that every morphism of
tensor functors is an isomorphism, so that tensor morphisms and tensor isomorphisms have the same
representing object.

Preservation of the unit is essential. In a preadditive category the zero transformation is natural
and compatible with the tensor products, but it is not monoidal when the unit object is nonzero.

## Main declarations

* `CategoryTheory.NatTrans.isIso_app_left` and `CategoryTheory.NatTrans.isIso_app_right`: the
  components of a monoidal transformation at the two members of an exact pairing are isomorphisms;
* `CategoryTheory.NatTrans.inv_app_left` and `CategoryTheory.NatTrans.inv_app_right`: their
  inverses are mates;
* `CategoryTheory.NatTrans.isIso_of_rightRigid` and `CategoryTheory.NatTrans.isIso_of_leftRigid`:
  a monoidal transformation out of a rigid category is an isomorphism;
* the instances `IsGroupoid (MonoidalFunctor C D)` and `IsGroupoid (BraidedFunctor C D)`.

## References

* P. Deligne, J. S. Milne, *Tannakian categories*, Proposition 1.13.
-/

public section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory

open MonoidalCategory

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

namespace NatTrans

variable {F G : C ⥤ D} [F.Monoidal] [G.Monoidal] (τ : F ⟶ G) [τ.IsMonoidal]

/-- The component of a monoidal transformation at the left member of an exact pairing is an
isomorphism. -/
theorem isIso_app_left (X Y : C) [ExactPairing X Y] : IsIso (τ.app X) :=
  ⟨_, NatTrans.app_comp_leftMate_app τ X Y, NatTrans.leftMate_app_comp_app τ X Y⟩

/-- The component of a monoidal transformation at the right member of an exact pairing is an
isomorphism. -/
theorem isIso_app_right (X Y : C) [ExactPairing X Y] : IsIso (τ.app Y) :=
  ⟨_, NatTrans.app_comp_rightMate_app τ X Y, NatTrans.rightMate_app_comp_app τ X Y⟩

/-- The inverse of a monoidal transformation at the left member `X` of an exact pairing `(X, Y)` is
the left mate of its component at `Y`. -/
theorem inv_app_left (X Y : C) [ExactPairing X Y] [IsIso (τ.app X)] :
    inv (τ.app X) =
      ExactPairing.leftMate (F.mapExactPairing X Y) (G.mapExactPairing X Y) (τ.app Y) :=
  IsIso.inv_eq_of_hom_inv_id (NatTrans.app_comp_leftMate_app τ X Y)

/-- The inverse of a monoidal transformation at the right member `Y` of an exact pairing `(X, Y)` is
the right mate of its component at `X`. -/
theorem inv_app_right (X Y : C) [ExactPairing X Y] [IsIso (τ.app Y)] :
    inv (τ.app Y) =
      ExactPairing.rightMate (F.mapExactPairing X Y) (G.mapExactPairing X Y) (τ.app X) :=
  IsIso.inv_eq_of_hom_inv_id (NatTrans.app_comp_rightMate_app τ X Y)

/-- **Monoidal transformations out of a right rigid category are isomorphisms.** -/
theorem isIso_of_rightRigid [RightRigidCategory C] : IsIso τ :=
  have (X : C) : IsIso (τ.app X) := isIso_app_left τ X Xᘁ
  NatIso.isIso_of_isIso_app τ

/-- **Monoidal transformations out of a left rigid category are isomorphisms.** -/
theorem isIso_of_leftRigid [LeftRigidCategory C] : IsIso τ :=
  have (X : C) : IsIso (τ.app X) := isIso_app_right τ (ᘁX) X
  NatIso.isIso_of_isIso_app τ

end NatTrans

end CategoryTheory

namespace TauCeti

open CategoryTheory

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

namespace MonoidalFunctor

/-- A morphism of strong monoidal functors is an isomorphism as soon as its underlying natural
transformation is one. -/
theorem isIso_of_isIso_hom {F G : MonoidalFunctor C D} (α : F ⟶ G) [IsIso α.hom.hom] : IsIso α :=
  have : NatTrans.IsMonoidal (asIso α.hom.hom).hom := α.hom.isMonoidal
  (isoMk (asIso α.hom.hom)).isIso_hom

/-- Strong monoidal functors out of a right rigid category form a groupoid. -/
instance isGroupoid_of_rightRigid [RightRigidCategory C] : IsGroupoid (MonoidalFunctor C D) where
  all_isIso α :=
    have := α.hom.isMonoidal
    have : IsIso α.hom.hom := NatTrans.isIso_of_rightRigid α.hom.hom
    isIso_of_isIso_hom α

/-- Strong monoidal functors out of a left rigid category form a groupoid. -/
instance isGroupoid_of_leftRigid [LeftRigidCategory C] : IsGroupoid (MonoidalFunctor C D) where
  all_isIso α :=
    have := α.hom.isMonoidal
    have : IsIso α.hom.hom := NatTrans.isIso_of_leftRigid α.hom.hom
    isIso_of_isIso_hom α

end MonoidalFunctor

namespace BraidedFunctor

variable [BraidedCategory C] [BraidedCategory D]

/-- A morphism of strong braided functors is an isomorphism as soon as its underlying natural
transformation is one. -/
theorem isIso_of_isIso_hom {F G : BraidedFunctor C D} (α : F ⟶ G) [IsIso α.hom] : IsIso α :=
  have : NatTrans.IsMonoidal (asIso α.hom).hom := α.isMonoidal
  (isoMk (asIso α.hom)).isIso_hom

/-- Strong braided functors out of a right rigid category form a groupoid. -/
instance isGroupoid_of_rightRigid [RightRigidCategory C] : IsGroupoid (BraidedFunctor C D) where
  all_isIso α :=
    have := α.isMonoidal
    have : IsIso α.hom := NatTrans.isIso_of_rightRigid α.hom
    isIso_of_isIso_hom α

/-- Strong braided functors out of a left rigid category form a groupoid. -/
instance isGroupoid_of_leftRigid [LeftRigidCategory C] : IsGroupoid (BraidedFunctor C D) where
  all_isIso α :=
    have := α.isMonoidal
    have : IsIso α.hom := NatTrans.isIso_of_leftRigid α.hom
    isIso_of_isIso_hom α

end BraidedFunctor

end TauCeti
