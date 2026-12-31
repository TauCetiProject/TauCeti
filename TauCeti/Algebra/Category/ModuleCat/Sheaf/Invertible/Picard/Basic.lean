/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Skeleton
public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Dual
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Frame.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.TensorProduct.Closure
public import TauCeti.CategoryTheory.Skeletal

/-!
# The Picard group of a sheaf of commutative rings

Let `R` be a sheaf of commutative rings on a small site. The Picard group `Pic R` is the group of
isomorphism classes of the invertible `R`-modules, those which are locally isomorphic to `R`, under
the tensor product. The class of `R` is the unit and the class of the dual is the inverse.

For the structure sheaf of a complex manifold this is the group of holomorphic line bundles, and
for the structure sheaf of a ringed space it is the Picard group of the ringed space. "Invertible"
means locally free of rank one, as in `TauCeti.SheafOfModules.IsInvertible`; when the site is not
locally ringed, the tensor product can have further invertible objects, and they are not
in `Pic R`.

## Main definitions

* `TauCeti.SheafOfModules.isInvertible R`: the invertible modules, a monoidal property of objects.
* `CategoryTheory.Sheaf.Pic R`: the Picard group, with the class `Pic.mk M` of an invertible module.

## Main results

* `CategoryTheory.Sheaf.Pic.mk_eq_mk_iff`: two modules have the same class exactly when they are
  isomorphic.
* `CategoryTheory.Sheaf.Pic.mk_tensorObj`, `mk_unit`, `mk_dual`: the classes of a tensor
  product, of the structure sheaf and of the dual.

## References

* The Stacks Project, tag 01CR.
-/

public section

open CategoryTheory Opposite MonoidalCategory

universe u w

noncomputable section

namespace TauCeti.SheafOfModules

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} (R : Sheaf J CommRingCat.{u})

/-- The property of being an invertible module, locally isomorphic to the structure sheaf. -/
abbrev isInvertible : ObjectProperty (_root_.SheafOfModules.{u} (ringCatSheaf R)) :=
  IsInvertible.{u, u, u}

/-- The structure sheaf is invertible, and so are tensor products of invertible modules. -/
instance isMonoidal_isInvertible : (isInvertible R).IsMonoidal where
  -- the tensor unit is the structure sheaf by definition, see `tensorUnit_eq`
  prop_unit := _root_.SheafOfModules.isInvertible_unit R
  prop_tensor M N hM hN := by
    have : IsInvertible.{u, u, u} (tensorProduct R M N) :=
      IsInvertible.tensorProduct.{u, u, u}
    exact IsInvertible.of_iso.{u, u, u} (tensorProductIso R M N ≪≫ (M.tensorUnderlyingIso N).symm)

/-- The tensor product of two invertible modules is invertible, for the monoidal structure on
sheaves of modules. -/
instance isInvertible_tensorObj (M N : _root_.SheafOfModules.{u} (ringCatSheaf R))
    [hM : IsInvertible.{u, u, u} M] [hN : IsInvertible.{u, u, u} N] :
    IsInvertible.{u, u, u} (M ⊗ N) :=
  (isInvertible R).prop_tensor hM hN

end TauCeti.SheafOfModules

namespace CategoryTheory.Sheaf

open TauCeti.SheafOfModules

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} (R : Sheaf J CommRingCat.{u})

/-- The Picard group of a sheaf of commutative rings `R`: the isomorphism classes of invertible
`R`-modules, with the tensor product as multiplication. -/
def Pic : Type (u + 1) := Skeleton (isInvertible R).FullSubcategory

namespace Pic

variable {R} {M N : SheafOfModules.{u} (ringCatSheaf R)}

variable (M) in
/-- The class in the Picard group of an invertible module. -/
def mk [h : IsInvertible.{u, u, u} M] : Pic R :=
  toSkeleton (C := (isInvertible R).FullSubcategory) ⟨M, h⟩

/-- Two invertible modules have the same class exactly when they are isomorphic. -/
@[simp]
theorem mk_eq_mk_iff [hM : IsInvertible.{u, u, u} M] [hN : IsInvertible.{u, u, u} N] :
    mk M = mk N ↔ Nonempty (M ≅ N) :=
  (isInvertible R).toSkeleton_eq_toSkeleton_iff_nonempty_iso hM hN

/-- To prove a property of all elements of the Picard group, prove it for the classes of invertible
modules. -/
@[elab_as_elim]
theorem ind {motive : Pic R → Prop}
    (h : ∀ (M : SheafOfModules.{u} (ringCatSheaf R)) [IsInvertible.{u, u, u} M], motive (mk M))
    (x : Pic R) : motive x :=
  Quotient.inductionOn x fun L ↦ have := L.property; h L.obj

/-- A function on invertible modules that is invariant under isomorphisms, as a function on the
Picard group. -/
def lift {α : Sort w}
    (f : ∀ (M : SheafOfModules.{u} (ringCatSheaf R)) [IsInvertible.{u, u, u} M], α)
    (hf : ∀ (M N : SheafOfModules.{u} (ringCatSheaf R)) [IsInvertible.{u, u, u} M]
      [IsInvertible.{u, u, u} N], (M ≅ N) → f M = f N) : Pic R → α :=
  (isInvertible R).skeletonLift (fun L ↦ have := L.property; f L.obj) fun L K ⟨e⟩ ↦
    have := L.property
    have := K.property
    hf L.obj K.obj e

/-- The function on the Picard group defined by `f` sends the class of `M` to `f M`. -/
@[simp]
theorem lift_mk {α : Sort w}
    (f : ∀ (M : SheafOfModules.{u} (ringCatSheaf R)) [IsInvertible.{u, u, u} M], α)
    (hf : ∀ (M N : SheafOfModules.{u} (ringCatSheaf R)) [IsInvertible.{u, u, u} M]
      [IsInvertible.{u, u, u} N], (M ≅ N) → f M = f N) [IsInvertible.{u, u, u} M] :
    lift f hf (mk M) = f M :=
  ObjectProperty.skeletonLift_toSkeleton _ (X := ⟨M, _⟩)

/-- The Picard group is a commutative group under the tensor product, because the evaluation
`M ⊗ Mᵛ ⟶ R` of an invertible module is an isomorphism. -/
instance : CommGroup (Pic R) :=
  letI : CommMonoid (Pic R) :=
    inferInstanceAs (CommMonoid (Skeleton (isInvertible R).FullSubcategory))
  commGroupOfIsUnit fun x ↦ x.ind fun M _ ↦ .of_mul_eq_one (mk M.dual) <| by
    refine (Skeleton.toSkeleton_tensorObj (C := (isInvertible R).FullSubcategory)
      ⟨M, _⟩ ⟨M.dual, _⟩).symm.trans ?_
    exact ((isInvertible R).toSkeleton_eq_toSkeleton_iff_nonempty_iso _ _).2
      ⟨asIso ((ihom.ev M).app (SheafOfModules.unit (ringCatSheaf R)))⟩

/-- The class of a tensor product is the product of the classes. -/
@[simp]
theorem mk_tensorObj [IsInvertible.{u, u, u} M] [IsInvertible.{u, u, u} N] :
    mk (M ⊗ N) = mk M * mk N :=
  Skeleton.toSkeleton_tensorObj (C := (isInvertible R).FullSubcategory) ⟨M, _⟩ ⟨N, _⟩

/-- The class of the structure sheaf is the unit. -/
@[simp]
theorem mk_unit :
    mk (SheafOfModules.unit (ringCatSheaf R)) = 1 :=
  (rfl)

/-- The class of an invertible module is trivial exactly when the module is free of rank one. -/
theorem mk_eq_one_iff [IsInvertible.{u, u, u} M] :
    mk M = 1 ↔ Nonempty (M ≅ SheafOfModules.unit (ringCatSheaf R)) := by
  rw [← mk_unit, mk_eq_mk_iff]

/-- The class of the dual is the inverse of the class. -/
theorem mk_dual [IsInvertible.{u, u, u} M] : mk M.dual = (mk M)⁻¹ := by
  refine eq_inv_of_mul_eq_one_right ?_
  rw [← mk_tensorObj, mk_eq_one_iff]
  exact ⟨asIso ((ihom.ev M).app (SheafOfModules.unit (ringCatSheaf R)))⟩

end Pic

end CategoryTheory.Sheaf
