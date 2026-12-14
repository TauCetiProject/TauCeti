/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.Radical.Quotient.Category
public import TauCeti.CategoryTheory.Preadditive.Semisimple
public import TauCeti.CategoryTheory.Preadditive.SingleObj
public import TauCeti.CategoryTheory.Preadditive.VonNeumannRegular
public import TauCeti.RingTheory.Jacobson.Semilocal

/-!
# Semilocal preadditive categories

A preadditive category `C` is **semilocal** when the endomorphism ring of every object is a
semilocal ring (`TauCeti.IsSemilocalRing`), that is, when every `End X ⧸ Ring.jacobson (End X)`
is semisimple. For the one-object category of a ring this is semilocality of the ring.

Writing `J(C)` for the radical of `C`, the quotient `C ⧸ J(C)` has zero radical and its
endomorphism rings are the rings `End X ⧸ Ring.jacobson (End X)`. Thus `C` is semilocal exactly
when the endomorphism rings of `C ⧸ J(C)` are semisimple, and in that case `C ⧸ J(C)` is von
Neumann regular: a category with zero radical whose endomorphism rings are semisimple is von
Neumann regular (`TauCeti.IsVonNeumannRegularCategory.of_jacobsonRadicalIdeal_eq_bot`, from
`TauCeti.CategoryTheory.Preadditive.VonNeumannRegular`). By Simson's criterion for semisimple
categories (`TauCeti.isSemisimpleCategory_iff_isVonNeumannRegularCategory`), `C` is therefore
semilocal exactly when its radical quotient `C ⧸ J(C)` is a semisimple category. Restricting
modules along `C ⥤ C ⧸ J(C)`, every module `M` over a semilocal category has a semisimple
quotient `M ⧸ J(C) · M`.

## Main definitions

* `TauCeti.IsSemilocalCategory C`: every endomorphism ring of `C` is semilocal.

## Main results

* `TauCeti.isSemilocalCategory_iff_forall_isSemisimpleRing_end_quotient`: `C` is semilocal iff
  the endomorphism rings of `C ⧸ J(C)` are semisimple.
* `TauCeti.IsSemilocalCategory.isVonNeumannRegularCategory_quotient`: the radical quotient of a
  semilocal category is von Neumann regular.
* `TauCeti.isSemilocalCategory_iff_isSemisimpleCategory`: `C` is semilocal iff `C ⧸ J(C)` is a
  semisimple category.
* `TauCeti.ModCat.isSemisimple_cokernel_jacobson_smul`: over a semilocal category, every module
  modulo the action of the radical is semisimple.
* `CategoryTheory.Functor.isSemilocalCategory_of_fullyFaithful`: a fully faithful additive functor
  reflects semilocality.
* `TauCeti.isSemilocalCategory_singleObj_iff`: the one-object category of a ring is semilocal iff
  the ring is.

## References

* D. Simson, *On pure global dimension of locally finitely presented Grothendieck categories*,
  Fund. Math. 96 (1977), §1, p. 93 and Proposition 1.2, for semilocal and semisimple preadditive
  categories.
* T. Y. Lam, *A First Course in Noncommutative Rings*, 2nd ed., Definition (20.1).
-/

public section

open CategoryTheory Limits

universe v u

namespace TauCeti

variable (C : Type u) [Category.{v} C] [Preadditive C]

/-- A preadditive category is **semilocal** if the endomorphism ring of each object is a semilocal
ring. -/
class IsSemilocalCategory : Prop where
  /-- The endomorphism rings of a semilocal category are semilocal. -/
  isSemilocalRing_end (X : C) : IsSemilocalRing (End X)

attribute [instance] IsSemilocalCategory.isSemilocalRing_end

variable {C}

/-- **A category is semilocal exactly when the endomorphism rings of its radical quotient are
semisimple.** -/
theorem isSemilocalCategory_iff_forall_isSemisimpleRing_end_quotient :
    IsSemilocalCategory C ↔ ∀ X : (jacobsonRadicalIdeal C).Quotient, IsSemisimpleRing (End X) :=
  ⟨fun _ X ↦ (quotientJacobsonEndRingEquiv X.as).isSemisimpleRing,
    fun h ↦ ⟨fun X ↦ ⟨(quotientJacobsonEndRingEquiv X).isSemisimpleRing_iff.2 (h _)⟩⟩⟩

namespace IsSemilocalCategory

variable [IsSemilocalCategory C]

/-- The endomorphism rings of the radical quotient of a semilocal category are semisimple. -/
instance isSemisimpleRing_end_quotient (X : (jacobsonRadicalIdeal C).Quotient) :
    IsSemisimpleRing (End X) :=
  isSemilocalCategory_iff_forall_isSemisimpleRing_end_quotient.1 ‹_› X

/-- **The radical quotient of a semilocal category is von Neumann regular.** -/
instance isVonNeumannRegularCategory_quotient :
    IsVonNeumannRegularCategory (jacobsonRadicalIdeal C).Quotient :=
  .of_jacobsonRadicalIdeal_eq_bot jacobsonRadicalIdeal_quotient_jacobsonRadicalIdeal

/-- The opposite of a semilocal category is semilocal. -/
instance op : IsSemilocalCategory Cᵒᵖ where
  isSemilocalRing_end X := (End.opRingEquiv X.unop).isSemilocalRing

end IsSemilocalCategory

/-- **A category is semilocal exactly when its radical quotient is a semisimple category.** -/
theorem isSemilocalCategory_iff_isSemisimpleCategory :
    IsSemilocalCategory C ↔ IsSemisimpleCategory (jacobsonRadicalIdeal C).Quotient := by
  rw [isSemisimpleCategory_iff_isVonNeumannRegularCategory]
  exact ⟨fun _ ↦ ⟨inferInstance, inferInstance⟩,
    fun h ↦ isSemilocalCategory_iff_forall_isSemisimpleRing_end_quotient.2 h.2⟩

/-- **Modules modulo the radical over a semilocal category are semisimple.** Over a semilocal
category `C`, the quotient `M ⧸ J(C) · M` of every module `M` is semisimple: it is the restriction
of a module over the radical quotient `C ⧸ J(C)`, which is a semisimple category. -/
theorem ModCat.isSemisimple_cokernel_jacobson_smul [IsSemilocalCategory C] (M : ModCat.{v} C) :
    (cokernel ((jacobsonRadicalIdeal C : LeftMorphismIdeal C).smul M).ι).IsSemisimple := by
  let I := jacobsonRadicalIdeal C
  have h : (I.reduction.obj M).IsSemisimple :=
    isSemisimpleCategory_iff_forall_isSemisimple.1
      (isSemilocalCategory_iff_isSemisimpleCategory.1 ‹_›) _
  rw [← I.isSemisimple_restrictModCat_obj_iff] at h
  exact (Subobject.mapIsoToOrderIso (I.restrictReductionIsoCokernel M)).complementedLattice_iff.1 h

/-- Semilocality of a category is invariant under passage to the opposite category. -/
@[simp]
theorem isSemilocalCategory_op_iff : IsSemilocalCategory Cᵒᵖ ↔ IsSemilocalCategory C :=
  ⟨fun _ ↦ ⟨fun X ↦ (isSemilocalRing_mulOpposite_iff _).1
    (End.opRingEquiv X).symm.isSemilocalRing⟩, fun _ ↦ inferInstance⟩

/-- **A fully faithful additive functor reflects semilocality**: a preadditive category that
embeds fully faithfully into a semilocal one is semilocal. -/
theorem _root_.CategoryTheory.Functor.isSemilocalCategory_of_fullyFaithful {D : Type*}
    [Category* D] [Preadditive D] (F : C ⥤ D) [F.Additive] [F.Full] [F.Faithful]
    [IsSemilocalCategory D] : IsSemilocalCategory C where
  -- The functor identifies the endomorphism ring of `X` with that of its image.
  isSemilocalRing_end X :=
    (RingEquiv.ofBijective (F.mapEndRingHom X)
      ⟨by rw [Functor.coe_mapEndRingHom, Functor.mapEnd_injective_iff]; exact F.map_injective,
        F.mapEndRingHom_surjective X⟩).symm.isSemilocalRing

/-- **The one-object category of a ring is semilocal exactly when the ring is semilocal.** -/
@[simp]
theorem isSemilocalCategory_singleObj_iff (A : Type*) [Ring A] :
    IsSemilocalCategory (SingleObj A) ↔ IsSemilocalRing A :=
  ⟨fun _ ↦ (SingleObj.toEndRingEquiv A).symm.isSemilocalRing,
    fun _ ↦ ⟨fun _ ↦ (SingleObj.toEndRingEquiv A).isSemilocalRing⟩⟩

/-- The one-object category of a semilocal ring is semilocal. -/
instance (A : Type*) [Ring A] [IsSemilocalRing A] : IsSemilocalCategory (SingleObj A) :=
  (isSemilocalCategory_singleObj_iff A).2 ‹_›

end TauCeti
