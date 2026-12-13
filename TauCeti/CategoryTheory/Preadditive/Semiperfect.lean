/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.KrullSchmidt.Semiperfect
public import TauCeti.CategoryTheory.Preadditive.Semilocal

/-!
# Semiperfect preadditive categories

A preadditive category `C` is **semiperfect** when the endomorphism ring of every object is a
semiperfect ring (`TauCeti.IsSemiperfectRing`): its radical quotient is semisimple and idempotents
lift modulo the radical. For the one-object category of a ring this is semiperfectness of the ring.

Semiperfect categories are semilocal, since semiperfect rings are. Krause's criterion says that a
category with finite biproducts is Krull-Schmidt exactly when idempotents split and it is
semiperfect. Semiperfectness of `C` is the hypothesis under which modules over `C` behave like
modules over a semiperfect ring: every representable `Hom(-, X)` is a finite sum of projectives
with local endomorphism rings, and simple modules have projective covers
(`TauCeti/CategoryTheory/Preadditive/ModCat/Semiperfect.lean`).

## Main definitions

* `TauCeti.IsSemiperfectCategory C`: every endomorphism ring of `C` is semiperfect.

## Main results

* `TauCeti.IsSemiperfectCategory.isSemilocalCategory`: a semiperfect category is semilocal.
* `TauCeti.isSemiperfectCategory_op_iff`: `Cᵒᵖ` is semiperfect iff `C` is.
* `TauCeti.isKrullSchmidt_iff_isIdempotentComplete_and_isSemiperfectCategory`: **Krause's
  criterion**, a category with finite biproducts is Krull-Schmidt exactly when idempotents split
  and it is semiperfect.
* `TauCeti.isSemiperfectCategory_singleObj_iff`: the one-object category of a ring is semiperfect
  iff the ring is.

## References

* H. Krause, *Krull-Schmidt categories and projective covers*, Expo. Math. 33 (2015), 535–549,
  Corollary 4.4.
* D. Simson, *On pure global dimension of locally finitely presented Grothendieck categories*,
  Fund. Math. 96 (1977), 91–116, Theorem 5.6, p. 110, whose condition (c) asks for semiperfect
  endomorphism rings of finitely generated projective modules.
-/

public section

open CategoryTheory Limits

universe v u

namespace TauCeti

variable (C : Type u) [Category.{v} C] [Preadditive C]

/-- A preadditive category is **semiperfect** if the endomorphism ring of each object is a
semiperfect ring. -/
class IsSemiperfectCategory : Prop where
  /-- The endomorphism rings of a semiperfect category are semiperfect. -/
  isSemiperfectRing_end (X : C) : IsSemiperfectRing (End X)

attribute [instance] IsSemiperfectCategory.isSemiperfectRing_end

variable {C}

/-- A semiperfect category is semilocal. -/
instance IsSemiperfectCategory.isSemilocalCategory [IsSemiperfectCategory C] :
    IsSemilocalCategory C where
  isSemilocalRing_end _ := inferInstance

/-- The opposite of a semiperfect category is semiperfect. -/
instance IsSemiperfectCategory.op [IsSemiperfectCategory C] : IsSemiperfectCategory Cᵒᵖ where
  isSemiperfectRing_end X := (End.opRingEquiv X.unop).isSemiperfectRing

/-- **Semiperfectness of a category is invariant under passage to the opposite category**, since
the endomorphism rings of `Cᵒᵖ` are the opposites of those of `C` and semiperfectness of rings is
left-right symmetric. -/
@[simp]
theorem isSemiperfectCategory_op_iff : IsSemiperfectCategory Cᵒᵖ ↔ IsSemiperfectCategory C :=
  ⟨fun _ ↦ ⟨fun X ↦ (isSemiperfectRing_mulOpposite_iff _).mp
    (End.opRingEquiv X).symm.isSemiperfectRing⟩, fun _ ↦ inferInstance⟩

/-- A Krull-Schmidt category is semiperfect. -/
instance IsKrullSchmidt.isSemiperfectCategory [HasFiniteBiproducts C] [IsKrullSchmidt C] :
    IsSemiperfectCategory C where
  isSemiperfectRing_end _ := inferInstance

/-- **Krause's criterion**: a category with finite biproducts is Krull-Schmidt exactly when
idempotents split and it is semiperfect. -/
theorem isKrullSchmidt_iff_isIdempotentComplete_and_isSemiperfectCategory
    [HasFiniteBiproducts C] :
    IsKrullSchmidt C ↔ IsIdempotentComplete C ∧ IsSemiperfectCategory C :=
  ⟨fun _ ↦ ⟨inferInstance, inferInstance⟩,
    fun ⟨_, h⟩ ↦ isKrullSchmidt_of_isSemiperfectRing_end h.isSemiperfectRing_end⟩

/-- **The one-object category of a ring is semiperfect exactly when the ring is semiperfect.** -/
@[simp]
theorem isSemiperfectCategory_singleObj_iff (A : Type*) [Ring A] :
    IsSemiperfectCategory (SingleObj A) ↔ IsSemiperfectRing A :=
  ⟨fun _ ↦ (SingleObj.toEndRingEquiv A).symm.isSemiperfectRing,
    fun _ ↦ ⟨fun _ ↦ (SingleObj.toEndRingEquiv A).isSemiperfectRing⟩⟩

/-- The one-object category of a semiperfect ring is semiperfect. -/
instance (A : Type*) [Ring A] [IsSemiperfectRing A] : IsSemiperfectCategory (SingleObj A) :=
  (isSemiperfectCategory_singleObj_iff A).2 ‹_›

end TauCeti
