/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.ModCat.Semisimple
public import TauCeti.CategoryTheory.Preadditive.Radical.Reduction
public import TauCeti.RingTheory.Jacobson.Semilocal
public import Mathlib.CategoryTheory.Preadditive.SingleObj

import TauCeti.RingTheory.Jacobson.Quotient

/-!
# Semilocal preadditive categories

A preadditive category is semilocal if its endomorphism rings are semilocal.
Equivalently, its quotient by the Jacobson radical is semisimple in the sense of
Simson's Proposition 1.2 (*On pure global dimension of locally finitely presented
Grothendieck categories*). The one-object case recovers semilocal rings.
-/

public section

universe v u

open CategoryTheory

namespace TauCeti

variable (C : Type u) [Category.{v} C] [Preadditive C]

/-- A preadditive category is semilocal if every endomorphism ring is semilocal. -/
@[mk_iff]
class IsSemilocalCategory : Prop where
  /-- Each endomorphism ring is semilocal. -/
  isSemilocalRing_end (X : C) : IsSemilocalRing (End X)

attribute [instance] IsSemilocalCategory.isSemilocalRing_end

/-- A preadditive category is semilocal if and only if its radical quotient is semisimple. -/
theorem isSemilocalCategory_iff_isSemisimpleCategory :
    IsSemilocalCategory C ↔ IsSemisimpleCategory (jacobsonRadicalIdeal C).Quotient := by
  let J := jacobsonRadicalIdeal C
  rw [isSemisimpleCategory_iff_isVonNeumannRegularCategory]
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨fun X ↦ ⟨(endRingEquivRadicalQuotient X).isSemisimpleRing_iff.mpr
    (h.2 (J.quotientFunctor.obj X))⟩⟩⟩
  have hEnd (Y : J.Quotient) : IsSemisimpleRing (End Y) := by
    rw [← J.quotientFunctor_obj_as Y]
    have := h.isSemilocalRing_end Y.as
    exact (endRingEquivRadicalQuotient Y.as).isSemisimpleRing
  exact ⟨isVonNeumannRegularCategory_of_jacobsonRadicalIdeal_eq_bot
    jacobsonRadicalIdeal_quotient_eq_bot hEnd, hEnd⟩

/-- The category associated to left modules over a ring is semilocal exactly when the
ring is semilocal. -/
theorem isSemilocalCategory_singleObj_mulOpposite_iff (A : Type u) [Ring A] :
    IsSemilocalCategory (SingleObj Aᵐᵒᵖ) ↔ IsSemilocalRing A := by
  let e : Aᵐᵒᵖ ≃+* End (SingleObj.star Aᵐᵒᵖ) :=
    { SingleObj.toEnd Aᵐᵒᵖ with
      map_add' a b := by
        -- `SingleObj.toEnd` uses `End.of`, and the unique hom-group uses the ring's addition.
        exact (End.addEquiv (X := SingleObj.star Aᵐᵒᵖ)).symm.map_add a b }
  rw [← isSemilocalRing_mulOpposite_iff, isSemilocalRing_iff,
    e.quotientJacobsonCongr.isSemisimpleRing_iff]
  refine ⟨fun h ↦ (h.isSemilocalRing_end (SingleObj.star Aᵐᵒᵖ)).isSemisimpleRing,
    fun h ↦ ⟨fun X ↦ ?_⟩⟩
  have hX : X = SingleObj.star Aᵐᵒᵖ := Subsingleton.elim _ _
  exact hX.symm ▸ IsSemilocalRing.mk h

end TauCeti
