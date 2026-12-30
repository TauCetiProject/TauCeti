/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.CategoryTheory.Preadditive.Basic
public import TauCeti.CategoryTheory.ObjectProperty.BiproductRetractClosure
import TauCeti.CategoryTheory.Monoidal.Preadditive.OfRigid
import TauCeti.CategoryTheory.Monoidal.Rigid.Biproduct

/-!
# Duals of retracts of finite biproducts

Let `C` be a right (resp. left) rigid monoidal preadditive category with finite biproducts, and let
`P` be a property of its objects. Right (resp. left) duals of objects in the biproduct-retract
closure of `P` (`CategoryTheory.ObjectProperty.biproductRetractClosure`) can be checked on the
objects satisfying `P`. The tensor product is not assumed to be additive: this follows from the
existence of duals.

## Main results

* `CategoryTheory.ObjectProperty.prop_rightDual_of_biproductRetractClosure` and
  `CategoryTheory.ObjectProperty.prop_leftDual_of_biproductRetractClosure`: in a right (resp. left)
  rigid category, if `Q` is stable under retracts and closed under finite products, and contains the
  right (resp. left) duals of the objects of `P`, then it contains the right (resp. left) duals of
  the objects of the closure of `P`.
-/

public section

namespace CategoryTheory.ObjectProperty

open Limits MonoidalCategory

variable {C : Type*} [Category* C] [Preadditive C] [HasFiniteBiproducts C] [MonoidalCategory C]

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

/-- In a right rigid category, let `Q` be stable under retracts and closed under finite products.
If `Q` contains the right dual of every object satisfying `P`, then it contains the right dual of
every object in the biproduct-retract closure of `P`. -/
theorem prop_rightDual_of_biproductRetractClosure [RightRigidCategory C] {P Q : ObjectProperty C}
    [Q.IsStableUnderRetracts] [Q.IsClosedUnderFiniteProducts] (h : ∀ X, P X → Q Xᘁ) {Y : C}
    (hY : P.biproductRetractClosure Y) : Q Yᘁ := by
  have := TauCeti.monoidalPreadditive_of_rightRigid C
  obtain ⟨n, W, hW, ⟨r⟩⟩ := P.biproductRetractClosure_iff.1 hY
  -- The mates of the retraction and the inclusion exhibit `Yᘁ` as a retract of `(⨁ W)ᘁ`.
  refine Q.prop_of_retract (Y := (⨁ W)ᘁ)
    ⟨r.rᘁ, r.iᘁ, by rw [← comp_rightAdjointMate, r.retract, rightAdjointMate_id]⟩ ?_
  exact Q.prop_of_iso (rightDualIso (TauCeti.ExactPairing.biproduct W fun i ↦ (W i)ᘁ)
    HasRightDual.exact) (Q.prop_biproduct_iff.2 fun i ↦ h _ (hW i))

/-- In a left rigid category, let `Q` be stable under retracts and closed under finite products.
If `Q` contains the left dual of every object satisfying `P`, then it contains the left dual of
every object in the biproduct-retract closure of `P`. -/
theorem prop_leftDual_of_biproductRetractClosure [LeftRigidCategory C] {P Q : ObjectProperty C}
    [Q.IsStableUnderRetracts] [Q.IsClosedUnderFiniteProducts] (h : ∀ X, P X → Q (ᘁX)) {Y : C}
    (hY : P.biproductRetractClosure Y) : Q (ᘁY) := by
  have := TauCeti.monoidalPreadditive_of_leftRigid C
  obtain ⟨n, W, hW, ⟨r⟩⟩ := P.biproductRetractClosure_iff.1 hY
  -- The mates of the retraction and the inclusion exhibit `ᘁY` as a retract of `ᘁ(⨁ W)`.
  refine Q.prop_of_retract (Y := ᘁ(⨁ W))
    ⟨ᘁr.r, ᘁr.i, by rw [← comp_leftAdjointMate, r.retract, leftAdjointMate_id]⟩ ?_
  exact Q.prop_of_iso (leftDualIso (TauCeti.ExactPairing.biproduct (fun i ↦ ᘁ(W i)) W)
    HasLeftDual.exact) (Q.prop_biproduct_iff.2 fun i ↦ h _ (hW i))

end CategoryTheory.ObjectProperty
