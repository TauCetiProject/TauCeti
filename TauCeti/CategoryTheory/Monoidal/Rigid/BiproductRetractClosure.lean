/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import TauCeti.CategoryTheory.Monoidal.Rigid.Subcategory
public import TauCeti.CategoryTheory.ObjectProperty.BiproductRetractClosure
import TauCeti.CategoryTheory.Monoidal.Rigid.Biproduct

/-!
# Tensor products and duals of retracts of finite biproducts

Let `C` be a monoidal preadditive category with finite biproducts, whose tensor product is additive
in both variables, and let `P` be a property of its objects. Tensor products and duals of objects
in the biproduct-retract closure of `P` (`CategoryTheory.ObjectProperty.biproductRetractClosure`)
can be checked on the objects satisfying `P`.

## Main results

* `CategoryTheory.ObjectProperty.tensorLE_biproductRetractClosure`: if `Q` is stable under retracts
  and closed under finite products, and contains the tensor products of the objects of `P₁` with
  those of `P₂`, then it contains the tensor products of the objects of their closures.
* `CategoryTheory.ObjectProperty.prop_rightDual_of_biproductRetractClosure` and
  `CategoryTheory.ObjectProperty.prop_leftDual_of_biproductRetractClosure`: in a right (resp. left)
  rigid category, if such a `Q` contains the right (resp. left) duals of the objects of `P`, then
  it contains the right (resp. left) duals of the objects of the closure of `P`.
-/

public section

namespace CategoryTheory.ObjectProperty

open Limits MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
  [MonoidalCategory C] [MonoidalPreadditive C]

/-- **Tensor products of biproduct-retract closures can be checked on the given properties**: if
`Q` is stable under retracts and closed under finite products, and contains `X₁ ⊗ X₂` whenever
`P₁ X₁` and `P₂ X₂`, then the same holds with `P₁` and `P₂` replaced by their closures. -/
theorem tensorLE_biproductRetractClosure (P₁ P₂ Q : ObjectProperty C) [Q.IsStableUnderRetracts]
    [Q.IsClosedUnderFiniteProducts] [h : TensorLE P₁ P₂ Q] :
    TensorLE P₁.biproductRetractClosure P₂.biproductRetractClosure Q where
  prop_tensor X₁ X₂ h₁ h₂ := by
    refine (biproductRetractClosure_le_iff (Q := Q.inverseImage (tensorRight X₂))).2
      (fun Y₁ hY₁ ↦ ?_) X₁ h₁
    exact (biproductRetractClosure_le_iff (Q := Q.inverseImage (tensorLeft Y₁))).2
      (fun Y₂ hY₂ ↦ h.prop_tensor _ _ hY₁ hY₂) X₂ h₂

/-- In a right rigid category, let `Q` be stable under retracts and closed under finite products.
If `Q` contains the right dual of every object satisfying `P`, then it contains the right dual of
every object in the biproduct-retract closure of `P`. -/
theorem prop_rightDual_of_biproductRetractClosure [RightRigidCategory C] {P Q : ObjectProperty C}
    [Q.IsStableUnderRetracts] [Q.IsClosedUnderFiniteProducts] (h : ∀ X, P X → Q Xᘁ) {Y : C}
    (hY : P.biproductRetractClosure Y) : Q Yᘁ := by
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
  obtain ⟨n, W, hW, ⟨r⟩⟩ := P.biproductRetractClosure_iff.1 hY
  -- The mates of the retraction and the inclusion exhibit `ᘁY` as a retract of `ᘁ(⨁ W)`.
  refine Q.prop_of_retract (Y := ᘁ(⨁ W))
    ⟨ᘁr.r, ᘁr.i, by rw [← comp_leftAdjointMate, r.retract, leftAdjointMate_id]⟩ ?_
  exact Q.prop_of_iso (leftDualIso (TauCeti.ExactPairing.biproduct (fun i ↦ ᘁ(W i)) W)
    HasLeftDual.exact) (Q.prop_biproduct_iff.2 fun i ↦ h _ (hW i))

end CategoryTheory.ObjectProperty
