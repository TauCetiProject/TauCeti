/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import TauCeti.CategoryTheory.ObjectProperty.BiproductRetractClosure

/-!
# Tensor products of retracts of finite biproducts

Let `C` be a monoidal preadditive category with finite biproducts, whose tensor product is additive
in both variables. Tensor products of objects in biproduct-retract closures
(`CategoryTheory.ObjectProperty.biproductRetractClosure`) can be checked on the objects with the
given properties.

## Main results

* `CategoryTheory.ObjectProperty.tensorLE_biproductRetractClosure`: if `Q` is stable under retracts
  and closed under finite products, and contains the tensor products of the objects of `P₁` with
  those of `P₂`, then it contains the tensor products of the objects of their closures.
-/

public section

namespace CategoryTheory.ObjectProperty

open Limits MonoidalCategory

variable {C : Type*} [Category* C] [Preadditive C] [HasFiniteBiproducts C]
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

end CategoryTheory.ObjectProperty
