/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Subcategory

/-!
# Classes of objects that absorb tensor factors

Let `P` be a class of objects of a monoidal category that is closed under isomorphisms and under
left tensoring by arbitrary objects, that is, `TensorLE ⊤ P P`. Then `P` is the whole category
exactly when it contains the tensor unit. In a braided category, `P` is also closed under right
tensoring by arbitrary objects. Thick tensor ideals are the main example.

## Main declarations

* `CategoryTheory.ObjectProperty.prop_tensor_right`: absorption on the right in a braided category;
* `CategoryTheory.ObjectProperty.eq_top_iff_prop_unit`: the criterion for the whole category.
-/

public section

namespace CategoryTheory.ObjectProperty

open MonoidalCategory

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- In a braided category, if left tensoring by arbitrary objects carries `P` into `Q`, then so
does right tensoring by arbitrary objects. -/
lemma prop_tensor_right [BraidedCategory C] {P Q : ObjectProperty C} [Q.IsClosedUnderIsomorphisms]
    [TensorLE (⊤ : ObjectProperty C) P Q] {X : C} (hX : P X) (Y : C) : Q (X ⊗ Y) :=
  Q.prop_of_iso (β_ Y X) (prop_tensor_of_tensorLE_top Y hX)

/-- A class closed under isomorphisms and arbitrary left tensoring is the entire category
exactly when it contains the tensor unit. -/
lemma eq_top_iff_prop_unit (P : ObjectProperty C) [P.IsClosedUnderIsomorphisms]
    [TensorLE (⊤ : ObjectProperty C) P P] : P = ⊤ ↔ P (𝟙_ C) :=
  ⟨fun h ↦ h ▸ trivial, P.eq_top_of_prop_unit⟩

end CategoryTheory.ObjectProperty
