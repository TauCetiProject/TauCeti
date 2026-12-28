/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Localization.Monoidal.Basic
public import TauCeti.CategoryTheory.Monoidal.ListTensor

/-!
# Ordered tensor products of maps of a monoidal class

Let `W` be a class of maps of a monoidal category that is monoidal in the sense of Mathlib's
`CategoryTheory.MorphismProperty.IsMonoidal`: it contains the identities and is closed under
composition and under tensor products. Then `W` is closed under the ordered tensor products
`TauCeti.listTensorMap` of families of maps over lists.

## Main results

* `CategoryTheory.MorphismProperty.listTensorMap_mem`: an ordered tensor product of maps of `W` is
  in `W`, for `W` monoidal.
-/

public section

universe w v u

open CategoryTheory MonoidalCategory TauCeti

namespace CategoryTheory.MorphismProperty

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (W : MorphismProperty C)

/-- An ordered tensor product of maps of a monoidal class `W` is in `W`. -/
lemma listTensorMap_mem [W.IsMonoidal] {ι : Type w} {X Y : ι → C} (f : ∀ i, X i ⟶ Y i)
    (l : List ι) (hf : ∀ i ∈ l, W (f i)) : W (listTensorMap f l) := by
  induction l with
  | nil => simpa using W.id_mem (𝟙_ C)
  | cons a l ih =>
    rw [listTensorMap_cons]
    exact W.tensorHom_mem _ _ (hf a (by simp)) (ih fun i hi ↦ hf i (by simp [hi]))

end CategoryTheory.MorphismProperty
