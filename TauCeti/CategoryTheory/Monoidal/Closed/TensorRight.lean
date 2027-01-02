/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic

/-!
# Closed objects from a right adjoint of tensoring on the right

In a braided monoidal category, let `F` be a functor isomorphic to `- ⊗ L` with a right adjoint `G`.
Then `L` is closed with internal Hom `G`, because the braiding identifies `- ⊗ L` with `L ⊗ -`. This
applies when a tensor–Hom adjunction is known for another model `F` of the tensor product.

## Main declarations

* `CategoryTheory.Adjunction.closedOfIsoTensorRight`: the closed structure on `L`.
* `CategoryTheory.Adjunction.curry_closedOfIsoTensorRight`: currying is the given adjunction
  `F ⊣ G`, after the identification `F M ≅ M ⊗ L ≅ L ⊗ M` by the inverse of the braiding `β_ L M`.
-/

public section

noncomputable section

namespace CategoryTheory.Adjunction

open MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {L : C} {F G : C ⥤ C}

/-- If `F` is isomorphic to `- ⊗ L` and left adjoint to `G`, then `L` is closed with internal Hom
`G`. -/
-- Exposed: the internal Hom of an instance built with this definition must unfold to `G`.
@[expose, instance_reducible]
def closedOfIsoTensorRight [BraidedCategory C] (adj : F ⊣ G) (e : F ≅ tensorRight L) :
    Closed L where
  rightAdj := G
  adj := adj.ofNatIsoLeft (e ≪≫ (BraidedCategory.tensorLeftIsoTensorRight L).symm)

/-- The internal Hom of `adj.closedOfIsoTensorRight e` is the given right adjoint. -/
theorem ihom_closedOfIsoTensorRight [BraidedCategory C] (adj : F ⊣ G) (e : F ≅ tensorRight L) :
    letI := adj.closedOfIsoTensorRight e
    ihom L = G :=
  (rfl)

/-- Currying for `adj.closedOfIsoTensorRight e` is the bijection of `adj`, after the identification
`F M ≅ M ⊗ L ≅ L ⊗ M` by the inverse of the braiding `β_ L M`. -/
theorem curry_closedOfIsoTensorRight [BraidedCategory C] (adj : F ⊣ G) (e : F ≅ tensorRight L)
    {M N : C} (f : L ⊗ M ⟶ N) :
    letI := adj.closedOfIsoTensorRight e
    MonoidalClosed.curry f = adj.homEquiv M N (e.hom.app M ≫ (β_ L M).inv ≫ f) := by
  let := adj.closedOfIsoTensorRight e
  rw [← MonoidalClosed.homEquiv_apply_eq]
  -- By definition, the adjunction of the internal Hom is `adj`, transported along `e` and the
  -- braiding.
  exact (Adjunction.homEquiv_ofNatIsoLeft_apply ..).trans (congrArg _ (Category.assoc ..))

end CategoryTheory.Adjunction
