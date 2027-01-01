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

* `CategoryTheory.Closed.ofIsoTensorRight`: the closed structure on `L`.
* `CategoryTheory.Closed.curry_ofIsoTensorRight`: currying is the given adjunction `F ⊣ G`, after
  the identification `F M ≅ M ⊗ L ≅ L ⊗ M` by the inverse of the braiding `β_ L M`.
-/

public section

noncomputable section

namespace CategoryTheory.Closed

open MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {L : C} {F G : C ⥤ C}

/-- If `F` is isomorphic to `- ⊗ L` and left adjoint to `G`, then `L` is closed with internal Hom
`G`. -/
-- Exposed: the internal Hom of an instance built with this definition must unfold to `G`.
@[expose, instance_reducible]
def ofIsoTensorRight [BraidedCategory C] (e : F ≅ tensorRight L) (adj : F ⊣ G) : Closed L where
  rightAdj := G
  adj := adj.ofNatIsoLeft (e ≪≫ (BraidedCategory.tensorLeftIsoTensorRight L).symm)

/-- The internal Hom of `ofIsoTensorRight e adj` is the given right adjoint. -/
theorem ihom_ofIsoTensorRight [BraidedCategory C] (e : F ≅ tensorRight L) (adj : F ⊣ G) :
    letI := ofIsoTensorRight e adj
    ihom L = G :=
  (rfl)

/-- Currying for `ofIsoTensorRight e adj` is the bijection of `adj`, after the identification
`F M ≅ M ⊗ L ≅ L ⊗ M` by the inverse of the braiding `β_ L M`. -/
theorem curry_ofIsoTensorRight [BraidedCategory C] (e : F ≅ tensorRight L) (adj : F ⊣ G)
    {M N : C} (f : L ⊗ M ⟶ N) :
    letI := ofIsoTensorRight e adj
    MonoidalClosed.curry f = adj.homEquiv M N (e.hom.app M ≫ (β_ L M).inv ≫ f) := by
  let := ofIsoTensorRight e adj
  rw [← MonoidalClosed.homEquiv_apply_eq]
  -- By definition, the adjunction of the internal Hom is `adj`, transported along `e` and the
  -- braiding.
  exact (Adjunction.homEquiv_ofNatIsoLeft_apply ..).trans (congrArg _ (Category.assoc ..))

end CategoryTheory.Closed
