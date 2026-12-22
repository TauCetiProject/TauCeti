/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Products
public import Mathlib.CategoryTheory.Monoidal.Closed.Braided

/-!
# The internal hom takes coproducts to products

In a braided monoidal closed category, the contravariant functor `X ↦ [X, A]` sends colimits to
limits. This file gives the case of coproducts with explicit projections: if `P` is the coproduct
of a family `Y i` with inclusions `c i`, then `[P, A]` is the product of the `[Y i, A]`, and the
projections are the precompositions with the `c i`.

## Main definitions

* `CategoryTheory.Limits.IsColimit.isLimitFanPre`: the product above, as a limit fan.
-/

public section

noncomputable section

namespace CategoryTheory.Limits.IsColimit

open CategoryTheory.MonoidalClosed

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C] [MonoidalClosed C]

/-- **The internal hom takes coproducts to products.** If `P` is the coproduct of the objects `Y i`
with inclusions `c i`, then the internal hom `[P, A]` is the product of the internal homs
`[Y i, A]`, and its projections are the precompositions with the `c i`. -/
def isLimitFanPre {ι : Type*} {Y : ι → C} {P : C} {c : ∀ i, Y i ⟶ P}
    (hP : IsColimit (Cofan.mk P c)) (A : C) :
    IsLimit (Fan.mk ((ihom P).obj A) fun i ↦ (pre (c i)).app A) :=
  isLimitFanMkObjOfIsLimit (internalHom.flip.obj A) _ _ (Cofan.IsColimit.op hP)

end CategoryTheory.Limits.IsColimit
