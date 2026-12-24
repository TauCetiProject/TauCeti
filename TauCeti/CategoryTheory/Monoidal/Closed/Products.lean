/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Products
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Monoidal.Closed.Braided

/-!
# The internal hom takes coproducts to products and pushouts to pullbacks

In a braided monoidal closed category, the contravariant functor `X ↦ [X, A]` sends colimits to
limits. This file gives the cases of coproducts and pushouts with explicit projections: if `P` is
the coproduct of a family `Y i` with inclusions `c i`, then `[P, A]` is the product of the
`[Y i, A]`, and the projections are the precompositions with the `c i`; and a pushout square induces
a pullback square of internal homs, whose maps are the precompositions.

## Main definitions

* `CategoryTheory.Limits.IsColimit.isLimitFanPre`: the product above, as a limit fan.

## Main results

* `CategoryTheory.IsPushout.isPullback_pre_app`: the pullback square above.
* `CategoryTheory.MonoidalClosed.pre_app_comm`: a commutative square induces a commutative square of
  internal homs; this needs no braiding.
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

namespace CategoryTheory

open MonoidalClosed

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- A commutative square `f ≫ r = l ≫ g` of closed objects induces, by precomposition, a commutative
square of internal homs into any object `A`. -/
lemma MonoidalClosed.pre_app_comm {X₀ X₁ X₂ X : C} [Closed X₀] [Closed X₁] [Closed X₂] [Closed X]
    {f : X₀ ⟶ X₁} {l : X₀ ⟶ X₂} {r : X₁ ⟶ X} {g : X₂ ⟶ X} (h : f ≫ r = l ≫ g) (A : C) :
    (pre g).app A ≫ (pre l).app A = (pre r).app A ≫ (pre f).app A := by
  rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← pre_map, ← pre_map, h]

variable [BraidedCategory C] [MonoidalClosed C]

/-- **The internal hom takes pushouts to pullbacks.** A pushout square induces, by precomposition, a
pullback square of internal homs into any object `A`. -/
lemma IsPushout.isPullback_pre_app {X₀ X₁ X₂ X : C} {t : X₀ ⟶ X₁} {l : X₀ ⟶ X₂} {r : X₁ ⟶ X}
    {b : X₂ ⟶ X} (sq : IsPushout t l r b) (A : C) :
    IsPullback ((pre r).app A) ((pre b).app A) ((pre t).app A) ((pre l).app A) :=
  (sq.op.map (internalHom.flip.obj A)).flip

end CategoryTheory
