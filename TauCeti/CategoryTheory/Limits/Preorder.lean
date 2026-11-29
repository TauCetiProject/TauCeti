/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.InducedCategory
public import Mathlib.CategoryTheory.Limits.Preserves.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs

import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Pullbacks in meet-semilattices and meet-closed induced subcategories

In a `SemilatticeInf` (without requiring `OrderTop`), any cospan `f : x ⟶ z`, `g : y ⟶ z` has
the meet `x ⊓ y` as its pullback (`Preorder.isPullback_inf`). For a subset `B : Set α` closed
under binary meets, the same holds in the induced full subcategory
`InducedCategory α (Subtype.val : B → α)` (`Preorder.isPullback_inf_inducedCategory`,
`Preorder.hasPullbacks_inducedCategory`), and the inclusion functor
`inducedFunctor (Subtype.val : B → α)` preserves pullbacks
(`Preorder.preservesLimit_cospan_inducedFunctor`,
`Preorder.preservesLimitsOfShape_walkingCospan_inducedFunctor`).
-/

public section

universe u

open CategoryTheory Limits

namespace Preorder

section SemilatticeInf

variable {α : Type u} [SemilatticeInf α]

/-- In a meet-semilattice, `x ⊓ y` is the pullback of any cospan `f : x ⟶ z`, `g : y ⟶ z`. -/
theorem isPullback_inf {z x y : α} (f : x ⟶ z) (g : y ⟶ z) :
    IsPullback (homOfLE inf_le_left : x ⊓ y ⟶ x) (homOfLE inf_le_right : x ⊓ y ⟶ y) f g :=
  IsPullback.mk' (Subsingleton.elim _ _) (fun _ _ _ _ _ ↦ Subsingleton.elim _ _)
    fun _ a b _ ↦ ⟨homOfLE (le_inf a.le b.le), Subsingleton.elim _ _, Subsingleton.elim _ _⟩

variable {B : Set α} (hBinf : ∀ ⦃a b : α⦄, a ∈ B → b ∈ B → a ⊓ b ∈ B)

/-- In the induced full subcategory on a meet-closed subset `B` of a meet-semilattice `α`, any
cospan `f : A ⟶ Z`, `g : C ⟶ Z` has `⟨A.val ⊓ C.val, hBinf A.property C.property⟩` as its
pullback. -/
theorem isPullback_inf_inducedCategory
    {Z A C : InducedCategory α (Subtype.val : B → α)} (f : A ⟶ Z) (g : C ⟶ Z) :
    @IsPullback (InducedCategory α (Subtype.val : B → α)) _
      ⟨A.val ⊓ C.val, hBinf A.property C.property⟩ A C Z
      (InducedCategory.homMk (homOfLE inf_le_left))
      (InducedCategory.homMk (homOfLE inf_le_right))
      f g :=
  IsPullback.mk' (InducedCategory.hom_ext (Subsingleton.elim _ _))
    (fun _ _ _ _ _ ↦ InducedCategory.hom_ext (Subsingleton.elim _ _))
    fun _ a b _ ↦ ⟨InducedCategory.homMk (homOfLE (le_inf a.hom.le b.hom.le)),
      InducedCategory.hom_ext (Subsingleton.elim _ _),
      InducedCategory.hom_ext (Subsingleton.elim _ _)⟩

/-- The induced full subcategory on a meet-closed subset `B` of a meet-semilattice `α` has
pullbacks. -/
theorem hasPullbacks_inducedCategory {B : Set α}
    (hBinf : ∀ ⦃a b : α⦄, a ∈ B → b ∈ B → a ⊓ b ∈ B) :
    HasPullbacks (InducedCategory α (Subtype.val : B → α)) :=
  letI : ∀ {A C Z : InducedCategory α (Subtype.val : B → α)} {f : A ⟶ Z} {g : C ⟶ Z},
      HasLimit (cospan f g) :=
    fun {_ _ _ f g} ↦ (isPullback_inf_inducedCategory hBinf f g).hasPullback
  hasPullbacks_of_hasLimit_cospan (InducedCategory α (Subtype.val : B → α))

/-- The inclusion functor of a meet-closed subset `B` of a meet-semilattice `α` preserves the
pullback of any cospan `f : A ⟶ Z`, `g : C ⟶ Z`. -/
theorem preservesLimit_cospan_inducedFunctor {B : Set α}
    (hBinf : ∀ ⦃a b : α⦄, a ∈ B → b ∈ B → a ⊓ b ∈ B)
    {Z A C : InducedCategory α (Subtype.val : B → α)} (f : A ⟶ Z) (g : C ⟶ Z) :
    PreservesLimit (cospan f g) (inducedFunctor (Subtype.val : B → α)) :=
  ⟨fun hc ↦
    ⟨{ lift := fun s ↦ homOfLE ((le_inf (s.π.app .left).le (s.π.app .right).le).trans
         ((isPullback_inf_inducedCategory hBinf f g).isLimit.conePointUniqueUpToIso hc).hom.hom.le)
       fac := fun _ _ ↦ Subsingleton.elim _ _
       uniq := fun _ _ _ ↦ Subsingleton.elim _ _ }⟩⟩

/-- The inclusion functor of a meet-closed subset `B` of a meet-semilattice `α` preserves all
pullbacks (limits of shape `WalkingCospan`). -/
theorem preservesLimitsOfShape_walkingCospan_inducedFunctor {B : Set α}
    (hBinf : ∀ ⦃a b : α⦄, a ∈ B → b ∈ B → a ⊓ b ∈ B) :
    PreservesLimitsOfShape WalkingCospan (inducedFunctor (Subtype.val : B → α)) where
  preservesLimit {K} :=
    haveI := preservesLimit_cospan_inducedFunctor hBinf
      (K.map WalkingCospan.Hom.inl) (K.map WalkingCospan.Hom.inr)
    preservesLimit_of_iso_diagram (inducedFunctor (Subtype.val : B → α)) (diagramIsoCospan K).symm

end SemilatticeInf

end Preorder

end
