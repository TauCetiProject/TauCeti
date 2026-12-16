/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Sliding.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Calculus.Comp

/-!
# Tight pasting for restriction and extension sliding

Sliding a tight composite can be computed by sliding its two cells separately. For restriction
sliding, first slide the upper cell, whisker the slide of the lower cell, and compare the
iterated restriction with the restriction along the composite frames. For extension sliding,
use the dual order. The comparison isomorphisms explicitly incorporate the chosen companions
and conjoints of the composite frames, so no compatibility of the choices is required.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738, Proposition 5.5 and Appendix C.
-/

public section

universe u v w x

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct PseudoDoubleCategory
open scoped PseudoDoubleCategoryStruct

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

/-- Restriction sliding takes tight pasting to composition with a whiskered slide, followed by
comparison from the iterated restriction to the restriction along the composite frames. -/
theorem slideRestrictionEquiv_vcomp {a b c d e e' : D}
    {m : Loose a b} {n : Loose c d} {p : Loose e e'}
    {f : a ⟶ c} {g : b ⟶ d} {h : c ⟶ e} {k : d ⟶ e'}
    (F : Companion f) (H : Companion h) (FH : Companion (f ≫ h))
    (G : Conjoint g) (K : Conjoint k) (GK : Conjoint (g ≫ k))
    (α : Cell m n f g) (β : Cell n p h k) :
    slideRestrictionEquiv FH GK (vcomp α β rfl rfl) =
      Globular.comp (slideRestrictionEquiv F G α)
        (Globular.comp
          (Globular.whiskerRight (Globular.whiskerLeft F.loose (slideRestrictionEquiv H K β))
            G.loose)
          (Restriction.compOfCompanionConjointIso FH F H GK G K p).inv) := by
  rw [← Globular.comp_assoc, ← slideRestrictionEquiv_vcomp_right]
  refine (slideRestrictionEquiv_eq_iff FH GK (vcomp α β rfl rfl) _).mpr ?_
  -- Reduce restriction loose projections when exposing the comparison and its binding cells.
  erw [Globular.comp_vcomp, Restriction.compOfCompanionConjointIso_inv_vcomp]
  calc
    _ = vcomp (vcomp α (slideRestrictionEquiv H K β)
          (Category.comp_id f) (Category.comp_id g))
        (Restriction.ofCompanionConjoint H p K).cell rfl rfl := by
      erw [← PseudoDoubleCategory.globular_vcomp_vcomp,
        slideRestrictionEquiv_vcomp_ofCompanionConjoint_cell]
    _ = vcomp α β rfl rfl := by
      simpa only [slideRestrictionEquiv_vcomp_ofCompanionConjoint_cell] using
        (PseudoDoubleCategory.vcomp_globular_vcomp α (slideRestrictionEquiv H K β)
          (Restriction.ofCompanionConjoint H p K).cell rfl rfl)

/-- Extension sliding takes tight pasting to comparison with the iterated extension, followed
by a whiskered slide of the upper cell and the slide of the lower cell. -/
theorem slideExtensionEquiv_vcomp {a b c d e e' : D}
    {m : Loose a b} {n : Loose c d} {p : Loose e e'}
    {f : a ⟶ c} {g : b ⟶ d} {h : c ⟶ e} {k : d ⟶ e'}
    (F : Conjoint f) (H : Conjoint h) (FH : Conjoint (f ≫ h))
    (G : Companion g) (K : Companion k) (GK : Companion (g ≫ k))
    (α : Cell m n f g) (β : Cell n p h k) :
    slideExtensionEquiv FH GK (vcomp α β rfl rfl) =
      Globular.comp (Extension.compOfConjointCompanionIso FH H F GK K G m).hom
        (Globular.comp
          (Globular.whiskerRight (Globular.whiskerLeft H.loose (slideExtensionEquiv F G α))
            K.loose)
          (slideExtensionEquiv H K β)) := by
  have hpaste := congrArg TightOp.Cell.unop
    (slideRestrictionEquiv_vcomp
      ((Companion.tightOpEquivConjoint h).symm H)
      ((Companion.tightOpEquivConjoint f).symm F)
      ((Companion.tightOpEquivConjoint (f ≫ h)).symm FH)
      ((Conjoint.tightOpEquivCompanion k).symm K)
      ((Conjoint.tightOpEquivCompanion g).symm G)
      ((Conjoint.tightOpEquivCompanion (g ≫ k)).symm GK)
      (TightOp.opCell β) (TightOp.opCell α))
  rw [← TightOp.opCell_vcomp α β rfl rfl] at hpaste
  simp only [TightOp.unop_globular_comp, TightOp.unop_globular_whiskerLeft,
    TightOp.unop_globular_whiskerRight,
    ← Extension.compOfConjointCompanionIso_hom_eq_unop,
    TightOp.opCell_unop (TightOp.Cell.op (vcomp α β rfl rfl)),
    TightOp.opCell_unop (TightOp.Cell.op α),
    TightOp.opCell_unop (TightOp.Cell.op β)] at hpaste
  rw [slideExtensionEquiv_eq_unop_slideRestrictionEquiv FH GK,
    slideExtensionEquiv_eq_unop_slideRestrictionEquiv F G,
    slideExtensionEquiv_eq_unop_slideRestrictionEquiv H K]
  exact hpaste.trans (Globular.comp_assoc _ _ _)

end TauCeti
