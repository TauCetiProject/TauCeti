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
          (hcomp (hcomp (cellId F.loose) (slideRestrictionEquiv H K β)) (cellId G.loose))
          (Restriction.compOfCompanionConjointIso FH F H GK G K p).inv) := by
  refine (slideRestrictionEquiv_eq_iff FH GK (vcomp α β rfl rfl) _).mpr ?_
  simp only [Globular.comp_def]
  -- Use `erw` to identify the restriction loose projections in the binding-cell endpoints
  -- with the stated loose composites.
  erw [PseudoDoubleCategory.globular_vcomp_vcomp,
    PseudoDoubleCategory.globular_vcomp_vcomp,
    Restriction.compOfCompanionConjointIso_inv_vcomp]
  -- Move the whiskered slide across the first restriction cell, then absorb both slides.
  erw [← PseudoDoubleCategory.vcomp_assoc
      (hcomp (hcomp (cellId F.loose) (slideRestrictionEquiv H K β)) (cellId G.loose))
      (Restriction.ofCompanionConjoint F ((H.loose ⊙ p) ⊙ K.loose) G).cell
      (Restriction.ofCompanionConjoint H p K).cell (f₁₂ := f) (g₁₂ := g),
    Restriction.hcomp_vcomp_ofCompanionConjoint_cell,
    PseudoDoubleCategory.vcomp_assoc (Restriction.ofCompanionConjoint F n G).cell
      (slideRestrictionEquiv H K β) (Restriction.ofCompanionConjoint H p K).cell
      (f₂₃ := h) (g₂₃ := k),
    slideRestrictionEquiv_vcomp_ofCompanionConjoint_cell,
    ← PseudoDoubleCategory.vcomp_assoc (slideRestrictionEquiv F G α)
      (Restriction.ofCompanionConjoint F n G).cell β (f₁₂ := f) (g₁₂ := g),
    slideRestrictionEquiv_vcomp_ofCompanionConjoint_cell]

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
          (hcomp (hcomp (cellId H.loose) (slideExtensionEquiv F G α)) (cellId K.loose))
          (slideExtensionEquiv H K β)) := by
  refine (slideExtensionEquiv_eq_iff FH GK (vcomp α β rfl rfl) _).mpr ?_
  simp only [Globular.comp_def]
  -- Use `erw` to identify the extension loose projections in the binding-cell endpoints
  -- with the stated loose composites.
  erw [← PseudoDoubleCategory.vcomp_vcomp_globular,
    ← PseudoDoubleCategory.vcomp_vcomp_globular,
    Extension.cell_vcomp_compOfConjointCompanionIso_hom]
  -- Move the whiskered slide across the second extension cell, then absorb both slides.
  erw [PseudoDoubleCategory.vcomp_assoc (Extension.ofConjointCompanion F m G).cell
      (Extension.ofConjointCompanion H ((F.loose ⊙ m) ⊙ G.loose) K).cell
      (hcomp (hcomp (cellId H.loose) (slideExtensionEquiv F G α)) (cellId K.loose))
      (f₂₃ := h) (g₂₃ := k),
    Extension.ofConjointCompanion_cell_vcomp_hcomp,
    ← PseudoDoubleCategory.vcomp_assoc (Extension.ofConjointCompanion F m G).cell
      (slideExtensionEquiv F G α) (Extension.ofConjointCompanion H n K).cell
      (f₁₂ := f) (g₁₂ := g),
    Extension.ofConjointCompanion_cell_vcomp_slideExtensionEquiv,
    PseudoDoubleCategory.vcomp_assoc α (Extension.ofConjointCompanion H n K).cell
      (slideExtensionEquiv H K β) (f₂₃ := h) (g₂₃ := k),
    Extension.ofConjointCompanion_cell_vcomp_slideExtensionEquiv]

end TauCeti
