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
  refine (slideRestrictionEquiv_eq_iff FH GK (vcomp α β rfl rfl) _).mpr ?_
  simp only [Globular.whiskerRight_def, Globular.whiskerLeft_def]
  -- Reduce restriction loose projections when exposing the comparison and its binding cells.
  erw [Globular.comp_vcomp, Globular.comp_vcomp]
  erw [Restriction.compOfCompanionConjointIso_inv_vcomp]
  calc
    _ = vcomp (slideRestrictionEquiv F G α)
        (vcomp
          (vcomp
            (hcomp (hcomp (cellId F.loose) (slideRestrictionEquiv H K β)) (cellId G.loose))
            (Restriction.ofCompanionConjoint F ((H.loose ⊙ p) ⊙ K.loose) G).cell
            (Category.id_comp f) (Category.id_comp g))
          (Restriction.ofCompanionConjoint H p K).cell rfl rfl)
        (Category.id_comp (f ≫ h)) (Category.id_comp (g ≫ k)) := by
      exact (congrArg (fun δ ↦ vcomp (slideRestrictionEquiv F G α) δ
        (Category.id_comp (f ≫ h)) (Category.id_comp (g ≫ k)))
        (PseudoDoubleCategory.globular_vcomp_vcomp _ _ _ rfl rfl)).symm
    _ = vcomp (slideRestrictionEquiv F G α)
        (vcomp
          (vcomp (Restriction.ofCompanionConjoint F n G).cell (slideRestrictionEquiv H K β)
            (Category.comp_id f) (Category.comp_id g))
          (Restriction.ofCompanionConjoint H p K).cell rfl rfl)
        (Category.id_comp (f ≫ h)) (Category.id_comp (g ≫ k)) := by
      exact congrArg (fun δ ↦ vcomp (slideRestrictionEquiv F G α)
        (vcomp δ (Restriction.ofCompanionConjoint H p K).cell rfl rfl)
        (Category.id_comp (f ≫ h)) (Category.id_comp (g ≫ k)))
        (Restriction.hcomp_vcomp_ofCompanionConjoint_cell F G (slideRestrictionEquiv H K β))
    _ = vcomp (slideRestrictionEquiv F G α)
        (vcomp (Restriction.ofCompanionConjoint F n G).cell β rfl rfl)
        (Category.id_comp (f ≫ h)) (Category.id_comp (g ≫ k)) := by
      apply congrArg (fun δ ↦ vcomp (slideRestrictionEquiv F G α) δ
        (Category.id_comp (f ≫ h)) (Category.id_comp (g ≫ k)))
      have hpaste := PseudoDoubleCategory.vcomp_globular_vcomp
        (Restriction.ofCompanionConjoint F n G).cell (slideRestrictionEquiv H K β)
        (Restriction.ofCompanionConjoint H p K).cell rfl rfl
      simp only [slideRestrictionEquiv_vcomp_ofCompanionConjoint_cell H K β] at hpaste
      exact hpaste
    _ = vcomp α β rfl rfl := by
      simpa only [slideRestrictionEquiv_vcomp_ofCompanionConjoint_cell F G α] using
        (PseudoDoubleCategory.globular_vcomp_vcomp (slideRestrictionEquiv F G α)
          (Restriction.ofCompanionConjoint F n G).cell β rfl rfl).symm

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
  refine (slideExtensionEquiv_eq_iff FH GK (vcomp α β rfl rfl) _).mpr ?_
  simp only [Globular.whiskerRight_def, Globular.whiskerLeft_def]
  -- Reduce extension loose projections when exposing the comparison and its binding cells.
  erw [Globular.vcomp_comp, Globular.vcomp_comp]
  erw [Extension.cell_vcomp_compOfConjointCompanionIso_hom]
  calc
    _ = vcomp
        (vcomp (Extension.ofConjointCompanion F m G).cell
          (vcomp (Extension.ofConjointCompanion H ((F.loose ⊙ m) ⊙ G.loose) K).cell
            (hcomp (hcomp (cellId H.loose) (slideExtensionEquiv F G α)) (cellId K.loose))
            (Category.comp_id h) (Category.comp_id k)) rfl rfl)
        (slideExtensionEquiv H K β) (Category.comp_id (f ≫ h)) (Category.comp_id (g ≫ k)) := by
      exact congrArg (fun δ ↦ vcomp δ (slideExtensionEquiv H K β)
        (Category.comp_id (f ≫ h)) (Category.comp_id (g ≫ k)))
        (PseudoDoubleCategory.vcomp_vcomp_globular _ _ _ rfl rfl)
    _ = vcomp
        (vcomp (Extension.ofConjointCompanion F m G).cell
          (vcomp (slideExtensionEquiv F G α) (Extension.ofConjointCompanion H n K).cell
            (Category.id_comp h) (Category.id_comp k)) rfl rfl)
        (slideExtensionEquiv H K β) (Category.comp_id (f ≫ h)) (Category.comp_id (g ≫ k)) := by
      exact congrArg (fun δ ↦ vcomp
        (vcomp (Extension.ofConjointCompanion F m G).cell δ rfl rfl)
        (slideExtensionEquiv H K β) (Category.comp_id (f ≫ h)) (Category.comp_id (g ≫ k)))
        (Extension.ofConjointCompanion_cell_vcomp_hcomp H K (slideExtensionEquiv F G α))
    _ = vcomp α β rfl rfl := by
      simp only [← PseudoDoubleCategory.vcomp_globular_vcomp
          (Extension.ofConjointCompanion F m G).cell (slideExtensionEquiv F G α)
          (Extension.ofConjointCompanion H n K).cell rfl rfl,
        PseudoDoubleCategory.vcomp_vcomp_globular α (Extension.ofConjointCompanion H n K).cell
          (slideExtensionEquiv H K β) rfl rfl,
        Extension.ofConjointCompanion_cell_vcomp_slideExtensionEquiv F G α,
        Extension.ofConjointCompanion_cell_vcomp_slideExtensionEquiv H K β]

end TauCeti
