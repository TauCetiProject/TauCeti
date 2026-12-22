/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Sliding.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Restriction.LooseComp

/-!
# Loose pasting for restriction and extension sliding

Sliding the loose composite of two framed cells can be computed from their individual slides.
For restriction sliding, compose the slides loosely and then apply the comparison between the
composite of restrictions and the restriction of the composite. For extension sliding, first
apply the dual comparison and then compose the slides loosely.

The common middle frame is arbitrary. Only the displayed companions and conjoints are needed;
there is no global equipment assumption, and no invertibility of the comparisons is asserted.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of
  Categories **20** (2008), no. 18, 650–738, Proposition 5.5 and Appendix C.
-/

public section

universe u v w x

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct PseudoDoubleCategory
open scoped PseudoDoubleCategoryStruct

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]
variable {a b c a' b' c' : D} {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'}
variable {m : Loose a b} {m' : Loose b c} {n : Loose a' b'} {n' : Loose b' c'}

/-- Restriction sliding respects loose pasting through the canonical comparison for the
three specified restrictions. -/
theorem slideRestrictionEquiv_hcomp (F : Companion f) (G : Conjoint g)
    (G' : Companion g) (H : Conjoint h) (α : Cell m n f g) (β : Cell m' n' g h) :
    slideRestrictionEquiv F H (hcomp α β) =
      Globular.comp (hcomp (slideRestrictionEquiv F G α) (slideRestrictionEquiv G' H β))
        ((Restriction.ofCompanionConjoint F n G).looseCompComparison
          (Restriction.ofCompanionConjoint G' n' H)
          (Restriction.ofCompanionConjoint F (n ⊙ n') H)) := by
  simp only [slideRestrictionEquiv_apply]
  exact (Restriction.hcomp_lift _ _ _ α β).symm

/-- Extension sliding respects loose pasting through the canonical comparison for the
three specified extensions. -/
theorem slideExtensionEquiv_hcomp (F : Conjoint f) (G : Companion g)
    (G' : Conjoint g) (H : Companion h) (α : Cell m n f g) (β : Cell m' n' g h) :
    slideExtensionEquiv F H (hcomp α β) =
      Globular.comp
        ((Extension.ofConjointCompanion F m G).looseCompComparison
          (Extension.ofConjointCompanion G' m' H)
          (Extension.ofConjointCompanion F (m ⊙ m') H))
        (hcomp (slideExtensionEquiv F G α) (slideExtensionEquiv G' H β)) := by
  -- Use the factorization equations without unfolding the tight-opposite extension construction.
  exact (slideExtensionEquiv_apply F H (hcomp α β)).trans
    ((Extension.hcomp_desc (Extension.ofConjointCompanion F m G)
      (Extension.ofConjointCompanion G' m' H)
      (Extension.ofConjointCompanion F (m ⊙ m') H) α β).symm.trans
        (congrArg (Globular.comp _)
          (congrArg₂ (fun γ δ ↦ hcomp γ δ) (slideExtensionEquiv_apply F G α).symm
            (slideExtensionEquiv_apply G' H β).symm)))

end TauCeti
