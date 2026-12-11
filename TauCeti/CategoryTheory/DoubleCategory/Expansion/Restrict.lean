/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Expansion.Evaluation
public import TauCeti.CategoryTheory.DoubleCategory.Implicit.Restrict

/-!
# Wide-subquiver restrictions for expanded double categories

Restricting the expansion of a strict double category `D` to wide subquivers of
horizontal and vertical arrows retains all strict double-category laws and the evaluation
functor to `D`. The non-representable restrictions of the terminal expansion are developed
in `TauCeti.Examples.CategoryTheory.DoubleCategory.NonRepresentable`; their obstruction
follows from `ImplicitDoubleCategory.not_representable_of_isEmpty_horizontal_hom`.

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied Categorical
  Structures **34** (2026), article 26; Definition 3.12.
-/

public section

universe s u h v

namespace TauCeti.StrictDoubleCategory

open CategoryTheory DoubleCategoryStruct

section ExpandRestrict

variable {O : Type u} {H : Category.{h} O} {V : Category.{v} O}
  (D : StrictDoubleCategory.{s} O H V)
  (H₀ : @WideSubquiver O H.toQuiver) (V₀ : @WideSubquiver O V.toQuiver)

/-- Restrict the expansion of `D` to wide subquivers of horizontal and vertical edges. -/
abbrev expandRestrict :
    ImplicitDoubleCategory.{s} O
      (Quiver.wideSubquiver H.toQuiver H₀) (Quiver.wideSubquiver V.toQuiver V₀) :=
  D.expand.restrict H₀ V₀

/-- Evaluate a wide-subquiver restriction of `D.expand` back into `D`. Exposed so
boundary maps compute in dependent cell types. -/
@[expose]
def expandRestrictEval : StrictDoubleFunctor (D.expandRestrict H₀ V₀) D :=
  (D.expand.restrictProjection H₀ V₀).toStrictDoubleFunctor.comp D.expandEval

@[simp]
theorem expandRestrictEval_obj (a : O) :
    (D.expandRestrictEval H₀ V₀).obj a = a := (rfl)

@[simp]
theorem expandRestrictEval_hMap {a b : O}
    (p : Edge (pathCategory O (Quiver.wideSubquiver H.toQuiver H₀)) a b) :
    (D.expandRestrictEval H₀ V₀).hMap p =
      @composePath O H _ _
        (@Prefunctor.mapPath O (Quiver.wideSubquiver H.toQuiver H₀) O H.toQuiver
          (Quiver.wideSubquiverIncl H.toQuiver H₀) a b p) := (rfl)

@[simp]
theorem expandRestrictEval_vMap {a b : O}
    (p : Edge (pathCategory O (Quiver.wideSubquiver V.toQuiver V₀)) a b) :
    (D.expandRestrictEval H₀ V₀).vMap p =
      @composePath O V _ _
        (@Prefunctor.mapPath O (Quiver.wideSubquiver V.toQuiver V₀) O V.toQuiver
          (Quiver.wideSubquiverIncl V.toQuiver V₀) a b p) := (rfl)

@[simp]
theorem expandRestrictEval_map {a b c d : O}
    {p : Edge (pathCategory O (Quiver.wideSubquiver H.toQuiver H₀)) a b}
    {q : Edge (pathCategory O (Quiver.wideSubquiver H.toQuiver H₀)) c d}
    {l : Edge (pathCategory O (Quiver.wideSubquiver V.toQuiver V₀)) a c}
    {r : Edge (pathCategory O (Quiver.wideSubquiver V.toQuiver V₀)) b d}
    (α : (D.expandRestrict H₀ V₀).Cell p q l r) :
    (D.expandRestrictEval H₀ V₀).map α = α := (rfl)

end ExpandRestrict

end TauCeti.StrictDoubleCategory
