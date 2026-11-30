/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Representation.Strict

/-!
# Extracting a strict double category

A represented implicit double category whose two generator bicategories are strict yields
an ordinary strict double category. Its arrows are the generators, and its cells have four
singleton boundaries. Composition pastes path cells and replaces the composite boundaries
using the binary representation comparisons. Identities use the nullary comparisons.

Strictness includes the coherence maps, not just equality of the generator composites:
the equality of the derived associator with an equality isomorphism supplies associativity
of square pasting. The two induced edge categories are explicit arguments, so their instances
do not compete on the common object type.

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied Categorical
  Structures **34** (2026), article 26; Definition 3.12 and Proposition 3.13.
-/

public section

universe s u h v

namespace TauCeti.ImplicitDoubleCategory.Representation

open CategoryTheory StrictDoubleCategory DoubleCategoryStruct

variable {O : Type u} {H : Quiver.{h} O} {V : Quiver.{v} O}
  {D : ImplicitDoubleCategory.{s} O H V} (R : D.Representation)
  [Bicategory.Strict R.horizontal.GeneratorBicategory]
  [Bicategory.Strict R.vertical.GeneratorBicategory]

/-- Extract the ordinary double category of singleton-boundary squares. The exposed data
let the cell type compute as `D.Square`, while its laws are derived from path pasting and
the strictness of both induced bicategories. -/
@[expose]
def extract : StrictDoubleCategory.{s} O R.horizontal.edgeCategory R.vertical.edgeCategory :=
  let S : DoubleCategoryStruct.{s} O R.horizontal.edgeCategory R.vertical.edgeCategory :=
    { Cell := D.Square, hId := R.hId, vId := R.vId, hComp := R.hComp, vComp := R.vComp }
  { toDoubleCategoryStruct := S
    hId_hComp α := by
      apply (Cell.eq_cast_iff_heq (D := S) _ _ _ _ _ _).2
      exact (heq_of_eq (R.hId_hComp α)).trans (Cell.cast_heq _ _ _ _ _)
    hComp_hId α := by
      apply (Cell.eq_cast_iff_heq (D := S) _ _ _ _ _ _).2
      exact (heq_of_eq (R.hComp_hId α)).trans (Cell.cast_heq _ _ _ _ _)
    vId_vComp α := by
      apply (Cell.eq_cast_iff_heq (D := S) _ _ _ _ _ _).2
      exact (heq_of_eq (R.vId_vComp α)).trans (Cell.cast_heq _ _ _ _ _)
    vComp_vId α := by
      apply (Cell.eq_cast_iff_heq (D := S) _ _ _ _ _ _).2
      exact (heq_of_eq (R.vComp_vId α)).trans (Cell.cast_heq _ _ _ _ _)
    hComp_assoc α β γ := by
      apply (Cell.eq_cast_iff_heq (D := S) _ _ _ _ _ _).2
      exact (heq_of_eq (R.hComp_assoc α β γ)).trans (Cell.cast_heq _ _ _ _ _)
    vComp_assoc α β γ := by
      apply (Cell.eq_cast_iff_heq (D := S) _ _ _ _ _ _).2
      exact (heq_of_eq (R.vComp_assoc α β γ)).trans (Cell.cast_heq _ _ _ _ _)
    interchange := R.interchange
    hId_comp := R.hId_mul
    vId_comp := R.vId_mul
    hId_id := R.hId_unit }

/-- Transport of an extracted square is transport of its four singleton paths. -/
@[simp]
theorem extract_cast {a b c d : O} {p p' : @Quiver.Hom O H a b}
    {q q' : @Quiver.Hom O H c d} {l l' : @Quiver.Hom O V a c}
    {r r' : @Quiver.Hom O V b d} (hp : p = p') (hq : q = q') (hl : l = l') (hr : r = r')
    (α : R.extract.Cell p q l r) :
    Cell.cast (D := R.extract.toDoubleCategoryStruct) hp hq hl hr α =
      Cell.cast (D := D.toDoubleCategoryStruct) (congrArg (@Quiver.Hom.toPath O H _ _) hp)
        (congrArg (@Quiver.Hom.toPath O H _ _) hq)
        (congrArg (@Quiver.Hom.toPath O V _ _) hl)
        (congrArg (@Quiver.Hom.toPath O V _ _) hr) α := by
  subst hp hq hl hr
  rfl

/-- The horizontal identity in the extracted double category is the represented identity. -/
@[simp]
theorem extract_hId {a b : O} (l : @Quiver.Hom O V a b) : R.extract.hId l = R.hId l := (rfl)

/-- The vertical identity in the extracted double category is the represented identity. -/
@[simp]
theorem extract_vId {a b : O} (p : @Quiver.Hom O H a b) : R.extract.vId p = R.vId p := (rfl)

/-- Extraction uses horizontal path pasting followed by the two binary comparisons. -/
@[simp]
theorem extract_hComp {a b c d e f : O}
    {p : @Quiver.Hom O H a b} {q : @Quiver.Hom O H b c}
    {r : @Quiver.Hom O H d e} {t : @Quiver.Hom O H e f}
    {l : @Quiver.Hom O V a d} {m : @Quiver.Hom O V b e} {n : @Quiver.Hom O V c f}
    (α : D.Square p r l m) (β : D.Square q t m n) :
    R.extract.hComp α β = R.hComp α β := (rfl)

/-- Extraction uses vertical path pasting followed by the two binary comparisons. -/
@[simp]
theorem extract_vComp {a b c d e f : O}
    {p : @Quiver.Hom O H a b} {q : @Quiver.Hom O H c d} {r : @Quiver.Hom O H e f}
    {l : @Quiver.Hom O V a c} {m : @Quiver.Hom O V b d}
    {n : @Quiver.Hom O V c e} {t : @Quiver.Hom O V d f}
    (α : D.Square p q l m) (β : D.Square q r n t) :
    R.extract.vComp α β = R.vComp α β := (rfl)

end TauCeti.ImplicitDoubleCategory.Representation
