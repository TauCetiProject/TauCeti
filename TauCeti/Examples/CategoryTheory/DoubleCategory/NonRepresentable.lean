/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Expansion.Restrict
public import TauCeti.CategoryTheory.DoubleCategory.Terminal

/-!
# Non-representable path double categories and distinct nullary boundaries

A strict double category whose edge categories are free paths need not be representable.
This file develops two presentations of one non-representable example and contrasts them
with represented expansions:

* `emptyQuiverDoubleCategory`: the one-object implicit double category with empty
  horizontal and vertical generating quivers. Its empty paths exist and carry cells, while
  no singleton generating arrow exists, so neither direction is representable.
* `terminalNonIdIsoEmptyQuiver`: a strict double isomorphism identifying the
  nonidentity-arrow restriction of the expanded terminal strict double category with
  `emptyQuiverDoubleCategory`.
* In `terminal.expand`, the empty path `[]` and the singleton identity path `[𝟙]`
  remain distinct.

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied Categorical
  Structures **34** (2026), article 26; Definitions 3.1–3.3 and 3.12, Remark 3.5.
-/

public section

universe u

namespace TauCeti.StrictDoubleCategory

open CategoryTheory DoubleCategoryStruct

namespace terminal

/-- The expansion of the terminal strict double category restricted to nonidentity generating
arrows in both directions. -/
abbrev expandRestrictNonId :
    ImplicitDoubleCategory.{0} (Discrete PUnit.{u + 1})
      (Quiver.wideSubquiver _
        (Category.nonIdSubquiver (inferInstance : Category.{u} (Discrete PUnit.{u + 1}))))
      (Quiver.wideSubquiver _
        (Category.nonIdSubquiver (inferInstance : Category.{u} (Discrete PUnit.{u + 1})))) :=
  terminal.{u}.expandRestrict (Category.nonIdSubquiver _) (Category.nonIdSubquiver _)

instance expandRestrictNonId_isEmpty_hom (a b : Discrete PUnit.{u + 1}) :
    IsEmpty (@Quiver.Hom (Discrete PUnit.{u + 1})
      (Quiver.wideSubquiver _
        (Category.nonIdSubquiver (inferInstance : Category.{u} (Discrete PUnit.{u + 1}))))
      a b) :=
  Category.isEmpty_wideSubquiver_nonIdSubquiver _ a b

/-- Every boundary in the nonidentity-restricted terminal expansion carries a unique cell. -/
noncomputable instance expandRestrictNonId_uniqueCell
    {a b c d : Discrete PUnit.{u + 1}}
    (p : Edge (pathCategory (Discrete PUnit.{u + 1}) _) a b)
    (q : Edge (pathCategory (Discrete PUnit.{u + 1}) _) c d)
    (l : Edge (pathCategory (Discrete PUnit.{u + 1}) _) a c)
    (r : Edge (pathCategory (Discrete PUnit.{u + 1}) _) b d) :
    Unique (expandRestrictNonId.{u}.Cell p q l r) := by
  apply ImplicitDoubleCategory.comapGeneratorsUniqueCell (_uniqueCell := ?_)
  intro a b c d p q l r
  exact inferInstanceAs (Unique (terminal.{u}.Cell _ _ _ _))

end terminal

end TauCeti.StrictDoubleCategory

namespace TauCeti.Examples.NonRepresentable

open CategoryTheory StrictDoubleCategory DoubleCategoryStruct

section EmptyQuivers

/-- The one-object implicit double category with empty horizontal and vertical generating
quivers, obtained by pulling back `terminal.expand` along the empty prefunctor on generators.
Exposed so its path-indexed cell types compute directly as terminal cells. -/
@[expose]
noncomputable def emptyQuiverDoubleCategory :
    ImplicitDoubleCategory.{0} PUnit.{u + 1}
      (Quiver.emptyQuiver PUnit.{u + 1}) (Quiver.emptyQuiver PUnit.{u + 1}) :=
  terminal.{u}.expand.comapGenerators (fun _ ↦ Discrete.mk PUnit.unit)
    (fun {_ _} f ↦ PEmpty.elim f) (fun {_ _} f ↦ PEmpty.elim f)

/-- The empty path used in both directions of `emptyQuiverDoubleCategory`. -/
def emptyPath :
    Edge (pathCategory PUnit.{u + 1} (Quiver.emptyQuiver PUnit.{u + 1}))
      PUnit.unit PUnit.unit :=
  @Quiver.Path.nil PUnit.{u + 1} (Quiver.emptyQuiver PUnit.{u + 1}) PUnit.unit

/-- Every boundary in `emptyQuiverDoubleCategory` carries a unique cell. -/
noncomputable instance emptyQuiverUniqueCell {a b c d : PUnit.{u + 1}}
    (p : @Quiver.Path PUnit.{u + 1} (Quiver.emptyQuiver PUnit.{u + 1}) a b)
    (q : @Quiver.Path PUnit.{u + 1} (Quiver.emptyQuiver PUnit.{u + 1}) c d)
    (l : @Quiver.Path PUnit.{u + 1} (Quiver.emptyQuiver PUnit.{u + 1}) a c)
    (r : @Quiver.Path PUnit.{u + 1} (Quiver.emptyQuiver PUnit.{u + 1}) b d) :
    Unique (emptyQuiverDoubleCategory.{u}.Cell p q l r) := by
  apply ImplicitDoubleCategory.comapGeneratorsUniqueCell (_uniqueCell := ?_)
  intro a b c d p q l r
  exact inferInstanceAs (Unique (terminal.{u}.Cell _ _ _ _))

/-- The two identity cells on the empty paths agree in `emptyQuiverDoubleCategory`. -/
theorem emptyQuiver_hId_eq_vId :
    emptyQuiverDoubleCategory.{u}.hId emptyPath =
      emptyQuiverDoubleCategory.{u}.vId emptyPath :=
  emptyQuiverDoubleCategory.{u}.hId_id PUnit.unit

/-- `emptyQuiverDoubleCategory` is not horizontally representable: `emptyPath` exists
while no horizontal generating arrow exists. -/
theorem emptyQuiver_not_horizontallyRepresentable :
    ¬ emptyQuiverDoubleCategory.{u}.HorizontallyRepresentable :=
  emptyQuiverDoubleCategory.{u}.not_horizontallyRepresentable_of_isEmpty_hom emptyPath

/-- `emptyQuiverDoubleCategory` is not vertically representable. -/
theorem emptyQuiver_not_verticallyRepresentable :
    ¬ emptyQuiverDoubleCategory.{u}.transpose.HorizontallyRepresentable :=
  emptyQuiverDoubleCategory.{u}.transpose.not_horizontallyRepresentable_of_isEmpty_hom emptyPath

/-- `emptyQuiverDoubleCategory` is not representable. -/
theorem emptyQuiver_not_representable :
    ¬ emptyQuiverDoubleCategory.{u}.Representable :=
  emptyQuiverDoubleCategory.{u}.not_representable_of_isEmpty_horizontal_hom emptyPath

/-- `emptyQuiverDoubleCategory` admits no `HorizontalRepresentation`. -/
theorem emptyQuiver_isEmpty_horizontalRepresentation :
    IsEmpty emptyQuiverDoubleCategory.{u}.HorizontalRepresentation :=
  emptyQuiverDoubleCategory.{u}.isEmpty_horizontalRepresentation_of_isEmpty_hom emptyPath

/-- `emptyQuiverDoubleCategory` admits no `Representation`. -/
theorem emptyQuiver_isEmpty_representation :
    IsEmpty emptyQuiverDoubleCategory.{u}.Representation :=
  emptyQuiverDoubleCategory.{u}.isEmpty_representation_of_isEmpty_horizontal_hom emptyPath

/-- Restricting the terminal expansion to nonidentity generators is strictly double
isomorphic to the one-object implicit double category with empty generating quivers. -/
noncomputable def terminalNonIdIsoEmptyQuiver :
    StrictDoubleIso terminal.expandRestrictNonId.{u} emptyQuiverDoubleCategory.{u} where
  hom := (ImplicitDoubleFunctor.ofUniqueCells (fun _ ↦ PUnit.unit)
    (fun f ↦ isEmptyElim f) (fun f ↦ isEmptyElim f)).toStrictDoubleFunctor
  inv := (ImplicitDoubleFunctor.ofUniqueCells (fun _ ↦ Discrete.mk PUnit.unit)
    (fun f ↦ isEmptyElim f) (fun f ↦ isEmptyElim f)).toStrictDoubleFunctor
  hom_inv_id := by
    have := Quiver.subsingleton_path_of_isEmpty _ terminal.expandRestrictNonId_isEmpty_hom
    exact StrictDoubleFunctor.ext_of_subsingleton _ _
  inv_hom_id := by
    have : ∀ a b : PUnit.{u + 1},
        Subsingleton
          (Edge (pathCategory PUnit.{u + 1} (Quiver.emptyQuiver PUnit.{u + 1})) a b) :=
      Quiver.subsingleton_path_of_isEmpty _ (Quiver.isEmptyHom_emptyQuiver _)
    exact StrictDoubleFunctor.ext_of_subsingleton _ _

end EmptyQuivers

section TerminalContrast

/-- Restricting the terminal expansion to nonidentity arrows is not representable. -/
theorem terminal_expandRestrictNonId_not_representable :
    ¬ terminal.expandRestrictNonId.{u}.Representable :=
  terminal.expandRestrictNonId.{u}.not_representable_of_isEmpty_horizontal_hom
    (@Quiver.Path.nil (Discrete PUnit.{u + 1})
      (Quiver.wideSubquiver _
        (Category.nonIdSubquiver (inferInstance : Category.{u} (Discrete PUnit.{u + 1}))))
      (Discrete.mk PUnit.unit))

/-- The nonidentity-restricted terminal expansion admits no representation. -/
theorem terminal_expandRestrictNonId_isEmpty_representation :
    IsEmpty terminal.expandRestrictNonId.{u}.Representation :=
  terminal.expandRestrictNonId.{u}.isEmpty_representation_of_isEmpty_horizontal_hom
    (@Quiver.Path.nil (Discrete PUnit.{u + 1})
      (Quiver.wideSubquiver _
        (Category.nonIdSubquiver (inferInstance : Category.{u} (Discrete PUnit.{u + 1}))))
      (Discrete.mk PUnit.unit))

/-- Even in `terminal.expand`, the empty path and the singleton identity path are distinct. -/
theorem terminal_expand_hNil_ne_unit_toPath :
    @Quiver.Path.nil (Discrete PUnit.{u + 1}) _ (Discrete.mk PUnit.unit) ≠
      @Quiver.Hom.toPath (Discrete PUnit.{u + 1}) _ (Discrete.mk PUnit.unit)
        (Discrete.mk PUnit.unit)
        (terminal.{u}.expandRepresentation.horizontal.unit (Discrete.mk PUnit.unit)) :=
  Quiver.Path.nil_ne_cons _ _

end TerminalContrast

end TauCeti.Examples.NonRepresentable
