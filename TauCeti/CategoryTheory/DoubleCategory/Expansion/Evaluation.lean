/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Expansion.Representation
public import TauCeti.CategoryTheory.DoubleCategory.Globular.Functor

/-!
# Evaluation of expanded double categories

Composing each path boundary defines a strict double functor from the expansion of a strict
double category back to that category. Its cell map retains the original cell, and it
preserves both pastings with their evaluation transports. On horizontal globular categories
it is the fully faithful evaluation functor used to construct the representation comparisons.

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied Categorical
  Structures **34** (2026), article 26; Definition 3.12 and Proposition 3.13.
-/

public section

universe s u h v

namespace TauCeti.StrictDoubleCategory

open CategoryTheory DoubleCategoryStruct

variable {O : Type u} {H : Category.{h} O} {V : Category.{v} O}
  (D : StrictDoubleCategory.{s} O H V)

/-- Evaluate all four path boundaries, retaining the underlying original cell.
The body is exposed so that the evaluated boundaries compute in cell types. -/
@[expose]
def expandEval : StrictDoubleFunctor D.expand D where
  obj a := a
  hMap p := @composePath O H _ _ p
  hMap_id _ := rfl
  hMap_comp p q := @composePath_comp O H _ _ _ p q
  vMap p := @composePath O V _ _ p
  vMap_id _ := rfl
  vMap_comp p q := @composePath_comp O V _ _ _ p q
  map α := α
  map_hId _ := rfl
  map_vId _ := rfl
  map_hComp α β := D.expand_hComp α β
  map_vComp α β := D.expand_vComp α β

@[simp]
theorem expandEval_obj (a : O) : D.expandEval.obj a = a := (rfl)

@[simp]
theorem expandEval_hMap {a b : O} (p : Edge (pathCategory O H.toQuiver) a b) :
    D.expandEval.hMap p = @composePath O H _ _ p := (rfl)

@[simp]
theorem expandEval_vMap {a b : O} (p : Edge (pathCategory O V.toQuiver) a b) :
    D.expandEval.vMap p = @composePath O V _ _ p := (rfl)

@[simp]
theorem expandEval_map {a b c d : O} {p : Edge (pathCategory O H.toQuiver) a b}
    {q : Edge (pathCategory O H.toQuiver) c d} {l : Edge (pathCategory O V.toQuiver) a c}
    {r : Edge (pathCategory O V.toQuiver) b d} (α : D.expand.Cell p q l r) :
    D.expandEval.map α = α := (rfl)

/-- The globular action of evaluation agrees with the existing fully faithful evaluation. -/
@[simp]
theorem expandEval_horizontalGlobularFunctor (a b : O) :
    D.expandEval.horizontalGlobularFunctor a b = D.expandHorizontalEval a b := by
  rfl

/-- Changing an expanded top boundary by its canonical comparison evaluates to equality
transport in the original double category. -/
@[simp]
theorem expand_changeTop {a b c d : O}
    {p p' : Edge (pathCategory O H.toQuiver) a b}
    {q : Edge (pathCategory O H.toQuiver) c d}
    {l : Edge (pathCategory O V.toQuiver) a c}
    {r : Edge (pathCategory O V.toQuiver) b d}
    (hp : @composePath O H _ _ p = @composePath O H _ _ p')
    (α : D.expand.Cell p q l r) :
    D.expand.changeTop (D.expandHorizontalIso hp) α =
      Cell.cast (D := D.toDoubleCategoryStruct) hp rfl rfl rfl α := by
  calc
    _ = D.changeTop ((D.expandHorizontalEval a b).mapIso (D.expandHorizontalIso hp)) α :=
      D.expandEval.map_changeTop _ _
    _ = _ := by
      rw [expandHorizontalEval_mapIso]
      exact D.changeTop_eqToIso _ α

/-- Changing an expanded bottom boundary by its canonical comparison evaluates to equality
transport in the original double category. -/
@[simp]
theorem expand_changeBottom {a b c d : O}
    {p : Edge (pathCategory O H.toQuiver) a b}
    {q q' : Edge (pathCategory O H.toQuiver) c d}
    {l : Edge (pathCategory O V.toQuiver) a c}
    {r : Edge (pathCategory O V.toQuiver) b d}
    (hq : @composePath O H _ _ q = @composePath O H _ _ q')
    (α : D.expand.Cell p q l r) :
    D.expand.changeBottom (D.expandHorizontalIso hq) α =
      Cell.cast (D := D.toDoubleCategoryStruct) rfl hq rfl rfl α := by
  calc
    _ = D.changeBottom ((D.expandHorizontalEval c d).mapIso (D.expandHorizontalIso hq)) α :=
      D.expandEval.map_changeBottom _ _
    _ = _ := by
      rw [expandHorizontalEval_mapIso]
      exact D.changeBottom_eqToIso _ α

/-- Changing an expanded left boundary by its canonical comparison evaluates to equality
transport in the original double category. -/
@[simp]
theorem expand_changeLeft {a b c d : O}
    {p : Edge (pathCategory O H.toQuiver) a b}
    {q : Edge (pathCategory O H.toQuiver) c d}
    {l l' : Edge (pathCategory O V.toQuiver) a c}
    {r : Edge (pathCategory O V.toQuiver) b d}
    (hl : @composePath O V _ _ l = @composePath O V _ _ l')
    (α : D.expand.Cell p q l r) :
    D.expand.changeLeft (D.transpose.expandHorizontalIso hl) α =
      Cell.cast (D := D.toDoubleCategoryStruct) rfl rfl hl rfl α :=
  (D.expand.changeLeft_eq_transpose_changeTop _ _).trans
    ((D.transpose.expand_changeTop hl α).trans
      (DoubleCategoryStruct.transpose_cast D.toDoubleCategoryStruct hl rfl rfl rfl α))

/-- Changing an expanded right boundary by its canonical comparison evaluates to equality
transport in the original double category. -/
@[simp]
theorem expand_changeRight {a b c d : O}
    {p : Edge (pathCategory O H.toQuiver) a b}
    {q : Edge (pathCategory O H.toQuiver) c d}
    {l : Edge (pathCategory O V.toQuiver) a c}
    {r r' : Edge (pathCategory O V.toQuiver) b d}
    (hr : @composePath O V _ _ r = @composePath O V _ _ r')
    (α : D.expand.Cell p q l r) :
    D.expand.changeRight (D.transpose.expandHorizontalIso hr) α =
      Cell.cast (D := D.toDoubleCategoryStruct) rfl rfl rfl hr α :=
  (D.expand.changeRight_eq_transpose_changeBottom _ _).trans
    ((D.transpose.expand_changeBottom hr α).trans
      (DoubleCategoryStruct.transpose_cast D.toDoubleCategoryStruct rfl hr rfl rfl α))

/-- Every recursive horizontal representation comparison in an expansion is the canonical
comparison between the path and its evaluated singleton. -/
theorem expandHorizontalRepresentation_repIso {a b : O}
    (p : Edge (pathCategory O H.toQuiver) a b) :
    D.expandHorizontalRepresentation.repIso p =
      D.expandHorizontalIso
        (p := p)
        (q := @Quiver.Hom.toPath O H.toQuiver a b
          (D.expandHorizontalRepresentation.rep p))
        (by simp) := by
  induction p with
  | nil =>
    rw [HorizontalRepresentation.repIso_nil, expandHorizontalRepresentation_unitIso]
    rfl
  | @cons b c p f ih =>
    cases p with
    | nil =>
      rw [HorizontalRepresentation.repIso_cons_nil]
      apply (D.expandHorizontalEval a c).mapIso_injective
      apply Iso.ext
      apply HorizontalGlobular.hom_ext
      -- Unfold `HorizontalGlobular` identity cells behind `mapIso_refl`.
      erw [Functor.mapIso_refl, Iso.refl_hom, HorizontalGlobular.id_cell,
        Functor.mapIso_hom, expandHorizontalEval_map_cell, expandHorizontalIso_hom_cell]
      exact (DoubleCategoryStruct.cast_vId (D := D.toDoubleCategoryStruct) _).symm
    | @cons d _ p g =>
      rw [HorizontalRepresentation.repIso_cons_cons]
      apply (D.expandHorizontalEval a c).mapIso_injective
      apply Iso.ext
      apply HorizontalGlobular.hom_ext
      dsimp only [Functor.mapIso, Iso.trans, expandHorizontalEval]
      -- Unfold `HorizontalGlobular` composition and expanded operations to evaluate cells.
      erw [HorizontalGlobular.comp_cell, D.expand_cast,
        StrictDoubleCategory.hWhiskerRight_map_cell,
        ih, expandHorizontalRepresentation_mulIso, D.expand_vComp, D.expand_hComp,
        D.expand_vId, expandHorizontalIso_hom_cell, expandHorizontalIso_hom_cell,
        expandHorizontalIso_hom_cell]
      simp only [DoubleCategoryStruct.Cell.cast_cast]
      apply eq_of_heq
      refine (DoubleCategoryStruct.Cell.cast_heq _ _ _ _ (D.vComp _ _)).trans ?_
      refine (DoubleCategoryStruct.vComp_heq (by simp) (by simp) (by simp) (by simp) rfl rfl
        (by simp)
        ((DoubleCategoryStruct.Cell.cast_heq _ _ _ _ (D.hComp _ _)).trans
          (DoubleCategoryStruct.hComp_heq rfl rfl (by simp) rfl (by simp) rfl rfl
            (DoubleCategoryStruct.Cell.cast_heq _ _ _ _ (D.vId _)) HEq.rfl))
        ((DoubleCategoryStruct.Cell.cast_heq _ _ _ _ (D.vId _)).trans
          (congr_arg_heq D.vId (by simp)))).trans ?_
      exact (heq_of_eq (D.vComp_vId _)).trans
        ((DoubleCategoryStruct.Cell.cast_heq _ _ _ _ _).trans
          ((heq_of_eq (D.vId_comp _ _).symm).trans
            ((congr_arg_heq D.vId (by simp)).trans
              (DoubleCategoryStruct.Cell.cast_heq _ _ _ _ (D.vId _)).symm)))

/-- Recursive vertical path representation in an expansion is path evaluation in the
original vertical category. -/
@[simp]
theorem expandRepresentation_vertical_rep {a b : O}
    (l : Edge (pathCategory O V.toQuiver) a b) :
    D.expandRepresentation.vertical.rep l = @composePath O V _ _ l := by
  have transport {D₂ : StrictDoubleCategory.{s} O (pathCategory O V.toQuiver)
      (pathCategory O H.toQuiver)} (e : D.transpose.expand = D₂)
      (R : D.transpose.expand.HorizontalRepresentation) :
      (e ▸ R).rep l = R.rep l := by
    cases e
    rfl
  rw [expandRepresentation_vertical, transport D.expand_transpose]
  exact D.transpose.expandHorizontalRepresentation_rep l

/-- Every recursive vertical representation comparison in an expansion is the canonical
comparison in the transposed expansion between the path and its evaluated singleton. -/
theorem expandRepresentation_vertical_repIso {a b : O}
    (l : Edge (pathCategory O V.toQuiver) a b) :
    D.expandRepresentation.vertical.repIso l =
      D.transpose.expandHorizontalIso
        (p := l)
        (q := @Quiver.Hom.toPath O V.toQuiver a b
          (D.expandRepresentation.vertical.rep l))
        (by simp) := by
  have transport {D₂ : StrictDoubleCategory.{s} O (pathCategory O V.toQuiver)
      (pathCategory O H.toQuiver)} (e : D.transpose.expand = D₂)
      (R : D.transpose.expand.HorizontalRepresentation)
      (R₂ : D₂.HorizontalRepresentation) (hR₂ : R₂ = e ▸ R)
      (hp : @composePath O V _ _ l = @composePath O V _ _
        (@Quiver.Hom.toPath O V.toQuiver a b (R₂.rep l)))
      (hp' : @composePath O V _ _ l = @composePath O V _ _
        (@Quiver.Hom.toPath O V.toQuiver a b (R.rep l)))
      (hR : R.repIso l = D.transpose.expandHorizontalIso hp') :
      R₂.repIso l ≍ D.transpose.expandHorizontalIso hp := by
    subst hR₂
    cases e
    exact heq_of_eq hR
  apply eq_of_heq
  exact transport D.expand_transpose D.transpose.expandHorizontalRepresentation
    D.expandRepresentation.vertical D.expandRepresentation_vertical _ (by simp)
    (D.transpose.expandHorizontalRepresentation_repIso l)

end TauCeti.StrictDoubleCategory
