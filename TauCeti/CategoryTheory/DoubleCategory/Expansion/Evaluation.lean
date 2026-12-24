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

/-- Evaluating a cell after changing its empty top boundary to the singleton identity
generator gives the original cell with boundary transport. -/
theorem expandEval_map_changeTop_unitIso {a c d : O}
    {q : Edge (pathCategory O H.toQuiver) c d}
    {l : Edge (pathCategory O V.toQuiver) a c}
    {r : Edge (pathCategory O V.toQuiver) a d}
    (α : D.expand.Cell (@Quiver.Path.nil O H.toQuiver a) q l r) :
    D.expandEval.map
      (D.expand.changeTop (D.expandRepresentation.horizontal.unitIso a) α) =
      Cell.cast (D := D.toDoubleCategoryStruct)
        (composePath_toPath (edgeId H a)).symm rfl rfl rfl α := by
  rw [expandEval_map]
  -- Rewriting the representation record would vary its dependent boundary indices.
  -- Fix the horizontal comparison first, then use its characterization.
  change D.expand.changeTop (D.expandHorizontalRepresentation.unitIso a) α = _
  rw [expandHorizontalRepresentation_unitIso]
  simp only [edgeId, Quiver.pathCategory_id]
  -- The comparison endpoints contain the semireducible chosen unit generator.
  erw [expand_changeTop]
  -- Empty paths evaluate to identities; the cast proofs are proof-irrelevant.
  rfl

/-- Evaluating the horizontal identity after changing its empty top boundary to the
singleton identity generator gives the original horizontal identity, with boundary transport. -/
theorem expandEval_map_changeTop_unitIso_hId {a b : O} (l : Edge V a b) :
    D.expandEval.map
      (D.expand.changeTop (D.expandRepresentation.horizontal.unitIso a)
        (D.expand.hId (@Quiver.Hom.toPath O V.toQuiver a b l))) =
      Cell.cast (D := D.toDoubleCategoryStruct)
        (composePath_toPath (edgeId H a)).symm rfl
        (composePath_toPath l).symm (composePath_toPath l).symm (D.hId l) := by
  rw [expandEval_map_changeTop_unitIso, expand_hId]
  rw [← D.toDoubleCategoryStruct.cast_hId (composePath_toPath l), Cell.cast_cast]
  -- Empty paths evaluate to identities; the remaining cast proofs are proof-irrelevant.
  rfl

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

/-- Right whiskering a canonical horizontal path comparison in an expansion yields the
canonical comparison on the concatenated paths. -/
private theorem hWhiskerRight_mapIso_expandHorizontalIso {a b c : O}
    {p₁ p₂ : Edge (pathCategory O H.toQuiver) a b}
    (q : Edge (pathCategory O H.toQuiver) b c)
    (hp : @composePath O H _ _ p₁ = @composePath O H _ _ p₂) :
    (D.expand.hWhiskerRight q).mapIso (D.expandHorizontalIso hp) =
      D.expandHorizontalIso
        (p := edgeComp (pathCategory O H.toQuiver) p₁ q)
        (q := edgeComp (pathCategory O H.toQuiver) p₂ q)
        (by simp [edgeComp, hp]) := by
  apply Iso.ext
  apply HorizontalGlobular.hom_ext
  rw [Functor.mapIso_hom]
  apply eq_of_heq
  have hcell :
      D.expandEval.map (D.expandHorizontalIso hp).hom.cell ≍
        (eqToHom (congrArg HorizontalGlobular.mk hp) :
          (⟨@composePath O H _ _ p₁⟩ : D.HorizontalGlobular a b) ⟶
            ⟨@composePath O H _ _ p₂⟩).cell := by
    rw [expandEval_map, expandHorizontalIso_hom_cell, HorizontalGlobular.eqToHom_cell]
    exact (Cell.cast_heq _ _ _ _ _).trans (Cell.cast_heq _ _ _ _ _).symm
  have hwh := D.expandEval.map_hWhiskerRight_cell_heq q (D.expandHorizontalIso hp).hom
    (eqToHom (congrArg HorizontalGlobular.mk hp)) rfl rfl rfl hcell
  rw [expandEval_map, eqToHom_map, HorizontalGlobular.eqToHom_cell] at hwh
  rw [expandHorizontalIso_hom_cell]
  exact hwh.trans ((Cell.cast_heq _ _ _ _ _).trans
    ((congr_arg_heq D.vId (@composePath_comp O H _ _ _ p₁ q).symm).trans
      (Cell.cast_heq _ _ _ _ _).symm))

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
    apply Iso.ext
    apply HorizontalGlobular.hom_ext
    rw [HorizontalRepresentation.repIso_nil, expandHorizontalRepresentation_unitIso,
      expandHorizontalIso_hom_cell, expandHorizontalIso_hom_cell]
    exact eq_of_heq ((Cell.cast_heq _ _ _ _ _).trans (Cell.cast_heq _ _ _ _ _).symm)
  | @cons b c p f ih =>
    cases p with
    | nil =>
      apply Iso.ext
      apply HorizontalGlobular.hom_ext
      rw [HorizontalRepresentation.repIso_cons_nil, Iso.refl_hom, HorizontalGlobular.id_cell,
        expandHorizontalIso_hom_cell, expand_vId]
      exact eq_of_heq (Cell.cast_heq _ _ _ _ _).symm
    | @cons d _ p g =>
      refine (HorizontalRepresentation.repIso_cons_cons _ p g f).trans ?_
      have hleft := (congrArg
          (D.expand.hWhiskerRight (@Quiver.Hom.toPath O H.toQuiver b c f)).mapIso ih).trans
        (D.hWhiskerRight_mapIso_expandHorizontalIso (@Quiver.Hom.toPath O H.toQuiver b c f) _)
      have hright := D.expandHorizontalRepresentation_mulIso
        (D.expandHorizontalRepresentation.rep (@Quiver.Path.cons O H.toQuiver a d b p g)) f
      exact (congrArg₂ Iso.trans hleft hright).trans (D.expandHorizontalIso_trans _ _)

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
