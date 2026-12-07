/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Expansion.Restrict
public import TauCeti.Examples.CategoryTheory.DoubleCategory.Quintet.Comparison

/-!
# Non-representable path double categories and distinct nullary boundaries

A strict double category whose edge categories are free paths need not be representable.
This file develops the two canonical obstructions and contrasts them with represented
expansions:

* `emptyQuiverDoubleCategory`: the one-object implicit double category with empty
  horizontal and vertical generating quivers. Its empty paths exist and carry cells, while
  no singleton generating arrow exists, so neither direction is representable.
* `terminalNonIdIsoEmptyQuiver`: a strict double isomorphism identifying the
  nonidentity-arrow restriction of the expanded terminal strict double category with
  `emptyQuiverDoubleCategory`.
* Distinct nullary and binary boundaries in represented expansions: in both
  `terminal.expand` and the nontrivial `(quintet Cat).expand`, the empty path `[]` and
  the singleton identity path `[𝟙]` remain unequal while connected by the invertible
  nullary comparison, and changing boundaries on cells with nonidentity `squaring` sides
  evaluates to boundary casts in `quintet Cat` while cancelling in both directions.

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied Categorical
  Structures **34** (2026), article 26; Definitions 3.1–3.3 and 3.12, Remark 3.5.
-/

public section

universe u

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

/-- The unique horizontal path in `emptyQuiverDoubleCategory` is the empty path. -/
def emptyHPath :
    Edge (pathCategory PUnit.{u + 1} (Quiver.emptyQuiver PUnit.{u + 1}))
      PUnit.unit PUnit.unit :=
  @Quiver.Path.nil PUnit.{u + 1} (Quiver.emptyQuiver PUnit.{u + 1}) PUnit.unit

/-- The unique vertical path in `emptyQuiverDoubleCategory` is the empty path. -/
def emptyVPath :
    Edge (pathCategory PUnit.{u + 1} (Quiver.emptyQuiver PUnit.{u + 1}))
      PUnit.unit PUnit.unit :=
  @Quiver.Path.nil PUnit.{u + 1} (Quiver.emptyQuiver PUnit.{u + 1}) PUnit.unit

instance (a b : PUnit.{u + 1}) :
    IsEmpty (@Quiver.Hom PUnit.{u + 1} (Quiver.emptyQuiver PUnit.{u + 1}) a b) :=
  inferInstanceAs (IsEmpty PEmpty)

/-- Every boundary in `emptyQuiverDoubleCategory` carries a unique cell. -/
noncomputable instance emptyQuiverUniqueCell {a b c d : PUnit.{u + 1}}
    (p : @Quiver.Path PUnit.{u + 1} (Quiver.emptyQuiver PUnit.{u + 1}) a b)
    (q : @Quiver.Path PUnit.{u + 1} (Quiver.emptyQuiver PUnit.{u + 1}) c d)
    (l : @Quiver.Path PUnit.{u + 1} (Quiver.emptyQuiver PUnit.{u + 1}) a c)
    (r : @Quiver.Path PUnit.{u + 1} (Quiver.emptyQuiver PUnit.{u + 1}) b d) :
    Unique (emptyQuiverDoubleCategory.{u}.Cell p q l r) :=
  inferInstanceAs (Unique (terminal.{u}.Cell _ _ _ _))

/-- The two identity cells on the empty paths agree in `emptyQuiverDoubleCategory`. -/
theorem emptyQuiver_hId_eq_vId :
    emptyQuiverDoubleCategory.{u}.hId emptyVPath =
      emptyQuiverDoubleCategory.{u}.vId emptyHPath :=
  emptyQuiverDoubleCategory.{u}.hId_id PUnit.unit

/-- `emptyQuiverDoubleCategory` is not horizontally representable: `emptyHPath` exists
while no horizontal generating arrow exists. -/
theorem emptyQuiver_not_horizontallyRepresentable :
    ¬ emptyQuiverDoubleCategory.{u}.HorizontallyRepresentable :=
  emptyQuiverDoubleCategory.{u}.not_horizontallyRepresentable_of_isEmpty_hom emptyHPath

/-- `emptyQuiverDoubleCategory` is not vertically representable. -/
theorem emptyQuiver_not_verticallyRepresentable :
    ¬ emptyQuiverDoubleCategory.{u}.transpose.HorizontallyRepresentable :=
  emptyQuiverDoubleCategory.{u}.transpose.not_horizontallyRepresentable_of_isEmpty_hom emptyVPath

/-- `emptyQuiverDoubleCategory` is not representable. -/
theorem emptyQuiver_not_representable :
    ¬ emptyQuiverDoubleCategory.{u}.Representable :=
  emptyQuiverDoubleCategory.{u}.not_representable_of_isEmpty_horizontal_hom emptyHPath

/-- `emptyQuiverDoubleCategory` admits no `HorizontalRepresentation`. -/
theorem emptyQuiver_isEmpty_horizontalRepresentation :
    IsEmpty emptyQuiverDoubleCategory.{u}.HorizontalRepresentation :=
  emptyQuiverDoubleCategory.{u}.isEmpty_horizontalRepresentation_of_isEmpty_hom emptyHPath

/-- `emptyQuiverDoubleCategory` admits no `Representation`. -/
theorem emptyQuiver_isEmpty_representation :
    IsEmpty emptyQuiverDoubleCategory.{u}.Representation :=
  emptyQuiverDoubleCategory.{u}.isEmpty_representation_of_isEmpty_horizontal_hom emptyHPath

private noncomputable def terminalNonIdToEmptyQuiver :
    StrictDoubleFunctor terminal.expandRestrictNonId.{u} emptyQuiverDoubleCategory.{u} where
  obj _ := PUnit.unit
  hMap p := by cases p with
    | nil => exact @Quiver.Path.nil PUnit.{u + 1} (Quiver.emptyQuiver PUnit.{u + 1}) PUnit.unit
    | cons _ f => exact isEmptyElim f
  hMap_id _ := rfl
  hMap_comp p q := by
    cases p with
    | nil => cases q with
      | nil => rfl
      | cons _ f => exact isEmptyElim f
    | cons _ f => exact isEmptyElim f
  vMap p := by cases p with
    | nil => exact @Quiver.Path.nil PUnit.{u + 1} (Quiver.emptyQuiver PUnit.{u + 1}) PUnit.unit
    | cons _ f => exact isEmptyElim f
  vMap_id _ := rfl
  vMap_comp p q := by
    cases p with
    | nil => cases q with
      | nil => rfl
      | cons _ f => exact isEmptyElim f
    | cons _ f => exact isEmptyElim f
  map _ := default
  map_hId _ := Subsingleton.elim _ _
  map_vId _ := Subsingleton.elim _ _
  map_hComp _ _ := Subsingleton.elim _ _
  map_vComp _ _ := Subsingleton.elim _ _

private noncomputable def emptyQuiverToTerminalNonId :
    StrictDoubleFunctor emptyQuiverDoubleCategory.{u} terminal.expandRestrictNonId.{u} where
  obj _ := Discrete.mk PUnit.unit
  hMap p := by cases p with
    | nil =>
      exact @Quiver.Path.nil (Discrete PUnit.{u + 1})
        (subquiver _ (nonIdSubquiver (inferInstance : Category.{u} (Discrete PUnit.{u + 1}))))
        (Discrete.mk PUnit.unit)
    | cons _ f => exact isEmptyElim f
  hMap_id _ := rfl
  hMap_comp p q := by
    cases p with
    | nil => cases q with
      | nil => rfl
      | cons _ f => exact isEmptyElim f
    | cons _ f => exact isEmptyElim f
  vMap p := by cases p with
    | nil =>
      exact @Quiver.Path.nil (Discrete PUnit.{u + 1})
        (subquiver _ (nonIdSubquiver (inferInstance : Category.{u} (Discrete PUnit.{u + 1}))))
        (Discrete.mk PUnit.unit)
    | cons _ f => exact isEmptyElim f
  vMap_id _ := rfl
  vMap_comp p q := by
    cases p with
    | nil => cases q with
      | nil => rfl
      | cons _ f => exact isEmptyElim f
    | cons _ f => exact isEmptyElim f
  map _ := default
  map_hId _ := Subsingleton.elim _ _
  map_vId _ := Subsingleton.elim _ _
  map_hComp _ _ := Subsingleton.elim _ _
  map_vComp _ _ := Subsingleton.elim _ _

private theorem path_subsingleton_of_isEmpty {V : Type u} (Q : Quiver V)
    (hQ : ∀ a b : V, IsEmpty (@Quiver.Hom V Q a b)) (a b : V) :
    Subsingleton (Edge (pathCategory V Q) a b) := by
  refine ⟨fun p q ↦ ?_⟩
  cases p with
  | nil => cases q with
    | nil => rfl
    | cons _ f => exact ((hQ _ _).false f).elim
  | cons _ f => exact ((hQ _ _).false f).elim

private theorem subsingleton_path_functor_ext {O₁ : Type u} {H₁ : Category O₁}
    {V₁ : Category O₁} {D₁ : StrictDoubleCategory O₁ H₁ V₁}
    {O₂ : Type u} [Subsingleton O₂] {H₂ V₂ : Quiver O₂}
    {D₂ : ImplicitDoubleCategory.{0} O₂ H₂ V₂}
    (hH : ∀ a b : O₂, IsEmpty (@Quiver.Hom O₂ H₂ a b))
    (hV : ∀ a b : O₂, IsEmpty (@Quiver.Hom O₂ V₂ a b))
    (hCell : ∀ {a b c d : O₂} (p : @Quiver.Path O₂ H₂ a b) (q : @Quiver.Path O₂ H₂ c d)
      (l : @Quiver.Path O₂ V₂ a c) (r : @Quiver.Path O₂ V₂ b d),
      Subsingleton (D₂.Cell p q l r))
    (F G : StrictDoubleFunctor D₁ D₂) : F = G := by
  rcases F with ⟨Fo, Fh, -, -, Fv, -, -, Fm, -, -, -, -⟩
  rcases G with ⟨Go, Gh, -, -, Gv, -, -, Gm, -, -, -, -⟩
  obtain rfl : Fo = Go := funext fun _ ↦ Subsingleton.elim _ _
  obtain rfl : @Fh = @Gh := funext fun a ↦ funext fun b ↦ funext fun _ ↦
    @Subsingleton.elim _ (path_subsingleton_of_isEmpty H₂ hH (Fo a) (Fo b)) _ _
  obtain rfl : @Fv = @Gv := funext fun a ↦ funext fun b ↦ funext fun _ ↦
    @Subsingleton.elim _ (path_subsingleton_of_isEmpty V₂ hV (Fo a) (Fo b)) _ _
  obtain rfl : @Fm = @Gm := funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ funext fun _ ↦
    funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ funext fun _ ↦
      @Subsingleton.elim _ (hCell _ _ _ _) _ _
  rfl

/-- Restricting the terminal expansion to nonidentity generators is strictly double
isomorphic to the one-object implicit double category with empty generating quivers. -/
noncomputable def terminalNonIdIsoEmptyQuiver :
    StrictDoubleIso terminal.expandRestrictNonId.{u} emptyQuiverDoubleCategory.{u} where
  hom := terminalNonIdToEmptyQuiver
  inv := emptyQuiverToTerminalNonId
  hom_inv_id := subsingleton_path_functor_ext
    terminal.expandRestrictNonId_isEmpty_hom terminal.expandRestrictNonId_isEmpty_hom
    (fun _ _ _ _ ↦ inferInstance) _ _
  inv_hom_id := subsingleton_path_functor_ext
    (fun _ _ ↦ inferInstanceAs (IsEmpty PEmpty))
    (fun _ _ ↦ inferInstanceAs (IsEmpty PEmpty))
    (fun _ _ _ _ ↦ inferInstance) _ _

end EmptyQuivers

section TerminalContrast

/-- With all arrows retained as generators, the expanded terminal strict double category is
representable. -/
theorem terminal_expand_representable : terminal.{u}.expand.Representable :=
  terminal.{u}.expand_representable

/-- Even in `terminal.expand`, the empty path and the singleton identity path are distinct. -/
theorem terminal_expand_nil_ne_id_toPath :
    @Quiver.Path.nil (Discrete PUnit.{u + 1}) _ (Discrete.mk PUnit.unit) ≠
      @Quiver.Hom.toPath (Discrete PUnit.{u + 1}) _ (Discrete.mk PUnit.unit)
        (Discrete.mk PUnit.unit)
        (terminal.{u}.expandRepresentation.horizontal.unit (Discrete.mk PUnit.unit)) :=
  Quiver.Path.nil_ne_cons _ _

/-- Both directions of the horizontal nullary comparison in `terminal.expand` cancel. -/
theorem terminal_expand_hUnitIso_hom_inv :
    (terminal.{u}.expandRepresentation.horizontal.unitIso (Discrete.mk PUnit.unit)).hom ≫
      (terminal.{u}.expandRepresentation.horizontal.unitIso (Discrete.mk PUnit.unit)).inv =
      𝟙 _ :=
  Iso.hom_inv_id _

/-- The inverse horizontal nullary comparison followed by the forward one is the identity
on the singleton identity path in `terminal.expand`. -/
theorem terminal_expand_hUnitIso_inv_hom :
    (terminal.{u}.expandRepresentation.horizontal.unitIso (Discrete.mk PUnit.unit)).inv ≫
      (terminal.{u}.expandRepresentation.horizontal.unitIso (Discrete.mk PUnit.unit)).hom =
      𝟙 _ :=
  Iso.inv_hom_id _

end TerminalContrast

section QuintetChecks

open TauCeti.Examples.Quintet

/-- Expansion evaluates the empty path at `natCategory` to `𝟙 natCategory`. -/
theorem quintet_composePath_nil :
    @composePath Cat _ natCategory natCategory
      (@Quiver.Path.nil Cat (inferInstance : Category Cat).toQuiver natCategory) =
      𝟙 natCategory :=
  rfl

/-- Expansion evaluates the length-two path `[squaring, squaring]` to `squaring ≫ squaring`. -/
theorem quintet_composePath_two :
    @composePath Cat _ natCategory natCategory
      ((@Quiver.Hom.toPath Cat (inferInstance : Category Cat).toQuiver
          natCategory natCategory squaring).comp
        (@Quiver.Hom.toPath Cat (inferInstance : Category Cat).toQuiver
          natCategory natCategory squaring)) =
      squaring ≫ squaring := by
  simp

/-- In `(quintet Cat).expand`, the forward nullary comparison `[] ≅ [𝟙 natCategory]` is the
vertical identity cell of `𝟙 natCategory` after evaluation transport. -/
theorem quintet_hUnitIso_hom_cell :
    ((quintet Cat).expandRepresentation.horizontal.unitIso natCategory).hom.cell =
      Cell.cast (D := (quintet Cat).toDoubleCategoryStruct)
        rfl (composePath_toPath (𝟙 natCategory)).symm rfl rfl
        ((quintet Cat).vId (𝟙 natCategory)) :=
  (quintet Cat).expandHorizontalRepresentation_unitIso_hom_cell natCategory

/-- In `(quintet Cat).expand`, the inverse nullary comparison `[𝟙 natCategory] ≅ []` is the
vertical identity cell of `𝟙 natCategory` after evaluation transport. -/
theorem quintet_hUnitIso_inv_cell :
    ((quintet Cat).expandRepresentation.horizontal.unitIso natCategory).inv.cell =
      Cell.cast (D := (quintet Cat).toDoubleCategoryStruct)
        (composePath_toPath (𝟙 natCategory)).symm rfl rfl rfl
        ((quintet Cat).vId (𝟙 natCategory)) :=
  (quintet Cat).expandHorizontalRepresentation_unitIso_inv_cell natCategory

/-- In `(quintet Cat).expand`, the forward binary comparison `[squaring, squaring] ≅
[squaring ≫ squaring]` is the vertical identity cell of `squaring ≫ squaring` after
evaluation transport. -/
theorem quintet_mulIso_hom_cell :
    ((quintet Cat).expandRepresentation.horizontal.mulIso squaring squaring).hom.cell =
      Cell.cast (D := (quintet Cat).toDoubleCategoryStruct)
        (by simp) (composePath_toPath (squaring ≫ squaring)).symm rfl rfl
        ((quintet Cat).vId (squaring ≫ squaring)) :=
  (quintet Cat).expandHorizontalRepresentation_mulIso_hom_cell squaring squaring

/-- In `(quintet Cat).expand`, the inverse binary comparison `[squaring ≫ squaring] ≅
[squaring, squaring]` is the vertical identity cell of `squaring ≫ squaring` after
evaluation transport. -/
theorem quintet_mulIso_inv_cell :
    ((quintet Cat).expandRepresentation.horizontal.mulIso squaring squaring).inv.cell =
      Cell.cast (D := (quintet Cat).toDoubleCategoryStruct)
        (composePath_toPath (squaring ≫ squaring)).symm (by simp) rfl rfl
        ((quintet Cat).vId (squaring ≫ squaring)) :=
  (quintet Cat).expandHorizontalRepresentation_mulIso_inv_cell squaring squaring

/-- In `(quintet Cat).expand`, the empty horizontal path and the singleton path `[𝟙]`
remain distinct. -/
theorem quintet_hNil_ne_unit_toPath :
    @Quiver.Path.nil Cat (inferInstance : Category Cat).toQuiver natCategory ≠
      @Quiver.Hom.toPath Cat (inferInstance : Category Cat).toQuiver natCategory natCategory
        ((quintet Cat).expandRepresentation.horizontal.unit natCategory) :=
  Quiver.Path.nil_ne_cons _ _

/-- In `(quintet Cat).expand`, the empty vertical path and the singleton path `[𝟙]`
remain distinct. -/
theorem quintet_vNil_ne_unit_toPath :
    @Quiver.Path.nil Cat (inferInstance : Category Cat).toQuiver natCategory ≠
      @Quiver.Hom.toPath Cat (inferInstance : Category Cat).toQuiver natCategory natCategory
        ((quintet Cat).expandRepresentation.vertical.unit natCategory) :=
  Quiver.Path.nil_ne_cons _ _

/-- The recursive comparison for `[]` in `(quintet Cat).expand` is the chosen nullary
comparison. -/
theorem quintet_repIso_nil :
    (quintet Cat).expandRepresentation.horizontal.repIso
      (@Quiver.Path.nil Cat (inferInstance : Category Cat).toQuiver natCategory) =
      (quintet Cat).expandRepresentation.horizontal.unitIso natCategory :=
  StrictDoubleCategory.HorizontalRepresentation.repIso_nil _ natCategory

/-- The recursive comparison for `[squaring]` in `(quintet Cat).expand` is the identity. -/
theorem quintet_repIso_singleton :
    (quintet Cat).expandRepresentation.horizontal.repIso
      (@Quiver.Hom.toPath Cat (inferInstance : Category Cat).toQuiver
        natCategory natCategory squaring) = Iso.refl _ :=
  StrictDoubleCategory.HorizontalRepresentation.repIso_cons_nil _ squaring

/-- Replacing the empty top boundary of `(quintet Cat).expand.hId squaring.toPath` by
`[𝟙 natCategory]` via the horizontal nullary comparison and returning via its inverse
recovers the original cell. -/
theorem quintet_changeTop_hUnitIso_roundtrip :
    (quintet Cat).expand.changeTop
      ((quintet Cat).expandRepresentation.horizontal.unitIso natCategory).symm
      ((quintet Cat).expand.changeTop
        ((quintet Cat).expandRepresentation.horizontal.unitIso natCategory)
        ((quintet Cat).expand.hId
          (@Quiver.Hom.toPath Cat (inferInstance : Category Cat).toQuiver
            natCategory natCategory squaring))) =
      (quintet Cat).expand.hId
        (@Quiver.Hom.toPath Cat (inferInstance : Category Cat).toQuiver
          natCategory natCategory squaring) :=
  (quintet Cat).expand.changeTop_symm_changeTop _ _

/-- Starting from a cell with top boundary `[𝟙 natCategory]`, replacing it by `[]` via the
inverse horizontal nullary comparison and returning via the forward comparison recovers
the cell. -/
theorem quintet_changeTop_hUnitIso_symm_roundtrip
    (α : (quintet Cat).expand.Cell
      (@Quiver.Hom.toPath Cat (inferInstance : Category Cat).toQuiver natCategory natCategory
        ((quintet Cat).expandRepresentation.horizontal.unit natCategory))
      (@Quiver.Path.nil Cat (inferInstance : Category Cat).toQuiver natCategory)
      (@Quiver.Hom.toPath Cat (inferInstance : Category Cat).toQuiver
        natCategory natCategory squaring)
      (@Quiver.Hom.toPath Cat (inferInstance : Category Cat).toQuiver
        natCategory natCategory squaring)) :
    (quintet Cat).expand.changeTop
      ((quintet Cat).expandRepresentation.horizontal.unitIso natCategory)
      ((quintet Cat).expand.changeTop
        ((quintet Cat).expandRepresentation.horizontal.unitIso natCategory).symm α) = α :=
  (quintet Cat).expand.changeTop_changeTop_symm _ _

/-- Replacing the empty left boundary of `(quintet Cat).expand.vId squaring.toPath` by
`[𝟙 natCategory]` via the vertical nullary comparison and returning via its inverse
recovers the original cell. -/
theorem quintet_changeLeft_vUnitIso_roundtrip :
    (quintet Cat).expand.changeLeft
      ((quintet Cat).expandRepresentation.vertical.unitIso natCategory).symm
      ((quintet Cat).expand.changeLeft
        ((quintet Cat).expandRepresentation.vertical.unitIso natCategory)
        ((quintet Cat).expand.vId
          (@Quiver.Hom.toPath Cat (inferInstance : Category Cat).toQuiver
            natCategory natCategory squaring))) =
      (quintet Cat).expand.vId
        (@Quiver.Hom.toPath Cat (inferInstance : Category Cat).toQuiver
          natCategory natCategory squaring) :=
  (quintet Cat).expand.changeLeft_symm_changeLeft _ _

/-- Evaluating the cell obtained by changing the empty top boundary of `hId squaring.toPath`
to `[𝟙 natCategory]` recovers `(quintet Cat).hId squaring` after evaluation transport. -/
theorem quintet_expand_changeTop_unitIso_eval :
    (quintet Cat).expandEval.map
      ((quintet Cat).expand.changeTop
        ((quintet Cat).expandRepresentation.horizontal.unitIso natCategory)
        ((quintet Cat).expand.hId
          (@Quiver.Hom.toPath Cat (inferInstance : Category Cat).toQuiver
            natCategory natCategory squaring))) =
      Cell.cast (D := (quintet Cat).toDoubleCategoryStruct)
        (composePath_toPath (𝟙 natCategory)).symm rfl
        (composePath_toPath squaring).symm (composePath_toPath squaring).symm
        ((quintet Cat).hId squaring) := by
  dsimp only [expandEval, expandRepresentation]
  rw [expandHorizontalRepresentation_unitIso]
  -- `expand.hId` indexes top/bottom by `edgeId (pathCategory _)` whereas `unitIso` uses `Path.nil`.
  erw [StrictDoubleCategory.expand_changeTop, StrictDoubleCategory.expand_hId]
  apply eq_of_heq
  refine (Cell.cast_heq (D := (quintet Cat).toDoubleCategoryStruct) _ _ _ _ _).trans ?_
  refine HEq.trans ?_ (Cell.cast_heq (D := (quintet Cat).toDoubleCategoryStruct) _ _ _ _ _).symm
  exact congr_arg_heq (fun x ↦ (quintet Cat).hId x) (composePath_toPath squaring)

end QuintetChecks

end TauCeti.Examples.NonRepresentable
