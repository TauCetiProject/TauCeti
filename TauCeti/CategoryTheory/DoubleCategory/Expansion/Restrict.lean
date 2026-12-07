/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Expansion.Evaluation
public import TauCeti.CategoryTheory.DoubleCategory.Implicit.Restrict
public import TauCeti.CategoryTheory.DoubleCategory.Terminal

/-!
# Wide-subquiver restrictions and comparison formulas for expanded double categories

Restricting the expansion of a strict double category `D` to wide subquivers of
horizontal and vertical arrows retains all strict double-category laws and the evaluation
functor to `D`. When the restricted horizontal (or vertical) wide subquiver omits all
loops at some object — in particular, when restricting to nonidentity morphisms at an
object with unique endomorphism, such as in the terminal strict double category — the
empty path at that object has no representing generator, so the restricted expansion is
not representable.

This module also exports the explicit cell formulas for the binary and nullary comparison
isomorphisms of `D.expandRepresentation` in terms of `D.vId` and `composePath` transports.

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
    ImplicitDoubleCategory.{s} O (subquiver H.toQuiver H₀) (subquiver V.toQuiver V₀) :=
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
    (p : Edge (pathCategory O (subquiver H.toQuiver H₀)) a b) :
    (D.expandRestrictEval H₀ V₀).hMap p =
      @composePath O H _ _
        (@Prefunctor.mapPath O (subquiver H.toQuiver H₀) O H.toQuiver
          (subquiverIncl H.toQuiver H₀) a b p) := (rfl)

@[simp]
theorem expandRestrictEval_vMap {a b : O}
    (p : Edge (pathCategory O (subquiver V.toQuiver V₀)) a b) :
    (D.expandRestrictEval H₀ V₀).vMap p =
      @composePath O V _ _
        (@Prefunctor.mapPath O (subquiver V.toQuiver V₀) O V.toQuiver
          (subquiverIncl V.toQuiver V₀) a b p) := (rfl)

@[simp]
theorem expandRestrictEval_map {a b c d : O}
    {p : Edge (pathCategory O (subquiver H.toQuiver H₀)) a b}
    {q : Edge (pathCategory O (subquiver H.toQuiver H₀)) c d}
    {l : Edge (pathCategory O (subquiver V.toQuiver V₀)) a c}
    {r : Edge (pathCategory O (subquiver V.toQuiver V₀)) b d}
    (α : (D.expandRestrict H₀ V₀).Cell p q l r) :
    (D.expandRestrictEval H₀ V₀).map α = α := (rfl)

/-- If `a : O` has a unique horizontal endomorphism, restricting `D.expand` to nonidentity
horizontal generators leaves no horizontal representation for the empty path at `a`. -/
theorem not_horizontallyRepresentable_expandRestrict_nonId (a : O)
    [Subsingleton (Edge H a a)] (V₀ : @WideSubquiver O V.toQuiver) :
    ¬ (D.expandRestrict (nonIdSubquiver H) V₀).HorizontallyRepresentable :=
  D.expand.not_horizontallyRepresentable_restrict_of_empty (nonIdSubquiver H) V₀
    (@Quiver.Path.nil O (subquiver H.toQuiver (nonIdSubquiver H)) a)
    (nonIdSubquiver_self_eq_empty_of_subsingleton H a)

/-- If `a : O` has a unique horizontal endomorphism, restricting `D.expand` to nonidentity
horizontal generators admits no `HorizontalRepresentation`. -/
theorem isEmpty_horizontalRepresentation_expandRestrict_nonId (a : O)
    [Subsingleton (Edge H a a)] (V₀ : @WideSubquiver O V.toQuiver) :
    IsEmpty (D.expandRestrict (nonIdSubquiver H) V₀).HorizontalRepresentation :=
  ⟨fun R ↦ D.not_horizontallyRepresentable_expandRestrict_nonId a V₀ R.horizontallyRepresentable⟩

/-- If `a : O` has a unique horizontal endomorphism, restricting `D.expand` to nonidentity
horizontal generators is not representable. -/
theorem not_representable_expandRestrict_nonId_horizontal (a : O)
    [Subsingleton (Edge H a a)] (V₀ : @WideSubquiver O V.toQuiver) :
    ¬ (D.expandRestrict (nonIdSubquiver H) V₀).Representable :=
  fun hR ↦ D.not_horizontallyRepresentable_expandRestrict_nonId a V₀ hR.horizontallyRepresentable

/-- If `a : O` has a unique vertical endomorphism, restricting `D.expand` to nonidentity
vertical generators is not representable. -/
theorem not_representable_expandRestrict_nonId_vertical (a : O)
    [Subsingleton (Edge V a a)] (H₀ : @WideSubquiver O H.toQuiver) :
    ¬ (D.expandRestrict H₀ (nonIdSubquiver V)).Representable :=
  D.expand.not_representable_restrict_of_empty_vertical H₀ (nonIdSubquiver V)
    (@Quiver.Path.nil O (subquiver V.toQuiver (nonIdSubquiver V)) a)
    (nonIdSubquiver_self_eq_empty_of_subsingleton V a)

/-- If `a : O` has a unique horizontal endomorphism, restricting `D.expand` to nonidentity
horizontal generators admits no `Representation`. -/
theorem isEmpty_representation_expandRestrict_nonId_horizontal (a : O)
    [Subsingleton (Edge H a a)] (V₀ : @WideSubquiver O V.toQuiver) :
    IsEmpty (D.expandRestrict (nonIdSubquiver H) V₀).Representation :=
  ⟨fun R ↦ D.not_representable_expandRestrict_nonId_horizontal a V₀
    (ImplicitDoubleCategory.representable_of_representation _ R)⟩

/-- If `a : O` has a unique vertical endomorphism, restricting `D.expand` to nonidentity
vertical generators admits no `Representation`. -/
theorem isEmpty_representation_expandRestrict_nonId_vertical (a : O)
    [Subsingleton (Edge V a a)] (H₀ : @WideSubquiver O H.toQuiver) :
    IsEmpty (D.expandRestrict H₀ (nonIdSubquiver V)).Representation :=
  ⟨fun R ↦ D.not_representable_expandRestrict_nonId_vertical a H₀
    (ImplicitDoubleCategory.representable_of_representation _ R)⟩

end ExpandRestrict

namespace terminal

/-- The expansion of the terminal strict double category restricted to nonidentity generating
arrows in both directions. -/
abbrev expandRestrictNonId :
    ImplicitDoubleCategory.{0} (Discrete PUnit.{u + 1})
      (subquiver _ (nonIdSubquiver (inferInstance : Category.{u} (Discrete PUnit.{u + 1}))))
      (subquiver _ (nonIdSubquiver (inferInstance : Category.{u} (Discrete PUnit.{u + 1})))) :=
  terminal.{u}.expandRestrict (nonIdSubquiver _) (nonIdSubquiver _)

instance expandRestrictNonId_isEmpty_hom (a b : Discrete PUnit.{u + 1}) :
    IsEmpty (@Quiver.Hom (Discrete PUnit.{u + 1})
      (subquiver _ (nonIdSubquiver (inferInstance : Category.{u} (Discrete PUnit.{u + 1}))))
      a b) :=
  isEmpty_subquiver_nonIdSubquiver _ a b

/-- Every boundary in `expandRestrictNonId` carries a unique cell. -/
noncomputable instance expandRestrictNonId_uniqueCell
    {a b c d : Discrete PUnit.{u + 1}}
    (p : Edge (pathCategory (Discrete PUnit.{u + 1}) _) a b)
    (q : Edge (pathCategory (Discrete PUnit.{u + 1}) _) c d)
    (l : Edge (pathCategory (Discrete PUnit.{u + 1}) _) a c)
    (r : Edge (pathCategory (Discrete PUnit.{u + 1}) _) b d) :
    Unique (expandRestrictNonId.{u}.Cell p q l r) :=
  inferInstanceAs (Unique (terminal.{u}.Cell _ _ _ _))

/-- Restricting the terminal expansion to nonidentity arrows destroys horizontal
representability: the empty path exists, whereas no horizontal generator exists. -/
theorem expandRestrictNonId_not_horizontallyRepresentable :
    ¬ expandRestrictNonId.{u}.HorizontallyRepresentable :=
  terminal.{u}.not_horizontallyRepresentable_expandRestrict_nonId
    (Discrete.mk PUnit.unit) (nonIdSubquiver _)

/-- Restricting the terminal expansion to nonidentity arrows destroys vertical
representability. -/
theorem expandRestrictNonId_not_verticallyRepresentable :
    ¬ expandRestrictNonId.{u}.transpose.HorizontallyRepresentable :=
  terminal.{u}.transpose.not_horizontallyRepresentable_expandRestrict_nonId
    (Discrete.mk PUnit.unit) (nonIdSubquiver _)

/-- Restricting the terminal expansion to nonidentity arrows is not representable. -/
theorem expandRestrictNonId_not_representable :
    ¬ expandRestrictNonId.{u}.Representable :=
  fun hR ↦ expandRestrictNonId_not_horizontallyRepresentable.{u} hR.horizontallyRepresentable

/-- Restricting the terminal expansion to nonidentity arrows admits no `Representation`. -/
theorem expandRestrictNonId_isEmpty_representation :
    IsEmpty expandRestrictNonId.{u}.Representation :=
  ⟨fun R ↦ expandRestrictNonId_not_representable.{u}
    (ImplicitDoubleCategory.representable_of_representation _ R)⟩

end terminal

section ComparisonCells

variable {O : Type u} {H : Category.{h} O} {V : Category.{v} O}
  (D : StrictDoubleCategory.{s} O H V)

/-- The forward nullary comparison `[] ≅ [𝟙]` of `D.expand` is the vertical identity cell
of `𝟙` after evaluation transport. -/
theorem expandHorizontalRepresentation_unitIso_hom_cell (a : O) :
    (D.expandHorizontalRepresentation.unitIso a).hom.cell =
      Cell.cast (D := D.toDoubleCategoryStruct)
        rfl (composePath_toPath (edgeId H a)).symm rfl rfl (D.vId (edgeId H a)) := by
  rw [expandHorizontalRepresentation_unitIso, expandHorizontalIso_hom_cell]
  rfl

/-- The inverse nullary comparison `[𝟙] ≅ []` of `D.expand` is the vertical identity cell
of `𝟙` after evaluation transport. -/
theorem expandHorizontalRepresentation_unitIso_inv_cell (a : O) :
    (D.expandHorizontalRepresentation.unitIso a).inv.cell =
      Cell.cast (D := D.toDoubleCategoryStruct)
        (composePath_toPath (edgeId H a)).symm rfl rfl rfl (D.vId (edgeId H a)) := by
  rw [expandHorizontalRepresentation_unitIso, expandHorizontalIso_inv_cell]
  apply eq_of_heq
  refine (Cell.cast_heq (D := D.toDoubleCategoryStruct) _ _ _ _ _).trans ?_
  refine HEq.trans ?_ (Cell.cast_heq (D := D.toDoubleCategoryStruct) _ _ _ _ _).symm
  exact congr_arg_heq (fun x ↦ D.vId x) (composePath_toPath (edgeId H a))

/-- The forward binary comparison `[f, g] ≅ [f ≫ g]` of `D.expand` is the vertical identity
cell of `f ≫ g` after evaluation transport. -/
theorem expandHorizontalRepresentation_mulIso_hom_cell {a b c : O}
    (f : Edge H a b) (g : Edge H b c) :
    (D.expandHorizontalRepresentation.mulIso f g).hom.cell =
      Cell.cast (D := D.toDoubleCategoryStruct)
        (by simp [edgeComp]) (composePath_toPath (edgeComp H f g)).symm rfl rfl
        (D.vId (edgeComp H f g)) := by
  rw [expandHorizontalRepresentation_mulIso, expandHorizontalIso_hom_cell]
  apply eq_of_heq
  refine (Cell.cast_heq (D := D.toDoubleCategoryStruct) _ _ _ _ _).trans ?_
  refine HEq.trans ?_ (Cell.cast_heq (D := D.toDoubleCategoryStruct) _ _ _ _ _).symm
  exact congr_arg_heq (fun x ↦ D.vId x) (by simp [edgeComp])

/-- The inverse binary comparison `[f ≫ g] ≅ [f, g]` of `D.expand` is the vertical identity
cell of `f ≫ g` after evaluation transport. -/
theorem expandHorizontalRepresentation_mulIso_inv_cell {a b c : O}
    (f : Edge H a b) (g : Edge H b c) :
    (D.expandHorizontalRepresentation.mulIso f g).inv.cell =
      Cell.cast (D := D.toDoubleCategoryStruct)
        (composePath_toPath (edgeComp H f g)).symm (by simp [edgeComp]) rfl rfl
        (D.vId (edgeComp H f g)) := by
  rw [expandHorizontalRepresentation_mulIso, expandHorizontalIso_inv_cell]
  apply eq_of_heq
  refine (Cell.cast_heq (D := D.toDoubleCategoryStruct) _ _ _ _ _).trans ?_
  refine HEq.trans ?_ (Cell.cast_heq (D := D.toDoubleCategoryStruct) _ _ _ _ _).symm
  exact congr_arg_heq (fun x ↦ D.vId x) (composePath_toPath (edgeComp H f g))

end ComparisonCells

end TauCeti.StrictDoubleCategory
