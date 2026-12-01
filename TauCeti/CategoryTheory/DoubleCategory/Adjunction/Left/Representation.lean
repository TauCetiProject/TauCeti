/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Adjunction.Left.Basic
public import TauCeti.CategoryTheory.Bicategory.Path.Functor
public import TauCeti.CategoryTheory.DoubleCategory.Representation.Basic

/-!
# Horizontal representations of left-adjoint squares

Horizontal globular left-adjoint squares have empty vertical paths. Removing their identity
boundaries and evaluating paths identifies them with the genuine 2-cells of the original
bicategory. This evaluation is fully faithful, so identities and binary composites in the
original bicategory supply the chosen horizontal representation comparisons.

The empty path and the singleton identity remain different paths. Their comparison, and
the comparison of a binary path with its composite singleton, evaluate to identity 2-cells.
No strictness of the original bicategory is required.

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied Categorical
  Structures **34** (2026), article 26; Example 3.10.
-/

public section

universe w v u

namespace TauCeti.Bicategory.leftAdjointDoubleCategory

open CategoryTheory StrictDoubleCategory
open scoped Bicategory

variable (B : Type u) [Bicategory.{w, v} B]

private def fullyFaithfulProjection (a b : B) :
    ((leftAdjointDoubleProjection B).horizontalGlobularFunctor a b).FullyFaithful where
  preimage α := ⟨α.cell⟩
  map_preimage _ := HorizontalGlobular.hom_ext rfl
  preimage_map _ := HorizontalGlobular.hom_ext rfl

/-- Evaluate a horizontal globular left-adjoint square as a 2-cell between evaluated paths.
The object map is exposed because it indexes the mapped 2-cells. -/
@[expose]
def horizontalEvaluation (a b : B) :
    (leftAdjointDoubleCategory B).HorizontalGlobular a b ⥤ (a ⟶ b) :=
  (leftAdjointDoubleProjection B).horizontalGlobularFunctor a b ⋙
    quintet.horizontalEvaluation (B := Paths B) ⟨a⟩ ⟨b⟩ ⋙
      (Paths.evaluation B).mapFunctor ⟨a⟩ ⟨b⟩

variable {B} {a b c : B}

@[simp]
theorem horizontalEvaluation_obj (p : (leftAdjointDoubleCategory B).HorizontalGlobular a b) :
    (horizontalEvaluation B a b).obj p = p.edge.eval := (rfl)

/-- Evaluate the projected globular square after removing its identity boundaries in the
strict path bicategory. -/
theorem horizontalEvaluation_map
    {p q : (leftAdjointDoubleCategory B).HorizontalGlobular a b} (α : p ⟶ q) :
    (horizontalEvaluation B a b).map α =
      (Paths.evaluation B).map₂
        (quintet.horizontalCellEquiv
          (((leftAdjointDoubleProjection B).horizontalGlobularFunctor a b).obj p)
          (((leftAdjointDoubleProjection B).horizontalGlobularFunctor a b).obj q)
          (((leftAdjointDoubleProjection B).horizontalGlobularFunctor a b).map α)) := (rfl)

variable (B) in
/-- Horizontal globular evaluation retains all original 2-cells, with an explicit inverse. -/
def fullyFaithfulHorizontalEvaluation (a b : B) :
    (horizontalEvaluation B a b).FullyFaithful :=
  (fullyFaithfulProjection B a b).comp
    ((quintet.fullyFaithfulHorizontalEvaluation (B := Paths B) ⟨a⟩ ⟨b⟩).comp
      (Paths.homEquivalence (B := B) ⟨a⟩ ⟨b⟩).fullyFaithfulFunctor)

instance : (horizontalEvaluation B a b).Full :=
  (fullyFaithfulHorizontalEvaluation B a b).full

instance : (horizontalEvaluation B a b).Faithful :=
  (fullyFaithfulHorizontalEvaluation B a b).faithful

variable (B) in
/-- Choose horizontal identities and composites from the original bicategory. Their
globular comparison isomorphisms evaluate to identity 2-cells, despite distinct paths.
The chosen generators are exposed because they occur in comparison boundary types. -/
@[expose]
def horizontalRepresentation : (leftAdjointDoubleCategory B).HorizontalRepresentation where
  unit a := 𝟙 a
  mul f g := f ≫ g
  unitIso a := (fullyFaithfulHorizontalEvaluation B a a).preimageIso (Iso.refl (𝟙 a))
  mulIso {a _ c} f g :=
    (fullyFaithfulHorizontalEvaluation B a c).preimageIso (Iso.refl (f ≫ g))

@[simp]
theorem horizontalRepresentation_unit (a : B) :
    (horizontalRepresentation B).unit a = 𝟙 a := (rfl)

@[simp]
theorem horizontalRepresentation_mul (f : a ⟶ b) (g : b ⟶ c) :
    (horizontalRepresentation B).mul f g = f ≫ g := (rfl)

/-- The chosen nullary comparison evaluates to the identity of the original unit arrow. -/
@[simp]
theorem horizontalRepresentation_unitIso_hom (a : B) :
    (horizontalEvaluation B a a).map ((horizontalRepresentation B).unitIso a).hom =
      𝟙 (𝟙 a) :=
  (fullyFaithfulHorizontalEvaluation B a a).map_preimage _

@[simp]
theorem horizontalRepresentation_unitIso_inv (a : B) :
    (horizontalEvaluation B a a).map ((horizontalRepresentation B).unitIso a).inv =
      𝟙 (𝟙 a) :=
  (fullyFaithfulHorizontalEvaluation B a a).map_preimage _

/-- The chosen binary comparison evaluates to the identity of the original composite. -/
@[simp]
theorem horizontalRepresentation_mulIso_hom (f : a ⟶ b) (g : b ⟶ c) :
    (horizontalEvaluation B a c).map ((horizontalRepresentation B).mulIso f g).hom =
      𝟙 (f ≫ g) :=
  (fullyFaithfulHorizontalEvaluation B a c).map_preimage _

@[simp]
theorem horizontalRepresentation_mulIso_inv (f : a ⟶ b) (g : b ⟶ c) :
    (horizontalEvaluation B a c).map ((horizontalRepresentation B).mulIso f g).inv =
      𝟙 (f ≫ g) :=
  (fullyFaithfulHorizontalEvaluation B a c).map_preimage _

/-- The recursive representative is the left-associated evaluation of the horizontal path. -/
@[simp]
theorem horizontalRepresentation_rep (p : Quiver.Path a b) :
    (horizontalRepresentation B).rep p = p.eval := by
  induction p with
  | nil => rfl
  | cons p f ih =>
    cases p with
    | nil => rfl
    | cons p g =>
      simpa only [HorizontalRepresentation.rep_cons_cons, horizontalRepresentation_mul,
        Quiver.Path.eval_cons_cons] using congrArg (fun k ↦ k ≫ f) ih

end TauCeti.Bicategory.leftAdjointDoubleCategory
