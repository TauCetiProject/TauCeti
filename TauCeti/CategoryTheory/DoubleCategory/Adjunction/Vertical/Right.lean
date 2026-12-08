/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Adjunction.Representation
public import TauCeti.CategoryTheory.DoubleCategory.Adjunction.Vertical.Bicategory
public import TauCeti.CategoryTheory.DoubleCategory.Implicit.RepresentedFunctor.Bicategory

/-!
# The vertical bicategory of right-adjoint squares

Vertical generators and globular right-adjoint squares recover the 2-cell dual
of the bicategory of specified adjunctions. Evaluation and insertion are strictly
inverse strict 2-functors, so the identification preserves whiskering, unitors
and associators without assuming the ambient bicategory strict. Taking mates
commutes with this identification: it retains the full conjugate pair, with its
reversed left component and its right component.

The construction uses the represented double isomorphism of mates and the vertical
comparison for left-adjoint squares.

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied Categorical
  Structures **34** (2026), article 26; Example 3.10.
* Mathlib's mate equivalence, by Yuma Mizuno and Joël Riou, and strict pseudofunctors,
  by Calle Sönne.
-/

public section

universe w v u

namespace TauCeti.Bicategory.rightAdjointDoubleCategory

open CategoryTheory StrictDoubleCategory
open CategoryTheory.Bicategory (Adj)

variable (B : Type u) [Bicategory.{w, v} B]

/-- Evaluate a vertical right-adjoint globular square as a reversed conjugate pair.
The object and arrow maps compute in dependent 2-cell types. -/
@[expose]
def verticalGeneratorEvaluation : StrictPseudofunctor
    (verticalRepresentation B).GeneratorBicategory (Co (Adj B)) :=
  (representedMatesDoubleIso B).inv.verticalGeneratorPseudofunctor.comp
    (leftAdjointDoubleCategory.verticalGeneratorEvaluation B)

/-- Insert a 2-cell as a singleton right-adjoint vertical globular square.
The object and arrow maps compute in dependent 2-cell types. -/
@[expose]
def verticalGeneratorInclusion : StrictPseudofunctor (Co (Adj B))
    (verticalRepresentation B).GeneratorBicategory :=
  (leftAdjointDoubleCategory.verticalGeneratorInclusion B).comp
    (representedMatesDoubleIso B).hom.verticalGeneratorPseudofunctor

@[simp]
theorem verticalGeneratorEvaluation_obj (a : (verticalRepresentation B).GeneratorBicategory) :
    (verticalGeneratorEvaluation B).obj a = Co.co (⟨a.obj⟩ : Adj B) := (rfl)

@[simp]
theorem verticalGeneratorEvaluation_map {a b : (verticalRepresentation B).GeneratorBicategory}
    (f : a ⟶ b) : (verticalGeneratorEvaluation B).map f = Opposite.op f := (rfl)

@[simp]
theorem verticalGeneratorInclusion_obj (a : Co (Adj B)) :
    ((verticalGeneratorInclusion B).obj a).obj = a.unco.obj := (rfl)

@[simp]
theorem verticalGeneratorInclusion_map {a b : Co (Adj B)} (f : a ⟶ b) :
    (verticalGeneratorInclusion B).map f = Opposite.unop f := (rfl)

/-- The cell map is the existing right-adjoint globular evaluation on singleton paths.
Its right component is the original square with its horizontal unitors removed. -/
@[simp]
theorem verticalGeneratorEvaluation_map₂
    {a b : (verticalRepresentation B).GeneratorBicategory} {f g : a ⟶ b} (α : f ⟶ g) :
    (verticalGeneratorEvaluation B).map₂ α = (verticalEvaluation B a.obj b.obj).map α.hom :=
  (rfl)

/-- Insertion takes the mate of the corresponding left-adjoint globular square. -/
@[simp]
theorem verticalGeneratorInclusion_map₂
    {a b : Co (Adj B)} {f g : a ⟶ b} (α : f ⟶ g) :
    (verticalGeneratorInclusion B).map₂ α =
      (representedMatesDoubleIso B).hom.verticalGeneratorPseudofunctor.map₂
        ((leftAdjointDoubleCategory.verticalGeneratorInclusion B).map₂ α) := (rfl)

/-- Evaluation after insertion fixes every reversed conjugate pair. -/
theorem verticalGeneratorEvaluation_verticalGeneratorInclusion_map₂
    {a b : Co (Adj B)} {f g : a ⟶ b} (α : f ⟶ g) :
    (verticalGeneratorEvaluation B).map₂ ((verticalGeneratorInclusion B).map₂ α) = α := by
  have h := congr_arg_heq (fun F ↦ F.map₂
    ((leftAdjointDoubleCategory.verticalGeneratorInclusion B).map₂ α))
    (representedMatesDoubleIso B).verticalGeneratorPseudofunctor_hom_inv_id
  exact
    (congrArg (leftAdjointDoubleCategory.verticalGeneratorEvaluation B).map₂ (eq_of_heq h)).trans
    (leftAdjointDoubleCategory.verticalGeneratorEvaluation_verticalGeneratorInclusion_map₂ B α)

/-- Insertion after evaluation fixes every right-adjoint globular square. -/
theorem verticalGeneratorInclusion_verticalGeneratorEvaluation_map₂
    {a b : (verticalRepresentation B).GeneratorBicategory} {f g : a ⟶ b} (α : f ⟶ g) :
    (verticalGeneratorInclusion B).map₂ ((verticalGeneratorEvaluation B).map₂ α) = α := by
  have h :=
    leftAdjointDoubleCategory.verticalGeneratorInclusion_verticalGeneratorEvaluation_map₂ B
      ((representedMatesDoubleIso B).inv.verticalGeneratorPseudofunctor.map₂ α)
  exact (congrArg (representedMatesDoubleIso B).hom.verticalGeneratorPseudofunctor.map₂ h).trans
    (eq_of_heq (congr_arg_heq (fun F ↦ F.map₂ α)
      (representedMatesDoubleIso B).verticalGeneratorPseudofunctor_inv_hom_id))

/-- Evaluation after insertion is the identity on the full strict 2-functor data. -/
@[simp]
theorem verticalGeneratorInclusion_comp_verticalGeneratorEvaluation :
    (verticalGeneratorInclusion B).comp (verticalGeneratorEvaluation B) =
      StrictPseudofunctor.id (Co (Adj B)) := by
  apply StrictPseudofunctor.hext
  · intro a; rfl
  · intro a b f; rfl
  · intro a b f g α
    exact heq_of_eq (verticalGeneratorEvaluation_verticalGeneratorInclusion_map₂ B α)

/-- Insertion after evaluation recovers the full vertical generator bicategory. -/
@[simp]
theorem verticalGeneratorEvaluation_comp_verticalGeneratorInclusion :
    (verticalGeneratorEvaluation B).comp (verticalGeneratorInclusion B) =
      StrictPseudofunctor.id (verticalRepresentation B).GeneratorBicategory := by
  apply StrictPseudofunctor.hext
  · intro a; rfl
  · intro a b f; rfl
  · intro a b f g α
    exact heq_of_eq (verticalGeneratorInclusion_verticalGeneratorEvaluation_map₂ B α)

/-- Taking mates followed by right-adjoint evaluation is left-adjoint evaluation,
including its action on coherence cells. -/
@[simp]
theorem mates_verticalGeneratorEvaluation :
    (representedMatesDoubleIso B).hom.verticalGeneratorPseudofunctor.comp
      (verticalGeneratorEvaluation B) =
        leftAdjointDoubleCategory.verticalGeneratorEvaluation B := by
  apply StrictPseudofunctor.hext
  · intro a; rfl
  · intro a b f; rfl
  · intro a b f g α
    have hi := (representedMatesDoubleIso B).verticalGeneratorPseudofunctor_hom_inv_id
    have h := congr_arg_heq (fun F ↦ F.map₂ α) hi
    exact heq_of_eq (congrArg (leftAdjointDoubleCategory.verticalGeneratorEvaluation B).map₂
      (eq_of_heq h))

end TauCeti.Bicategory.rightAdjointDoubleCategory
