/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Adjunction.Representation
public import TauCeti.CategoryTheory.DoubleCategory.Adjunction.Left.Bicategory
public import TauCeti.CategoryTheory.DoubleCategory.Implicit.RepresentedFunctor.Bicategory

/-!
# The horizontal bicategory of right-adjoint squares

Horizontal generators and globular right-adjoint squares recover the ambient bicategory.
Evaluation and insertion are strictly inverse strict 2-functors, so the identification
preserves whiskering, unitors and associators without assuming the ambient bicategory strict.
Taking mates commutes with this identification: it changes the unitors on a horizontal
globular square while retaining its underlying 2-cell.

The construction uses the represented double isomorphism of mates and the horizontal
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

variable (B : Type u) [Bicategory.{w, v} B]

/-- Evaluate a horizontal right-adjoint globular square in the ambient bicategory.
The object and arrow maps compute in dependent 2-cell types. -/
@[expose]
def generatorEvaluation : StrictPseudofunctor
    (horizontalRepresentation B).GeneratorBicategory B :=
  (representedMatesDoubleIso B).inv.horizontalGeneratorPseudofunctor.comp
    (leftAdjointDoubleCategory.generatorEvaluation B)

/-- Insert a 2-cell as a singleton right-adjoint horizontal globular square.
The object and arrow maps compute in dependent 2-cell types. -/
@[expose]
def generatorInclusion : StrictPseudofunctor B
    (horizontalRepresentation B).GeneratorBicategory :=
  (leftAdjointDoubleCategory.generatorInclusion B).comp
    (representedMatesDoubleIso B).hom.horizontalGeneratorPseudofunctor

@[simp]
theorem generatorEvaluation_obj (a : (horizontalRepresentation B).GeneratorBicategory) :
    (generatorEvaluation B).obj a = a.obj := (rfl)

@[simp]
theorem generatorEvaluation_map {a b : (horizontalRepresentation B).GeneratorBicategory}
    (f : a ⟶ b) : (generatorEvaluation B).map f = (f : a.obj ⟶ b.obj) := (rfl)

@[simp]
theorem generatorInclusion_obj (a : B) : ((generatorInclusion B).obj a).obj = a := (rfl)

@[simp]
theorem generatorInclusion_map {a b : B} (f : a ⟶ b) :
    (generatorInclusion B).map f = f := (rfl)

/-- Evaluate the inverse mate as a left-adjoint globular cell. This characterizes the
cell map using the existing horizontal evaluation, without unfolding either 2-functor. -/
@[simp]
theorem generatorEvaluation_map₂
    {a b : (horizontalRepresentation B).GeneratorBicategory} {f g : a ⟶ b} (α : f ⟶ g) :
    (generatorEvaluation B).map₂ α =
      (leftAdjointDoubleCategory.generatorEvaluation B).map₂
        ((representedMatesDoubleIso B).inv.horizontalGeneratorPseudofunctor.map₂ α) := (rfl)

/-- Insertion takes the mate of the corresponding left-adjoint globular square. -/
@[simp]
theorem generatorInclusion_map₂ {a b : B} {f g : a ⟶ b} (α : f ⟶ g) :
    (generatorInclusion B).map₂ α =
      (representedMatesDoubleIso B).hom.horizontalGeneratorPseudofunctor.map₂
        ((leftAdjointDoubleCategory.generatorInclusion B).map₂ α) := (rfl)

/-- Evaluation after insertion fixes every ambient 2-cell. -/
theorem generatorEvaluation_generatorInclusion_map₂ {a b : B} {f g : a ⟶ b} (α : f ⟶ g) :
    (generatorEvaluation B).map₂ ((generatorInclusion B).map₂ α) = α := by
  have h := congr_arg_heq (fun F ↦ F.map₂
    ((leftAdjointDoubleCategory.generatorInclusion B).map₂ α))
    (representedMatesDoubleIso B).horizontalGeneratorPseudofunctor_hom_inv_id
  exact (congrArg (leftAdjointDoubleCategory.generatorEvaluation B).map₂ (eq_of_heq h)).trans
    (leftAdjointDoubleCategory.generatorEvaluation_generatorInclusion_map₂ B α)

/-- Insertion after evaluation fixes every right-adjoint globular square. -/
theorem generatorInclusion_generatorEvaluation_map₂
    {a b : (horizontalRepresentation B).GeneratorBicategory} {f g : a ⟶ b} (α : f ⟶ g) :
    (generatorInclusion B).map₂ ((generatorEvaluation B).map₂ α) = α := by
  have h := leftAdjointDoubleCategory.generatorInclusion_generatorEvaluation_map₂ B
    ((representedMatesDoubleIso B).inv.horizontalGeneratorPseudofunctor.map₂ α)
  exact (congrArg (representedMatesDoubleIso B).hom.horizontalGeneratorPseudofunctor.map₂ h).trans
    (eq_of_heq (congr_arg_heq (fun F ↦ F.map₂ α)
      (representedMatesDoubleIso B).horizontalGeneratorPseudofunctor_inv_hom_id))

/-- Evaluation after insertion is the identity on the full strict 2-functor data. -/
@[simp]
theorem generatorInclusion_comp_generatorEvaluation :
    (generatorInclusion B).comp (generatorEvaluation B) = StrictPseudofunctor.id B := by
  apply StrictPseudofunctor.hext
  · intro a; rfl
  · intro a b f; rfl
  · intro a b f g α
    exact heq_of_eq (generatorEvaluation_generatorInclusion_map₂ B α)

/-- Insertion after evaluation recovers the full horizontal generator bicategory. -/
@[simp]
theorem generatorEvaluation_comp_generatorInclusion :
    (generatorEvaluation B).comp (generatorInclusion B) =
      StrictPseudofunctor.id (horizontalRepresentation B).GeneratorBicategory := by
  apply StrictPseudofunctor.hext
  · intro a; rfl
  · intro a b f; rfl
  · intro a b f g α
    exact heq_of_eq (generatorInclusion_generatorEvaluation_map₂ B α)

/-- Taking mates followed by right-adjoint evaluation is left-adjoint evaluation,
including its action on coherence cells. -/
@[simp]
theorem mates_generatorEvaluation :
    (representedMatesDoubleIso B).hom.horizontalGeneratorPseudofunctor.comp
      (generatorEvaluation B) = leftAdjointDoubleCategory.generatorEvaluation B := by
  apply StrictPseudofunctor.hext
  · intro a; rfl
  · intro a b f; rfl
  · intro a b f g α
    have hi := (representedMatesDoubleIso B).horizontalGeneratorPseudofunctor_hom_inv_id
    have h := congr_arg_heq (fun F ↦ F.map₂ α) hi
    exact heq_of_eq (congrArg (leftAdjointDoubleCategory.generatorEvaluation B).map₂
      (eq_of_heq h))

end TauCeti.Bicategory.rightAdjointDoubleCategory
