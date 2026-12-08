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
globular square while retaining its underlying 2-cell. In particular, `generatorEvaluation`
strips and `generatorInclusion` inserts the left and inverse right unitors, and the derived
path comparisons `repIso` evaluate to equality transports.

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
open scoped Bicategory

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

/-- The cell map of `generatorEvaluation` is horizontal globular evaluation on singleton
paths. -/
theorem generatorEvaluation_map₂_eq_horizontalEvaluation
    {a b : (horizontalRepresentation B).GeneratorBicategory} {f g : a ⟶ b} (α : f ⟶ g) :
    (generatorEvaluation B).map₂ α = (horizontalEvaluation B a.obj b.obj).map α.hom := (rfl)

/-- Evaluating a singleton horizontal globular right-adjoint cell strips the left and right
vertical unitors. -/
theorem generatorEvaluation_map₂_cell
    {a b : (horizontalRepresentation B).GeneratorBicategory} {f g : a ⟶ b} (α : f ⟶ g) :
    (generatorEvaluation B).map₂ α =
      (@CategoryTheory.Bicategory.leftUnitor B _ a.obj b.obj f).inv ≫
        (α.hom.cell : (rightAdjointDoubleCategory B).Cell
          (@Quiver.Hom.toPath B inferInstance a.obj b.obj f)
          (@Quiver.Hom.toPath B inferInstance a.obj b.obj g)
          (@Quiver.Path.nil B (adjunctionQuiver B) a.obj)
          (@Quiver.Path.nil B (adjunctionQuiver B) b.obj)) ≫
        (@CategoryTheory.Bicategory.rightUnitor B _ a.obj b.obj g).hom :=
  (generatorEvaluation_map₂_eq_horizontalEvaluation B α).trans
    ((horizontalEvaluation_map α.hom).trans (horizontalCellEquiv_apply _ _ _))

/-- Inserting an ambient 2-cell into `rightAdjointDoubleCategory` wraps it in the left and
inverse right unitors. -/
theorem generatorInclusion_map₂_cell {a b : B} {f g : a ⟶ b} (σ : f ⟶ g) :
    ((generatorInclusion B).map₂ σ).hom.cell = (λ_ f).hom ≫ σ ≫ (ρ_ g).inv :=
  (horizontalGlobular_cell (((generatorInclusion B).map₂ σ).hom :
      (⟨f.toPath⟩ : (rightAdjointDoubleCategory B).HorizontalGlobular a b) ⟶ ⟨g.toPath⟩)).trans
    (congrArg (fun τ ↦ (λ_ f).hom ≫ τ ≫ (ρ_ g).inv)
      ((generatorEvaluation_map₂_eq_horizontalEvaluation B
          ((generatorInclusion B).map₂ σ)).symm.trans
        (generatorEvaluation_generatorInclusion_map₂ B σ)))

variable {B}

/-- Evaluating the recursive horizontal representation isomorphism in `rightAdjointDoubleCategory`
gives the equality transport from the evaluated path to its representative. -/
@[simp]
theorem horizontalRepresentation_repIso_hom {a b : B} (p : Quiver.Path a b) :
    (horizontalEvaluation B a b).map ((horizontalRepresentation B).repIso p).hom =
      eqToHom (horizontalRepresentation_rep B p).symm := by
  have hrep : (leftAdjointDoubleCategory.horizontalRepresentation B).rep p =
      (horizontalRepresentation B).rep p :=
    (leftAdjointDoubleCategory.horizontalRepresentation_rep p).trans
      (horizontalRepresentation_rep B p).symm
  have hcell :
      (matesDoubleIso B).hom.map
          ((leftAdjointDoubleCategory.horizontalRepresentation B).repIso p).hom.cell ≍
        ((horizontalRepresentation B).repIso p).hom.cell :=
    (heq_of_eq ((mates_preservesHorizontalRepresentation B).map_repIso_hom p)).trans
      (DoubleCategoryStruct.Cell.cast_heq ..)
  have hcongr : ∀ {f g : a ⟶ b} (_ : f = g)
      {α : (leftAdjointDoubleCategory B).Cell p f.toPath
        (@Quiver.Path.nil B (adjunctionQuiver B) a) (@Quiver.Path.nil B (adjunctionQuiver B) b)}
      {β : (rightAdjointDoubleCategory B).Cell p g.toPath
        (@Quiver.Path.nil B (adjunctionQuiver B) a) (@Quiver.Path.nil B (adjunctionQuiver B) b)},
      (matesDoubleIso B).hom.map α ≍ β →
      horizontalCellEquiv p g.toPath β ≍
        leftAdjointDoubleCategory.horizontalCellEquiv p f.toPath α := by
    rintro f _ rfl α β h
    cases eq_of_heq h
    exact heq_of_eq (horizontalCellEquiv_mates_map p f.toPath α)
  have hev :
      (horizontalEvaluation B a b).map ((horizontalRepresentation B).repIso p).hom ≍
        (leftAdjointDoubleCategory.horizontalEvaluation B a b).map
          ((leftAdjointDoubleCategory.horizontalRepresentation B).repIso p).hom := by
    rw [horizontalEvaluation_map,
      leftAdjointDoubleCategory.horizontalEvaluation_map_eq_horizontalCellEquiv]
    exact hcongr hrep hcell
  have heq : eqToHom (leftAdjointDoubleCategory.horizontalRepresentation_rep p).symm ≍
      eqToHom (horizontalRepresentation_rep B p).symm := by
    have aux : ∀ {x y z : a ⟶ b} (h1 : x = y) (h2 : x = z), eqToHom h1 ≍ eqToHom h2 := by
      rintro x _ _ rfl rfl; rfl
    exact aux _ _
  exact eq_of_heq (hev.trans
    ((heq_of_eq (leftAdjointDoubleCategory.horizontalRepresentation_repIso_hom p)).trans heq))

/-- Evaluating the inverse recursive horizontal comparison gives the opposite equality map. -/
@[simp]
theorem horizontalRepresentation_repIso_inv {a b : B} (p : Quiver.Path a b) :
    (horizontalEvaluation B a b).map ((horizontalRepresentation B).repIso p).inv =
      eqToHom (horizontalRepresentation_rep B p) := by
  have h : (horizontalEvaluation B a b).mapIso ((horizontalRepresentation B).repIso p) =
      eqToIso (horizontalRepresentation_rep B p).symm :=
    Iso.ext (horizontalRepresentation_repIso_hom p)
  exact congrArg Iso.inv h

/-- The underlying cell of the recursive horizontal representation isomorphism in
`rightAdjointDoubleCategory` is the equality transport flanked by unitors. -/
theorem horizontalRepresentation_repIso_hom_cell {a b : B} (p : Quiver.Path a b) :
    ((horizontalRepresentation B).repIso p).hom.cell =
      (λ_ p.eval).hom ≫ eqToHom (horizontalRepresentation_rep B p).symm ≫
        (ρ_ ((horizontalRepresentation B).rep p)).inv := by
  have h := horizontalGlobular_cell ((horizontalRepresentation B).repIso p).hom
  rw [horizontalRepresentation_repIso_hom] at h
  exact h

/-- The underlying cell of the inverse recursive horizontal comparison is the opposite equality
transport flanked by unitors. -/
theorem horizontalRepresentation_repIso_inv_cell {a b : B} (p : Quiver.Path a b) :
    ((horizontalRepresentation B).repIso p).inv.cell =
      (λ_ ((horizontalRepresentation B).rep p)).hom ≫ eqToHom (horizontalRepresentation_rep B p) ≫
        (ρ_ p.eval).inv := by
  have h := horizontalGlobular_cell ((horizontalRepresentation B).repIso p).inv
  rw [horizontalRepresentation_repIso_inv] at h
  exact h

end TauCeti.Bicategory.rightAdjointDoubleCategory
