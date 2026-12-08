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
    ((generatorInclusion B).map₂ σ).hom.cell = (λ_ f).hom ≫ σ ≫ (ρ_ g).inv := by
  have h := generatorEvaluation_map₂_cell B ((generatorInclusion B).map₂ σ)
  rw [generatorEvaluation_generatorInclusion_map₂] at h
  have h' := congrArg (fun τ ↦ (λ_ f).hom ≫ τ ≫ (ρ_ g).inv) h
  erw [Category.assoc, Iso.hom_inv_id_assoc] at h'
  have h'' := h'.symm
  -- Cancel the trailing right unitor pair on the evaluated empty-adjunction codomain.
  erw [Category.assoc, Iso.hom_inv_id, Category.comp_id] at h''
  exact h''

variable {B}

/-- Evaluating the recursive horizontal representation isomorphism in `rightAdjointDoubleCategory`
gives the equality transport from the evaluated path to its representative. -/
@[simp]
theorem horizontalRepresentation_repIso_hom {a b : B} (p : Quiver.Path a b) :
    (horizontalEvaluation B a b).map ((horizontalRepresentation B).repIso p).hom =
      eqToHom (horizontalRepresentation_rep B p).symm := by
  induction p with
  | nil =>
    erw [StrictDoubleCategory.HorizontalRepresentation.repIso_nil,
      horizontalEvaluation_unitIso_hom]
    rfl
  | cons p f ih =>
    cases p with
    | nil =>
      erw [StrictDoubleCategory.HorizontalRepresentation.repIso_cons_nil, Iso.refl_hom,
        (horizontalEvaluation B a _).map_id]
      rfl
    | cons p g =>
      erw [StrictDoubleCategory.HorizontalRepresentation.repIso_cons_cons, Iso.trans_hom,
        Functor.map_comp, horizontalEvaluation_mulIso_hom, Category.comp_id,
        horizontalEvaluation_hWhiskerRight, ih, Quiver.Path.whiskerRightEval_def]
      -- Expose `evalCons` on both nonempty factors before canceling via `simp`.
      erw [Quiver.Path.evalComp_toPath, Quiver.Path.evalComp_toPath,
        Quiver.Path.evalCons_cons, Quiver.Path.evalCons_cons,
        CategoryTheory.Bicategory.eqToHom_whiskerRight]
      erw [Category.id_comp, Category.comp_id]
      rfl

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
  have h := horizontalRepresentation_repIso_hom p
  rw [horizontalEvaluation_map, horizontalCellEquiv_apply] at h
  have h' := congrArg (fun σ ↦ (λ_ p.eval).hom ≫ σ ≫
    (ρ_ ((horizontalRepresentation B).rep p)).inv) h
  erw [Category.assoc, Iso.hom_inv_id_assoc] at h'
  erw [Category.assoc, Iso.hom_inv_id, Category.comp_id] at h'
  exact h'

/-- The underlying cell of the inverse recursive horizontal comparison is the opposite equality
transport flanked by unitors. -/
theorem horizontalRepresentation_repIso_inv_cell {a b : B} (p : Quiver.Path a b) :
    ((horizontalRepresentation B).repIso p).inv.cell =
      (λ_ ((horizontalRepresentation B).rep p)).hom ≫ eqToHom (horizontalRepresentation_rep B p) ≫
        (ρ_ p.eval).inv := by
  have h := horizontalRepresentation_repIso_inv p
  rw [horizontalEvaluation_map, horizontalCellEquiv_apply] at h
  have h' := congrArg (fun σ ↦ (λ_ ((horizontalRepresentation B).rep p)).hom ≫ σ ≫
    (ρ_ p.eval).inv) h
  erw [Category.assoc, Iso.hom_inv_id_assoc] at h'
  erw [Category.assoc, Iso.hom_inv_id, Category.comp_id] at h'
  exact h'

end TauCeti.Bicategory.rightAdjointDoubleCategory
