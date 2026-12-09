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
reversed left component and its right component. In particular, `verticalGeneratorInclusion`
inserts the right and inverse left unitors around the right component, the recursive
vertical path comparisons `repIso` evaluate to equality transports, and the generator
unitors and associator agree with those in the 2-cell dual of `Adj B`.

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
open scoped Bicategory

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

/-- Inserting a reversed conjugate pair into `rightAdjointDoubleCategory` wraps its right
component in the right and inverse left unitors. -/
theorem verticalGeneratorInclusion_map₂_cell
    {a b : Co (Adj B)} {f g : a ⟶ b} (α : f ⟶ g) :
    ((verticalGeneratorInclusion B).map₂ α).hom.cell =
      (ρ_ (Opposite.unop f).r).hom ≫ α.unop.τr ≫ (λ_ (Opposite.unop g).r).inv :=
  (verticalGlobular_cell (((verticalGeneratorInclusion B).map₂ α).hom :
      (⟨@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ (Opposite.unop f)⟩ :
        (rightAdjointDoubleCategory B).VerticalGlobular a.unco.obj b.unco.obj) ⟶
        ⟨@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ (Opposite.unop g)⟩)).trans
    (congrArg (fun τ ↦ (ρ_ (Opposite.unop f).r).hom ≫ τ.unop.τr ≫ (λ_ (Opposite.unop g).r).inv)
      ((verticalGeneratorEvaluation_map₂ B ((verticalGeneratorInclusion B).map₂ α)).symm.trans
        (verticalGeneratorEvaluation_verticalGeneratorInclusion_map₂ B α)))

variable {B}

/-- Evaluating the recursive vertical representation isomorphism in `rightAdjointDoubleCategory`
gives the opposite equality map from the evaluated adjunction to its representative. -/
@[simp]
theorem verticalRepresentation_repIso_hom {a b : B}
    (l : @Quiver.Path B (adjunctionQuiver B) a b) :
    (verticalEvaluation B a b).map ((verticalRepresentation B).repIso l).hom =
      eqToHom (congrArg (Opposite.op : ((⟨a⟩ : Adj B) ⟶ ⟨b⟩) → _)
        (verticalRepresentation_rep B l).symm) := by
  have hrep : (leftAdjointDoubleCategory.verticalRepresentation B).rep l =
      (verticalRepresentation B).rep l :=
    (leftAdjointDoubleCategory.verticalRepresentation_rep B l).trans
      (verticalRepresentation_rep B l).symm
  have hcell :
      (matesDoubleIso B).hom.map
          ((leftAdjointDoubleCategory.verticalRepresentation B).repIso l).hom.cell ≍
        ((verticalRepresentation B).repIso l).hom.cell :=
    (heq_of_eq ((mates_preservesVerticalRepresentation B).map_repIso_hom l)).trans
      (DoubleCategoryStruct.Cell.cast_heq ..)
  have hcongr : ∀ {f g : Adj.Hom a b} (_ : f = g)
      {α : (leftAdjointDoubleCategory B).Cell Quiver.Path.nil Quiver.Path.nil l
        (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ f)}
      {β : (rightAdjointDoubleCategory B).Cell Quiver.Path.nil Quiver.Path.nil l
        (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ g)},
      (matesDoubleIso B).hom.map α ≍ β →
      (verticalEvaluation B a b).map (⟨β⟩ :
        (⟨l⟩ : (rightAdjointDoubleCategory B).VerticalGlobular a b) ⟶
          ⟨@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ g⟩) ≍
        (leftAdjointDoubleCategory.verticalEvaluation B a b).map (⟨α⟩ :
          (⟨l⟩ : (leftAdjointDoubleCategory B).VerticalGlobular a b) ⟶
            ⟨@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ f⟩) := by
    rintro f _ rfl α β h
    cases eq_of_heq h
    exact heq_of_eq (verticalEvaluation_mates_map (⟨α⟩ :
      (⟨l⟩ : (leftAdjointDoubleCategory B).VerticalGlobular a b) ⟶
        ⟨@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ f⟩))
  have heq :
      eqToHom (congrArg (Opposite.op : ((⟨a⟩ : Adj B) ⟶ ⟨b⟩) → _)
        (leftAdjointDoubleCategory.verticalRepresentation_rep B l).symm) ≍
      eqToHom (congrArg (Opposite.op : ((⟨a⟩ : Adj B) ⟶ ⟨b⟩) → _)
        (verticalRepresentation_rep B l).symm) := by
    have aux : ∀ {x y z : ((⟨a⟩ : Adj B) ⟶ ⟨b⟩)ᵒᵖ} (h₁ : x = y) (h₂ : x = z),
        eqToHom h₁ ≍ eqToHom h₂ := by
      rintro x _ _ rfl rfl; rfl
    exact aux _ _
  exact eq_of_heq ((hcongr hrep hcell).trans
    ((heq_of_eq (leftAdjointDoubleCategory.verticalRepresentation_repIso_hom l)).trans heq))

/-- Evaluating the inverse recursive vertical comparison gives the opposite equality map. -/
@[simp]
theorem verticalRepresentation_repIso_inv {a b : B}
    (l : @Quiver.Path B (adjunctionQuiver B) a b) :
    (verticalEvaluation B a b).map ((verticalRepresentation B).repIso l).inv =
      eqToHom (congrArg (Opposite.op : ((⟨a⟩ : Adj B) ⟶ ⟨b⟩) → _)
        (verticalRepresentation_rep B l)) := by
  have h : (verticalEvaluation B a b).mapIso ((verticalRepresentation B).repIso l) =
      eqToIso (congrArg (Opposite.op : ((⟨a⟩ : Adj B) ⟶ ⟨b⟩) → _)
        (verticalRepresentation_rep B l).symm) :=
    Iso.ext (verticalRepresentation_repIso_hom l)
  exact congrArg Iso.inv h

/-- The underlying cell of the recursive vertical representation isomorphism in
`rightAdjointDoubleCategory` is the equality transport on right adjoints flanked by unitors. -/
theorem verticalRepresentation_repIso_hom_cell {a b : B}
    (l : @Quiver.Path B (adjunctionQuiver B) a b) :
    ((verticalRepresentation B).repIso l).hom.cell =
      (ρ_ l.evalAdjunction.r).hom ≫
        eqToHom (congrArg Adj.Hom.r (verticalRepresentation_rep B l).symm) ≫
        (λ_ ((verticalRepresentation B).rep l).r).inv := by
  have h := verticalGlobular_cell ((verticalRepresentation B).repIso l).hom
  -- `verticalEvaluation` has a semireducible object map, so `erw` aligns the endpoints.
  erw [verticalRepresentation_repIso_hom, eqToHom_unop, Adj.eqToHom_τr] at h
  exact h

/-- The underlying cell of the inverse recursive vertical comparison is the opposite equality
transport on right adjoints flanked by unitors. -/
theorem verticalRepresentation_repIso_inv_cell {a b : B}
    (l : @Quiver.Path B (adjunctionQuiver B) a b) :
    ((verticalRepresentation B).repIso l).inv.cell =
      (ρ_ ((verticalRepresentation B).rep l).r).hom ≫
        eqToHom (congrArg Adj.Hom.r (verticalRepresentation_rep B l)) ≫
        (λ_ l.evalAdjunction.r).inv := by
  have h := verticalGlobular_cell ((verticalRepresentation B).repIso l).inv
  -- `verticalEvaluation` has a semireducible object map, so `erw` aligns the endpoints.
  erw [verticalRepresentation_repIso_inv, eqToHom_unop, Adj.eqToHom_τr] at h
  exact h

/-- Taking mates sends the vertical left unitor cell of `L(B)` to that of `R(B)`. -/
theorem mates_map_verticalLeftUnitor_hom {a b : B} (F : Adj.Hom a b) :
    (matesDoubleIso B).hom.map
        (((leftAdjointDoubleCategory B).transpose.singletonFunctor a b).map
          (@CategoryTheory.Bicategory.leftUnitor
            (leftAdjointDoubleCategory.verticalRepresentation B).GeneratorBicategory _
            ⟨a⟩ ⟨b⟩ F).hom).cell =
      (((rightAdjointDoubleCategory B).transpose.singletonFunctor a b).map
        (@CategoryTheory.Bicategory.leftUnitor
          (verticalRepresentation B).GeneratorBicategory _ ⟨a⟩ ⟨b⟩ F).hom).cell :=
  eq_of_heq ((representedMatesDoubleIso B).hom.vertical.map_generator_leftUnitor_heq F)

/-- Taking mates sends the vertical right unitor cell of `L(B)` to that of `R(B)`. -/
theorem mates_map_verticalRightUnitor_hom {a b : B} (F : Adj.Hom a b) :
    (matesDoubleIso B).hom.map
        (((leftAdjointDoubleCategory B).transpose.singletonFunctor a b).map
          (@CategoryTheory.Bicategory.rightUnitor
            (leftAdjointDoubleCategory.verticalRepresentation B).GeneratorBicategory _
            ⟨a⟩ ⟨b⟩ F).hom).cell =
      (((rightAdjointDoubleCategory B).transpose.singletonFunctor a b).map
        (@CategoryTheory.Bicategory.rightUnitor
          (verticalRepresentation B).GeneratorBicategory _ ⟨a⟩ ⟨b⟩ F).hom).cell :=
  eq_of_heq ((representedMatesDoubleIso B).hom.vertical.map_generator_rightUnitor_heq F)

/-- Vertical singleton evaluation sends the generator left unitor of `R(B)` to the left
unitor in the 2-cell dual of specified adjunctions. -/
theorem verticalEvaluation_map_leftUnitor_hom {a b : B} (F : Adj.Hom a b) :
    (verticalEvaluation B a b).map
        (((rightAdjointDoubleCategory B).transpose.singletonFunctor a b).map
          (@CategoryTheory.Bicategory.leftUnitor
            (verticalRepresentation B).GeneratorBicategory _ ⟨a⟩ ⟨b⟩ F).hom) =
      (@CategoryTheory.Bicategory.leftUnitor (Co (Adj B)) _
        (Co.co ⟨a⟩) (Co.co ⟨b⟩) (Opposite.op F)).hom := by
  have hm : ((matesDoubleIso B).hom.verticalGlobularFunctor a b).map
        (((leftAdjointDoubleCategory B).transpose.singletonFunctor a b).map
          (@CategoryTheory.Bicategory.leftUnitor
            (leftAdjointDoubleCategory.verticalRepresentation B).GeneratorBicategory _
            ⟨a⟩ ⟨b⟩ F).hom) =
      (((rightAdjointDoubleCategory B).transpose.singletonFunctor a b).map
        (@CategoryTheory.Bicategory.leftUnitor
          (verticalRepresentation B).GeneratorBicategory _ ⟨a⟩ ⟨b⟩ F).hom) := by
    apply HorizontalGlobular.hom_ext
    exact mates_map_verticalLeftUnitor_hom F
  rw [← hm]
  -- `(matesDoubleIso B).hom` fixes objects definitionally (`transportIso` is not reducible).
  erw [verticalEvaluation_mates_map]
  exact leftAdjointDoubleCategory.verticalEvaluation_map_leftUnitor_hom F

/-- Vertical singleton evaluation sends the generator right unitor of `R(B)` to the right
unitor in the 2-cell dual of specified adjunctions. -/
theorem verticalEvaluation_map_rightUnitor_hom {a b : B} (F : Adj.Hom a b) :
    (verticalEvaluation B a b).map
        (((rightAdjointDoubleCategory B).transpose.singletonFunctor a b).map
          (@CategoryTheory.Bicategory.rightUnitor
            (verticalRepresentation B).GeneratorBicategory _ ⟨a⟩ ⟨b⟩ F).hom) =
      (@CategoryTheory.Bicategory.rightUnitor (Co (Adj B)) _
        (Co.co ⟨a⟩) (Co.co ⟨b⟩) (Opposite.op F)).hom := by
  have hm : ((matesDoubleIso B).hom.verticalGlobularFunctor a b).map
        (((leftAdjointDoubleCategory B).transpose.singletonFunctor a b).map
          (@CategoryTheory.Bicategory.rightUnitor
            (leftAdjointDoubleCategory.verticalRepresentation B).GeneratorBicategory _
            ⟨a⟩ ⟨b⟩ F).hom) =
      (((rightAdjointDoubleCategory B).transpose.singletonFunctor a b).map
        (@CategoryTheory.Bicategory.rightUnitor
          (verticalRepresentation B).GeneratorBicategory _ ⟨a⟩ ⟨b⟩ F).hom) := by
    apply HorizontalGlobular.hom_ext
    exact mates_map_verticalRightUnitor_hom F
  rw [← hm]
  -- `(matesDoubleIso B).hom` fixes objects definitionally (`transportIso` is not reducible).
  erw [verticalEvaluation_mates_map]
  exact leftAdjointDoubleCategory.verticalEvaluation_map_rightUnitor_hom F

/-- Vertical singleton evaluation sends the generator associator of `R(B)` to the associator
in the 2-cell dual of specified adjunctions. -/
theorem verticalEvaluation_map_associator_hom {a b c d : B}
    (F₁ : Adj.Hom a b) (F₂ : Adj.Hom b c) (F₃ : Adj.Hom c d) :
    (verticalEvaluation B a d).map
        (((rightAdjointDoubleCategory B).transpose.singletonFunctor a d).map
          (@CategoryTheory.Bicategory.associator
            (verticalRepresentation B).GeneratorBicategory _ ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩ F₁ F₂ F₃).hom) =
      (@CategoryTheory.Bicategory.associator (Co (Adj B)) _
        (Co.co ⟨a⟩) (Co.co ⟨b⟩) (Co.co ⟨c⟩) (Co.co ⟨d⟩)
        (Opposite.op F₁) (Opposite.op F₂) (Opposite.op F₃)).hom := by
  have hm : ((matesDoubleIso B).hom.verticalGlobularFunctor a d).map
        (((leftAdjointDoubleCategory B).transpose.singletonFunctor a d).map
          (@CategoryTheory.Bicategory.associator
            (leftAdjointDoubleCategory.verticalRepresentation B).GeneratorBicategory _
            ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩ F₁ F₂ F₃).hom) =
      (((rightAdjointDoubleCategory B).transpose.singletonFunctor a d).map
        (@CategoryTheory.Bicategory.associator
          (verticalRepresentation B).GeneratorBicategory _ ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩ F₁ F₂ F₃).hom) := by
    apply HorizontalGlobular.hom_ext
    exact eq_of_heq ((representedMatesDoubleIso B).hom.vertical.map_generator_associator_heq
      F₁ F₂ F₃)
  rw [← hm]
  -- `(matesDoubleIso B).hom` fixes objects definitionally (`transportIso` is not reducible).
  erw [verticalEvaluation_mates_map]
  exact leftAdjointDoubleCategory.verticalEvaluation_map_associator_hom F₁ F₂ F₃

/-- The vertical left unitor cell in `R(B)` evaluates to the right unitor of `F.r` flanked
by the vertical globular unitors. -/
theorem verticalLeftUnitor_hom_cell {a b : B} (F : Adj.Hom a b) :
    (((rightAdjointDoubleCategory B).transpose.singletonFunctor a b).map
        (@CategoryTheory.Bicategory.leftUnitor
          (verticalRepresentation B).GeneratorBicategory _ ⟨a⟩ ⟨b⟩ F).hom).cell =
      (ρ_ (𝟙 (⟨a⟩ : Adj B) ≫ F : (⟨a⟩ : Adj B) ⟶ ⟨b⟩).r).hom ≫
        (ρ_ F.r).hom ≫ (λ_ F.r).inv := by
  have h := verticalGlobular_cell
    (((rightAdjointDoubleCategory B).transpose.singletonFunctor a b).map
      (@CategoryTheory.Bicategory.leftUnitor
        (verticalRepresentation B).GeneratorBicategory _ ⟨a⟩ ⟨b⟩ F).hom)
  -- `singletonFunctor` and `verticalEvaluation` have semireducible object maps.
  erw [verticalEvaluation_map_leftUnitor_hom, Co.unop_leftUnitor_hom,
    Adj.leftUnitor_inv_τr] at h
  exact h

/-- The vertical right unitor cell in `R(B)` reduces to the outer right unitor of the
composite right adjoint. -/
theorem verticalRightUnitor_hom_cell {a b : B} (F : Adj.Hom a b) :
    (((rightAdjointDoubleCategory B).transpose.singletonFunctor a b).map
        (@CategoryTheory.Bicategory.rightUnitor
          (verticalRepresentation B).GeneratorBicategory _ ⟨a⟩ ⟨b⟩ F).hom).cell =
      (ρ_ (F ≫ 𝟙 (⟨b⟩ : Adj B) : (⟨a⟩ : Adj B) ⟶ ⟨b⟩).r).hom := by
  have h := verticalGlobular_cell
    (((rightAdjointDoubleCategory B).transpose.singletonFunctor a b).map
      (@CategoryTheory.Bicategory.rightUnitor
        (verticalRepresentation B).GeneratorBicategory _ ⟨a⟩ ⟨b⟩ F).hom)
  -- `singletonFunctor` and `verticalEvaluation` have semireducible object maps.
  erw [verticalEvaluation_map_rightUnitor_hom, Co.unop_rightUnitor_hom,
    Adj.rightUnitor_inv_τr, Iso.hom_inv_id, Category.comp_id] at h
  exact h

end TauCeti.Bicategory.rightAdjointDoubleCategory
