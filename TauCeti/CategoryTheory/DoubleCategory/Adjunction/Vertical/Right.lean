/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Adjunction.Representation
public import TauCeti.CategoryTheory.DoubleCategory.Adjunction.Vertical.Bicategory
public import TauCeti.CategoryTheory.DoubleCategory.Implicit.RepresentedFunctor.Bicategory
public import TauCeti.CategoryTheory.DoubleCategory.Implicit.RepresentedFunctor.Biequivalence
public import TauCeti.CategoryTheory.DoubleCategory.Representation.Path.Pseudofunctor
import TauCeti.CategoryTheory.DoubleCategory.Implicit.RepresentedFunctor.Reduction

/-!
# The vertical bicategory of right-adjoint squares

Vertical generators and globular right-adjoint squares recover the 2-cell dual
of the bicategory of specified adjunctions. Evaluation and insertion are strictly
inverse strict 2-functors, so the identification preserves whiskering, unitors
and associators without assuming the ambient bicategory strict. Taking mates
commutes with this identification: it retains the full conjugate pair, with its
reversed left component and its right component. In particular, `verticalGeneratorInclusion`
inserts the right and inverse left unitors around the right component, the recursive
vertical path comparisons `repIso` evaluate to equality transports, the vertical
concatenation comparisons `repCompIso` evaluate to the reversed opposite of
`Quiver.Path.evalAdjunctionComp`, and the generator
unitors and associator agree with those in the 2-cell dual of `Adj B`.

The construction uses the represented double isomorphism of mates and the vertical
comparison for left-adjoint squares, and extends to compatibility with recursive path
reduction (`repPseudofunctor`) at the full pseudofunctor level.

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
open scoped Bicategory Pseudofunctor.StrongTrans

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

/-- Reducing vertical paths in `L(B)` and evaluating into `Co (Adj B)` equals taking
mates on vertical globular paths followed by reducing and evaluating in `R(B)`, as an
equality of complete pseudofunctors. -/
theorem mates_vertical_repPseudofunctor_comp_verticalGeneratorEvaluation :
    (leftAdjointDoubleCategory.verticalRepresentation B).repPseudofunctor.comp
        (leftAdjointDoubleCategory.verticalGeneratorEvaluation B).toPseudofunctor =
      (matesDoubleIso B).hom.transpose.mapHorizontalBicategory.toPseudofunctor.comp
        ((verticalRepresentation B).repPseudofunctor.comp
          (verticalGeneratorEvaluation B).toPseudofunctor) := by
  have hhom :
      (representedMatesDoubleIso B).hom.toImplicitDoubleFunctor.transpose.toStrictDoubleFunctor =
        (matesDoubleIso B).hom.transpose := by
    rw [ImplicitDoubleFunctor.transpose_toStrictDoubleFunctor]
    exact congrArg StrictDoubleFunctor.transpose
      ((representedMatesDoubleIso B).toStrictDoubleIso_hom.symm.trans
        (congrArg StrictDoubleIso.hom (representedMatesDoubleIso_toStrictDoubleIso B)))
  have h := (representedMatesDoubleIso B).hom.vertical.repPseudofunctor_comp_of_comp_eq
    (congrArg (·.toPseudofunctor) (mates_verticalGeneratorEvaluation B))
  rw [hhom] at h
  exact h

/-- Taking mates on vertical globular paths intertwines the recursive comparison strong
transformations `repComparisonStrongTrans` of `L(B)` and `R(B)`. -/
theorem mates_vertical_repComparisonStrongTrans_naturality :
    HEq ((matesDoubleIso B).hom.transpose.mapHorizontalBicategory.toPseudofunctor.whiskerRight
          (leftAdjointDoubleCategory.verticalRepresentation B).repComparisonStrongTrans)
      ((matesDoubleIso B).hom.transpose.mapHorizontalBicategory.toPseudofunctor.whiskerLeft
        (verticalRepresentation B).repComparisonStrongTrans) := by
  have hhom :
      (representedMatesDoubleIso B).hom.toImplicitDoubleFunctor.transpose.toStrictDoubleFunctor =
        (matesDoubleIso B).hom.transpose := by
    rw [ImplicitDoubleFunctor.transpose_toStrictDoubleFunctor]
    exact congrArg StrictDoubleFunctor.transpose
      ((representedMatesDoubleIso B).toStrictDoubleIso_hom.symm.trans
        (congrArg StrictDoubleIso.hom (representedMatesDoubleIso_toStrictDoubleIso B)))
  have h := (representedMatesDoubleIso B).hom.vertical.repComparisonStrongTrans_naturality
  rw [hhom] at h
  exact h

/-- Taking mates intertwines the vertical generator-level unit adjoint equivalences
`pathBiequivalence.unitEquiv` of `L(B)` and `R(B)`. -/
theorem mates_vertical_pathBiequivalence_unitEquiv_naturality :
    HEq (((representedMatesDoubleIso B).hom.verticalGeneratorPseudofunctor.toPseudofunctor
            |>.postcomposition
            (leftAdjointDoubleCategory.verticalRepresentation B).GeneratorBicategory).mapEquivalence
          (leftAdjointDoubleCategory.verticalRepresentation B).pathBiequivalence.unitEquiv)
      (((representedMatesDoubleIso B).hom.verticalGeneratorPseudofunctor.toPseudofunctor
            |>.precomposition
          (verticalRepresentation B).GeneratorBicategory).mapEquivalence
        (verticalRepresentation B).pathBiequivalence.unitEquiv) :=
  (representedMatesDoubleIso B).hom.vertical.pathBiequivalence_unitEquiv_naturality

/-- Taking mates intertwines the vertical path-level counit adjoint equivalences
`pathBiequivalence.counitEquiv` of `L(B)` and `R(B)`. -/
theorem mates_vertical_pathBiequivalence_counitEquiv_naturality :
    HEq (((matesDoubleIso B).hom.transpose.mapHorizontalBicategory.toPseudofunctor.postcomposition
          (leftAdjointDoubleCategory B).transpose.HorizontalBicategory).mapEquivalence
          (leftAdjointDoubleCategory.verticalRepresentation B).pathBiequivalence.counitEquiv)
      (((matesDoubleIso B).hom.transpose.mapHorizontalBicategory.toPseudofunctor.precomposition
        (rightAdjointDoubleCategory B).transpose.HorizontalBicategory).mapEquivalence
        (verticalRepresentation B).pathBiequivalence.counitEquiv) := by
  have hhom :
      (representedMatesDoubleIso B).hom.toImplicitDoubleFunctor.transpose.toStrictDoubleFunctor =
        (matesDoubleIso B).hom.transpose := by
    rw [ImplicitDoubleFunctor.transpose_toStrictDoubleFunctor]
    exact congrArg StrictDoubleFunctor.transpose
      ((representedMatesDoubleIso B).toStrictDoubleIso_hom.symm.trans
        (congrArg StrictDoubleIso.hom (representedMatesDoubleIso_toStrictDoubleIso B)))
  have h := (representedMatesDoubleIso B).hom.vertical.pathBiequivalence_counitEquiv_naturality
  rw [hhom] at h
  exact h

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
theorem verticalEvaluation_repIso_hom {a b : B}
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
  have hev := verticalEvaluation_map_heq_of_mates_map_cell_heq rfl
    (congrArg (@Quiver.Hom.toPath B (adjunctionQuiver B) a b) hrep) hcell
  exact eq_of_heq (hev.trans
    ((heq_of_eq (leftAdjointDoubleCategory.verticalRepresentation_repIso_hom l)).trans
      ((eqToHom_heq_id_dom _ _ _).trans (eqToHom_heq_id_dom _ _ _).symm)))

/-- Evaluating the inverse recursive vertical comparison gives the opposite equality map. -/
@[simp]
theorem verticalEvaluation_repIso_inv {a b : B}
    (l : @Quiver.Path B (adjunctionQuiver B) a b) :
    (verticalEvaluation B a b).map ((verticalRepresentation B).repIso l).inv =
      eqToHom (congrArg (Opposite.op : ((⟨a⟩ : Adj B) ⟶ ⟨b⟩) → _)
        (verticalRepresentation_rep B l)) := by
  have h : (verticalEvaluation B a b).mapIso ((verticalRepresentation B).repIso l) =
      eqToIso (congrArg (Opposite.op : ((⟨a⟩ : Adj B) ⟶ ⟨b⟩) → _)
        (verticalRepresentation_rep B l).symm) :=
    Iso.ext (verticalEvaluation_repIso_hom l)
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
  erw [verticalEvaluation_repIso_hom, eqToHom_unop, Adj.eqToHom_τr] at h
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
  erw [verticalEvaluation_repIso_inv, eqToHom_unop, Adj.eqToHom_τr] at h
  exact h

/-- Vertical singleton evaluation sends the generator left unitor of `R(B)` to the left
unitor in the 2-cell dual of specified adjunctions. -/
theorem verticalEvaluation_map_leftUnitor_hom {a b : B} (F : Adj.Hom a b) :
    (verticalEvaluation B a b).map
        (((rightAdjointDoubleCategory B).transpose.singletonFunctor a b).map
          (@CategoryTheory.Bicategory.leftUnitor
            (verticalRepresentation B).GeneratorBicategory _ ⟨a⟩ ⟨b⟩ F).hom) =
      (@CategoryTheory.Bicategory.leftUnitor (Co (Adj B)) _
        (Co.co ⟨a⟩) (Co.co ⟨b⟩) (Opposite.op F)).hom :=
  (eq_of_heq (verticalEvaluation_map_heq_of_mates_map_cell_heq rfl rfl
    ((representedMatesDoubleIso B).hom.vertical.map_generator_leftUnitor_heq F))).trans
    (leftAdjointDoubleCategory.verticalEvaluation_map_leftUnitor_hom F)

/-- Vertical singleton evaluation sends the generator right unitor of `R(B)` to the right
unitor in the 2-cell dual of specified adjunctions. -/
theorem verticalEvaluation_map_rightUnitor_hom {a b : B} (F : Adj.Hom a b) :
    (verticalEvaluation B a b).map
        (((rightAdjointDoubleCategory B).transpose.singletonFunctor a b).map
          (@CategoryTheory.Bicategory.rightUnitor
            (verticalRepresentation B).GeneratorBicategory _ ⟨a⟩ ⟨b⟩ F).hom) =
      (@CategoryTheory.Bicategory.rightUnitor (Co (Adj B)) _
        (Co.co ⟨a⟩) (Co.co ⟨b⟩) (Opposite.op F)).hom :=
  (eq_of_heq (verticalEvaluation_map_heq_of_mates_map_cell_heq rfl rfl
    ((representedMatesDoubleIso B).hom.vertical.map_generator_rightUnitor_heq F))).trans
    (leftAdjointDoubleCategory.verticalEvaluation_map_rightUnitor_hom F)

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
        (Opposite.op F₁) (Opposite.op F₂) (Opposite.op F₃)).hom :=
  (eq_of_heq (verticalEvaluation_map_heq_of_mates_map_cell_heq rfl rfl
    ((representedMatesDoubleIso B).hom.vertical.map_generator_associator_heq
      F₁ F₂ F₃))).trans
    (leftAdjointDoubleCategory.verticalEvaluation_map_associator_hom F₁ F₂ F₃)

/-- The vertical left unitor cell in `R(B)` is `(ρ_ F.r).hom` flanked by the right unitor of
`(𝟙 ⟨a⟩ ≫ F).r` and the inverse left unitor of `F.r`. -/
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

/-- Right-adjoint vertical evaluation sends `repCompIso` of arbitrary adjunction paths to the
reversed opposite of `Quiver.Path.evalAdjunctionComp`. -/
theorem verticalEvaluation_repCompIso_hom {a b c : B}
    (p : @Quiver.Path B (adjunctionQuiver B) a b)
    (q : @Quiver.Path B (adjunctionQuiver B) b c) :
    (verticalEvaluation B a c).map
        ((verticalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩).hom.hom =
      eqToHom (congrArg (Opposite.op : ((⟨a⟩ : Adj B) ⟶ ⟨c⟩) → _)
          (verticalRepresentation_rep B (@Quiver.Path.comp B (adjunctionQuiver B) _ _ _ p q))) ≫
        (Quiver.Path.evalAdjunctionComp p q).symm.op.hom ≫
        eqToHom (congrArg (Opposite.op : ((⟨a⟩ : Adj B) ⟶ ⟨c⟩) → _)
          (congrArg₂ (CategoryStruct.comp (obj := Adj B))
            (verticalRepresentation_rep B p).symm
            (verticalRepresentation_rep B q).symm)) := by
  have hev := verticalEvaluation_map_heq_of_mates_map_cell_heq
    (congrArg (@Quiver.Hom.toPath B (adjunctionQuiver B) a c)
      ((mates_preservesVerticalRepresentation B).map_rep
        (@Quiver.Path.comp B (adjunctionQuiver B) _ _ _ p q)))
    (congrArg (@Quiver.Hom.toPath B (adjunctionQuiver B) a c)
      (congrArg₂ (verticalRepresentation B).mul
        ((mates_preservesVerticalRepresentation B).map_rep p)
        ((mates_preservesVerticalRepresentation B).map_rep q)))
    (mates_map_verticalRepresentation_repCompIso_hom_heq p q)
  exact (conj_eqToHom_iff_heq' _ (Quiver.Path.evalAdjunctionComp p q).symm.op.hom _ _).2
    (hev.trans ((conj_eqToHom_iff_heq' _ (Quiver.Path.evalAdjunctionComp p q).symm.op.hom _ _).1
      (leftAdjointDoubleCategory.verticalEvaluation_repCompIso_hom p q)))

/-- Isomorphism form of `rightAdjointDoubleCategory.verticalEvaluation_repCompIso_hom`. -/
theorem verticalEvaluation_repCompIso {a b c : B}
    (p : @Quiver.Path B (adjunctionQuiver B) a b)
    (q : @Quiver.Path B (adjunctionQuiver B) b c) :
    (verticalEvaluation B a c).mapIso
        (((rightAdjointDoubleCategory B).transpose.singletonFunctor a c).mapIso
          ((verticalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩)) =
      eqToIso (congrArg (Opposite.op : ((⟨a⟩ : Adj B) ⟶ ⟨c⟩) → _)
          (verticalRepresentation_rep B (@Quiver.Path.comp B (adjunctionQuiver B) _ _ _ p q))) ≪≫
        (Quiver.Path.evalAdjunctionComp p q).symm.op ≪≫
        eqToIso (congrArg (Opposite.op : ((⟨a⟩ : Adj B) ⟶ ⟨c⟩) → _)
          (congrArg₂ (CategoryStruct.comp (obj := Adj B))
            (verticalRepresentation_rep B p).symm
            (verticalRepresentation_rep B q).symm)) :=
  Iso.ext (verticalEvaluation_repCompIso_hom p q)

/-- Evaluating the inverse right-adjoint vertical `repCompIso` yields the opposite of
`Quiver.Path.evalAdjunctionComp`. -/
theorem verticalEvaluation_repCompIso_inv {a b c : B}
    (p : @Quiver.Path B (adjunctionQuiver B) a b)
    (q : @Quiver.Path B (adjunctionQuiver B) b c) :
    (verticalEvaluation B a c).map
        ((verticalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩).inv.hom =
      eqToHom (congrArg (Opposite.op : ((⟨a⟩ : Adj B) ⟶ ⟨c⟩) → _)
          (congrArg₂ (CategoryStruct.comp (obj := Adj B))
            (verticalRepresentation_rep B p)
            (verticalRepresentation_rep B q))) ≫
        (Quiver.Path.evalAdjunctionComp p q).op.hom ≫
        eqToHom (congrArg (Opposite.op : ((⟨a⟩ : Adj B) ⟶ ⟨c⟩) → _)
          (verticalRepresentation_rep B
            (@Quiver.Path.comp B (adjunctionQuiver B) _ _ _ p q)).symm) := by
  have h := congrArg Iso.inv (verticalEvaluation_repCompIso (B := B) p q)
  dsimp only [StrictDoubleCategory.singletonFunctor, inducedFunctor_obj] at h
  simpa only [Functor.mapIso_inv, CategoryTheory.inducedFunctor_map, Iso.trans_inv,
    Iso.op_inv, Iso.op_hom, Iso.symm_hom, Iso.symm_inv, eqToIso.inv, Category.assoc] using h

/-- The underlying cell of the forward vertical `repCompIso` in `rightAdjointDoubleCategory`
is `(Adj.rIso (Quiver.Path.evalAdjunctionComp p q)).hom` flanked by the right-adjoint evaluation
equalities and vertical globular unitors. -/
theorem verticalRepresentation_repCompIso_hom_cell {a b c : B}
    (p : @Quiver.Path B (adjunctionQuiver B) a b)
    (q : @Quiver.Path B (adjunctionQuiver B) b c) :
    ((verticalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩).hom.hom.cell =
      (ρ_ ((verticalRepresentation B).rep
          (@Quiver.Path.comp B (adjunctionQuiver B) _ _ _ p q)).r).hom ≫
        (eqToHom (congrArg Adj.Hom.r
            (verticalRepresentation_rep B (@Quiver.Path.comp B (adjunctionQuiver B) _ _ _ p q))) ≫
          (Adj.rIso (Quiver.Path.evalAdjunctionComp p q)).hom ≫
          eqToHom (congrArg Adj.Hom.r
            (congrArg₂ (CategoryStruct.comp (obj := Adj B))
              (verticalRepresentation_rep B p)
              (verticalRepresentation_rep B q))).symm) ≫
        (λ_ (((((verticalRepresentation B).rep p : (⟨a⟩ : Adj B) ⟶ ⟨b⟩) ≫
          (verticalRepresentation B).rep q) : (⟨a⟩ : Adj B) ⟶ ⟨c⟩).r)).inv := by
  have h := verticalGlobular_cell_eq_of_verticalEvaluation_eq
    ((verticalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩).hom.hom
    (verticalRepresentation_rep B (@Quiver.Path.comp B (adjunctionQuiver B) _ _ _ p q))
    (congrArg₂ (CategoryStruct.comp (obj := Adj B))
      (verticalRepresentation_rep B p) (verticalRepresentation_rep B q))
    (Quiver.Path.evalAdjunctionComp p q).symm.op.hom
    (verticalEvaluation_repCompIso_hom p q)
  simp only [Iso.op_hom, Iso.symm_hom, Quiver.Hom.unop_op, ← Adj.rIso_hom] at h
  exact h

/-- The underlying cell of the inverse vertical `repCompIso` in `rightAdjointDoubleCategory`
is `(Adj.rIso (Quiver.Path.evalAdjunctionComp p q)).inv` flanked by the right-adjoint evaluation
equalities and vertical globular unitors. -/
theorem verticalRepresentation_repCompIso_inv_cell {a b c : B}
    (p : @Quiver.Path B (adjunctionQuiver B) a b)
    (q : @Quiver.Path B (adjunctionQuiver B) b c) :
    ((verticalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩).inv.hom.cell =
      (ρ_ (((((verticalRepresentation B).rep p : (⟨a⟩ : Adj B) ⟶ ⟨b⟩) ≫
          (verticalRepresentation B).rep q) : (⟨a⟩ : Adj B) ⟶ ⟨c⟩).r)).hom ≫
        (eqToHom (congrArg Adj.Hom.r
            (congrArg₂ (CategoryStruct.comp (obj := Adj B))
              (verticalRepresentation_rep B p)
              (verticalRepresentation_rep B q))) ≫
          (Adj.rIso (Quiver.Path.evalAdjunctionComp p q)).inv ≫
          eqToHom (congrArg Adj.Hom.r
            (verticalRepresentation_rep B
              (@Quiver.Path.comp B (adjunctionQuiver B) _ _ _ p q))).symm) ≫
        (λ_ ((verticalRepresentation B).rep
          (@Quiver.Path.comp B (adjunctionQuiver B) _ _ _ p q)).r).inv := by
  have h := verticalGlobular_cell_eq_of_verticalEvaluation_eq
    ((verticalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩).inv.hom
    (congrArg₂ (CategoryStruct.comp (obj := Adj B))
      (verticalRepresentation_rep B p) (verticalRepresentation_rep B q))
    (verticalRepresentation_rep B (@Quiver.Path.comp B (adjunctionQuiver B) _ _ _ p q))
    (Quiver.Path.evalAdjunctionComp p q).op.hom
    (verticalEvaluation_repCompIso_inv p q)
  simp only [Iso.op_hom, Quiver.Hom.unop_op, ← Adj.rIso_inv] at h
  exact h

end TauCeti.Bicategory.rightAdjointDoubleCategory
