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
reversed left component and its right component, identifies the vertical path
evaluation pseudofunctor and vertical representation comparisons, and yields
the explicit reversed right-adjoint cell formulas.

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

open CategoryTheory CategoryTheory.Bicategory Quiver StrictDoubleCategory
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

/-! ### Vertical path evaluation and representation comparisons -/

/-- Evaluate the strict vertical path bicategory of `R(B)` in the 2-cell dual of specified
adjunctions, by composing the inverse mates 2-functor with left-adjoint path evaluation.
The object and arrow maps compute because they index the mapped cells. -/
@[expose]
def verticalPathEvaluation :
    (rightAdjointDoubleCategory B).VerticalBicategory ⥤ᵖ Co (Adj B) :=
  (matesDoubleIso B).inv.transpose.mapHorizontalBicategory.toPseudofunctor.comp
    (leftAdjointDoubleCategory.verticalPathEvaluation B)

@[simp]
theorem verticalPathEvaluation_obj (a : (rightAdjointDoubleCategory B).VerticalBicategory) :
    (verticalPathEvaluation B).obj a = Co.co (⟨a.obj⟩ : Adj B) := (rfl)

@[simp]
theorem verticalPathEvaluation_map {a b : (rightAdjointDoubleCategory B).VerticalBicategory}
    (p : a ⟶ b) :
    (verticalPathEvaluation B).map p = Opposite.op p.edge.evalAdjunction := (rfl)

/-- On each hom-category vertical path evaluation is `verticalEvaluation`. -/
@[simp]
theorem verticalPathEvaluation_mapFunctor
    (a b : (rightAdjointDoubleCategory B).VerticalBicategory) :
    (verticalPathEvaluation B).mapFunctor a b = verticalEvaluation B a.obj b.obj := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun p q α ↦ ?_
  -- Both functors act on `α` via `(matesDoubleIso B).inv` and left-adjoint evaluation.
  have hmap : ((verticalPathEvaluation B).mapFunctor a b).map α =
      (verticalEvaluation B a.obj b.obj).map α := (rfl)
  have h1 : (verticalEvaluation B a.obj b.obj).map α =
      eqToHom (rfl : ((verticalPathEvaluation B).mapFunctor a b).obj p =
        (verticalEvaluation B a.obj b.obj).obj p) ≫
        (verticalEvaluation B a.obj b.obj).map α ≫
        eqToHom (rfl : (verticalEvaluation B a.obj b.obj).obj q =
          ((verticalPathEvaluation B).mapFunctor a b).obj q) :=
    (Category.id_comp _).symm.trans (congrArg₂ (· ≫ ·) (eqToHom_refl _ rfl).symm
      ((Category.comp_id _).symm.trans
        (congrArg ((verticalEvaluation B a.obj b.obj).map α ≫ ·) (eqToHom_refl _ rfl).symm)))
  exact hmap.trans h1

/-- The identity comparison of `verticalPathEvaluation` is the identity 2-isomorphism. -/
@[simp]
theorem verticalPathEvaluation_mapId
    (a : (rightAdjointDoubleCategory B).VerticalBicategory) :
    (verticalPathEvaluation B).mapId a = Iso.refl _ := by
  dsimp only [verticalPathEvaluation]
  rw [Pseudofunctor.comp_mapId, StrictlyUnitaryPseudofunctor.mapId_eq_eqToIso]
  apply Iso.ext
  have hm : ((leftAdjointDoubleCategory.verticalPathEvaluation B).toPrelaxFunctor.map₂Iso
      (eqToIso (((matesDoubleIso B).inv.transpose.mapHorizontalBicategory).map_id a))).hom =
      eqToHom (congrArg (leftAdjointDoubleCategory.verticalPathEvaluation B).map
        (((matesDoubleIso B).inv.transpose.mapHorizontalBicategory).map_id a)) := by
    rw [PrelaxFunctor.map₂Iso_hom, eqToIso.hom, PrelaxFunctor.map₂_eqToHom]
  exact (Iso.trans_hom _ _).trans ((congrArg (· ≫ _) (hm.trans (eqToHom_refl _ rfl))).trans
    ((Category.id_comp _).trans (congrArg Iso.hom
      (leftAdjointDoubleCategory.verticalPathEvaluation_mapId B ⟨a.obj⟩))))

/-- The composition comparison of `verticalPathEvaluation` is the opposite inverse
adjunction path comparison. -/
@[simp]
theorem verticalPathEvaluation_mapComp
    {a b c : (rightAdjointDoubleCategory B).VerticalBicategory} (p : a ⟶ b) (q : b ⟶ c) :
    (verticalPathEvaluation B).mapComp p q =
      (Path.evalAdjunctionComp p.edge q.edge).symm.op := by
  dsimp only [verticalPathEvaluation]
  rw [Pseudofunctor.comp_mapComp, StrictPseudofunctor.mapComp_eq_eqToIso]
  apply Iso.ext
  have hm : ((leftAdjointDoubleCategory.verticalPathEvaluation B).toPrelaxFunctor.map₂Iso
      (eqToIso (((matesDoubleIso B).inv.transpose.mapHorizontalBicategory).map_comp p q))).hom =
      eqToHom (congrArg (leftAdjointDoubleCategory.verticalPathEvaluation B).map
        (((matesDoubleIso B).inv.transpose.mapHorizontalBicategory).map_comp p q)) := by
    rw [PrelaxFunctor.map₂Iso_hom, eqToIso.hom, PrelaxFunctor.map₂_eqToHom]
  exact (Iso.trans_hom _ _).trans ((congrArg (· ≫ _) (hm.trans (eqToHom_refl _ rfl))).trans
    ((Category.id_comp _).trans (congrArg Iso.hom
      (leftAdjointDoubleCategory.verticalPathEvaluation_mapComp B _ _))))

/-- Taking mates intertwines `verticalPathEvaluation` with left-adjoint path evaluation. -/
@[simp]
theorem mates_verticalPathEvaluation :
    (matesDoubleIso B).hom.transpose.mapHorizontalBicategory.toPseudofunctor.comp
      (verticalPathEvaluation B) =
        leftAdjointDoubleCategory.verticalPathEvaluation B := by
  refine Pseudofunctor.hext (fun _ ↦ rfl) (fun _ ↦ HEq.rfl)
    (fun α ↦ heq_of_eq (verticalEvaluation_mates_map B α)) (fun a ↦ heq_of_eq ?_)
    (fun p q ↦ heq_of_eq ?_)
  · rw [Pseudofunctor.comp_mapId, StrictlyUnitaryPseudofunctor.mapId_eq_eqToIso]
    apply Iso.ext
    have hm : ((verticalPathEvaluation B).toPrelaxFunctor.map₂Iso
        (eqToIso (((matesDoubleIso B).hom.transpose.mapHorizontalBicategory).map_id a))).hom =
        eqToHom (congrArg (verticalPathEvaluation B).map
          (((matesDoubleIso B).hom.transpose.mapHorizontalBicategory).map_id a)) := by
      rw [PrelaxFunctor.map₂Iso_hom, eqToIso.hom, PrelaxFunctor.map₂_eqToHom]
    exact (Iso.trans_hom _ _).trans ((congrArg (· ≫ _) (hm.trans (eqToHom_refl _ rfl))).trans
      ((Category.id_comp _).trans (congrArg Iso.hom (verticalPathEvaluation_mapId B _))))
  · rw [Pseudofunctor.comp_mapComp, StrictPseudofunctor.mapComp_eq_eqToIso]
    apply Iso.ext
    have hm : ((verticalPathEvaluation B).toPrelaxFunctor.map₂Iso
        (eqToIso (((matesDoubleIso B).hom.transpose.mapHorizontalBicategory).map_comp p q))).hom =
        eqToHom (congrArg (verticalPathEvaluation B).map
          (((matesDoubleIso B).hom.transpose.mapHorizontalBicategory).map_comp p q)) := by
      rw [PrelaxFunctor.map₂Iso_hom, eqToIso.hom, PrelaxFunctor.map₂_eqToHom]
    exact (Iso.trans_hom _ _).trans ((congrArg (· ≫ _) (hm.trans (eqToHom_refl _ rfl))).trans
      ((Category.id_comp _).trans (congrArg Iso.hom (verticalPathEvaluation_mapComp B _ _))))

/-- Evaluating the right-adjoint vertical nullary comparison gives the identity conjugate pair. -/
@[simp]
theorem verticalEvaluation_unitIso_hom (a : B) :
    (verticalEvaluation B a a).map ((verticalRepresentation B).unitIso a).hom =
      𝟙 (Opposite.op (Adj.Hom.mk (Adjunction.id a)) : ((⟨a⟩ : Adj B) ⟶ ⟨a⟩)ᵒᵖ) :=
  (verticalEvaluation_mates_map B _).trans
    (leftAdjointDoubleCategory.verticalRepresentation_unitIso_hom B a)

/-- Evaluating the inverse right-adjoint vertical nullary comparison gives the identity
conjugate pair. -/
@[simp]
theorem verticalEvaluation_unitIso_inv (a : B) :
    (verticalEvaluation B a a).map ((verticalRepresentation B).unitIso a).inv =
      𝟙 (Opposite.op (Adj.Hom.mk (Adjunction.id a)) : ((⟨a⟩ : Adj B) ⟶ ⟨a⟩)ᵒᵖ) :=
  (verticalEvaluation_mates_map B _).trans
    (leftAdjointDoubleCategory.verticalRepresentation_unitIso_inv B a)

/-- Evaluating the right-adjoint vertical binary comparison gives the identity of the
specified composite adjunction. -/
@[simp]
theorem verticalEvaluation_mulIso_hom {a b c : B} (f : Adj.Hom a b) (g : Adj.Hom b c) :
    (verticalEvaluation B a c).map ((verticalRepresentation B).mulIso f g).hom =
      𝟙 (Opposite.op (Adj.Hom.mk (f.adj.comp g.adj)) : ((⟨a⟩ : Adj B) ⟶ ⟨c⟩)ᵒᵖ) :=
  (verticalEvaluation_mates_map B _).trans
    (leftAdjointDoubleCategory.verticalRepresentation_mulIso_hom B f g)

/-- Evaluating the inverse right-adjoint vertical binary comparison gives the identity of
the specified composite adjunction. -/
@[simp]
theorem verticalEvaluation_mulIso_inv {a b c : B} (f : Adj.Hom a b) (g : Adj.Hom b c) :
    (verticalEvaluation B a c).map ((verticalRepresentation B).mulIso f g).inv =
      𝟙 (Opposite.op (Adj.Hom.mk (f.adj.comp g.adj)) : ((⟨a⟩ : Adj B) ⟶ ⟨c⟩)ᵒᵖ) :=
  (verticalEvaluation_mates_map B _).trans
    (leftAdjointDoubleCategory.verticalRepresentation_mulIso_inv B f g)

/-- Evaluating the recursive vertical comparison of `R(B)` gives the opposite equality map
identifying the evaluated adjunction with its representative. -/
@[simp]
theorem verticalEvaluation_repIso_hom {a b : B} (l : @Path B (adjunctionQuiver B) a b) :
    (verticalEvaluation B a b).map ((verticalRepresentation B).repIso l).hom =
      eqToHom (congrArg (Opposite.op : ((⟨a⟩ : Adj B) ⟶ ⟨b⟩) → _)
        (verticalRepresentation_rep B l).symm) := by
  let α := ((leftAdjointDoubleCategory.verticalRepresentation B).repIso l).hom
  have h1 : (((matesDoubleIso B).hom.verticalGlobularFunctor a b).map α).cell ≍
      ((matesDoubleIso B).hom.map α.cell).cast ((matesDoubleIso B).hom.hMap_id a)
        ((matesDoubleIso B).hom.hMap_id b) rfl rfl :=
    heq_of_eq (StrictDoubleFunctor.verticalGlobularFunctor_map_cell (matesDoubleIso B).hom α)
  have h2 := DoubleCategoryStruct.Cell.cast_heq
    (D := (rightAdjointDoubleCategory B).toDoubleCategoryStruct)
    ((matesDoubleIso B).hom.hMap_id a) ((matesDoubleIso B).hom.hMap_id b) rfl rfl
    ((matesDoubleIso B).hom.map α.cell)
  have h3 := heq_of_eq ((mates_preservesVerticalRepresentation B).map_repIso_hom l)
  have h4 := DoubleCategoryStruct.Cell.cast_heq rfl
    ((congrArg (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _)
      ((mates_preservesVerticalRepresentation B).map_rep l)).trans
      ((matesFunctor B).transpose.hMap_toPath _)).symm
    ((matesFunctor B).transpose.vMap_id a).symm ((matesFunctor B).transpose.vMap_id b).symm
    ((verticalRepresentation B).repIso ((matesFunctor B).transpose.hMap l)).hom.cell
  have hcell : (((matesDoubleIso B).hom.verticalGlobularFunctor a b).map α).cell ≍
      ((verticalRepresentation B).repIso l).hom.cell :=
    h1.trans (h2.trans (h3.trans (h4.trans
      (HEq.rfl : ((verticalRepresentation B).repIso ((matesFunctor B).transpose.hMap l)).hom.cell ≍
        ((verticalRepresentation B).repIso l).hom.cell))))
  have hmap {p q p' q' : (rightAdjointDoubleCategory B).VerticalGlobular a b}
      (hp : p = p') (hq : q = q') {γ : p ⟶ q} {γ' : p' ⟶ q'} (hc : γ.cell ≍ γ'.cell) :
      (verticalEvaluation B a b).map γ ≍ (verticalEvaluation B a b).map γ' := by
    subst hp hq
    rw [HorizontalGlobular.hom_ext (eq_of_heq hc)]
  have hq : ((matesDoubleIso B).hom.verticalGlobularFunctor a b).obj
      ⟨@Quiver.Hom.toPath B (adjunctionQuiver B) _ _
        ((leftAdjointDoubleCategory.verticalRepresentation B).rep l)⟩ =
      ⟨@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ ((verticalRepresentation B).rep l)⟩ :=
    congrArg (fun x ↦ (⟨@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ x⟩ :
      (rightAdjointDoubleCategory B).VerticalGlobular a b))
      ((leftAdjointDoubleCategory.verticalRepresentation_rep B l).trans
        (verticalRepresentation_rep B l).symm)
  have hfe : (verticalEvaluation B a b).map ((verticalRepresentation B).repIso l).hom ≍
      eqToHom (congrArg (Opposite.op : ((⟨a⟩ : Adj B) ⟶ ⟨b⟩) → _)
        (leftAdjointDoubleCategory.verticalRepresentation_rep B l).symm) :=
    (hmap rfl hq hcell).symm.trans
      (heq_of_eq ((verticalEvaluation_mates_map B α).trans
        (leftAdjointDoubleCategory.verticalRepresentation_repIso_hom l)))
  have heq_toHom {x y₁ y₂ : ((⟨a⟩ : Adj B) ⟶ ⟨b⟩)ᵒᵖ} (p₁ : x = y₁) (p₂ : x = y₂) :
      eqToHom p₁ ≍ eqToHom p₂ := by
    subst p₁ p₂
    rfl
  exact eq_of_heq (hfe.trans (heq_toHom _ _))

/-- Evaluating the inverse recursive vertical comparison of `R(B)` gives the opposite
equality map. -/
@[simp]
theorem verticalEvaluation_repIso_inv {a b : B} (l : @Path B (adjunctionQuiver B) a b) :
    (verticalEvaluation B a b).map ((verticalRepresentation B).repIso l).inv =
      eqToHom (congrArg (Opposite.op : ((⟨a⟩ : Adj B) ⟶ ⟨b⟩) → _)
        (verticalRepresentation_rep B l)) := by
  have h : (verticalEvaluation B a b).mapIso ((verticalRepresentation B).repIso l) =
      eqToIso (congrArg (Opposite.op : ((⟨a⟩ : Adj B) ⟶ ⟨b⟩) → _)
        (verticalRepresentation_rep B l).symm) :=
    Iso.ext (verticalEvaluation_repIso_hom B l)
  exact congrArg Iso.inv h

/-! ### Explicit right-adjoint cell formulas for vertical representation comparisons -/

/-- The forward vertical nullary comparison cell of `R(B)` is the right unitor followed by
the inverse left unitor on the identity `1`-cell. -/
theorem verticalRepresentation_unitIso_hom_cell (a : B) :
    ((verticalRepresentation B).unitIso a).hom.cell = (ρ_ (𝟙 a)).hom ≫ (λ_ (𝟙 a)).inv :=
  (verticalGlobular_cell_eq_of_verticalEvaluation_map_eqToHom
    ((verticalRepresentation B).unitIso a).hom rfl
    ((verticalEvaluation_unitIso_hom B a).trans (eqToHom_refl _ _).symm)).trans
    (by rw [eqToHom_refl, Category.id_comp] :
      (ρ_ (𝟙 a)).hom ≫ eqToHom (rfl : 𝟙 a = 𝟙 a) ≫ (λ_ (𝟙 a)).inv = _)

/-- The inverse vertical nullary comparison cell of `R(B)` is the right unitor followed by
the inverse left unitor on the identity `1`-cell. -/
theorem verticalRepresentation_unitIso_inv_cell (a : B) :
    ((verticalRepresentation B).unitIso a).inv.cell = (ρ_ (𝟙 a)).hom ≫ (λ_ (𝟙 a)).inv :=
  (verticalGlobular_cell_eq_of_verticalEvaluation_map_eqToHom
    ((verticalRepresentation B).unitIso a).inv rfl
    ((verticalEvaluation_unitIso_inv B a).trans (eqToHom_refl _ _).symm)).trans
    (by rw [eqToHom_refl, Category.id_comp] :
      (ρ_ (𝟙 a)).hom ≫ eqToHom (rfl : 𝟙 a = 𝟙 a) ≫ (λ_ (𝟙 a)).inv = _)

/-- The forward vertical binary comparison cell of `R(B)` is the right unitor followed by
the inverse left unitor on the reversed composite right adjoint `g.r ≫ f.r`. -/
theorem verticalRepresentation_mulIso_hom_cell {a b c : B}
    (f : Adj.Hom a b) (g : Adj.Hom b c) :
    ((verticalRepresentation B).mulIso f g).hom.cell =
      (ρ_ (g.r ≫ f.r)).hom ≫ (λ_ (g.r ≫ f.r)).inv :=
  (verticalGlobular_cell_eq_of_verticalEvaluation_map_eqToHom
    ((verticalRepresentation B).mulIso f g).hom rfl
    ((verticalEvaluation_mulIso_hom B f g).trans (eqToHom_refl _ _).symm)).trans
    (by rw [eqToHom_refl, Category.id_comp] :
      (ρ_ (g.r ≫ f.r)).hom ≫ eqToHom (rfl : g.r ≫ f.r = g.r ≫ f.r) ≫ (λ_ (g.r ≫ f.r)).inv = _)

/-- The inverse vertical binary comparison cell of `R(B)` is the right unitor followed by
the inverse left unitor on the reversed composite right adjoint `g.r ≫ f.r`. -/
theorem verticalRepresentation_mulIso_inv_cell {a b c : B}
    (f : Adj.Hom a b) (g : Adj.Hom b c) :
    ((verticalRepresentation B).mulIso f g).inv.cell =
      (ρ_ (g.r ≫ f.r)).hom ≫ (λ_ (g.r ≫ f.r)).inv :=
  (verticalGlobular_cell_eq_of_verticalEvaluation_map_eqToHom
    ((verticalRepresentation B).mulIso f g).inv rfl
    ((verticalEvaluation_mulIso_inv B f g).trans (eqToHom_refl _ _).symm)).trans
    (by rw [eqToHom_refl, Category.id_comp] :
      (ρ_ (g.r ≫ f.r)).hom ≫ eqToHom (rfl : g.r ≫ f.r = g.r ≫ f.r) ≫ (λ_ (g.r ≫ f.r)).inv = _)

/-- The forward recursive vertical comparison cell of `R(B)` is the equality transport
between evaluated right adjoints flanked by the horizontal unitors. -/
theorem verticalRepresentation_repIso_hom_cell {a b : B}
    (l : @Path B (adjunctionQuiver B) a b) :
    ((verticalRepresentation B).repIso l).hom.cell =
      (ρ_ l.evalAdjunction.r).hom ≫
        eqToHom (congrArg Adj.Hom.r (verticalRepresentation_rep B l).symm) ≫
          (λ_ ((verticalRepresentation B).rep l).r).inv :=
  verticalGlobular_cell_eq_of_verticalEvaluation_map_eqToHom
    ((verticalRepresentation B).repIso l).hom (verticalRepresentation_rep B l).symm
    (verticalEvaluation_repIso_hom B l)

/-- The inverse recursive vertical comparison cell of `R(B)` is the reversed equality
transport between evaluated right adjoints flanked by the horizontal unitors. -/
theorem verticalRepresentation_repIso_inv_cell {a b : B}
    (l : @Path B (adjunctionQuiver B) a b) :
    ((verticalRepresentation B).repIso l).inv.cell =
      (ρ_ ((verticalRepresentation B).rep l).r).hom ≫
        eqToHom (congrArg Adj.Hom.r (verticalRepresentation_rep B l)) ≫
          (λ_ l.evalAdjunction.r).inv :=
  verticalGlobular_cell_eq_of_verticalEvaluation_map_eqToHom
    ((verticalRepresentation B).repIso l).inv (verticalRepresentation_rep B l)
    (verticalEvaluation_repIso_inv B l)

/-! ### Explicit inclusion cells and generator coherence -/

/-- Insertion reinstates the horizontal unitors around the right component of the
reversed conjugate pair. -/
-- Not `@[simp]`: `verticalGeneratorInclusion_map₂` already simplifies the left-hand side.
theorem verticalGeneratorInclusion_map₂_cell {a b : Co (Adj B)} {f g : a ⟶ b} (α : f ⟶ g) :
    ((verticalGeneratorInclusion B).map₂ α).hom.cell =
      (ρ_ (Opposite.unop f).r).hom ≫ α.unop.τr ≫ (λ_ (Opposite.unop g).r).inv := by
  have hτ : ((verticalEvaluation B a.unco.obj b.unco.obj).map
      ((verticalGeneratorInclusion B).map₂ α).hom).unop.τr = α.unop.τr :=
    congrArg (fun σ ↦ σ.unop.τr)
      ((verticalGeneratorEvaluation_map₂ B _).symm.trans
        (verticalGeneratorEvaluation_verticalGeneratorInclusion_map₂ B α))
  exact (verticalGlobular_cell ((verticalGeneratorInclusion B).map₂ α).hom).trans
    (congrArg (fun σ ↦ (ρ_ (Opposite.unop f).r).hom ≫ σ ≫
      (λ_ (Opposite.unop g).r).inv) hτ)

/-- Vertical singleton evaluation sends the generator left unitor of `R(B)` to the left
unitor in the 2-cell dual of specified adjunctions. -/
theorem verticalEvaluation_map_leftUnitor_hom {a b : B} (F : Adj.Hom a b) :
    (verticalEvaluation B a b).map
        (@CategoryTheory.Bicategory.leftUnitor (verticalRepresentation B).GeneratorBicategory
          _ ⟨a⟩ ⟨b⟩ F).hom.hom =
      (@CategoryTheory.Bicategory.leftUnitor (Co (Adj B)) _
        (Co.co ⟨a⟩) (Co.co ⟨b⟩) (Opposite.op F)).hom := by
  have h := (verticalGeneratorEvaluation B).toPseudofunctor.map₂_left_unitor
    (a := ⟨a⟩) (b := ⟨b⟩) F
  simp only [StrictlyUnitaryPseudofunctor.mapId_eq_eqToIso,
    StrictPseudofunctor.mapComp_eq_eqToIso, eqToIso.hom, eqToHom_whiskerRight,
    eqToHom_trans_assoc] at h
  exact eq_of_heq ((heq_of_eq h).trans (eqToHom_comp_heq _ _))

/-- Vertical singleton evaluation sends the generator right unitor to the right
unitor in the 2-cell dual of specified adjunctions. -/
theorem verticalEvaluation_map_rightUnitor_hom {a b : B} (F : Adj.Hom a b) :
    (verticalEvaluation B a b).map
        (@CategoryTheory.Bicategory.rightUnitor (verticalRepresentation B).GeneratorBicategory
          _ ⟨a⟩ ⟨b⟩ F).hom.hom =
      (@CategoryTheory.Bicategory.rightUnitor (Co (Adj B)) _
        (Co.co ⟨a⟩) (Co.co ⟨b⟩) (Opposite.op F)).hom := by
  have h := (verticalGeneratorEvaluation B).toPseudofunctor.map₂_right_unitor
    (a := ⟨a⟩) (b := ⟨b⟩) F
  simp only [StrictlyUnitaryPseudofunctor.mapId_eq_eqToIso,
    StrictPseudofunctor.mapComp_eq_eqToIso, eqToIso.hom, whiskerLeft_eqToHom,
    eqToHom_trans_assoc] at h
  exact eq_of_heq ((heq_of_eq h).trans (eqToHom_comp_heq _ _))

/-- Vertical singleton evaluation sends the generator associator of `R(B)` to the
associator in the 2-cell dual of specified adjunctions. -/
theorem verticalEvaluation_map_associator_hom {a b c d : B}
    (F₁ : Adj.Hom a b) (F₂ : Adj.Hom b c) (F₃ : Adj.Hom c d) :
    (verticalEvaluation B a d).map
        (@CategoryTheory.Bicategory.associator (verticalRepresentation B).GeneratorBicategory
          _ ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩ F₁ F₂ F₃).hom.hom =
      (@CategoryTheory.Bicategory.associator (Co (Adj B)) _
        (Co.co ⟨a⟩) (Co.co ⟨b⟩) (Co.co ⟨c⟩) (Co.co ⟨d⟩)
        (Opposite.op F₁) (Opposite.op F₂) (Opposite.op F₃)).hom := by
  have h := (verticalGeneratorEvaluation B).toPseudofunctor.map₂_associator
    (a := ⟨a⟩) (b := ⟨b⟩) (c := ⟨c⟩) (d := ⟨d⟩) F₁ F₂ F₃
  simp only [StrictPseudofunctor.mapComp_eq_eqToIso, eqToIso.hom, eqToIso.inv,
    eqToHom_whiskerRight, whiskerLeft_eqToHom, eqToHom_trans_assoc, eqToHom_trans] at h
  exact eq_of_heq ((heq_of_eq h).trans
    ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)))

/-- Taking mates sends the vertical left-unitor cell of `L(B)` to that of `R(B)`. -/
theorem mates_map_verticalLeftUnitor_hom {a b : B} (F : Adj.Hom a b) :
    (matesDoubleIso B).hom.map
        (((leftAdjointDoubleCategory B).transpose.singletonFunctor a b).map
          (@CategoryTheory.Bicategory.leftUnitor
            (leftAdjointDoubleCategory.verticalRepresentation B).GeneratorBicategory
            _ ⟨a⟩ ⟨b⟩ F).hom).cell =
      (((rightAdjointDoubleCategory B).transpose.singletonFunctor a b).map
        (@CategoryTheory.Bicategory.leftUnitor
          (verticalRepresentation B).GeneratorBicategory _ ⟨a⟩ ⟨b⟩ F).hom).cell :=
  mates_map_cell_eq_of_verticalEvaluation_eq B _ _
    ((leftAdjointDoubleCategory.verticalEvaluation_map_leftUnitor_hom F).trans
      (verticalEvaluation_map_leftUnitor_hom B F).symm)

/-- Taking mates sends the vertical right-unitor cell of `L(B)` to that of `R(B)`. -/
theorem mates_map_verticalRightUnitor_hom {a b : B} (F : Adj.Hom a b) :
    (matesDoubleIso B).hom.map
        (((leftAdjointDoubleCategory B).transpose.singletonFunctor a b).map
          (@CategoryTheory.Bicategory.rightUnitor
            (leftAdjointDoubleCategory.verticalRepresentation B).GeneratorBicategory
            _ ⟨a⟩ ⟨b⟩ F).hom).cell =
      (((rightAdjointDoubleCategory B).transpose.singletonFunctor a b).map
        (@CategoryTheory.Bicategory.rightUnitor
          (verticalRepresentation B).GeneratorBicategory _ ⟨a⟩ ⟨b⟩ F).hom).cell :=
  mates_map_cell_eq_of_verticalEvaluation_eq B _ _
    ((leftAdjointDoubleCategory.verticalEvaluation_map_rightUnitor_hom F).trans
      (verticalEvaluation_map_rightUnitor_hom B F).symm)

/-- The vertical left-unitor cell of `R(B)` evaluates to the right unitor of `F.r` flanked
by the vertical globular unitors. -/
theorem verticalLeftUnitor_hom_cell {a b : B} (F : Adj.Hom a b) :
    (((rightAdjointDoubleCategory B).transpose.singletonFunctor a b).map
        (@CategoryTheory.Bicategory.leftUnitor
          (verticalRepresentation B).GeneratorBicategory _ ⟨a⟩ ⟨b⟩ F).hom).cell =
      (ρ_ (𝟙 (⟨a⟩ : Adj B) ≫ F : (⟨a⟩ : Adj B) ⟶ ⟨b⟩).r).hom ≫
        (ρ_ F.r).hom ≫ (λ_ F.r).inv := by
  have hτ : ((verticalEvaluation B a b).map
      (@CategoryTheory.Bicategory.leftUnitor (verticalRepresentation B).GeneratorBicategory
        _ ⟨a⟩ ⟨b⟩ F).hom.hom).unop.τr = (ρ_ F.r).hom :=
    (congrArg (fun σ ↦ σ.unop.τr) (verticalEvaluation_map_leftUnitor_hom B F)).trans
      ((congrArg Adj.Hom₂.τr
        (Co.unop_leftUnitor_hom (a := Co.co (⟨a⟩ : Adj B)) (b := Co.co (⟨b⟩ : Adj B))
          (Opposite.op F))).trans (Adj.leftUnitor_inv_τr F))
  exact (verticalGlobular_cell (@CategoryTheory.Bicategory.leftUnitor
    (verticalRepresentation B).GeneratorBicategory _ ⟨a⟩ ⟨b⟩ F).hom.hom).trans
    (congrArg (fun σ ↦ (ρ_ (𝟙 (⟨a⟩ : Adj B) ≫ F : (⟨a⟩ : Adj B) ⟶ ⟨b⟩).r).hom ≫ σ ≫
      (λ_ F.r).inv) hτ)

/-- The vertical right-unitor cell of `R(B)` evaluates to the left unitor of `F.r` flanked
by the vertical globular unitors. -/
theorem verticalRightUnitor_hom_cell {a b : B} (F : Adj.Hom a b) :
    (((rightAdjointDoubleCategory B).transpose.singletonFunctor a b).map
        (@CategoryTheory.Bicategory.rightUnitor
          (verticalRepresentation B).GeneratorBicategory _ ⟨a⟩ ⟨b⟩ F).hom).cell =
      (ρ_ (F ≫ 𝟙 (⟨b⟩ : Adj B) : (⟨a⟩ : Adj B) ⟶ ⟨b⟩).r).hom ≫
        (λ_ F.r).hom ≫ (λ_ F.r).inv := by
  have hτ : ((verticalEvaluation B a b).map
      (@CategoryTheory.Bicategory.rightUnitor (verticalRepresentation B).GeneratorBicategory
        _ ⟨a⟩ ⟨b⟩ F).hom.hom).unop.τr = (λ_ F.r).hom :=
    (congrArg (fun σ ↦ σ.unop.τr) (verticalEvaluation_map_rightUnitor_hom B F)).trans
      ((congrArg Adj.Hom₂.τr
        (Co.unop_rightUnitor_hom (a := Co.co (⟨a⟩ : Adj B)) (b := Co.co (⟨b⟩ : Adj B))
          (Opposite.op F))).trans (Adj.rightUnitor_inv_τr F))
  exact (verticalGlobular_cell (@CategoryTheory.Bicategory.rightUnitor
    (verticalRepresentation B).GeneratorBicategory _ ⟨a⟩ ⟨b⟩ F).hom.hom).trans
    (congrArg (fun σ ↦ (ρ_ (F ≫ 𝟙 (⟨b⟩ : Adj B) : (⟨a⟩ : Adj B) ⟶ ⟨b⟩).r).hom ≫ σ ≫
      (λ_ F.r).inv) hτ)

end TauCeti.Bicategory.rightAdjointDoubleCategory
