/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Adjunction.Comparison
public import TauCeti.CategoryTheory.DoubleCategory.Expansion.Naturality
import TauCeti.CategoryTheory.DoubleCategory.Adjunction.Boundary
import TauCeti.CategoryTheory.DoubleCategory.Adjunction.Left.Bicategory
import TauCeti.CategoryTheory.DoubleCategory.Adjunction.Vertical.Pasting

/-!
# Expansion and extraction compatibility for strict double mates

For an arbitrary bicategory, reducing all four path boundaries of an adjoint square to their
representing generators acts on the evaluated ambient 2-cell only by equality transports
identifying each evaluated path with its representative.

When the ambient bicategory is strict, combining the expansion-after-extraction comparisons
with the extracted comparisons identifies the represented left- and right-adjoint path
double categories with the expansions of the ordinary adjoint-square double categories.
The represented double isomorphism of mates commutes with these comparisons as an equality
of full represented double isomorphisms, showing that the ordinary Kelly–Street isomorphism
is a specialization of the general bicategorical mates isomorphism.

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied Categorical
  Structures **34** (2026), article 26; Example 3.10, Definition 3.12, Proposition 3.13,
  and Corollary 3.14.
* G. M. Kelly and R. Street, *Review of the elements of 2-categories*, Category Seminar,
  Lecture Notes in Mathematics **420** (1974), Proposition 2.2. Vertical edges here point
  along left adjoints; their displayed vertical arrows point along right adjoints.

The mate correspondence and bicategory of specified adjunctions reuse Mathlib's
`CategoryTheory.Bicategory.mateEquiv` and `CategoryTheory.Bicategory.Adj` by Yuma Mizuno
and Joël Riou.
-/

public section

universe w v u

namespace TauCeti.Bicategory

open CategoryTheory CategoryTheory.Bicategory Quiver StrictDoubleCategory

section Arbitrary

variable {B : Type u} [CategoryTheory.Bicategory.{w, v} B]
  {a b c d : B} {p : Path a b} {q : Path c d}
  {l : @Path B (adjunctionQuiver B) a c} {r : @Path B (adjunctionQuiver B) b d}

namespace leftAdjointDoubleCategory

private theorem verticalCellEquiv_repIso_hom {b d : B} (r : @Path B (adjunctionQuiver B) b d) :
    verticalCellEquiv r
      (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ ((verticalRepresentation B).rep r))
      ((verticalRepresentation B).repIso r).hom.cell =
      eqToHom (by
        rw [Path.evalAdjunction_toPath]
        exact congrArg Adj.Hom.l (verticalRepresentation_rep B r)) := by
  exact verticalCellEquiv_eq_eqToHom_of_verticalEvaluation_map_eq B _ (by
    simpa only [Path.evalAdjunction_toPath] using verticalRepresentation_rep B r)
    (verticalRepresentation_repIso_hom r)

private theorem verticalCellEquiv_repIso_inv {a c : B} (l : @Path B (adjunctionQuiver B) a c) :
    verticalCellEquiv
      (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ ((verticalRepresentation B).rep l)) l
      ((verticalRepresentation B).repIso l).inv.cell =
      eqToHom (by
        rw [Path.evalAdjunction_toPath]
        exact congrArg Adj.Hom.l (verticalRepresentation_rep B l).symm) := by
  exact verticalCellEquiv_eq_eqToHom_of_verticalEvaluation_map_eq B _ (by
    simpa only [Path.evalAdjunction_toPath] using (verticalRepresentation_rep B l).symm)
    (verticalRepresentation_repIso_inv l)

/-- Reducing all four path boundaries of a left-adjoint square to their chosen
representatives preserves the evaluated 2-cell up to the evaluation equalities. -/
theorem cellEquiv_reduceCellEquiv
    (α : (leftAdjointDoubleCategory B).Cell p q l r) :
    cellEquiv ((horizontalRepresentation B).rep p).toPath
      ((horizontalRepresentation B).rep q).toPath
      (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ ((verticalRepresentation B).rep l))
      (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ ((verticalRepresentation B).rep r))
      ((representation B).reduceCellEquiv p q l r α) =
      eqToHom (congrArg₂ (fun x y ↦ x ≫ y)
        (horizontalRepresentation_rep p)
        (congrArg Adj.Hom.l (verticalRepresentation_rep B r))) ≫
      cellEquiv p q l r α ≫
      eqToHom (congrArg₂ (fun x y ↦ x ≫ y)
        (congrArg Adj.Hom.l (verticalRepresentation_rep B l))
        (horizontalRepresentation_rep q)).symm := by
  rw [ImplicitDoubleCategory.Representation.reduceCellEquiv_apply]
  dsimp only [representation]
  rw [cellEquiv_changeBottom, cellEquiv_changeTop, cellEquiv_changeRight, cellEquiv_changeLeft]
  -- Unfold `horizontalEvaluation` object wrappers to match `horizontalRepresentation_repIso_*`
  -- and the whiskering lemmas.
  erw [horizontalRepresentation_repIso_inv, horizontalRepresentation_repIso_hom]
  rw [verticalCellEquiv_repIso_hom, verticalCellEquiv_repIso_inv]
  erw [eqToHom_whiskerRight, eqToHom_whiskerRight, whiskerLeft_eqToHom, whiskerLeft_eqToHom]
  apply eq_of_heq
  refine HEq.trans (b := cellEquiv p q l r α) ?_
    ((eqToHom_comp_heq (cellEquiv p q l r α ≫ _) _).trans (comp_eqToHom_heq _ _)).symm
  refine (comp_eqToHom_heq _ _).trans ((eqToHom_comp_heq _ _).trans ?_)
  exact (eqToHom_comp_heq (cellEquiv p q l r α ≫ _) _).trans (comp_eqToHom_heq _ _)

end leftAdjointDoubleCategory

namespace rightAdjointDoubleCategory

private theorem mates_map_reduceCellEquiv_heq
    (β : (rightAdjointDoubleCategory B).Cell p q l r) :
    (matesDoubleIso B).hom.map
        ((leftAdjointDoubleCategory.representation B).reduceCellEquiv p q l r
          ((matesDoubleIso B).inv.map β)) ≍
      (representation B).reduceCellEquiv p q l r β := by
  let α : (leftAdjointDoubleCategory B).Cell p q l r := (matesDoubleIso B).inv.map β
  have hβ : (matesDoubleIso B).hom.map α = β := mates_map_inv_map β
  have hmap := (representedMatesDoubleIso B).hom.mapSquare_reduceCellEquiv α
  rw [ImplicitDoubleFunctor.mapSquare_def] at hmap
  have h1 : (matesDoubleIso B).hom.map
      ((leftAdjointDoubleCategory.representation B).reduceCellEquiv p q l r α) ≍
      (representedMatesDoubleIso B).hom.map
        ((leftAdjointDoubleCategory.representation B).reduceCellEquiv p q l r α) := by
    rw [representedMatesDoubleIso_hom_toImplicitDoubleFunctor]
    -- The represented mates functor has exactly the same underlying cell map.
    rfl
  have h2 : (representedMatesDoubleIso B).hom.map
      ((leftAdjointDoubleCategory.representation B).reduceCellEquiv p q l r α) ≍
      (representation B).reduceCellEquiv
        ((representedMatesDoubleIso B).hom.hMap p)
        ((representedMatesDoubleIso B).hom.hMap q)
        ((representedMatesDoubleIso B).hom.vMap l)
        ((representedMatesDoubleIso B).hom.vMap r)
        ((representedMatesDoubleIso B).hom.map α) :=
    (DoubleCategoryStruct.Cell.cast_heq
      (D := (rightAdjointDoubleCategory B).toDoubleCategoryStruct) _ _ _ _ _).symm.trans
      ((heq_of_eq hmap).trans
        (DoubleCategoryStruct.Cell.cast_heq
          (D := (rightAdjointDoubleCategory B).toDoubleCategoryStruct) _ _ _ _ _))
  have h3 : (representation B).reduceCellEquiv
      ((representedMatesDoubleIso B).hom.hMap p)
      ((representedMatesDoubleIso B).hom.hMap q)
      ((representedMatesDoubleIso B).hom.vMap l)
      ((representedMatesDoubleIso B).hom.vMap r)
      ((representedMatesDoubleIso B).hom.map α) ≍
      (representation B).reduceCellEquiv p q l r β := by
    rw [← hβ]
    have hfn : (representedMatesDoubleIso B).hom.toImplicitDoubleFunctor = matesFunctor B :=
      representedMatesDoubleIso_hom_toImplicitDoubleFunctor B
    -- Rewrite the underlying implicit double functor along `hfn` so boundary maps compute.
    change (representation B).reduceCellEquiv
      ((representedMatesDoubleIso B).hom.toImplicitDoubleFunctor.hMap p)
      ((representedMatesDoubleIso B).hom.toImplicitDoubleFunctor.hMap q)
      ((representedMatesDoubleIso B).hom.toImplicitDoubleFunctor.vMap l)
      ((representedMatesDoubleIso B).hom.toImplicitDoubleFunctor.vMap r)
      ((representedMatesDoubleIso B).hom.toImplicitDoubleFunctor.map α) ≍
      (representation B).reduceCellEquiv p q l r ((matesDoubleIso B).hom.map α)
    rw [hfn]
    -- Mates fixes objects and paths by definition; only its cell map is nonidentity.
    rfl
  exact h1.trans (h2.trans h3)

/-- Reducing all four path boundaries of a right-adjoint square acts only by equality
transports between evaluated paths and their representing generators. -/
theorem reduceCellEquiv_apply
    (β : (rightAdjointDoubleCategory B).Cell p q l r) :
    (representation B).reduceCellEquiv p q l r β =
      eqToHom (congrArg₂ (fun x y ↦ x ≫ y)
        (congrArg Adj.Hom.r (verticalRepresentation_rep B l))
        (horizontalRepresentation_rep B p)) ≫
      β ≫
      eqToHom (congrArg₂ (fun x y ↦ x ≫ y)
        (horizontalRepresentation_rep B q)
        (congrArg Adj.Hom.r (verticalRepresentation_rep B r))).symm := by
  let α : (leftAdjointDoubleCategory B).Cell p q l r := (matesDoubleIso B).inv.map β
  have hβ : (matesDoubleIso B).hom.map α = β := mates_map_inv_map β
  apply eq_of_heq
  refine (mates_map_reduceCellEquiv_heq β).symm.trans ?_
  have hm :=
    (mates_map ((leftAdjointDoubleCategory.representation B).reduceCellEquiv p q l r α)).trans
      (congrArg _ (leftAdjointDoubleCategory.cellEquiv_reduceCellEquiv α))
  have hRHS : β ≍
      eqToHom (congrArg₂ (fun x y ↦ x ≫ y)
        (congrArg Adj.Hom.r (verticalRepresentation_rep B l))
        (horizontalRepresentation_rep B p)) ≫
      β ≫
      eqToHom (congrArg₂ (fun x y ↦ x ≫ y)
        (horizontalRepresentation_rep B q)
        (congrArg Adj.Hom.r (verticalRepresentation_rep B r))).symm :=
    ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).symm
  refine HEq.trans ?_ hRHS
  have hmate : ∀ {p' : a ⟶ b} {q' : c ⟶ d} {l' : Adj.Hom a c} {r' : Adj.Hom b d}
      (hp : p' = p.eval) (hq : q' = q.eval) (hl : l' = l.evalAdjunction)
      (hr : r' = r.evalAdjunction)
      (u : p.eval ≫ r.evalAdjunction.l ⟶ l.evalAdjunction.l ≫ q.eval),
      mateEquiv l'.adj r'.adj
        (eqToHom (congrArg₂ (fun x y ↦ x ≫ y) hp (congrArg Adj.Hom.l hr)) ≫ u ≫
          eqToHom (congrArg₂ (fun x y ↦ x ≫ y) (congrArg Adj.Hom.l hl) hq).symm) ≍
        mateEquiv l.evalAdjunction.adj r.evalAdjunction.adj u := by
    intro p' q' l' r' hp hq hl hr u
    subst hp hq hl hr
    simp
  refine (heq_of_eq hm).trans ?_
  refine (hmate (leftAdjointDoubleCategory.horizontalRepresentation_rep p)
    (leftAdjointDoubleCategory.horizontalRepresentation_rep q)
    (leftAdjointDoubleCategory.verticalRepresentation_rep B l)
    (leftAdjointDoubleCategory.verticalRepresentation_rep B r)
    (leftAdjointDoubleCategory.cellEquiv p q l r α)).trans ?_
  rw [← hβ, mates_map]
  -- The local abbreviation α is the inverse mates image of β.
  rfl

end rightAdjointDoubleCategory

end Arbitrary

section Strict

variable (B : Type u) [CategoryTheory.Bicategory.{w, v} B] [Bicategory.Strict B]

namespace leftAdjointDoubleCategory

/-- Comparing the represented left-adjoint path double category with the expansion of
ordinary left-adjoint squares, via extraction and the ordinary comparison. Its boundary
maps are identity maps so forward and inverse cell maps compose directly on fixed paths. -/
abbrev expandOrdinaryIso :
    RepresentedImplicitDoubleIso (representation B)
      (ordinaryLeftAdjointDoubleCategory B).expandRepresentation :=
  (representation B).expandIso (extractOrdinaryIso B)
    (fun _ ↦ rfl) (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)

variable {B} {a b c d : B} {p : Path a b} {q : Path c d}
  {l : @Path B (adjunctionQuiver B) a c} {r : @Path B (adjunctionQuiver B) b d}

omit [Bicategory.Strict B] in
private theorem leftCellEquiv_congr_heq
    {p p' : Path a b} {q q' : Path c d}
    {l l' : @Path B (adjunctionQuiver B) a c} {r r' : @Path B (adjunctionQuiver B) b d}
    (hp : p = p') (hq : q = q') (hl : l = l') (hr : r = r')
    {x : (leftAdjointDoubleCategory B).Cell p q l r}
    {y : (leftAdjointDoubleCategory B).Cell p' q' l' r'} (hxy : x ≍ y) :
    cellEquiv p q l r x ≍ cellEquiv p' q' l' r' y := by
  subst hp hq hl hr
  cases eq_of_heq hxy
  rfl

/-- Mapping an arbitrary left-adjoint path cell across `expandOrdinaryIso` evaluates to
the same ambient 2-cell up to the strict path-evaluation equalities. -/
theorem cellEquiv_expandOrdinaryIso_hom_map
    (α : (leftAdjointDoubleCategory B).Cell p q l r) :
    ordinaryLeftAdjointDoubleCategory.cellEquiv
      (@composePath B (StrictBicategory.category B) _ _ p)
      (@composePath B (StrictBicategory.category B) _ _ q)
      (@composePath B (adjunctionCategory B) _ _ l)
      (@composePath B (adjunctionCategory B) _ _ r)
      ((expandOrdinaryIso B).hom.map α) =
      eqToHom (congrArg₂ (fun x y ↦ x ≫ y)
        (p.composePath_eq_eval)
        (congrArg Adj.Hom.l (r.composePath_eq_evalAdjunction))) ≫
      cellEquiv p q l r α ≫
      eqToHom (congrArg₂ (fun x y ↦ x ≫ y)
        (congrArg Adj.Hom.l (l.composePath_eq_evalAdjunction))
        (q.composePath_eq_eval)).symm := by
  apply (conj_eqToHom_iff_heq' _ _ _ _).2
  have hmap : (expandOrdinaryIso B).hom.map α =
      (extractOrdinaryIso B).hom.map ((representation B).expandExtractCellEquiv p q l r α) :=
    eq_of_heq ((representation B).expandIso_hom_map_heq (extractOrdinaryIso B)
      (fun _ ↦ rfl) (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl) α)
  rw [hmap]
  -- Unfold expanded-cell indexing to match `cellEquiv_extractOrdinaryIso_hom_map`.
  erw [cellEquiv_extractOrdinaryIso_hom_map]
  rw [ImplicitDoubleCategory.Representation.expandExtractCellEquiv_apply]
  refine (leftCellEquiv_congr_heq
    (congrArg Quiver.Hom.toPath ((horizontalRepresentation B).rep_eq_composePath p).symm)
    (congrArg Quiver.Hom.toPath ((horizontalRepresentation B).rep_eq_composePath q).symm)
    (congrArg (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _)
      ((verticalRepresentation B).rep_eq_composePath l).symm)
    (congrArg (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _)
      ((verticalRepresentation B).rep_eq_composePath r).symm)
    (DoubleCategoryStruct.Cell.cast_heq
      (D := (leftAdjointDoubleCategory B).toDoubleCategoryStruct) _ _ _ _ _)).trans ?_
  rw [cellEquiv_reduceCellEquiv]
  exact (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)

/-- The inverse comparison recovers the evaluated left-adjoint 2-cell up to the strict
path-evaluation equalities. -/
theorem cellEquiv_expandOrdinaryIso_inv_map
    (α : (ordinaryLeftAdjointDoubleCategory B).expand.Cell p q l r) :
    cellEquiv p q l r ((expandOrdinaryIso B).inv.map α) =
      eqToHom (congrArg₂ (fun x y ↦ x ≫ y)
        (p.composePath_eq_eval).symm
        (congrArg Adj.Hom.l (r.composePath_eq_evalAdjunction).symm)) ≫
      ordinaryLeftAdjointDoubleCategory.cellEquiv
        (@composePath B (StrictBicategory.category B) _ _ p)
        (@composePath B (StrictBicategory.category B) _ _ q)
        (@composePath B (adjunctionCategory B) _ _ l)
        (@composePath B (adjunctionCategory B) _ _ r) α ≫
      eqToHom (congrArg₂ (fun x y ↦ x ≫ y)
        (congrArg Adj.Hom.l (l.composePath_eq_evalAdjunction).symm)
        (q.composePath_eq_eval).symm).symm := by
  apply (conj_eqToHom_iff_heq' _ _ _ _).2
  have h := cellEquiv_expandOrdinaryIso_hom_map (p := p) (q := q) (l := l) (r := r)
    ((expandOrdinaryIso B).inv.map α)
  -- Unfold `expandOrdinaryIso` and `edgeCategory` to apply `expandIso_hom_map_inv_map`.
  dsimp only [expandOrdinaryIso] at h ⊢
  erw [(representation B).expandIso_hom_map_inv_map (extractOrdinaryIso B)
    (fun _ ↦ rfl) (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)] at h
  have hL : eqToHom (congrArg₂ (fun x y ↦ x ≫ y)
        (p.composePath_eq_eval)
        (congrArg Adj.Hom.l (r.composePath_eq_evalAdjunction))) ≫
      cellEquiv p q l r ((expandOrdinaryIso B).inv.map α) ≫
      eqToHom (congrArg₂ (fun x y ↦ x ≫ y)
        (congrArg Adj.Hom.l (l.composePath_eq_evalAdjunction))
        (q.composePath_eq_eval)).symm ≍
      cellEquiv p q l r ((expandOrdinaryIso B).inv.map α) :=
    (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)
  exact ((heq_of_eq h).trans hL).symm

end leftAdjointDoubleCategory

namespace rightAdjointDoubleCategory

/-- Comparing the represented right-adjoint path double category with the expansion of
ordinary right-adjoint squares, via extraction and the ordinary comparison. Its boundary
maps are identity maps so forward and inverse cell maps compose directly on fixed paths. -/
abbrev expandOrdinaryIso :
    RepresentedImplicitDoubleIso (representation B)
      (ordinaryRightAdjointDoubleCategory B).expandRepresentation :=
  (representation B).expandIso (extractOrdinaryIso B)
    (fun _ ↦ rfl) (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)

variable {B} {a b c d : B} {p : Path a b} {q : Path c d}
  {l : @Path B (adjunctionQuiver B) a c} {r : @Path B (adjunctionQuiver B) b d}

/-- Mapping an arbitrary right-adjoint path cell across `expandOrdinaryIso` retains the
same ambient 2-cell up to the strict path-evaluation equalities. -/
theorem expandOrdinaryIso_hom_map
    (β : (rightAdjointDoubleCategory B).Cell p q l r) :
    (expandOrdinaryIso B).hom.map β =
      eqToHom (congrArg₂ (fun x y ↦ x ≫ y)
        (congrArg Adj.Hom.r (l.composePath_eq_evalAdjunction))
        (p.composePath_eq_eval)) ≫
      β ≫
      eqToHom (congrArg₂ (fun x y ↦ x ≫ y)
        (q.composePath_eq_eval)
        (congrArg Adj.Hom.r (r.composePath_eq_evalAdjunction))).symm := by
  apply (conj_eqToHom_iff_heq' _ _ _ _).2
  refine ((representation B).expandIso_hom_map_heq (extractOrdinaryIso B)
    (fun _ ↦ rfl) (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl) β).trans ?_
  -- Unfold `representation`'s `edgeCategory` to match `extractOrdinaryIso_hom_map`.
  erw [extractOrdinaryIso_hom_map, Equiv.refl_apply,
    ImplicitDoubleCategory.Representation.expandExtractCellEquiv_apply]
  refine (DoubleCategoryStruct.Cell.cast_heq
    (D := (rightAdjointDoubleCategory B).toDoubleCategoryStruct) _ _ _ _ _).trans ?_
  rw [reduceCellEquiv_apply]
  exact (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)

/-- The inverse comparison recovers the evaluated right-adjoint 2-cell up to the strict
path-evaluation equalities. -/
theorem expandOrdinaryIso_inv_map
    (β : (ordinaryRightAdjointDoubleCategory B).expand.Cell p q l r) :
    (expandOrdinaryIso B).inv.map β =
      eqToHom (congrArg₂ (fun x y ↦ x ≫ y)
        (congrArg Adj.Hom.r (l.composePath_eq_evalAdjunction).symm)
        (p.composePath_eq_eval).symm) ≫
      β ≫
      eqToHom (congrArg₂ (fun x y ↦ x ≫ y)
        (q.composePath_eq_eval).symm
        (congrArg Adj.Hom.r (r.composePath_eq_evalAdjunction).symm)).symm := by
  apply (conj_eqToHom_iff_heq' _ _ _ _).2
  have h := expandOrdinaryIso_hom_map ((expandOrdinaryIso B).inv.map β)
  -- Unfold `expandOrdinaryIso` and `edgeCategory` to apply `expandIso_hom_map_inv_map`.
  dsimp only [expandOrdinaryIso] at h ⊢
  erw [(representation B).expandIso_hom_map_inv_map (extractOrdinaryIso B)
    (fun _ ↦ rfl) (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)] at h
  have hL : eqToHom (congrArg₂ (fun x y ↦ x ≫ y)
        (congrArg Adj.Hom.r (l.composePath_eq_evalAdjunction))
        (p.composePath_eq_eval)) ≫
      (expandOrdinaryIso B).inv.map β ≫
      eqToHom (congrArg₂ (fun x y ↦ x ≫ y)
        (q.composePath_eq_eval)
        (congrArg Adj.Hom.r (r.composePath_eq_evalAdjunction))).symm ≍
      (expandOrdinaryIso B).inv.map β :=
    (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)
  exact ((heq_of_eq h).trans hL).symm

end rightAdjointDoubleCategory

/-- Conjugating the extracted mates isomorphism by the ordinary comparisons recovers the
ordinary Kelly–Street isomorphism as an equality of full strict double isomorphisms. -/
@[simp]
theorem extractOrdinaryIso_symm_trans_extract_mates_trans :
    (leftAdjointDoubleCategory.extractOrdinaryIso B).symm.trans
      ((representedMatesDoubleIso B).extract.trans
        (rightAdjointDoubleCategory.extractOrdinaryIso B)) =
      ordinaryMatesDoubleIso B := by
  rw [extract_mates_trans_extractOrdinaryIso, ← StrictDoubleIso.trans_assoc,
    StrictDoubleIso.symm_trans_self, StrictDoubleIso.refl_trans]

/-- The represented mates isomorphism commutes with expansion of the ordinary comparisons
as an equality of full represented double isomorphisms. -/
theorem representedMates_trans_expandOrdinaryIso :
    (representedMatesDoubleIso B).trans (rightAdjointDoubleCategory.expandOrdinaryIso B) =
      (leftAdjointDoubleCategory.expandOrdinaryIso B).trans
        (ordinaryMatesDoubleIso B).expandRepresented := by
  -- Unfold `expandOrdinaryIso` and `representation`'s `edgeCategory` to apply `expandIso_eq_trans`.
  dsimp only [rightAdjointDoubleCategory.expandOrdinaryIso,
    leftAdjointDoubleCategory.expandOrdinaryIso]
  erw [(rightAdjointDoubleCategory.representation B).expandIso_eq_trans
      (rightAdjointDoubleCategory.extractOrdinaryIso B)
      (fun _ ↦ rfl) (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl),
    (leftAdjointDoubleCategory.representation B).expandIso_eq_trans
      (leftAdjointDoubleCategory.extractOrdinaryIso B)
      (fun _ ↦ rfl) (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)]
  erw [← RepresentedImplicitDoubleIso.trans_assoc,
    (representedMatesDoubleIso B).expandExtractIso_naturality,
    RepresentedImplicitDoubleIso.trans_assoc, RepresentedImplicitDoubleIso.trans_assoc,
    ← StrictDoubleIso.expandRepresented_trans, extract_mates_trans_extractOrdinaryIso,
    StrictDoubleIso.expandRepresented_trans]
  rfl

/-- Conjugating the expanded ordinary Kelly–Street isomorphism by `expandOrdinaryIso`
recovers the general represented mates isomorphism. -/
@[simp]
theorem expandOrdinaryIso_trans_expandRepresented_ordinaryMates_trans_symm :
    (leftAdjointDoubleCategory.expandOrdinaryIso B).trans
      ((ordinaryMatesDoubleIso B).expandRepresented.trans
        (rightAdjointDoubleCategory.expandOrdinaryIso B).symm) =
      representedMatesDoubleIso B := by
  rw [← RepresentedImplicitDoubleIso.trans_assoc, ← representedMates_trans_expandOrdinaryIso,
    RepresentedImplicitDoubleIso.trans_assoc, RepresentedImplicitDoubleIso.self_trans_symm,
    RepresentedImplicitDoubleIso.trans_refl]

/-- Conjugating the represented mates isomorphism by `expandOrdinaryIso` recovers the
expanded ordinary Kelly–Street isomorphism. -/
@[simp]
theorem expandOrdinaryIso_symm_trans_representedMates_trans :
    (leftAdjointDoubleCategory.expandOrdinaryIso B).symm.trans
      ((representedMatesDoubleIso B).trans
        (rightAdjointDoubleCategory.expandOrdinaryIso B)) =
      (ordinaryMatesDoubleIso B).expandRepresented := by
  rw [representedMates_trans_expandOrdinaryIso, ← RepresentedImplicitDoubleIso.trans_assoc,
    RepresentedImplicitDoubleIso.symm_trans_self, RepresentedImplicitDoubleIso.refl_trans]

end Strict

end TauCeti.Bicategory
