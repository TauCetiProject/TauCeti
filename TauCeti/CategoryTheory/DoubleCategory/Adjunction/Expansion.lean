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

private theorem eqToHom_congr_heq {x y : B} {a₁ a₂ b₁ b₂ : x ⟶ y}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (h₁ : a₁ = b₁) (h₂ : a₂ = b₂) :
    eqToHom h₁ ≍ eqToHom h₂ := by
  subst ha hb; rfl

private theorem eqToHom_τl {x y : Adj B} {f g : x ⟶ y} (e : f = g) :
    (eqToHom e).τl = eqToHom (congrArg Adj.Hom.l e) := by
  subst e; rfl

private theorem horizontalEvaluation_repIso_inv {a b : B} (p : Path a b) :
    (horizontalEvaluation B a b).map ((horizontalRepresentation B).repIso p).inv =
      eqToHom (by
        rw [horizontalEvaluation_obj, horizontalEvaluation_obj, Path.eval_toPath,
          horizontalRepresentation_rep p]) := by
  apply eq_of_heq
  exact (heq_of_eq (horizontalRepresentation_repIso_inv p)).trans
    (eqToHom_congr_heq
      ((Path.eval_toPath _).symm.trans (horizontalEvaluation_obj _).symm)
      (horizontalEvaluation_obj { edge := p }).symm _ _)

private theorem horizontalEvaluation_repIso_hom {c d : B} (q : Path c d) :
    (horizontalEvaluation B c d).map ((horizontalRepresentation B).repIso q).hom =
      eqToHom (by
        rw [horizontalEvaluation_obj, horizontalEvaluation_obj, Path.eval_toPath,
          horizontalRepresentation_rep q]) := by
  apply eq_of_heq
  exact (heq_of_eq (horizontalRepresentation_repIso_hom q)).trans
    (eqToHom_congr_heq
      (horizontalEvaluation_obj { edge := q }).symm
      ((Path.eval_toPath _).symm.trans (horizontalEvaluation_obj _).symm) _ _)

private theorem verticalCellEquiv_repIso_hom {b d : B} (r : @Path B (adjunctionQuiver B) b d) :
    verticalCellEquiv r
      (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ ((verticalRepresentation B).rep r))
      ((verticalRepresentation B).repIso r).hom.cell =
      eqToHom (by
        rw [Path.evalAdjunction_toPath]
        exact congrArg Adj.Hom.l (verticalRepresentation_rep B r)) := by
  have h := congrArg (fun σ ↦ σ.unop.τl) (verticalRepresentation_repIso_hom r)
  -- Match the vertical-evaluation morphism inside `VerticalGlobular.homEquiv` up to `Adj.Hom`.
  erw [verticalEvaluation_map_τl, VerticalGlobular.homEquiv_apply, eqToHom_unop] at h
  exact h.trans ((eqToHom_τl _).trans (by
    apply eq_of_heq
    exact eqToHom_congr_heq (by simp) (by simp) _ _))

private theorem verticalCellEquiv_repIso_inv {a c : B} (l : @Path B (adjunctionQuiver B) a c) :
    verticalCellEquiv
      (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ ((verticalRepresentation B).rep l)) l
      ((verticalRepresentation B).repIso l).inv.cell =
      eqToHom (by
        rw [Path.evalAdjunction_toPath]
        exact congrArg Adj.Hom.l (verticalRepresentation_rep B l).symm) := by
  have h := congrArg (fun σ ↦ σ.unop.τl) (verticalRepresentation_repIso_inv l)
  -- Match the inverse vertical-evaluation morphism inside `VerticalGlobular.homEquiv`.
  erw [verticalEvaluation_map_τl, VerticalGlobular.homEquiv_apply, eqToHom_unop] at h
  exact h.trans ((eqToHom_τl _).trans (by
    apply eq_of_heq
    exact eqToHom_congr_heq (by simp) (by simp) _ _))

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
  rw [horizontalEvaluation_repIso_inv, horizontalEvaluation_repIso_hom,
    verticalCellEquiv_repIso_hom, verticalCellEquiv_repIso_inv]
  simp only [eqToHom_whiskerRight, whiskerLeft_eqToHom]
  -- Match the remaining bottom whisker up to unfolding `horizontalEvaluation`.
  erw [whiskerLeft_eqToHom]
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
  rfl

end rightAdjointDoubleCategory

end Arbitrary

section Strict

section Helpers

universe u₁ h₁ v₁ s₁

private theorem mapPath_id_eq {O : Type u₁} {Q : Quiver.{h₁} O} {a b : O}
    (p : @Quiver.Path O Q a b) :
    @Prefunctor.mapPath O Q O Q
      (@Prefunctor.mk O Q O Q id (fun {_ _} f ↦ f)) a b p = p := by
  induction p with
  | nil => rfl
  | cons p f ih => exact congrArg (fun x ↦ x.cons f) ih

private theorem hId_heq {O : Type u₁} {H : Quiver.{h₁} O} {V : Quiver.{v₁} O}
    (D : ImplicitDoubleCategory.{s₁} O H V)
    {a a' b b' : O} (ha : a' = a) (hb : b' = b)
    {l : @Quiver.Path O V a b} {l' : @Quiver.Path O V a' b'} (hl : l' ≍ l) :
    D.hId l' ≍ D.hId l := by
  subst ha hb; cases hl; rfl

private theorem vId_heq {O : Type u₁} {H : Quiver.{h₁} O} {V : Quiver.{v₁} O}
    (D : ImplicitDoubleCategory.{s₁} O H V)
    {a a' b b' : O} (ha : a' = a) (hb : b' = b)
    {p : @Quiver.Path O H a b} {p' : @Quiver.Path O H a' b'} (hp : p' ≍ p) :
    D.vId p' ≍ D.vId p := by
  subst ha hb; cases hp; rfl

private theorem hComp_heq {O : Type u₁} {H : Quiver.{h₁} O} {V : Quiver.{v₁} O}
    (D : ImplicitDoubleCategory.{s₁} O H V)
    {a a' b b' c c' d d' e e' f f' : O}
    (ha : a' = a) (hb : b' = b) (hc : c' = c) (hd : d' = d) (he : e' = e) (hf : f' = f)
    {p : @Quiver.Path O H a b} {p' : @Quiver.Path O H a' b'}
    {q : @Quiver.Path O H b c} {q' : @Quiver.Path O H b' c'}
    {r : @Quiver.Path O H d e} {r' : @Quiver.Path O H d' e'}
    {t : @Quiver.Path O H e f} {t' : @Quiver.Path O H e' f'}
    {l : @Quiver.Path O V a d} {l' : @Quiver.Path O V a' d'}
    {m : @Quiver.Path O V b e} {m' : @Quiver.Path O V b' e'}
    {n : @Quiver.Path O V c f} {n' : @Quiver.Path O V c' f'}
    (hp : p' ≍ p) (hq : q' ≍ q) (hr : r' ≍ r) (ht : t' ≍ t)
    (hl : l' ≍ l) (hm : m' ≍ m) (hn : n' ≍ n)
    {α' : D.Cell p' r' l' m'} {α : D.Cell p r l m}
    {β' : D.Cell q' t' m' n'} {β : D.Cell q t m n}
    (hα : α' ≍ α) (hβ : β' ≍ β) :
    D.hComp α' β' ≍ D.hComp α β := by
  subst ha hb hc hd he hf
  cases hp; cases hq; cases hr; cases ht; cases hl; cases hm; cases hn
  cases eq_of_heq hα; cases eq_of_heq hβ
  rfl

private theorem vComp_heq {O : Type u₁} {H : Quiver.{h₁} O} {V : Quiver.{v₁} O}
    (D : ImplicitDoubleCategory.{s₁} O H V)
    {a a' b b' c c' d d' e e' f f' : O}
    (ha : a' = a) (hb : b' = b) (hc : c' = c) (hd : d' = d) (he : e' = e) (hf : f' = f)
    {p : @Quiver.Path O H a b} {p' : @Quiver.Path O H a' b'}
    {q : @Quiver.Path O H c d} {q' : @Quiver.Path O H c' d'}
    {r : @Quiver.Path O H e f} {r' : @Quiver.Path O H e' f'}
    {l : @Quiver.Path O V a c} {l' : @Quiver.Path O V a' c'}
    {m : @Quiver.Path O V b d} {m' : @Quiver.Path O V b' d'}
    {n : @Quiver.Path O V c e} {n' : @Quiver.Path O V c' e'}
    {t : @Quiver.Path O V d f} {t' : @Quiver.Path O V d' f'}
    (hp : p' ≍ p) (hq : q' ≍ q) (hr : r' ≍ r)
    (hl : l' ≍ l) (hm : m' ≍ m) (hn : n' ≍ n) (ht : t' ≍ t)
    {α' : D.Cell p' q' l' m'} {α : D.Cell p q l m}
    {β' : D.Cell q' r' n' t'} {β : D.Cell q r n t}
    (hα : α' ≍ α) (hβ : β' ≍ β) :
    D.vComp α' β' ≍ D.vComp α β := by
  subst ha hb hc hd he hf
  cases hp; cases hq; cases hr; cases hl; cases hm; cases hn; cases ht
  cases eq_of_heq hα; cases eq_of_heq hβ
  rfl

private theorem unitIso_cell_heq {O : Type u₁} {H : Quiver.{h₁} O} {V : Quiver.{v₁} O}
    {D : ImplicitDoubleCategory.{s₁} O H V} (S : D.HorizontalRepresentation)
    {a a' : O} (ha : a' = a) :
    (S.unitIso a').hom.cell ≍ (S.unitIso a).hom.cell := by
  subst ha; rfl

private theorem mulIso_cell_heq {O : Type u₁} {H : Quiver.{h₁} O} {V : Quiver.{v₁} O}
    {D : ImplicitDoubleCategory.{s₁} O H V} (S : D.HorizontalRepresentation)
    {a a' b b' c c' : O} (ha : a' = a) (hb : b' = b) (hc : c' = c)
    {f : @Quiver.Hom O H a b} {f' : @Quiver.Hom O H a' b'}
    {g : @Quiver.Hom O H b c} {g' : @Quiver.Hom O H b' c'}
    (hf : f' ≍ f) (hg : g' ≍ g) :
    (S.mulIso f' g').hom.cell ≍ (S.mulIso f g).hom.cell := by
  subst ha hb hc; cases hf; cases hg; rfl

private theorem mul_heq {O : Type u₁} {H : Quiver.{h₁} O} {V : Quiver.{v₁} O}
    {D : ImplicitDoubleCategory.{s₁} O H V} (S : D.HorizontalRepresentation)
    {a a' b b' c c' : O} (ha : a' = a) (hb : b' = b) (hc : c' = c)
    {f : @Quiver.Hom O H a b} {f' : @Quiver.Hom O H a' b'}
    {g : @Quiver.Hom O H b c} {g' : @Quiver.Hom O H b' c'}
    (hf : f' ≍ f) (hg : g' ≍ g) :
    S.mul f' g' ≍ S.mul f g := by
  subst ha hb hc; cases hf; cases hg; rfl

private theorem functor_hId_from_heq {O : Type u₁} {H : Quiver.{h₁} O} {V : Quiver.{v₁} O}
    {D₁ : ImplicitDoubleCategory.{s₁} O H V} {R₁ : D₁.Representation}
    {D₂ : ImplicitDoubleCategory.{s₁} O H V} {R₂ : D₂.Representation}
    (E : RepresentedImplicitDoubleFunctor R₁ R₂)
    (hobj : ∀ a, E.obj a = a) (hvMap : ∀ {a b} (l : @Quiver.Path O V a b), E.vMap l ≍ l)
    {φ : ∀ {a b c d : O} {p : @Quiver.Path O H a b} {q : @Quiver.Path O H c d}
      {l : @Quiver.Path O V a c} {r : @Quiver.Path O V b d}, D₁.Cell p q l r → D₂.Cell p q l r}
    (hφ : ∀ {a b c d : O} {p : @Quiver.Path O H a b} {q : @Quiver.Path O H c d}
      {l : @Quiver.Path O V a c} {r : @Quiver.Path O V b d} (α : D₁.Cell p q l r), φ α ≍ E.map α)
    {a b : O} (l : @Quiver.Path O V a b) :
    φ (D₁.hId l) = D₂.hId l := by
  apply eq_of_heq
  refine (hφ _).trans ((heq_of_eq (E.map_hId l)).trans ?_)
  refine (DoubleCategoryStruct.Cell.cast_heq (D := D₂.toDoubleCategoryStruct) _ _ _ _ _).trans ?_
  exact hId_heq D₂ (hobj _) (hobj _) (hvMap l)

private theorem functor_vId_from_heq {O : Type u₁} {H : Quiver.{h₁} O} {V : Quiver.{v₁} O}
    {D₁ : ImplicitDoubleCategory.{s₁} O H V} {R₁ : D₁.Representation}
    {D₂ : ImplicitDoubleCategory.{s₁} O H V} {R₂ : D₂.Representation}
    (E : RepresentedImplicitDoubleFunctor R₁ R₂)
    (hobj : ∀ a, E.obj a = a) (hhMap : ∀ {a b} (p : @Quiver.Path O H a b), E.hMap p ≍ p)
    {φ : ∀ {a b c d : O} {p : @Quiver.Path O H a b} {q : @Quiver.Path O H c d}
      {l : @Quiver.Path O V a c} {r : @Quiver.Path O V b d}, D₁.Cell p q l r → D₂.Cell p q l r}
    (hφ : ∀ {a b c d : O} {p : @Quiver.Path O H a b} {q : @Quiver.Path O H c d}
      {l : @Quiver.Path O V a c} {r : @Quiver.Path O V b d} (α : D₁.Cell p q l r), φ α ≍ E.map α)
    {a b : O} (p : @Quiver.Path O H a b) :
    φ (D₁.vId p) = D₂.vId p := by
  apply eq_of_heq
  refine (hφ _).trans ((heq_of_eq (E.map_vId p)).trans ?_)
  refine (DoubleCategoryStruct.Cell.cast_heq (D := D₂.toDoubleCategoryStruct) _ _ _ _ _).trans ?_
  exact vId_heq D₂ (hobj _) (hobj _) (hhMap p)

private theorem functor_hComp_from_heq {O : Type u₁} {H : Quiver.{h₁} O} {V : Quiver.{v₁} O}
    {D₁ : ImplicitDoubleCategory.{s₁} O H V} {R₁ : D₁.Representation}
    {D₂ : ImplicitDoubleCategory.{s₁} O H V} {R₂ : D₂.Representation}
    (E : RepresentedImplicitDoubleFunctor R₁ R₂)
    (hobj : ∀ a, E.obj a = a)
    (hhMap : ∀ {a b} (p : @Quiver.Path O H a b), E.hMap p ≍ p)
    (hvMap : ∀ {a b} (l : @Quiver.Path O V a b), E.vMap l ≍ l)
    {φ : ∀ {a b c d : O} {p : @Quiver.Path O H a b} {q : @Quiver.Path O H c d}
      {l : @Quiver.Path O V a c} {r : @Quiver.Path O V b d}, D₁.Cell p q l r → D₂.Cell p q l r}
    (hφ : ∀ {a b c d : O} {p : @Quiver.Path O H a b} {q : @Quiver.Path O H c d}
      {l : @Quiver.Path O V a c} {r : @Quiver.Path O V b d} (α : D₁.Cell p q l r), φ α ≍ E.map α)
    {a b c d e' f : O} {p : @Quiver.Path O H a b} {q : @Quiver.Path O H b c}
    {r : @Quiver.Path O H d e'} {t : @Quiver.Path O H e' f}
    {l : @Quiver.Path O V a d} {m : @Quiver.Path O V b e'} {n : @Quiver.Path O V c f}
    (α : D₁.Cell p r l m) (β : D₁.Cell q t m n) :
    φ (D₁.hComp α β) = D₂.hComp (φ α) (φ β) := by
  apply eq_of_heq
  refine (hφ _).trans ((heq_of_eq (E.map_hComp α β)).trans ?_)
  refine (DoubleCategoryStruct.Cell.cast_heq (D := D₂.toDoubleCategoryStruct) _ _ _ _ _).trans ?_
  exact hComp_heq D₂ (hobj a) (hobj b) (hobj c) (hobj d) (hobj e') (hobj f)
    (hhMap p) (hhMap q) (hhMap r) (hhMap t) (hvMap l) (hvMap m) (hvMap n)
    (hφ α).symm (hφ β).symm

private theorem functor_vComp_from_heq {O : Type u₁} {H : Quiver.{h₁} O} {V : Quiver.{v₁} O}
    {D₁ : ImplicitDoubleCategory.{s₁} O H V} {R₁ : D₁.Representation}
    {D₂ : ImplicitDoubleCategory.{s₁} O H V} {R₂ : D₂.Representation}
    (E : RepresentedImplicitDoubleFunctor R₁ R₂)
    (hobj : ∀ a, E.obj a = a)
    (hhMap : ∀ {a b} (p : @Quiver.Path O H a b), E.hMap p ≍ p)
    (hvMap : ∀ {a b} (l : @Quiver.Path O V a b), E.vMap l ≍ l)
    {φ : ∀ {a b c d : O} {p : @Quiver.Path O H a b} {q : @Quiver.Path O H c d}
      {l : @Quiver.Path O V a c} {r : @Quiver.Path O V b d}, D₁.Cell p q l r → D₂.Cell p q l r}
    (hφ : ∀ {a b c d : O} {p : @Quiver.Path O H a b} {q : @Quiver.Path O H c d}
      {l : @Quiver.Path O V a c} {r : @Quiver.Path O V b d} (α : D₁.Cell p q l r), φ α ≍ E.map α)
    {a b c d e' f : O} {p : @Quiver.Path O H a b} {q : @Quiver.Path O H c d}
    {r : @Quiver.Path O H e' f} {l : @Quiver.Path O V a c} {m : @Quiver.Path O V b d}
    {n : @Quiver.Path O V c e'} {t : @Quiver.Path O V d f}
    (α : D₁.Cell p q l m) (β : D₁.Cell q r n t) :
    φ (D₁.vComp α β) = D₂.vComp (φ α) (φ β) := by
  apply eq_of_heq
  refine (hφ _).trans ((heq_of_eq (E.map_vComp α β)).trans ?_)
  refine (DoubleCategoryStruct.Cell.cast_heq (D := D₂.toDoubleCategoryStruct) _ _ _ _ _).trans ?_
  exact vComp_heq D₂ (hobj a) (hobj b) (hobj c) (hobj d) (hobj e') (hobj f)
    (hhMap p) (hhMap q) (hhMap r) (hvMap l) (hvMap m) (hvMap n) (hvMap t)
    (hφ α).symm (hφ β).symm

private theorem preservesHorizontal_from_heq
    {O : Type u₁} {H : Quiver.{h₁} O} {V : Quiver.{v₁} O}
    {D₁ : ImplicitDoubleCategory.{s₁} O H V} {R₁ : D₁.Representation}
    {D₂ : ImplicitDoubleCategory.{s₁} O H V} {R₂ : D₂.Representation}
    (E : RepresentedImplicitDoubleFunctor R₁ R₂)
    (hobj : ∀ a, E.obj a = a) (hhGen : ∀ {a b} (f : @Quiver.Hom O H a b), E.hGenerator f ≍ f)
    {φ : ∀ {a b c d : O} {p : @Quiver.Path O H a b} {q : @Quiver.Path O H c d}
      {l : @Quiver.Path O V a c} {r : @Quiver.Path O V b d}, D₁.Cell p q l r ≃ D₂.Cell p q l r}
    {hHId : ∀ {a b} (l : @Quiver.Path O V a b), φ (D₁.hId l) = D₂.hId l}
    {hVId : ∀ {a b} (p : @Quiver.Path O H a b), φ (D₁.vId p) = D₂.vId p}
    {hHComp : ∀ {a b c d e' f : O} {p : @Quiver.Path O H a b} {q : @Quiver.Path O H b c}
      {r : @Quiver.Path O H d e'} {t : @Quiver.Path O H e' f}
      {l : @Quiver.Path O V a d} {m : @Quiver.Path O V b e'} {n : @Quiver.Path O V c f}
      (α : D₁.Cell p r l m) (β : D₁.Cell q t m n), φ (D₁.hComp α β) = D₂.hComp (φ α) (φ β)}
    {hVComp : ∀ {a b c d e' f : O} {p : @Quiver.Path O H a b} {q : @Quiver.Path O H c d}
      {r : @Quiver.Path O H e' f} {l : @Quiver.Path O V a c} {m : @Quiver.Path O V b d}
      {n : @Quiver.Path O V c e'} {t : @Quiver.Path O V d f}
      (α : D₁.Cell p q l m) (β : D₁.Cell q r n t), φ (D₁.vComp α β) = D₂.vComp (φ α) (φ β)}
    (hφ : ∀ {a b c d : O} {p : @Quiver.Path O H a b} {q : @Quiver.Path O H c d}
      {l : @Quiver.Path O V a c} {r : @Quiver.Path O V b d} (α : D₁.Cell p q l r), φ α ≍ E.map α) :
    ImplicitDoubleFunctor.PreservesHorizontalRepresentation
      (ImplicitDoubleFunctor.ofCellEquiv φ hHId hVId hHComp hVComp)
      R₁.horizontal R₂.horizontal where
  map_unit a := eq_of_heq ((hhGen _).symm.trans ((heq_of_eq (E.horizontal.map_unit a)).trans
    (congr_arg_heq R₂.horizontal.unit (hobj a))))
  map_mul f g := eq_of_heq ((hhGen _).symm.trans ((heq_of_eq (E.horizontal.map_mul f g)).trans
    (mul_heq R₂.horizontal (hobj _) (hobj _) (hobj _) (hhGen f) (hhGen g))))
  map_unitIso_hom a := by
    apply eq_of_heq
    refine (hφ _).trans ((heq_of_eq (E.horizontal.map_unitIso_hom a)).trans ?_)
    refine (DoubleCategoryStruct.Cell.cast_heq (D := D₂.toDoubleCategoryStruct) _ _ _ _ _).trans ?_
    exact (unitIso_cell_heq R₂.horizontal (hobj a)).trans
      (DoubleCategoryStruct.Cell.cast_heq (D := D₂.toDoubleCategoryStruct) _ _ _ _ _).symm
  map_mulIso_hom f g := by
    apply eq_of_heq
    refine (hφ _).trans ((heq_of_eq (E.horizontal.map_mulIso_hom f g)).trans ?_)
    refine (DoubleCategoryStruct.Cell.cast_heq (D := D₂.toDoubleCategoryStruct) _ _ _ _ _).trans ?_
    exact (mulIso_cell_heq R₂.horizontal (hobj _) (hobj _) (hobj _)
      (hhGen f) (hhGen g)).trans
      (DoubleCategoryStruct.Cell.cast_heq (D := D₂.toDoubleCategoryStruct) _ _ _ _ _).symm

private theorem preservesVertical_from_heq
    {O : Type u₁} {H : Quiver.{h₁} O} {V : Quiver.{v₁} O}
    {D₁ : ImplicitDoubleCategory.{s₁} O H V} {R₁ : D₁.Representation}
    {D₂ : ImplicitDoubleCategory.{s₁} O H V} {R₂ : D₂.Representation}
    (E : RepresentedImplicitDoubleFunctor R₁ R₂)
    (hobj : ∀ a, E.obj a = a) (hvGen : ∀ {a b} (f : @Quiver.Hom O V a b), E.vGenerator f ≍ f)
    {φ : ∀ {a b c d : O} {p : @Quiver.Path O H a b} {q : @Quiver.Path O H c d}
      {l : @Quiver.Path O V a c} {r : @Quiver.Path O V b d}, D₁.Cell p q l r ≃ D₂.Cell p q l r}
    {hHId : ∀ {a b} (l : @Quiver.Path O V a b), φ (D₁.hId l) = D₂.hId l}
    {hVId : ∀ {a b} (p : @Quiver.Path O H a b), φ (D₁.vId p) = D₂.vId p}
    {hHComp : ∀ {a b c d e' f : O} {p : @Quiver.Path O H a b} {q : @Quiver.Path O H b c}
      {r : @Quiver.Path O H d e'} {t : @Quiver.Path O H e' f}
      {l : @Quiver.Path O V a d} {m : @Quiver.Path O V b e'} {n : @Quiver.Path O V c f}
      (α : D₁.Cell p r l m) (β : D₁.Cell q t m n), φ (D₁.hComp α β) = D₂.hComp (φ α) (φ β)}
    {hVComp : ∀ {a b c d e' f : O} {p : @Quiver.Path O H a b} {q : @Quiver.Path O H c d}
      {r : @Quiver.Path O H e' f} {l : @Quiver.Path O V a c} {m : @Quiver.Path O V b d}
      {n : @Quiver.Path O V c e'} {t : @Quiver.Path O V d f}
      (α : D₁.Cell p q l m) (β : D₁.Cell q r n t), φ (D₁.vComp α β) = D₂.vComp (φ α) (φ β)}
    (hφ : ∀ {a b c d : O} {p : @Quiver.Path O H a b} {q : @Quiver.Path O H c d}
      {l : @Quiver.Path O V a c} {r : @Quiver.Path O V b d} (α : D₁.Cell p q l r), φ α ≍ E.map α) :
    ImplicitDoubleFunctor.PreservesHorizontalRepresentation
      (ImplicitDoubleFunctor.ofCellEquiv φ hHId hVId hHComp hVComp).transpose
      R₁.vertical R₂.vertical where
  map_unit a := eq_of_heq ((hvGen _).symm.trans ((heq_of_eq (E.vertical.map_unit a)).trans
    (congr_arg_heq R₂.vertical.unit (hobj a))))
  map_mul f g := eq_of_heq ((hvGen _).symm.trans ((heq_of_eq (E.vertical.map_mul f g)).trans
    (mul_heq R₂.vertical (hobj _) (hobj _) (hobj _) (hvGen f) (hvGen g))))
  map_unitIso_hom a := by
    apply eq_of_heq
    refine (hφ _).trans ((heq_of_eq (E.vertical.map_unitIso_hom a)).trans ?_)
    refine (DoubleCategoryStruct.Cell.cast_heq
      (D := D₂.transpose.toDoubleCategoryStruct) _ _ _ _ _).trans ?_
    exact (unitIso_cell_heq R₂.vertical (hobj a)).trans
      (DoubleCategoryStruct.Cell.cast_heq
        (D := D₂.transpose.toDoubleCategoryStruct) _ _ _ _ _).symm
  map_mulIso_hom f g := by
    apply eq_of_heq
    refine (hφ _).trans ((heq_of_eq (E.vertical.map_mulIso_hom f g)).trans ?_)
    refine (DoubleCategoryStruct.Cell.cast_heq
      (D := D₂.transpose.toDoubleCategoryStruct) _ _ _ _ _).trans ?_
    exact (mulIso_cell_heq R₂.vertical (hobj _) (hobj _) (hobj _) (hvGen f) (hvGen g)).trans
      (DoubleCategoryStruct.Cell.cast_heq
        (D := D₂.transpose.toDoubleCategoryStruct) _ _ _ _ _).symm

private theorem ofCellEquiv_eq_of_heq
    {O : Type u₁} {H : Quiver.{h₁} O} {V : Quiver.{v₁} O}
    {D₁ : ImplicitDoubleCategory.{s₁} O H V} {R₁ : D₁.Representation}
    {D₂ : ImplicitDoubleCategory.{s₁} O H V} {R₂ : D₂.Representation}
    {E : RepresentedImplicitDoubleIso R₁ R₂}
    {φ : ∀ {a b c d : O} {p : @Quiver.Path O H a b} {q : @Quiver.Path O H c d}
      {l : @Quiver.Path O V a c} {r : @Quiver.Path O V b d}, D₁.Cell p q l r ≃ D₂.Cell p q l r}
    (hHId : ∀ {a b} (l : @Quiver.Path O V a b), φ (D₁.hId l) = D₂.hId l)
    (hVId : ∀ {a b} (p : @Quiver.Path O H a b), φ (D₁.vId p) = D₂.vId p)
    (hHComp : ∀ {a b c d e' f : O} {p : @Quiver.Path O H a b} {q : @Quiver.Path O H b c}
      {r : @Quiver.Path O H d e'} {t : @Quiver.Path O H e' f}
      {l : @Quiver.Path O V a d} {m : @Quiver.Path O V b e'} {n : @Quiver.Path O V c f}
      (α : D₁.Cell p r l m) (β : D₁.Cell q t m n),
      φ (D₁.hComp α β) = D₂.hComp (φ α) (φ β))
    (hVComp : ∀ {a b c d e' f : O} {p : @Quiver.Path O H a b} {q : @Quiver.Path O H c d}
      {r : @Quiver.Path O H e' f} {l : @Quiver.Path O V a c} {m : @Quiver.Path O V b d}
      {n : @Quiver.Path O V c e'} {t : @Quiver.Path O V d f}
      (α : D₁.Cell p q l m) (β : D₁.Cell q r n t),
      φ (D₁.vComp α β) = D₂.vComp (φ α) (φ β))
    (horiz : ImplicitDoubleFunctor.PreservesHorizontalRepresentation
      (ImplicitDoubleFunctor.ofCellEquiv φ hHId hVId hHComp hVComp) R₁.horizontal R₂.horizontal)
    (vert : ImplicitDoubleFunctor.PreservesHorizontalRepresentation
      (ImplicitDoubleFunctor.ofCellEquiv φ hHId hVId hHComp hVComp).transpose
      R₁.vertical R₂.vertical)
    (hobj : ∀ a, E.hom.obj a = a)
    (hhMap : ∀ {a b} (p : @Quiver.Path O H a b), E.hom.hMap p ≍ p)
    (hvMap : ∀ {a b} (l : @Quiver.Path O V a b), E.hom.vMap l ≍ l)
    (hφ : ∀ {a b c d : O} {p : @Quiver.Path O H a b} {q : @Quiver.Path O H c d}
      {l : @Quiver.Path O V a c} {r : @Quiver.Path O V b d} (α : D₁.Cell p q l r),
      φ α ≍ E.hom.map α) :
    RepresentedImplicitDoubleIso.ofCellEquiv φ hHId hVId hHComp hVComp horiz vert = E := by
  apply RepresentedImplicitDoubleIso.ext
  apply RepresentedImplicitDoubleFunctor.ext
  apply ImplicitDoubleFunctor.ext
  refine StrictDoubleFunctor.hext (fun a ↦ (hobj a).symm)
    (fun {_ _} p ↦ (hhMap p).symm) (fun {_ _} l ↦ (hvMap l).symm) ?_
  intro a b c d p q l r α
  exact hφ α

end Helpers

variable (B : Type u) [CategoryTheory.Bicategory.{w, v} B] [Bicategory.Strict B]

/-- Evaluating a horizontal path in the strict ambient bicategory's edge category agrees
with horizontal path evaluation. -/
theorem composePath_eq_eval {B : Type u} [CategoryTheory.Bicategory.{w, v} B]
    [Bicategory.Strict B] {a b : B} (p : Path a b) :
    @composePath B (StrictBicategory.category B) _ _ p = p.eval :=
  ((leftAdjointDoubleCategory.horizontalRepresentation B).rep_eq_composePath p).symm.trans
    (leftAdjointDoubleCategory.horizontalRepresentation_rep p)

/-- Evaluating a vertical path in the adjunction edge category agrees with adjunction path
evaluation. -/
theorem composePath_eq_evalAdjunction {B : Type u} [CategoryTheory.Bicategory.{w, v} B]
    [Bicategory.Strict B] {a c : B} (l : @Path B (adjunctionQuiver B) a c) :
    @composePath B (adjunctionCategory B) _ _ l = l.evalAdjunction :=
  ((leftAdjointDoubleCategory.verticalRepresentation B).rep_eq_composePath l).symm.trans
    (leftAdjointDoubleCategory.verticalRepresentation_rep B l)

namespace leftAdjointDoubleCategory

private theorem trans_expand_hom_hMap {a b : B} (p : Path a b) :
    ((representation B).expandExtractIso.trans (extractOrdinaryIso B).expandRepresented).hom.hMap
      p ≍ p := by
  rw [RepresentedImplicitDoubleIso.trans_hom,
    RepresentedImplicitDoubleFunctor.comp_toImplicitDoubleFunctor,
    StrictDoubleIso.expandRepresented_hom,
    StrictDoubleFunctor.expandRepresented_toImplicitDoubleFunctor]
  -- Unfold composition of implicit double functors on horizontal paths.
  change (extractOrdinaryIso B).hom.expand.hMap ((representation B).expandExtractIso.hom.hMap p) ≍ p
  rw [(representation B).expandExtractIso_hom_hMap]
  exact heq_of_eq (mapPath_id_eq p)

private theorem trans_expand_hom_vMap {a b : B} (l : @Path B (adjunctionQuiver B) a b) :
    ((representation B).expandExtractIso.trans (extractOrdinaryIso B).expandRepresented).hom.vMap
      l ≍ l := by
  rw [RepresentedImplicitDoubleIso.trans_hom,
    RepresentedImplicitDoubleFunctor.comp_toImplicitDoubleFunctor,
    StrictDoubleIso.expandRepresented_hom,
    StrictDoubleFunctor.expandRepresented_toImplicitDoubleFunctor]
  -- Unfold composition of implicit double functors on vertical paths.
  change (extractOrdinaryIso B).hom.expand.vMap ((representation B).expandExtractIso.hom.vMap l) ≍ l
  rw [(representation B).expandExtractIso_hom_vMap]
  exact heq_of_eq (mapPath_id_eq l)

private theorem expandExtractCellEquiv_trans_heq {a b c d : B}
    {p : Path a b} {q : Path c d}
    {l : @Path B (adjunctionQuiver B) a c} {r : @Path B (adjunctionQuiver B) b d}
    (α : (leftAdjointDoubleCategory B).Cell p q l r) :
    (((representation B).expandExtractCellEquiv p q l r).trans
      { toFun := fun (γ : (representation B).extract.expand.Cell p q l r) ↦
          (extractOrdinaryIso B).hom.map γ
        invFun := fun (β : (ordinaryLeftAdjointDoubleCategory B).expand.Cell p q l r) ↦
          (extractOrdinaryIso B).inv.map β
        left_inv := fun γ ↦ eq_of_heq ((extractOrdinaryIso B).inv_map_hom_map_heq γ)
        right_inv := fun β ↦
          eq_of_heq ((extractOrdinaryIso B).hom_map_inv_map_heq β) }) α ≍
      ((representation B).expandExtractIso.trans
        (extractOrdinaryIso B).expandRepresented).hom.map α := by
  rw [RepresentedImplicitDoubleIso.trans_hom,
    RepresentedImplicitDoubleFunctor.comp_toImplicitDoubleFunctor,
    StrictDoubleIso.expandRepresented_hom,
    StrictDoubleFunctor.expandRepresented_toImplicitDoubleFunctor]
  -- Expose the underlying expanded cell map before applying `StrictDoubleFunctor.expand_map`.
  change _ ≍ (extractOrdinaryIso B).hom.expand.map ((representation B).expandExtractIso.hom.map α)
  rw [StrictDoubleFunctor.expand_map, (representation B).expandExtractIso_hom_map]
  exact (DoubleCategoryStruct.Cell.cast_heq
    (D := (ordinaryLeftAdjointDoubleCategory B).toDoubleCategoryStruct) _ _ _ _ _).symm

/-- Comparing the represented left-adjoint path double category with the expansion of
ordinary left-adjoint squares, via extraction and the ordinary comparison. Its boundary
maps are identity maps so forward and inverse cell maps compose directly on fixed paths. -/
@[simps! -isSimp hom_obj hom_hMap hom_vMap hom_hGenerator hom_vGenerator
  inv_obj inv_hMap inv_vMap inv_hGenerator inv_vGenerator]
noncomputable abbrev expandOrdinaryIso :
    RepresentedImplicitDoubleIso (representation B)
      (ordinaryLeftAdjointDoubleCategory B).expandRepresentation :=
  RepresentedImplicitDoubleIso.ofCellEquiv
    (fun {a b c d p q l r} ↦
      ((representation B).expandExtractCellEquiv p q l r).trans
        { toFun := fun (γ : (representation B).extract.expand.Cell p q l r) ↦
            (extractOrdinaryIso B).hom.map γ
          invFun := fun (β : (ordinaryLeftAdjointDoubleCategory B).expand.Cell p q l r) ↦
            (extractOrdinaryIso B).inv.map β
          left_inv := fun γ ↦ eq_of_heq ((extractOrdinaryIso B).inv_map_hom_map_heq γ)
          right_inv := fun β ↦ eq_of_heq ((extractOrdinaryIso B).hom_map_inv_map_heq β) })
    (by
      intro a b l
      exact functor_hId_from_heq _ (fun _ ↦ by
          rw [RepresentedImplicitDoubleIso.trans_hom, StrictDoubleIso.expandRepresented_hom]; rfl)
        (fun _ ↦ trans_expand_hom_vMap B _) (fun γ ↦ expandExtractCellEquiv_trans_heq B γ) l)
    (by
      intro a b p
      exact functor_vId_from_heq _ (fun _ ↦ by
          rw [RepresentedImplicitDoubleIso.trans_hom, StrictDoubleIso.expandRepresented_hom]; rfl)
        (fun _ ↦ trans_expand_hom_hMap B _) (fun γ ↦ expandExtractCellEquiv_trans_heq B γ) p)
    (by
      intro a b c d e' f p q r t l m n α β
      exact functor_hComp_from_heq _ (fun _ ↦ by
          rw [RepresentedImplicitDoubleIso.trans_hom, StrictDoubleIso.expandRepresented_hom]; rfl)
        (fun _ ↦ trans_expand_hom_hMap B _) (fun _ ↦ trans_expand_hom_vMap B _)
        (fun γ ↦ expandExtractCellEquiv_trans_heq B γ) α β)
    (by
      intro a b c d e' f p q r l m n t α β
      exact functor_vComp_from_heq _ (fun _ ↦ by
          rw [RepresentedImplicitDoubleIso.trans_hom, StrictDoubleIso.expandRepresented_hom]; rfl)
        (fun _ ↦ trans_expand_hom_hMap B _) (fun _ ↦ trans_expand_hom_vMap B _)
        (fun γ ↦ expandExtractCellEquiv_trans_heq B γ) α β)
    (by
      exact preservesHorizontal_from_heq _
        (fun _ ↦ by
          rw [RepresentedImplicitDoubleIso.trans_hom, StrictDoubleIso.expandRepresented_hom]; rfl)
        (fun _ ↦ by
          rw [RepresentedImplicitDoubleIso.trans_hom, StrictDoubleIso.expandRepresented_hom]
          exact HEq.rfl)
        (fun γ ↦ expandExtractCellEquiv_trans_heq B γ))
    (by
      exact preservesVertical_from_heq _
        (fun _ ↦ by
          rw [RepresentedImplicitDoubleIso.trans_hom, StrictDoubleIso.expandRepresented_hom]; rfl)
        (fun _ ↦ by
          rw [RepresentedImplicitDoubleIso.trans_hom, StrictDoubleIso.expandRepresented_hom]
          exact HEq.rfl)
        (fun γ ↦ expandExtractCellEquiv_trans_heq B γ))

attribute [simp] expandOrdinaryIso_hom_obj expandOrdinaryIso_hom_hMap expandOrdinaryIso_hom_vMap
  expandOrdinaryIso_hom_hGenerator expandOrdinaryIso_hom_vGenerator
  expandOrdinaryIso_inv_obj expandOrdinaryIso_inv_hMap expandOrdinaryIso_inv_vMap
  expandOrdinaryIso_inv_hGenerator expandOrdinaryIso_inv_vGenerator

/-- The direct expansion comparison equals the composite of expansion-after-extraction and
expanded ordinary extraction as full represented double isomorphisms. -/
theorem expandOrdinaryIso_eq_trans :
    expandOrdinaryIso B =
      (representation B).expandExtractIso.trans (extractOrdinaryIso B).expandRepresented :=
  ofCellEquiv_eq_of_heq _ _ _ _ _ _
    (fun _ ↦ by
      rw [RepresentedImplicitDoubleIso.trans_hom, StrictDoubleIso.expandRepresented_hom]; rfl)
    (fun _ ↦ trans_expand_hom_hMap B _) (fun _ ↦ trans_expand_hom_vMap B _)
    (fun γ ↦ expandExtractCellEquiv_trans_heq B γ)

variable {B} {a b c d : B} {p : Path a b} {q : Path c d}
  {l : @Path B (adjunctionQuiver B) a c} {r : @Path B (adjunctionQuiver B) b d}

/-- Inverse after forward comparison fixes every left-adjoint path cell. -/
theorem expandOrdinaryIso_inv_map_hom_map
    (α : (leftAdjointDoubleCategory B).Cell p q l r) :
    (expandOrdinaryIso B).inv.map ((expandOrdinaryIso B).hom.map α) = α :=
  eq_of_heq ((expandOrdinaryIso B).toStrictDoubleIso.inv_map_hom_map_heq α)

/-- Forward after inverse comparison fixes every expanded ordinary left-adjoint cell. -/
theorem expandOrdinaryIso_hom_map_inv_map
    (α : (ordinaryLeftAdjointDoubleCategory B).expand.Cell p q l r) :
    (expandOrdinaryIso B).hom.map ((expandOrdinaryIso B).inv.map α) = α :=
  eq_of_heq ((expandOrdinaryIso B).toStrictDoubleIso.hom_map_inv_map_heq α)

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
        (composePath_eq_eval p)
        (congrArg Adj.Hom.l (composePath_eq_evalAdjunction r))) ≫
      cellEquiv p q l r α ≫
      eqToHom (congrArg₂ (fun x y ↦ x ≫ y)
        (congrArg Adj.Hom.l (composePath_eq_evalAdjunction l))
        (composePath_eq_eval q)).symm := by
  apply (conj_eqToHom_iff_heq' _ _ _ _).2
  dsimp only [Equiv.trans_apply, Equiv.coe_fn_mk]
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
        (composePath_eq_eval p).symm
        (congrArg Adj.Hom.l (composePath_eq_evalAdjunction r).symm)) ≫
      ordinaryLeftAdjointDoubleCategory.cellEquiv
        (@composePath B (StrictBicategory.category B) _ _ p)
        (@composePath B (StrictBicategory.category B) _ _ q)
        (@composePath B (adjunctionCategory B) _ _ l)
        (@composePath B (adjunctionCategory B) _ _ r) α ≫
      eqToHom (congrArg₂ (fun x y ↦ x ≫ y)
        (congrArg Adj.Hom.l (composePath_eq_evalAdjunction l).symm)
        (composePath_eq_eval q).symm).symm := by
  apply (conj_eqToHom_iff_heq' _ _ _ _).2
  have h := cellEquiv_expandOrdinaryIso_hom_map ((expandOrdinaryIso B).inv.map α)
  rw [expandOrdinaryIso_hom_map_inv_map] at h
  have hL : eqToHom (congrArg₂ (fun x y ↦ x ≫ y)
        (composePath_eq_eval p)
        (congrArg Adj.Hom.l (composePath_eq_evalAdjunction r))) ≫
      cellEquiv p q l r ((expandOrdinaryIso B).inv.map α) ≫
      eqToHom (congrArg₂ (fun x y ↦ x ≫ y)
        (congrArg Adj.Hom.l (composePath_eq_evalAdjunction l))
        (composePath_eq_eval q)).symm ≍
      cellEquiv p q l r ((expandOrdinaryIso B).inv.map α) :=
    (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)
  exact ((heq_of_eq h).trans hL).symm

variable (B) in
/-- Extracting `expandOrdinaryIso` and composing with `extractExpandIso` recovers
`extractOrdinaryIso` as an equality of full strict double isomorphisms. -/
@[simp]
theorem extract_expandOrdinaryIso_trans_extractExpandIso :
    (expandOrdinaryIso B).extract.trans
      (ordinaryLeftAdjointDoubleCategory B).extractExpandIso =
      extractOrdinaryIso B := by
  rw [expandOrdinaryIso_eq_trans, RepresentedImplicitDoubleIso.extract_trans,
    StrictDoubleIso.trans_assoc, StrictDoubleIso.extractExpandIso_naturality,
    ← StrictDoubleIso.trans_assoc,
    ImplicitDoubleCategory.Representation.expandExtractIso_extract_trans_extractExpandIso,
    StrictDoubleIso.refl_trans]

end leftAdjointDoubleCategory

namespace rightAdjointDoubleCategory

private theorem trans_expand_hom_hMap {a b : B} (p : Path a b) :
    ((representation B).expandExtractIso.trans (extractOrdinaryIso B).expandRepresented).hom.hMap
      p ≍ p := by
  rw [RepresentedImplicitDoubleIso.trans_hom,
    RepresentedImplicitDoubleFunctor.comp_toImplicitDoubleFunctor,
    StrictDoubleIso.expandRepresented_hom,
    StrictDoubleFunctor.expandRepresented_toImplicitDoubleFunctor]
  -- Unfold composition of implicit double functors on horizontal paths.
  change (extractOrdinaryIso B).hom.expand.hMap ((representation B).expandExtractIso.hom.hMap p) ≍ p
  rw [(representation B).expandExtractIso_hom_hMap]
  exact heq_of_eq (mapPath_id_eq p)

private theorem trans_expand_hom_vMap {a b : B} (l : @Path B (adjunctionQuiver B) a b) :
    ((representation B).expandExtractIso.trans (extractOrdinaryIso B).expandRepresented).hom.vMap
      l ≍ l := by
  rw [RepresentedImplicitDoubleIso.trans_hom,
    RepresentedImplicitDoubleFunctor.comp_toImplicitDoubleFunctor,
    StrictDoubleIso.expandRepresented_hom,
    StrictDoubleFunctor.expandRepresented_toImplicitDoubleFunctor]
  -- Unfold composition of implicit double functors on vertical paths.
  change (extractOrdinaryIso B).hom.expand.vMap ((representation B).expandExtractIso.hom.vMap l) ≍ l
  rw [(representation B).expandExtractIso_hom_vMap]
  exact heq_of_eq (mapPath_id_eq l)

private theorem expandExtractCellEquiv_trans_heq {a b c d : B}
    {p : Path a b} {q : Path c d}
    {l : @Path B (adjunctionQuiver B) a c} {r : @Path B (adjunctionQuiver B) b d}
    (β : (rightAdjointDoubleCategory B).Cell p q l r) :
    ((representation B).expandExtractCellEquiv p q l r).trans
        (Equiv.refl ((ordinaryRightAdjointDoubleCategory B).expand.Cell p q l r)) β ≍
      ((representation B).expandExtractIso.trans
        (extractOrdinaryIso B).expandRepresented).hom.map β := by
  rw [RepresentedImplicitDoubleIso.trans_hom,
    RepresentedImplicitDoubleFunctor.comp_toImplicitDoubleFunctor,
    StrictDoubleIso.expandRepresented_hom,
    StrictDoubleFunctor.expandRepresented_toImplicitDoubleFunctor]
  -- Expose the underlying expanded cell map before applying `StrictDoubleFunctor.expand_map`.
  change _ ≍ (extractOrdinaryIso B).hom.expand.map ((representation B).expandExtractIso.hom.map β)
  rw [StrictDoubleFunctor.expand_map, (representation B).expandExtractIso_hom_map]
  exact (DoubleCategoryStruct.Cell.cast_heq
    (D := (ordinaryRightAdjointDoubleCategory B).toDoubleCategoryStruct) _ _ _ _ _).symm

/-- Comparing the represented right-adjoint path double category with the expansion of
ordinary right-adjoint squares, via extraction and the ordinary comparison. Its boundary
maps are identity maps so forward and inverse cell maps compose directly on fixed paths. -/
@[simps! -isSimp hom_obj hom_hMap hom_vMap hom_hGenerator hom_vGenerator
  inv_obj inv_hMap inv_vMap inv_hGenerator inv_vGenerator]
noncomputable abbrev expandOrdinaryIso :
    RepresentedImplicitDoubleIso (representation B)
      (ordinaryRightAdjointDoubleCategory B).expandRepresentation :=
  RepresentedImplicitDoubleIso.ofCellEquiv
    (fun {a b c d p q l r} ↦
      ((representation B).expandExtractCellEquiv p q l r).trans
        (Equiv.refl ((ordinaryRightAdjointDoubleCategory B).expand.Cell p q l r)))
    (by
      intro a b l
      exact functor_hId_from_heq _ (fun _ ↦ by
          rw [RepresentedImplicitDoubleIso.trans_hom, StrictDoubleIso.expandRepresented_hom]; rfl)
        (fun _ ↦ trans_expand_hom_vMap B _) (fun γ ↦ expandExtractCellEquiv_trans_heq B γ) l)
    (by
      intro a b p
      exact functor_vId_from_heq _ (fun _ ↦ by
          rw [RepresentedImplicitDoubleIso.trans_hom, StrictDoubleIso.expandRepresented_hom]; rfl)
        (fun _ ↦ trans_expand_hom_hMap B _) (fun γ ↦ expandExtractCellEquiv_trans_heq B γ) p)
    (by
      intro a b c d e' f p q r t l m n α β
      exact functor_hComp_from_heq _ (fun _ ↦ by
          rw [RepresentedImplicitDoubleIso.trans_hom, StrictDoubleIso.expandRepresented_hom]; rfl)
        (fun _ ↦ trans_expand_hom_hMap B _) (fun _ ↦ trans_expand_hom_vMap B _)
        (fun γ ↦ expandExtractCellEquiv_trans_heq B γ) α β)
    (by
      intro a b c d e' f p q r l m n t α β
      exact functor_vComp_from_heq _ (fun _ ↦ by
          rw [RepresentedImplicitDoubleIso.trans_hom, StrictDoubleIso.expandRepresented_hom]; rfl)
        (fun _ ↦ trans_expand_hom_hMap B _) (fun _ ↦ trans_expand_hom_vMap B _)
        (fun γ ↦ expandExtractCellEquiv_trans_heq B γ) α β)
    (by
      exact preservesHorizontal_from_heq _
        (fun _ ↦ by
          rw [RepresentedImplicitDoubleIso.trans_hom, StrictDoubleIso.expandRepresented_hom]; rfl)
        (fun _ ↦ by
          rw [RepresentedImplicitDoubleIso.trans_hom, StrictDoubleIso.expandRepresented_hom]
          exact HEq.rfl)
        (fun γ ↦ expandExtractCellEquiv_trans_heq B γ))
    (by
      exact preservesVertical_from_heq _
        (fun _ ↦ by
          rw [RepresentedImplicitDoubleIso.trans_hom, StrictDoubleIso.expandRepresented_hom]; rfl)
        (fun _ ↦ by
          rw [RepresentedImplicitDoubleIso.trans_hom, StrictDoubleIso.expandRepresented_hom]
          exact HEq.rfl)
        (fun γ ↦ expandExtractCellEquiv_trans_heq B γ))

attribute [simp] expandOrdinaryIso_hom_obj expandOrdinaryIso_hom_hMap expandOrdinaryIso_hom_vMap
  expandOrdinaryIso_hom_hGenerator expandOrdinaryIso_hom_vGenerator
  expandOrdinaryIso_inv_obj expandOrdinaryIso_inv_hMap expandOrdinaryIso_inv_vMap
  expandOrdinaryIso_inv_hGenerator expandOrdinaryIso_inv_vGenerator

/-- The direct expansion comparison equals the composite of expansion-after-extraction and
expanded ordinary extraction as full represented double isomorphisms. -/
theorem expandOrdinaryIso_eq_trans :
    expandOrdinaryIso B =
      (representation B).expandExtractIso.trans (extractOrdinaryIso B).expandRepresented :=
  ofCellEquiv_eq_of_heq _ _ _ _ _ _
    (fun _ ↦ by
      rw [RepresentedImplicitDoubleIso.trans_hom, StrictDoubleIso.expandRepresented_hom]; rfl)
    (fun _ ↦ trans_expand_hom_hMap B _) (fun _ ↦ trans_expand_hom_vMap B _)
    (fun γ ↦ expandExtractCellEquiv_trans_heq B γ)

variable {B} {a b c d : B} {p : Path a b} {q : Path c d}
  {l : @Path B (adjunctionQuiver B) a c} {r : @Path B (adjunctionQuiver B) b d}

/-- Inverse after forward comparison fixes every right-adjoint path cell. -/
theorem expandOrdinaryIso_inv_map_hom_map
    (β : (rightAdjointDoubleCategory B).Cell p q l r) :
    (expandOrdinaryIso B).inv.map ((expandOrdinaryIso B).hom.map β) = β :=
  eq_of_heq ((expandOrdinaryIso B).toStrictDoubleIso.inv_map_hom_map_heq β)

/-- Forward after inverse comparison fixes every expanded ordinary right-adjoint cell. -/
theorem expandOrdinaryIso_hom_map_inv_map
    (β : (ordinaryRightAdjointDoubleCategory B).expand.Cell p q l r) :
    (expandOrdinaryIso B).hom.map ((expandOrdinaryIso B).inv.map β) = β :=
  eq_of_heq ((expandOrdinaryIso B).toStrictDoubleIso.hom_map_inv_map_heq β)

/-- Mapping an arbitrary right-adjoint path cell across `expandOrdinaryIso` retains the
same ambient 2-cell up to the strict path-evaluation equalities. -/
theorem expandOrdinaryIso_hom_map
    (β : (rightAdjointDoubleCategory B).Cell p q l r) :
    (expandOrdinaryIso B).hom.map β =
      eqToHom (congrArg₂ (fun x y ↦ x ≫ y)
        (congrArg Adj.Hom.r (composePath_eq_evalAdjunction l))
        (composePath_eq_eval p)) ≫
      β ≫
      eqToHom (congrArg₂ (fun x y ↦ x ≫ y)
        (composePath_eq_eval q)
        (congrArg Adj.Hom.r (composePath_eq_evalAdjunction r))).symm := by
  apply (conj_eqToHom_iff_heq' _ _ _ _).2
  -- Expose the underlying cell equivalence `(representation B).expandExtractCellEquiv`.
  change (representation B).expandExtractCellEquiv p q l r β ≍ β
  rw [ImplicitDoubleCategory.Representation.expandExtractCellEquiv_apply]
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
        (congrArg Adj.Hom.r (composePath_eq_evalAdjunction l).symm)
        (composePath_eq_eval p).symm) ≫
      β ≫
      eqToHom (congrArg₂ (fun x y ↦ x ≫ y)
        (composePath_eq_eval q).symm
        (congrArg Adj.Hom.r (composePath_eq_evalAdjunction r).symm)).symm := by
  apply (conj_eqToHom_iff_heq' _ _ _ _).2
  have h := expandOrdinaryIso_hom_map ((expandOrdinaryIso B).inv.map β)
  rw [expandOrdinaryIso_hom_map_inv_map] at h
  have hL : eqToHom (congrArg₂ (fun x y ↦ x ≫ y)
        (congrArg Adj.Hom.r (composePath_eq_evalAdjunction l))
        (composePath_eq_eval p)) ≫
      (expandOrdinaryIso B).inv.map β ≫
      eqToHom (congrArg₂ (fun x y ↦ x ≫ y)
        (composePath_eq_eval q)
        (congrArg Adj.Hom.r (composePath_eq_evalAdjunction r))).symm ≍
      (expandOrdinaryIso B).inv.map β :=
    (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)
  exact ((heq_of_eq h).trans hL).symm

variable (B) in
/-- Extracting `expandOrdinaryIso` and composing with `extractExpandIso` recovers
`extractOrdinaryIso` as an equality of full strict double isomorphisms. -/
@[simp]
theorem extract_expandOrdinaryIso_trans_extractExpandIso :
    (expandOrdinaryIso B).extract.trans
      (ordinaryRightAdjointDoubleCategory B).extractExpandIso =
      extractOrdinaryIso B := by
  rw [expandOrdinaryIso_eq_trans, RepresentedImplicitDoubleIso.extract_trans,
    StrictDoubleIso.trans_assoc, StrictDoubleIso.extractExpandIso_naturality,
    ← StrictDoubleIso.trans_assoc,
    ImplicitDoubleCategory.Representation.expandExtractIso_extract_trans_extractExpandIso,
    StrictDoubleIso.refl_trans]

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
  rw [rightAdjointDoubleCategory.expandOrdinaryIso_eq_trans,
    leftAdjointDoubleCategory.expandOrdinaryIso_eq_trans,
    ← RepresentedImplicitDoubleIso.trans_assoc,
    (representedMatesDoubleIso B).expandExtractIso_naturality,
    RepresentedImplicitDoubleIso.trans_assoc, RepresentedImplicitDoubleIso.trans_assoc,
    ← StrictDoubleIso.expandRepresented_trans, extract_mates_trans_extractOrdinaryIso,
    StrictDoubleIso.expandRepresented_trans]

/-- Conjugating the expanded ordinary Kelly–Street isomorphism by `expandOrdinaryIso`
recovers the general represented mates isomorphism. -/
@[simp]
theorem expandOrdinaryIso_trans_expand_ordinaryMates_trans_symm :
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
