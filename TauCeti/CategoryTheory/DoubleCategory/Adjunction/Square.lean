/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Adjunction.Boundary
public import TauCeti.CategoryTheory.DoubleCategory.Adjunction.Representation
public import TauCeti.CategoryTheory.DoubleCategory.Implicit.Square

/-!
# Represented adjoint squares

The represented operations on singleton-boundary adjoint squares evaluate to the usual
bicategorical pastings and identity squares. The binary and nullary comparisons disappear
under evaluation, while the boundary paths themselves remain distinct. These formulas
identify the operations used by extraction with the ordinary adjoint-square operations.
They hold in an arbitrary bicategory, before any strictness assumption needed for extraction.

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied Categorical
  Structures **34** (2026), article 26; Example 3.10 and Proposition 3.13.
* G. M. Kelly and R. Street, *Review of the elements of 2-categories*, Category Seminar,
  Lecture Notes in Mathematics **420** (1974), Proposition 2.2. Vertical edges here point
  along left adjoints; their displayed arrows point along right adjoints.
-/

public section

universe w v u

namespace TauCeti.Bicategory.leftAdjointDoubleCategory

open CategoryTheory CategoryTheory.Bicategory Quiver StrictDoubleCategory

variable {B : Type u} [CategoryTheory.Bicategory.{w, v} B]

/-- Whiskered identity comparisons disappear around a horizontal-pasting cell. -/
-- The comparisons `φ₁`, `φ₂` are left general so that `exact` can match the boundaries up to
-- unfolding, which `simp` cannot.
private theorem whiskerRight_comp_comp_whiskerLeft_eq {a b c d : B} {g : b ⟶ d} {f : a ⟶ c}
    {X : a ⟶ b} {Z : c ⟶ d} {φ₁ : X ⟶ X} {φ₂ : Z ⟶ Z} (γ : X ≫ g ⟶ f ≫ Z)
    (h₁ : φ₁ = 𝟙 X) (h₂ : φ₂ = 𝟙 Z) : φ₁ ▷ g ≫ γ ≫ f ◁ φ₂ = γ := by
  subst h₁ h₂
  simp

/-- Whiskered identity comparisons disappear around a vertical-pasting cell. -/
-- The comparisons `φ₁`, `φ₂` are left general so that `exact` can match the boundaries up to
-- unfolding, which `simp` cannot.
private theorem whiskerLeft_comp_comp_whiskerRight_eq {a b c d : B} {f : a ⟶ b} {g : c ⟶ d}
    {X : b ⟶ d} {Y : a ⟶ c} {φ₁ : X ⟶ X} {φ₂ : Y ⟶ Y} (γ : f ≫ X ⟶ Y ≫ g)
    (h₁ : φ₁ = 𝟙 X) (h₂ : φ₂ = 𝟙 Y) : f ◁ φ₁ ≫ γ ≫ φ₂ ▷ g = γ := by
  subst h₁ h₂
  simp

private theorem cellEquiv_changeTop_heq_of_inv_heq {a b c d : B} {p p' : Path a b}
    {q : Path c d} {l : @Path B (adjunctionQuiver B) a c}
    {r : @Path B (adjunctionQuiver B) b d}
    (e : (leftAdjointDoubleCategory B).HorizontalIso p p')
    (hp : p'.eval = p.eval)
    (he : (horizontalEvaluation B a b).map e.inv ≍ 𝟙 p.eval)
    (α : (leftAdjointDoubleCategory B).Cell p q l r) :
    cellEquiv p' q l r ((leftAdjointDoubleCategory B).changeTop e α) ≍
      cellEquiv p q l r α := by
  rw [cellEquiv_changeTop]
  have hp' : (horizontalEvaluation B a b).obj ⟨p'⟩ = (horizontalEvaluation B a b).obj ⟨p⟩ := by
    rw [horizontalEvaluation_obj, horizontalEvaluation_obj, hp]
  have he' : (horizontalEvaluation B a b).map e.inv = eqToHom hp' :=
    eq_of_heq (he.trans (eqToHom_heq_id_cod _ _ hp').symm)
  rw [he', eqToHom_whiskerRight]
  exact eqToHom_comp_heq _ _

private theorem cellEquiv_changeBottom_heq_of_hom_heq {a b c d : B} {p : Path a b}
    {q q' : Path c d} {l : @Path B (adjunctionQuiver B) a c}
    {r : @Path B (adjunctionQuiver B) b d}
    (e : (leftAdjointDoubleCategory B).HorizontalIso q q')
    (hq : q'.eval = q.eval)
    (he : (horizontalEvaluation B c d).map e.hom ≍ 𝟙 q.eval)
    (α : (leftAdjointDoubleCategory B).Cell p q l r) :
    cellEquiv p q' l r ((leftAdjointDoubleCategory B).changeBottom e α) ≍
      cellEquiv p q l r α := by
  rw [cellEquiv_changeBottom]
  have hq' : (horizontalEvaluation B c d).obj ⟨q'⟩ = q.eval := by rw [horizontalEvaluation_obj, hq]
  have he' : (horizontalEvaluation B c d).map e.hom = eqToHom hq'.symm :=
    eq_of_heq (he.trans (eqToHom_heq_id_dom _ _ hq'.symm).symm)
  rw [he', whiskerLeft_eqToHom]
  exact comp_eqToHom_heq _ _

private theorem cellEquiv_changeLeft_heq_of_inv_eq {a b c d : B} {p : Path a b}
    {q : Path c d} {l l' : @Path B (adjunctionQuiver B) a c}
    {r : @Path B (adjunctionQuiver B) b d}
    (e : (leftAdjointDoubleCategory B).transpose.HorizontalIso l l')
    (hl : l.evalAdjunction = l'.evalAdjunction)
    (he : (verticalEvaluation B a c).map e.inv = eqToHom (congrArg Opposite.op hl.symm))
    (α : (leftAdjointDoubleCategory B).Cell p q l r) :
    cellEquiv p q l' r ((leftAdjointDoubleCategory B).changeLeft e α) ≍
      cellEquiv p q l r α := by
  rw [cellEquiv_changeLeft,
    verticalCellEquiv_eq_eqToHom_of_verticalEvaluation_map_eq B e.inv hl he, eqToHom_whiskerRight]
  exact comp_eqToHom_heq _ _

private theorem cellEquiv_changeRight_heq_of_hom_eq {a b c d : B} {p : Path a b}
    {q : Path c d} {l : @Path B (adjunctionQuiver B) a c}
    {r r' : @Path B (adjunctionQuiver B) b d}
    (e : (leftAdjointDoubleCategory B).transpose.HorizontalIso r r')
    (hr : r'.evalAdjunction = r.evalAdjunction)
    (he : (verticalEvaluation B b d).map e.hom = eqToHom (congrArg Opposite.op hr.symm))
    (α : (leftAdjointDoubleCategory B).Cell p q l r) :
    cellEquiv p q l r' ((leftAdjointDoubleCategory B).changeRight e α) ≍
      cellEquiv p q l r α := by
  rw [cellEquiv_changeRight,
    verticalCellEquiv_eq_eqToHom_of_verticalEvaluation_map_eq B e.hom hr he, whiskerLeft_eqToHom]
  exact eqToHom_comp_heq _ _

-- Fix coercion codomains explicitly: inferred path-evaluation types are not simp normal forms.
-- The `rfl` boundary arguments passed to the `cellEquiv_change*_heq` helpers below are
-- `Path.eval_nil`, `Path.eval_toPath` and `Path.evalAdjunction_toPath` (all `rfl` lemmas).

/-- The represented horizontal identity evaluates to the usual left-adjoint identity square. -/
@[simp]
theorem cellEquiv_representation_hId {a b : B} (l : Adj.Hom a b) :
    @DFunLike.coe (_ ≃ (𝟙 a ≫ l.l ⟶ l.l ≫ 𝟙 b))
      ((leftAdjointDoubleCategory B).Square (𝟙 a) (𝟙 b) l l) _ _
      (cellEquiv (𝟙 a).toPath (𝟙 b).toPath
        (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ l)
        (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ l))
      ((representation B).hId l) = (λ_ l.l).hom ≫ (ρ_ l.l).inv := by
  rw [ImplicitDoubleCategory.Representation.hId_def]
  apply eq_of_heq
  refine (cellEquiv_changeBottom_heq_of_hom_heq ((representation B).horizontal.unitIso b) rfl
    (heq_of_eq (horizontalRepresentation_unitIso_hom b)) _).trans ?_
  refine (cellEquiv_changeTop_heq_of_inv_heq ((representation B).horizontal.unitIso a) rfl
    (heq_of_eq (horizontalRepresentation_unitIso_inv a)) _).trans ?_
  exact heq_of_eq (cellEquiv_hId _)

/-- The represented vertical identity evaluates to the usual left-adjoint identity square. -/
@[simp]
theorem cellEquiv_representation_vId {a b : B} (p : a ⟶ b) :
    @DFunLike.coe (_ ≃ (p ≫ 𝟙 b ⟶ 𝟙 a ≫ p))
      ((leftAdjointDoubleCategory B).Square p p
        (Adj.Hom.mk (Adjunction.id a)) (Adj.Hom.mk (Adjunction.id b))) _ _
      (cellEquiv p.toPath p.toPath
        (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ (Adj.Hom.mk (Adjunction.id a)))
        (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ (Adj.Hom.mk (Adjunction.id b))))
      ((representation B).vId p) = (ρ_ p).hom ≫ (λ_ p).inv := by
  rw [ImplicitDoubleCategory.Representation.vId_def]
  apply eq_of_heq
  refine (cellEquiv_changeRight_heq_of_hom_eq ((representation B).vertical.unitIso b) rfl
    ((verticalRepresentation_unitIso_hom (B := B) b).trans (eqToHom_refl _ rfl).symm) _).trans ?_
  refine (cellEquiv_changeLeft_heq_of_inv_eq ((representation B).vertical.unitIso a) rfl
    ((verticalRepresentation_unitIso_inv (B := B) a).trans (eqToHom_refl _ rfl).symm) _).trans ?_
  exact heq_of_eq (cellEquiv_vId _)

/-- Represented horizontal pasting evaluates to the usual pasting, with no remaining
path comparison factors. -/
@[simp]
theorem cellEquiv_representation_hComp {a b c d e f : B} {p : a ⟶ b} {q : b ⟶ c}
    {r : d ⟶ e} {t : e ⟶ f} {l : Adj.Hom a d} {m : Adj.Hom b e} {n : Adj.Hom c f}
    (α : (leftAdjointDoubleCategory B).Square p r l m)
    (β : (leftAdjointDoubleCategory B).Square q t m n) :
    @DFunLike.coe (_ ≃ ((p ≫ q) ≫ n.l ⟶ l.l ≫ r ≫ t))
      ((leftAdjointDoubleCategory B).Square (p ≫ q) (r ≫ t) l n) _ _
      (cellEquiv (p ≫ q).toPath (r ≫ t).toPath
        (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ l)
        (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ n))
      ((representation B).hComp α β) =
        leftAdjointSquare.vcomp (cellEquiv p.toPath r.toPath _ _ α)
          (cellEquiv q.toPath t.toPath _ _ β) := by
  rw [ImplicitDoubleCategory.Representation.hComp_def]
  apply eq_of_heq
  refine (cellEquiv_changeBottom_heq_of_hom_heq ((representation B).horizontal.mulIso r t) rfl
    (heq_of_eq (horizontalRepresentation_mulIso_hom r t)) _).trans ?_
  refine (cellEquiv_changeTop_heq_of_inv_heq ((representation B).horizontal.mulIso p q) rfl
    (heq_of_eq (horizontalRepresentation_mulIso_inv p q)) _).trans ?_
  have hc := cellEquiv_hComp α β
  rw [Path.evalComp_toPath_toPath, Path.evalComp_toPath_toPath] at hc
  -- The boundaries of `hc` are `p ≫ q` and `r ≫ t` up to `Path.evalComp_toPath_toPath` (`rfl`),
  -- which `exact` unfolds.
  exact (heq_of_eq hc).trans (heq_of_eq
    (whiskerRight_comp_comp_whiskerLeft_eq _ (Iso.refl_hom _) (Iso.refl_inv _)))

/-- Represented vertical pasting evaluates to the usual pasting with the full specified
composite adjunctions on its vertical boundaries. -/
@[simp]
theorem cellEquiv_representation_vComp {a b c d e f : B} {p : a ⟶ b} {q : c ⟶ d}
    {r : e ⟶ f} {l : Adj.Hom a c} {m : Adj.Hom b d}
    {n : Adj.Hom c e} {t : Adj.Hom d f}
    (α : (leftAdjointDoubleCategory B).Square p q l m)
    (β : (leftAdjointDoubleCategory B).Square q r n t) :
    @DFunLike.coe (_ ≃ (p ≫ m.l ≫ t.l ⟶ (l.l ≫ n.l) ≫ r))
      ((leftAdjointDoubleCategory B).Square p r
        (Adj.Hom.mk (l.adj.comp n.adj)) (Adj.Hom.mk (m.adj.comp t.adj))) _ _
      (cellEquiv p.toPath r.toPath
        (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ (Adj.Hom.mk (l.adj.comp n.adj)))
        (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ (Adj.Hom.mk (m.adj.comp t.adj))))
      ((representation B).vComp α β) =
        leftAdjointSquare.hcomp (cellEquiv p.toPath q.toPath _ _ α)
          (cellEquiv q.toPath r.toPath _ _ β) := by
  rw [ImplicitDoubleCategory.Representation.vComp_def]
  apply eq_of_heq
  refine (cellEquiv_changeRight_heq_of_hom_eq ((representation B).vertical.mulIso m t) rfl
    ((verticalRepresentation_mulIso_hom (B := B) m t).trans (eqToHom_refl _ rfl).symm) _).trans ?_
  refine (cellEquiv_changeLeft_heq_of_inv_eq ((representation B).vertical.mulIso l n) rfl
    ((verticalRepresentation_mulIso_inv (B := B) l n).trans (eqToHom_refl _ rfl).symm) _).trans ?_
  have hc := cellEquiv_vComp α β
  rw [Path.evalAdjunctionComp_toPath_toPath, Path.evalAdjunctionComp_toPath_toPath] at hc
  -- The left boundary `(l.toPath.comp n.toPath).evalAdjunction.l` is `l.l ≫ n.l` by
  -- `Path.evalAdjunction_toPath_comp_toPath` (`rfl`), so the final `rfl` closes it.
  exact (heq_of_eq hc).trans (heq_of_eq
    (whiskerLeft_comp_comp_whiskerRight_eq _ (by simp [Adj.lIso]) (by simp [Adj.lIso]; rfl)))

end TauCeti.Bicategory.leftAdjointDoubleCategory

namespace TauCeti.Bicategory.rightAdjointDoubleCategory

open CategoryTheory CategoryTheory.Bicategory Quiver StrictDoubleCategory

variable {B : Type u} [CategoryTheory.Bicategory.{w, v} B]

private theorem matesFunctor_mapSquare_eq {a b c d : B}
    {p : a ⟶ b} {q : c ⟶ d} {l : Adj.Hom a c} {r : Adj.Hom b d}
    (α : (leftAdjointDoubleCategory B).Square p q l r) :
    (matesFunctor B).mapSquare α = (matesDoubleIso B).hom.map α :=
  (ImplicitDoubleFunctor.mapSquare_def _ _).trans
    (eq_of_heq (DoubleCategoryStruct.Cell.cast_heq
      (D := (rightAdjointDoubleCategory B).toDoubleCategoryStruct) _ _ _ _ _))

private theorem mates_map_singleton_eq {a b c d : B}
    {p : a ⟶ b} {q : c ⟶ d} {l : Adj.Hom a c} {r : Adj.Hom b d}
    (α : (leftAdjointDoubleCategory B).Square p q l r)
    {σ : p ≫ r.l ⟶ l.l ≫ q}
    (hσ : @DFunLike.coe (_ ≃ (p ≫ r.l ⟶ l.l ≫ q))
      ((leftAdjointDoubleCategory B).Square p q l r) _ _
      (leftAdjointDoubleCategory.cellEquiv p.toPath q.toPath
        (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ l)
        (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ r)) α = σ) :
    (matesDoubleIso B).hom.map α = mateEquiv l.adj r.adj σ := by
  subst hσ
  -- `mates_map` is stated for the evaluated singleton boundaries, which are `l` and `r` by
  -- `Path.evalAdjunction_toPath` (`rfl`); `rw` cannot use that lemma because the type of the
  -- cell depends on these boundaries, so `exact` matches them up to this unfolding.
  exact mates_map α

/-- The represented right-adjoint horizontal identity has the usual unitor formula. -/
@[simp]
theorem representation_hId {a b : B} (l : Adj.Hom a b) :
    (representation B).hId l = (ρ_ l.r).hom ≫ (λ_ l.r).inv := by
  have h := (mates_preservesHorizontalRepresentation B).mapSquare_hId
    (S₁ := leftAdjointDoubleCategory.representation B) (S₂ := representation B) l
  rw [matesFunctor_mapSquare_eq] at h
  have h' : (matesDoubleIso B).hom.map ((leftAdjointDoubleCategory.representation B).hId l) =
      (representation B).hId l :=
    eq_of_heq ((heq_of_eq h).trans (DoubleCategoryStruct.Cell.cast_heq ..))
  exact h'.symm.trans ((mates_map_singleton_eq _
    (leftAdjointDoubleCategory.cellEquiv_representation_hId l)).trans
    (mateEquiv_leftUnitor_hom_rightUnitor_inv l.adj))

/-- The represented right-adjoint vertical identity uses the specified identity adjunctions. -/
@[simp]
theorem representation_vId {a b : B} (p : a ⟶ b) :
    (representation B).vId p = (λ_ p).hom ≫ (ρ_ p).inv := by
  have h := ImplicitDoubleFunctor.PreservesHorizontalRepresentation.mapSquare_vId
    (S₁ := leftAdjointDoubleCategory.representation B) (S₂ := representation B)
    (mates_preservesVerticalRepresentation B) p
  rw [matesFunctor_mapSquare_eq] at h
  have h' : (matesDoubleIso B).hom.map ((leftAdjointDoubleCategory.representation B).vId p) =
      (representation B).vId p :=
    eq_of_heq ((heq_of_eq h).trans (DoubleCategoryStruct.Cell.cast_heq ..))
  apply eq_of_heq
  refine (heq_of_eq h'.symm).trans ?_
  refine (heq_of_eq (mates_map_singleton_eq _
    (leftAdjointDoubleCategory.cellEquiv_representation_vId p))).trans ?_
  have hid : mateEquiv (Adjunction.id a) (Adjunction.id b) ((ρ_ p).hom ≫ (λ_ p).inv) =
      (λ_ p).hom ≫ (ρ_ p).inv := by
    simpa only [Category.id_comp] using mateEquiv_adjunction_id (𝟙 p)
  -- `mateEquiv` above is on `(Adj.Hom.mk (Adjunction.id a)).adj`, which is `Adjunction.id a`
  -- since `Adj.Hom.adj` projects out of the constructor (`rfl`), so `hid` applies as stated.
  exact heq_of_eq hid

/-- Taking mates preserves represented horizontal pasting of singleton squares. -/
theorem mates_map_representation_hComp {a b c d e f : B} {p : a ⟶ b} {q : b ⟶ c}
    {r : d ⟶ e} {t : e ⟶ f} {l : Adj.Hom a d} {m : Adj.Hom b e} {n : Adj.Hom c f}
    (α : (leftAdjointDoubleCategory B).Square p r l m)
    (β : (leftAdjointDoubleCategory B).Square q t m n) :
    (matesDoubleIso B).hom.map ((leftAdjointDoubleCategory.representation B).hComp α β) =
      (representation B).hComp ((matesDoubleIso B).hom.map α) ((matesDoubleIso B).hom.map β) := by
  have h := (mates_preservesHorizontalRepresentation B).mapSquare_hComp
    (S₁ := leftAdjointDoubleCategory.representation B) (S₂ := representation B) α β
  rw [matesFunctor_mapSquare_eq, matesFunctor_mapSquare_eq, matesFunctor_mapSquare_eq] at h
  exact eq_of_heq ((heq_of_eq h).trans (DoubleCategoryStruct.Cell.cast_heq ..))

/-- Taking mates preserves represented vertical pasting of singleton squares. -/
theorem mates_map_representation_vComp {a b c d e f : B} {p : a ⟶ b} {q : c ⟶ d}
    {r : e ⟶ f} {l : Adj.Hom a c} {m : Adj.Hom b d}
    {n : Adj.Hom c e} {t : Adj.Hom d f}
    (α : (leftAdjointDoubleCategory B).Square p q l m)
    (β : (leftAdjointDoubleCategory B).Square q r n t) :
    (matesDoubleIso B).hom.map ((leftAdjointDoubleCategory.representation B).vComp α β) =
      (representation B).vComp ((matesDoubleIso B).hom.map α) ((matesDoubleIso B).hom.map β) := by
  have h := ImplicitDoubleFunctor.PreservesHorizontalRepresentation.mapSquare_vComp
    (S₁ := leftAdjointDoubleCategory.representation B) (S₂ := representation B)
    (mates_preservesVerticalRepresentation B) α β
  rw [matesFunctor_mapSquare_eq, matesFunctor_mapSquare_eq, matesFunctor_mapSquare_eq] at h
  exact eq_of_heq ((heq_of_eq h).trans (DoubleCategoryStruct.Cell.cast_heq ..))

/-- Represented horizontal pasting of right-adjoint squares is their usual bicategorical
pasting, with no residual path comparisons. -/
@[simp]
theorem representation_hComp {a b c d e f : B} {p : a ⟶ b} {q : b ⟶ c}
    {r : d ⟶ e} {t : e ⟶ f} {l : Adj.Hom a d} {m : Adj.Hom b e} {n : Adj.Hom c f}
    (α : (rightAdjointDoubleCategory B).Square p r l m)
    (β : (rightAdjointDoubleCategory B).Square q t m n) :
    (representation B).hComp α β = rightAdjointSquare.vcomp α β := by
  let α' : (leftAdjointDoubleCategory B).Square p r l m := (matesDoubleIso B).inv.map α
  let β' : (leftAdjointDoubleCategory B).Square q t m n := (matesDoubleIso B).inv.map β
  have hα : (matesDoubleIso B).hom.map α' = α := mates_map_inv_map α
  have hβ : (matesDoubleIso B).hom.map β' = β := mates_map_inv_map β
  have hmα : (matesDoubleIso B).hom.map α' =
      mateEquiv l.adj m.adj (leftAdjointDoubleCategory.cellEquiv p.toPath r.toPath _ _ α') :=
    mates_map_singleton_eq α' rfl
  have hmβ : (matesDoubleIso B).hom.map β' =
      mateEquiv m.adj n.adj (leftAdjointDoubleCategory.cellEquiv q.toPath t.toPath _ _ β') :=
    mates_map_singleton_eq β' rfl
  rw [← hα, ← hβ]
  refine (mates_map_representation_hComp α' β').symm.trans ?_
  refine (mates_map_singleton_eq _
    (leftAdjointDoubleCategory.cellEquiv_representation_hComp α' β')).trans ?_
  rw [hmα, hmβ]
  exact mateEquiv_vcomp l.adj m.adj n.adj _ _

/-- Represented vertical pasting of right-adjoint squares uses the usual reversed order
of right adjoints, retaining the full composite adjunctions. -/
@[simp]
theorem representation_vComp {a b c d e f : B} {p : a ⟶ b} {q : c ⟶ d}
    {r : e ⟶ f} {l : Adj.Hom a c} {m : Adj.Hom b d}
    {n : Adj.Hom c e} {t : Adj.Hom d f}
    (α : (rightAdjointDoubleCategory B).Square p q l m)
    (β : (rightAdjointDoubleCategory B).Square q r n t) :
    (representation B).vComp α β = rightAdjointSquare.hcomp α β := by
  let α' : (leftAdjointDoubleCategory B).Square p q l m := (matesDoubleIso B).inv.map α
  let β' : (leftAdjointDoubleCategory B).Square q r n t := (matesDoubleIso B).inv.map β
  have hα : (matesDoubleIso B).hom.map α' = α := mates_map_inv_map α
  have hβ : (matesDoubleIso B).hom.map β' = β := mates_map_inv_map β
  have hmα : (matesDoubleIso B).hom.map α' =
      mateEquiv l.adj m.adj (leftAdjointDoubleCategory.cellEquiv p.toPath q.toPath _ _ α') :=
    mates_map_singleton_eq α' rfl
  have hmβ : (matesDoubleIso B).hom.map β' =
      mateEquiv n.adj t.adj (leftAdjointDoubleCategory.cellEquiv q.toPath r.toPath _ _ β') :=
    mates_map_singleton_eq β' rfl
  rw [← hα, ← hβ]
  refine (mates_map_representation_vComp α' β').symm.trans ?_
  refine (mates_map_singleton_eq _
    (leftAdjointDoubleCategory.cellEquiv_representation_vComp α' β')).trans ?_
  rw [hmα, hmβ]
  -- The mate equivalence is indexed by the singleton evaluations of the chosen vertical
  -- generators, which are the full composites (`Path.evalAdjunction_toPath`, `rfl`).
  exact mateEquiv_hcomp l.adj m.adj n.adj t.adj _ _

end TauCeti.Bicategory.rightAdjointDoubleCategory
