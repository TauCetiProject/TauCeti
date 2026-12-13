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

-- Fix coercion codomains explicitly: inferred path-evaluation types are not simp normal forms.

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
  erw [cellEquiv_changeBottom, cellEquiv_changeTop]
  dsimp only [representation]
  erw [horizontalRepresentation_unitIso_inv, horizontalRepresentation_unitIso_hom, cellEquiv_hId]
  -- Give the identity whiskers ambient boundary types; the evaluated types prevent simp matching.
  change (𝟙 (𝟙 a) ▷ l.l ≫ (λ_ l.l).hom ≫ (ρ_ l.l).inv) ≫ l.l ◁ 𝟙 (𝟙 b) = _
  simp only [id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id]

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
  erw [cellEquiv_changeRight, cellEquiv_changeLeft]
  dsimp only [representation]
  have hb := congrArg (fun α ↦ α.unop.τl) (verticalRepresentation_unitIso_hom (B := B) b)
  have ha := congrArg (fun α ↦ α.unop.τl) (verticalRepresentation_unitIso_inv (B := B) a)
  erw [verticalEvaluation_map_τl, VerticalGlobular.homEquiv_apply] at hb ha
  erw [hb, ha, cellEquiv_vId]
  -- Normalize the dependent evaluation and opposite-category types before simplifying.
  change p ◁ 𝟙 (𝟙 b) ≫ ((ρ_ p).hom ≫ (λ_ p).inv) ≫ 𝟙 (𝟙 a) ▷ p = _
  simp only [whiskerLeft_id, id_whiskerRight, Category.id_comp, Category.comp_id]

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
  erw [cellEquiv_changeBottom, cellEquiv_changeTop, cellEquiv_hComp]
  dsimp only [representation]
  erw [horizontalRepresentation_mulIso_inv, horizontalRepresentation_mulIso_hom]
  erw [Path.evalComp_toPath, Path.evalComp_toPath]
  -- Singleton paths are snoc constructors; expose them to apply the evaluation formula.
  erw [Path.evalCons_cons, Path.evalCons_cons]
  let γ : (p ≫ q) ≫ n.l ⟶ l.l ≫ r ≫ t :=
    leftAdjointSquare.vcomp (cellEquiv p.toPath r.toPath _ _ α)
      (cellEquiv q.toPath t.toPath _ _ β)
  -- Normalize the dependent evaluation types so simp sees ambient identity whiskers.
  change (𝟙 (p ≫ q) ▷ n.l ≫ 𝟙 (p ≫ q) ▷ n.l ≫ γ ≫ l.l ◁ 𝟙 (r ≫ t)) ≫
    l.l ◁ 𝟙 (r ≫ t) = γ
  simp only [id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id]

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
  erw [cellEquiv_changeRight, cellEquiv_changeLeft, cellEquiv_vComp]
  dsimp only [representation]
  have hmt := congrArg (fun α ↦ α.unop.τl)
    (verticalRepresentation_mulIso_hom (B := B) m t)
  have hln := congrArg (fun α ↦ α.unop.τl)
    (verticalRepresentation_mulIso_inv (B := B) l n)
  erw [verticalEvaluation_map_τl, VerticalGlobular.homEquiv_apply] at hmt hln
  erw [hmt, hln, Path.evalAdjunctionComp_cons_toPath, Path.evalAdjunctionComp_cons_toPath]
  simp only [Adj.lIso, Iso.refl_hom, Iso.refl_inv]
  let γ : p ≫ m.l ≫ t.l ⟶ (l.l ≫ n.l) ≫ r :=
    leftAdjointSquare.hcomp (cellEquiv p.toPath q.toPath _ _ α)
      (cellEquiv q.toPath r.toPath _ _ β)
  -- Normalize the dependent evaluation and adjunction-component types before simplifying.
  change p ◁ 𝟙 (m.l ≫ t.l) ≫ (p ◁ 𝟙 (m.l ≫ t.l) ≫ γ ≫
    𝟙 (l.l ≫ n.l) ▷ r) ≫ 𝟙 (l.l ≫ n.l) ▷ r = γ
  simp only [whiskerLeft_id, id_whiskerRight, Category.id_comp, Category.comp_id]

end TauCeti.Bicategory.leftAdjointDoubleCategory

namespace TauCeti.Bicategory.rightAdjointDoubleCategory

open CategoryTheory CategoryTheory.Bicategory Quiver StrictDoubleCategory

variable {B : Type u} [CategoryTheory.Bicategory.{w, v} B]

/-- Taking mates preserves represented horizontal identity squares. -/
theorem mates_map_representation_hId {a b : B} (l : Adj.Hom a b) :
    (matesDoubleIso B).hom.map ((leftAdjointDoubleCategory.representation B).hId l) =
      (representation B).hId l := by
  have h := (mates_preservesHorizontalRepresentation B).mapSquare_hId
    (S₁ := leftAdjointDoubleCategory.representation B) (S₂ := representation B) l
  simp only [ImplicitDoubleFunctor.mapSquare_def, matesFunctor] at h
  repeat' erw [DoubleCategoryStruct.Cell.cast_rfl] at h
  exact h

/-- The represented right-adjoint horizontal identity has the usual unitor formula. -/
@[simp]
theorem representation_hId {a b : B} (l : Adj.Hom a b) :
    (representation B).hId l = (ρ_ l.r).hom ≫ (λ_ l.r).inv := by
  calc
    _ = (matesDoubleIso B).hom.map ((leftAdjointDoubleCategory.representation B).hId l) :=
      (mates_map_representation_hId l).symm
    _ = _ := by
      rw [mates_map]
      erw [leftAdjointDoubleCategory.cellEquiv_representation_hId]
      exact mateEquiv_leftUnitor_hom_rightUnitor_inv l.adj

/-- Taking mates preserves represented vertical identity squares. -/
theorem mates_map_representation_vId {a b : B} (p : a ⟶ b) :
    (matesDoubleIso B).hom.map ((leftAdjointDoubleCategory.representation B).vId p) =
      (representation B).vId p := by
  have h := ImplicitDoubleFunctor.PreservesHorizontalRepresentation.mapSquare_vId
    (S₁ := leftAdjointDoubleCategory.representation B) (S₂ := representation B)
    (mates_preservesVerticalRepresentation B) p
  simp only [ImplicitDoubleFunctor.mapSquare_def, matesFunctor] at h
  repeat' erw [DoubleCategoryStruct.Cell.cast_rfl] at h
  exact h

/-- The represented right-adjoint vertical identity uses the specified identity adjunctions. -/
@[simp]
theorem representation_vId {a b : B} (p : a ⟶ b) :
    (representation B).vId p = (λ_ p).hom ≫ (ρ_ p).inv := by
  calc
    _ = (matesDoubleIso B).hom.map ((leftAdjointDoubleCategory.representation B).vId p) :=
      (mates_map_representation_vId p).symm
    _ = _ := by
      rw [mates_map]
      erw [leftAdjointDoubleCategory.cellEquiv_representation_vId]
      -- Normalize the dependent coercion of the mate equivalence: the vertical
      -- singleton boundaries evaluate to the specified identity adjunctions.
      change mateEquiv (Adjunction.id a) (Adjunction.id b)
        ((ρ_ p).hom ≫ (λ_ p).inv) = _
      simpa only [Category.id_comp] using mateEquiv_adjunction_id (𝟙 p)

/-- Taking mates preserves represented horizontal pasting of singleton squares. -/
theorem mates_map_representation_hComp {a b c d e f : B} {p : a ⟶ b} {q : b ⟶ c}
    {r : d ⟶ e} {t : e ⟶ f} {l : Adj.Hom a d} {m : Adj.Hom b e} {n : Adj.Hom c f}
    (α : (leftAdjointDoubleCategory B).Square p r l m)
    (β : (leftAdjointDoubleCategory B).Square q t m n) :
    (matesDoubleIso B).hom.map ((leftAdjointDoubleCategory.representation B).hComp α β) =
      (representation B).hComp ((matesDoubleIso B).hom.map α) ((matesDoubleIso B).hom.map β) := by
  have h := (mates_preservesHorizontalRepresentation B).mapSquare_hComp
    (S₁ := leftAdjointDoubleCategory.representation B) (S₂ := representation B) α β
  simp only [ImplicitDoubleFunctor.mapSquare_def, matesFunctor] at h
  repeat' erw [DoubleCategoryStruct.Cell.cast_rfl] at h
  exact h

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
  simp only [ImplicitDoubleFunctor.mapSquare_def, matesFunctor] at h
  repeat' erw [DoubleCategoryStruct.Cell.cast_rfl] at h
  exact h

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
  rw [← hα, ← hβ]
  calc
    _ = (matesDoubleIso B).hom.map
        ((leftAdjointDoubleCategory.representation B).hComp α' β') :=
      (mates_map_representation_hComp α' β').symm
    _ = _ := by
      simp only [mates_map]
      erw [leftAdjointDoubleCategory.cellEquiv_representation_hComp]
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
  rw [← hα, ← hβ]
  calc
    _ = (matesDoubleIso B).hom.map
        ((leftAdjointDoubleCategory.representation B).vComp α' β') :=
      (mates_map_representation_vComp α' β').symm
    _ = _ := by
      simp only [mates_map]
      erw [leftAdjointDoubleCategory.cellEquiv_representation_vComp]
      -- The mate equivalence carries a dependent coercion indexed by the chosen
      -- vertical generators; identify their singleton evaluations with the full composites.
      change mateEquiv (l.adj.comp n.adj) (m.adj.comp t.adj) _ = _
      exact mateEquiv_hcomp l.adj m.adj n.adj t.adj _ _

/-- Taking the inverse mate preserves represented horizontal identity squares. -/
theorem mates_inv_map_representation_hId {a b : B} (l : Adj.Hom a b) :
    (matesDoubleIso B).inv.map ((representation B).hId l) =
      (leftAdjointDoubleCategory.representation B).hId l := by
  rw [← mates_map_representation_hId]
  exact mates_inv_map_map _

/-- Taking the inverse mate preserves represented vertical identity squares. -/
theorem mates_inv_map_representation_vId {a b : B} (p : a ⟶ b) :
    (matesDoubleIso B).inv.map ((representation B).vId p) =
      (leftAdjointDoubleCategory.representation B).vId p := by
  rw [← mates_map_representation_vId]
  exact mates_inv_map_map _

/-- Taking the inverse mate preserves represented horizontal pasting of singleton squares. -/
theorem mates_inv_map_representation_hComp {a b c d e f : B} {p : a ⟶ b} {q : b ⟶ c}
    {r : d ⟶ e} {t : e ⟶ f} {l : Adj.Hom a d} {m : Adj.Hom b e} {n : Adj.Hom c f}
    (α : (rightAdjointDoubleCategory B).Square p r l m)
    (β : (rightAdjointDoubleCategory B).Square q t m n) :
    (matesDoubleIso B).inv.map ((representation B).hComp α β) =
      (leftAdjointDoubleCategory.representation B).hComp
        ((matesDoubleIso B).inv.map α) ((matesDoubleIso B).inv.map β) := by
  let α' : (leftAdjointDoubleCategory B).Square p r l m := (matesDoubleIso B).inv.map α
  let β' : (leftAdjointDoubleCategory B).Square q t m n := (matesDoubleIso B).inv.map β
  have hα : (matesDoubleIso B).hom.map α' = α := mates_map_inv_map α
  have hβ : (matesDoubleIso B).hom.map β' = β := mates_map_inv_map β
  rw [← hα, ← hβ]
  calc
    _ = (matesDoubleIso B).inv.map
        ((matesDoubleIso B).hom.map
          ((leftAdjointDoubleCategory.representation B).hComp α' β')) :=
      congrArg (matesDoubleIso B).inv.map (mates_map_representation_hComp α' β').symm
    _ = _ := by
      rw [mates_inv_map_map]
      exact congrArg₂ (leftAdjointDoubleCategory.representation B).hComp
        (mates_inv_map_map α').symm (mates_inv_map_map β').symm

/-- Taking the inverse mate preserves represented vertical pasting of singleton squares. -/
theorem mates_inv_map_representation_vComp {a b c d e f : B} {p : a ⟶ b} {q : c ⟶ d}
    {r : e ⟶ f} {l : Adj.Hom a c} {m : Adj.Hom b d}
    {n : Adj.Hom c e} {t : Adj.Hom d f}
    (α : (rightAdjointDoubleCategory B).Square p q l m)
    (β : (rightAdjointDoubleCategory B).Square q r n t) :
    (matesDoubleIso B).inv.map ((representation B).vComp α β) =
      (leftAdjointDoubleCategory.representation B).vComp
        ((matesDoubleIso B).inv.map α) ((matesDoubleIso B).inv.map β) := by
  let α' : (leftAdjointDoubleCategory B).Square p q l m := (matesDoubleIso B).inv.map α
  let β' : (leftAdjointDoubleCategory B).Square q r n t := (matesDoubleIso B).inv.map β
  have hα : (matesDoubleIso B).hom.map α' = α := mates_map_inv_map α
  have hβ : (matesDoubleIso B).hom.map β' = β := mates_map_inv_map β
  rw [← hα, ← hβ]
  calc
    _ = (matesDoubleIso B).inv.map
        ((matesDoubleIso B).hom.map
          ((leftAdjointDoubleCategory.representation B).vComp α' β')) :=
      congrArg (matesDoubleIso B).inv.map (mates_map_representation_vComp α' β').symm
    _ = _ := by
      rw [mates_inv_map_map]
      exact congrArg₂ (leftAdjointDoubleCategory.representation B).vComp
        (mates_inv_map_map α').symm (mates_inv_map_map β').symm

end TauCeti.Bicategory.rightAdjointDoubleCategory
