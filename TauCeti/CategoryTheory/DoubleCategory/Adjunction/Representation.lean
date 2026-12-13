/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Adjunction.Right.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Adjunction.Left.Representation
public import TauCeti.CategoryTheory.DoubleCategory.Adjunction.Vertical.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Adjunction.Globular
public import TauCeti.CategoryTheory.DoubleCategory.Implicit.CellEquiv
public import TauCeti.CategoryTheory.DoubleCategory.Representation.Reduction
import TauCeti.CategoryTheory.DoubleCategory.Representation.Functor
import TauCeti.CategoryTheory.DoubleCategory.Implicit.RepresentedFunctor.Concatenation

/-!
# Represented double isomorphism of mates

The left-adjoint and right-adjoint path double categories have the same chosen composites:
horizontal composition in the ambient bicategory, and composition of specified adjunctions
vertically. The comparison cells for the right-adjoint structure are the mates of those for
the left-adjoint structure, with both the horizontal and vertical comparisons given explicitly by
unitors (via `mateEquiv_adjunction_id` horizontally and reversed right-adjoint composites
vertically). Mapping globular isomorphisms gives their inverses as well as
their forward cells, including for the nullary comparisons between empty paths and singleton
identity generators.

`representedMatesDoubleIso` packages mates as a represented implicit double isomorphism.
It therefore preserves the recursively derived comparison of every path, in addition to
the chosen binary and nullary comparisons, and its inverse satisfies the same conditions.
Taking mates also preserves the horizontal and vertical path concatenation comparisons
`repCompIso` and commutes with four-sided boundary reduction `reduceCellEquiv` up to the
canonical equalities identifying the left- and right-adjoint representatives.
The ambient bicategory need not be strict.

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied Categorical
  Structures **34** (2026), article 26; Definitions 3.1–3.3 and Example 3.10.
* G. M. Kelly and R. Street, *Review of the elements of 2-categories*, Category Seminar,
  Lecture Notes in Mathematics **420** (1974), Proposition 2.2. Our vertical generators
  point along left adjoints, whereas their displayed arrows point along right adjoints.

The cell correspondence is Mathlib's `CategoryTheory.Bicategory.mateEquiv`, by
Yuma Mizuno and Joël Riou. The chosen left-adjoint representations are reused unchanged.
-/

public section

universe w v u

namespace TauCeti.Bicategory

open CategoryTheory CategoryTheory.Bicategory Quiver StrictDoubleCategory

variable (B : Type u) [CategoryTheory.Bicategory.{w, v} B]

namespace leftAdjointDoubleCategory

/-- Represent horizontal paths by their composites and vertical paths by their full
specified composite adjunctions, including units and counits. The body is exposed so the
horizontal and vertical generator bicategories compute in dependent cell types. -/
@[expose]
def representation : (leftAdjointDoubleCategory B).Representation where
  horizontal := horizontalRepresentation B
  vertical := verticalRepresentation B

@[simp]
theorem representation_horizontal :
    (representation B).horizontal = horizontalRepresentation B := (rfl)

@[simp]
theorem representation_vertical :
    (representation B).vertical = verticalRepresentation B := (rfl)

end leftAdjointDoubleCategory

namespace rightAdjointDoubleCategory

/-- The horizontal representation with the ambient identity and composition as generators.
Its globular comparisons are the mates of the left-adjoint comparisons. The body is exposed
so chosen generators compute in comparison boundary types. -/
@[expose]
def horizontalRepresentation : (rightAdjointDoubleCategory B).HorizontalRepresentation where
  unit := (leftAdjointDoubleCategory.horizontalRepresentation B).unit
  mul := (leftAdjointDoubleCategory.horizontalRepresentation B).mul
  unitIso a := ((matesDoubleIso B).hom.horizontalGlobularFunctor a a).mapIso
    ((leftAdjointDoubleCategory.horizontalRepresentation B).unitIso a)
  mulIso {a _ c} f g := ((matesDoubleIso B).hom.horizontalGlobularFunctor a c).mapIso
    ((leftAdjointDoubleCategory.horizontalRepresentation B).mulIso f g)

/-- The vertical representation chooses identity and composite specified adjunctions.
Mapping the globular comparisons retains the reversed order of their right adjoints. The body
is exposed so specified composites compute in comparison boundary types. -/
@[expose]
def verticalRepresentation : (rightAdjointDoubleCategory B).transpose.HorizontalRepresentation where
  unit := (leftAdjointDoubleCategory.verticalRepresentation B).unit
  mul := (leftAdjointDoubleCategory.verticalRepresentation B).mul
  unitIso a := ((matesDoubleIso B).hom.verticalGlobularFunctor a a).mapIso
    ((leftAdjointDoubleCategory.verticalRepresentation B).unitIso a)
  mulIso {a _ c} f g := ((matesDoubleIso B).hom.verticalGlobularFunctor a c).mapIso
    ((leftAdjointDoubleCategory.verticalRepresentation B).mulIso f g)

/-- Right-adjoint path squares carry both horizontal and vertical representations. The body
is exposed so the generator bicategories compute in dependent cell types. -/
@[expose]
def representation : (rightAdjointDoubleCategory B).Representation where
  horizontal := horizontalRepresentation B
  vertical := verticalRepresentation B

@[simp]
theorem representation_horizontal :
    (representation B).horizontal = horizontalRepresentation B := (rfl)

@[simp]
theorem representation_vertical :
    (representation B).vertical = verticalRepresentation B := (rfl)

@[simp]
theorem horizontalRepresentation_unit (a : B) :
    (horizontalRepresentation B).unit a = 𝟙 a := (rfl)

@[simp]
theorem horizontalRepresentation_mul {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    (horizontalRepresentation B).mul f g = f ≫ g := (rfl)

@[simp]
theorem verticalRepresentation_unit (a : B) :
    (verticalRepresentation B).unit a = Adj.Hom.mk (Adjunction.id a) := (rfl)

@[simp]
theorem verticalRepresentation_mul {a b c : B} (f : Adj.Hom a b) (g : Adj.Hom b c) :
    (verticalRepresentation B).mul f g = Adj.Hom.mk (f.adj.comp g.adj) := (rfl)

/-- The horizontal nullary comparison is the image of the left-adjoint comparison. -/
@[simp]
theorem horizontalRepresentation_unitIso_hom (a : B) :
    ((horizontalRepresentation B).unitIso a).hom.cell =
      (matesDoubleIso B).hom.map
        ((leftAdjointDoubleCategory.horizontalRepresentation B).unitIso a).hom.cell := (rfl)

@[simp]
theorem horizontalRepresentation_unitIso_inv (a : B) :
    ((horizontalRepresentation B).unitIso a).inv.cell =
      (matesDoubleIso B).hom.map
        ((leftAdjointDoubleCategory.horizontalRepresentation B).unitIso a).inv.cell := (rfl)

/-- Both sides of the horizontal binary comparison have the same evaluated composite. -/
@[simp]
theorem horizontalRepresentation_mulIso_hom {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    ((horizontalRepresentation B).mulIso f g).hom.cell =
      (matesDoubleIso B).hom.map
        ((leftAdjointDoubleCategory.horizontalRepresentation B).mulIso f g).hom.cell := (rfl)

@[simp]
theorem horizontalRepresentation_mulIso_inv {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    ((horizontalRepresentation B).mulIso f g).inv.cell =
      (matesDoubleIso B).hom.map
        ((leftAdjointDoubleCategory.horizontalRepresentation B).mulIso f g).inv.cell := (rfl)

/-- The chosen nullary comparison evaluates to the identity 2-cell of `𝟙 a`. -/
@[simp]
theorem horizontalEvaluation_unitIso_hom (a : B) :
    (horizontalEvaluation B a a).map ((horizontalRepresentation B).unitIso a).hom =
      𝟙 (𝟙 a) :=
  (horizontalEvaluation_mates_map
    ((leftAdjointDoubleCategory.horizontalRepresentation B).unitIso a).hom).trans
    (leftAdjointDoubleCategory.horizontalRepresentation_unitIso_hom a)

/-- The inverse nullary comparison evaluates to the identity 2-cell of `𝟙 a`. -/
@[simp]
theorem horizontalEvaluation_unitIso_inv (a : B) :
    (horizontalEvaluation B a a).map ((horizontalRepresentation B).unitIso a).inv =
      𝟙 (𝟙 a) :=
  (horizontalEvaluation_mates_map
    ((leftAdjointDoubleCategory.horizontalRepresentation B).unitIso a).inv).trans
    (leftAdjointDoubleCategory.horizontalRepresentation_unitIso_inv a)

/-- The chosen binary comparison evaluates to the identity 2-cell of `f ≫ g`. -/
@[simp]
theorem horizontalEvaluation_mulIso_hom {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    (horizontalEvaluation B a c).map ((horizontalRepresentation B).mulIso f g).hom =
      𝟙 (f ≫ g) :=
  (horizontalEvaluation_mates_map
    ((leftAdjointDoubleCategory.horizontalRepresentation B).mulIso f g).hom).trans
    (leftAdjointDoubleCategory.horizontalRepresentation_mulIso_hom f g)

/-- The inverse binary comparison evaluates to the identity 2-cell of `f ≫ g`. -/
@[simp]
theorem horizontalEvaluation_mulIso_inv {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    (horizontalEvaluation B a c).map ((horizontalRepresentation B).mulIso f g).inv =
      𝟙 (f ≫ g) :=
  (horizontalEvaluation_mates_map
    ((leftAdjointDoubleCategory.horizontalRepresentation B).mulIso f g).inv).trans
    (leftAdjointDoubleCategory.horizontalRepresentation_mulIso_inv f g)

/-- The underlying cell of the chosen nullary horizontal comparison in
`rightAdjointDoubleCategory` is `(λ_ (𝟙 a)).hom ≫ (ρ_ (𝟙 a)).inv`. -/
theorem horizontalRepresentation_unitIso_hom_cell (a : B) :
    ((horizontalRepresentation B).unitIso a).hom.cell =
      (λ_ (𝟙 a)).hom ≫ (ρ_ (𝟙 a)).inv :=
  (horizontalGlobular_cell ((horizontalRepresentation B).unitIso a).hom).trans
    ((congrArg (fun σ ↦ (λ_ (𝟙 a)).hom ≫ σ ≫ (ρ_ (𝟙 a)).inv)
      (horizontalEvaluation_unitIso_hom B a)).trans
      (congrArg ((λ_ (𝟙 a)).hom ≫ ·) (Category.id_comp _)))

/-- The underlying cell of the inverse nullary horizontal comparison in
`rightAdjointDoubleCategory` is `(λ_ (𝟙 a)).hom ≫ (ρ_ (𝟙 a)).inv`. -/
theorem horizontalRepresentation_unitIso_inv_cell (a : B) :
    ((horizontalRepresentation B).unitIso a).inv.cell =
      (λ_ (𝟙 a)).hom ≫ (ρ_ (𝟙 a)).inv :=
  (horizontalGlobular_cell ((horizontalRepresentation B).unitIso a).inv).trans
    ((congrArg (fun σ ↦ (λ_ (𝟙 a)).hom ≫ σ ≫ (ρ_ (𝟙 a)).inv)
      (horizontalEvaluation_unitIso_inv B a)).trans
      (congrArg ((λ_ (𝟙 a)).hom ≫ ·) (Category.id_comp _)))

/-- The underlying cell of the chosen binary horizontal comparison in
`rightAdjointDoubleCategory` is `(λ_ (f ≫ g)).hom ≫ (ρ_ (f ≫ g)).inv`. -/
theorem horizontalRepresentation_mulIso_hom_cell {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    ((horizontalRepresentation B).mulIso f g).hom.cell =
      (λ_ (f ≫ g)).hom ≫ (ρ_ (f ≫ g)).inv :=
  (horizontalGlobular_cell ((horizontalRepresentation B).mulIso f g).hom).trans
    ((congrArg (fun σ ↦ (λ_ (f ≫ g)).hom ≫ σ ≫ (ρ_ (f ≫ g)).inv)
      (horizontalEvaluation_mulIso_hom B f g)).trans
      (congrArg ((λ_ (f ≫ g)).hom ≫ ·) (Category.id_comp _)))

/-- The underlying cell of the inverse binary horizontal comparison in
`rightAdjointDoubleCategory` is `(λ_ (f ≫ g)).hom ≫ (ρ_ (f ≫ g)).inv`. -/
theorem horizontalRepresentation_mulIso_inv_cell {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    ((horizontalRepresentation B).mulIso f g).inv.cell =
      (λ_ (f ≫ g)).hom ≫ (ρ_ (f ≫ g)).inv :=
  (horizontalGlobular_cell ((horizontalRepresentation B).mulIso f g).inv).trans
    ((congrArg (fun σ ↦ (λ_ (f ≫ g)).hom ≫ σ ≫ (ρ_ (f ≫ g)).inv)
      (horizontalEvaluation_mulIso_inv B f g)).trans
      (congrArg ((λ_ (f ≫ g)).hom ≫ ·) (Category.id_comp _)))

/-- The vertical nullary comparison uses the full specified identity adjunction. -/
@[simp]
theorem verticalRepresentation_unitIso_hom (a : B) :
    ((verticalRepresentation B).unitIso a).hom.cell =
      (matesDoubleIso B).hom.map
        ((leftAdjointDoubleCategory.verticalRepresentation B).unitIso a).hom.cell := (rfl)

@[simp]
theorem verticalRepresentation_unitIso_inv (a : B) :
    ((verticalRepresentation B).unitIso a).inv.cell =
      (matesDoubleIso B).hom.map
        ((leftAdjointDoubleCategory.verticalRepresentation B).unitIso a).inv.cell := (rfl)

/-- The vertical binary comparison uses the same specified composite on both sides. -/
@[simp]
theorem verticalRepresentation_mulIso_hom {a b c : B} (f : Adj.Hom a b) (g : Adj.Hom b c) :
    ((verticalRepresentation B).mulIso f g).hom.cell =
      (matesDoubleIso B).hom.map
        ((leftAdjointDoubleCategory.verticalRepresentation B).mulIso f g).hom.cell := (rfl)

@[simp]
theorem verticalRepresentation_mulIso_inv {a b c : B} (f : Adj.Hom a b) (g : Adj.Hom b c) :
    ((verticalRepresentation B).mulIso f g).inv.cell =
      (matesDoubleIso B).hom.map
        ((leftAdjointDoubleCategory.verticalRepresentation B).mulIso f g).inv.cell := (rfl)

/-- The chosen nullary vertical comparison evaluates to the identity conjugate pair on `𝟙 a`. -/
@[simp]
theorem verticalEvaluation_unitIso_hom (a : B) :
    (verticalEvaluation B a a).map ((verticalRepresentation B).unitIso a).hom =
      𝟙 (Opposite.op (Adj.Hom.mk (Adjunction.id a)) : ((⟨a⟩ : Adj B) ⟶ ⟨a⟩)ᵒᵖ) :=
  (verticalEvaluation_mates_map
    ((leftAdjointDoubleCategory.verticalRepresentation B).unitIso a).hom).trans
    (leftAdjointDoubleCategory.verticalRepresentation_unitIso_hom B a)

/-- The inverse nullary vertical comparison evaluates to the identity conjugate pair on `𝟙 a`. -/
@[simp]
theorem verticalEvaluation_unitIso_inv (a : B) :
    (verticalEvaluation B a a).map ((verticalRepresentation B).unitIso a).inv =
      𝟙 (Opposite.op (Adj.Hom.mk (Adjunction.id a)) : ((⟨a⟩ : Adj B) ⟶ ⟨a⟩)ᵒᵖ) :=
  (verticalEvaluation_mates_map
    ((leftAdjointDoubleCategory.verticalRepresentation B).unitIso a).inv).trans
    (leftAdjointDoubleCategory.verticalRepresentation_unitIso_inv B a)

/-- The chosen binary vertical comparison evaluates to the identity conjugate pair on the
specified composite adjunction, whose right adjoint has reversed factor order `g.r ≫ f.r`. -/
@[simp]
theorem verticalEvaluation_mulIso_hom {a b c : B} (f : Adj.Hom a b) (g : Adj.Hom b c) :
    (verticalEvaluation B a c).map ((verticalRepresentation B).mulIso f g).hom =
      𝟙 (Opposite.op (Adj.Hom.mk (f.adj.comp g.adj)) : ((⟨a⟩ : Adj B) ⟶ ⟨c⟩)ᵒᵖ) :=
  (verticalEvaluation_mates_map
    ((leftAdjointDoubleCategory.verticalRepresentation B).mulIso f g).hom).trans
    (leftAdjointDoubleCategory.verticalRepresentation_mulIso_hom B f g)

/-- The inverse binary vertical comparison evaluates to the identity of the same composite. -/
@[simp]
theorem verticalEvaluation_mulIso_inv {a b c : B} (f : Adj.Hom a b) (g : Adj.Hom b c) :
    (verticalEvaluation B a c).map ((verticalRepresentation B).mulIso f g).inv =
      𝟙 (Opposite.op (Adj.Hom.mk (f.adj.comp g.adj)) : ((⟨a⟩ : Adj B) ⟶ ⟨c⟩)ᵒᵖ) :=
  (verticalEvaluation_mates_map
    ((leftAdjointDoubleCategory.verticalRepresentation B).mulIso f g).inv).trans
    (leftAdjointDoubleCategory.verticalRepresentation_mulIso_inv B f g)

/-- The underlying cell of the chosen nullary vertical comparison in `rightAdjointDoubleCategory`
is `(ρ_ (𝟙 a)).hom ≫ (λ_ (𝟙 a)).inv`. -/
theorem verticalRepresentation_unitIso_hom_cell (a : B) :
    ((verticalRepresentation B).unitIso a).hom.cell =
      (ρ_ (𝟙 a)).hom ≫ (λ_ (𝟙 a)).inv := by
  have h := verticalGlobular_cell ((verticalRepresentation B).unitIso a).hom
  -- `(𝟙 (Opposite.op _)).unop.τr` is definitionally `𝟙 _`.
  erw [verticalEvaluation_unitIso_hom, Category.id_comp] at h
  exact h

/-- The underlying cell of the inverse nullary vertical comparison in `rightAdjointDoubleCategory`
is `(ρ_ (𝟙 a)).hom ≫ (λ_ (𝟙 a)).inv`. -/
theorem verticalRepresentation_unitIso_inv_cell (a : B) :
    ((verticalRepresentation B).unitIso a).inv.cell =
      (ρ_ (𝟙 a)).hom ≫ (λ_ (𝟙 a)).inv := by
  have h := verticalGlobular_cell ((verticalRepresentation B).unitIso a).inv
  -- `(𝟙 (Opposite.op _)).unop.τr` is definitionally `𝟙 _`.
  erw [verticalEvaluation_unitIso_inv, Category.id_comp] at h
  exact h

/-- The underlying cell of the chosen binary vertical comparison in `rightAdjointDoubleCategory`
is `(ρ_ (g.r ≫ f.r)).hom ≫ (λ_ (g.r ≫ f.r)).inv`, exhibiting the reversed composite right
adjoint. -/
theorem verticalRepresentation_mulIso_hom_cell {a b c : B} (f : Adj.Hom a b) (g : Adj.Hom b c) :
    ((verticalRepresentation B).mulIso f g).hom.cell =
      (ρ_ (g.r ≫ f.r)).hom ≫ (λ_ (g.r ≫ f.r)).inv := by
  have h := verticalGlobular_cell ((verticalRepresentation B).mulIso f g).hom
  -- `(𝟙 (Opposite.op _)).unop.τr` is definitionally `𝟙 _`.
  erw [verticalEvaluation_mulIso_hom, Category.id_comp] at h
  exact h

/-- The underlying cell of the inverse binary vertical comparison in `rightAdjointDoubleCategory`
is `(ρ_ (g.r ≫ f.r)).hom ≫ (λ_ (g.r ≫ f.r)).inv`. -/
theorem verticalRepresentation_mulIso_inv_cell {a b c : B} (f : Adj.Hom a b) (g : Adj.Hom b c) :
    ((verticalRepresentation B).mulIso f g).inv.cell =
      (ρ_ (g.r ≫ f.r)).hom ≫ (λ_ (g.r ≫ f.r)).inv := by
  have h := verticalGlobular_cell ((verticalRepresentation B).mulIso f g).inv
  -- `(𝟙 (Opposite.op _)).unop.τr` is definitionally `𝟙 _`.
  erw [verticalEvaluation_mulIso_inv, Category.id_comp] at h
  exact h

/-- Mates preserves the chosen horizontal composites and their comparison cells. -/
theorem mates_preservesHorizontalRepresentation :
    (matesFunctor B).PreservesHorizontalRepresentation
      (leftAdjointDoubleCategory.horizontalRepresentation B) (horizontalRepresentation B) where
  map_unit _ := rfl
  map_mul _ _ := rfl
  map_unitIso_hom _ := rfl
  map_mulIso_hom _ _ := rfl

/-- Mates preserves specified composite adjunctions and their vertical comparison cells. -/
theorem mates_preservesVerticalRepresentation :
    (matesFunctor B).transpose.PreservesHorizontalRepresentation
      (leftAdjointDoubleCategory.verticalRepresentation B) (verticalRepresentation B) where
  map_unit _ := rfl
  map_mul _ _ := rfl
  map_unitIso_hom _ := rfl
  map_mulIso_hom _ _ := rfl

/-- The right-adjoint horizontal representation recovers left-associated path evaluation. -/
@[simp]
theorem horizontalRepresentation_rep {a b : B} (p : Path a b) :
    (horizontalRepresentation B).rep p = p.eval := by
  have h := (mates_preservesHorizontalRepresentation B).map_rep p
  convert h.symm.trans (leftAdjointDoubleCategory.horizontalRepresentation_rep p) using 1
  rfl

/-- A right-adjoint vertical path represents its specified evaluated adjunction, including
its unit and counit; the right adjoints compose in reverse path order. -/
@[simp]
theorem verticalRepresentation_rep {a b : B} (p : @Path B (adjunctionQuiver B) a b) :
    (verticalRepresentation B).rep p = p.evalAdjunction := by
  have h := (mates_preservesVerticalRepresentation B).map_rep p
  convert h.symm.trans (leftAdjointDoubleCategory.verticalRepresentation_rep B p) using 1
  rfl

end rightAdjointDoubleCategory

/-- Taking mates is a represented implicit double isomorphism. Both strict inverse laws
hold as equalities of represented functors, and all objects and generators are fixed. The
body is exposed so the boundary maps compute when applying its cell map. -/
@[expose]
def representedMatesDoubleIso :
    RepresentedImplicitDoubleIso (leftAdjointDoubleCategory.representation B)
      (rightAdjointDoubleCategory.representation B) :=
  RepresentedImplicitDoubleIso.ofCellEquiv
    (D := leftAdjointDoubleCategory B) (E := rightAdjointDoubleCategory B)
    (fun {a b c d} {p q l r} ↦ leftAdjointDoubleCategory.mateCellEquiv B
      (p := p) (q := q) (l := l) (r := r))
    (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun α β ↦ by
      convert (matesDoubleIso B).hom.map_hComp α β using 1 <;> rfl)
    (fun α β ↦ by
      convert (matesDoubleIso B).hom.map_vComp α β using 1 <;> rfl)
    (by
      convert rightAdjointDoubleCategory.mates_preservesHorizontalRepresentation B using 1 <;> rfl)
    (by
      convert rightAdjointDoubleCategory.mates_preservesVerticalRepresentation B using 1 <;> rfl)

/-- Forgetting representations recovers the original strict double isomorphism of mates. -/
@[simp]
theorem representedMatesDoubleIso_toStrictDoubleIso :
    (representedMatesDoubleIso B).toStrictDoubleIso = matesDoubleIso B := by
  apply StrictDoubleIso.ext
  rfl

/-- The represented mates cell map is the original mates map on every path boundary. -/
-- Not `@[simp]`: it would rewrite the left-hand side of `toNatTrans_mates_map` in `Cat`.
theorem representedMatesDoubleIso_hom_map {a b c d : B} {p : Quiver.Path a b}
    {q : Quiver.Path c d} {l : @Quiver.Path B (adjunctionQuiver B) a c}
    {r : @Quiver.Path B (adjunctionQuiver B) b d}
    (α : (leftAdjointDoubleCategory B).Cell p q l r) :
    (representedMatesDoubleIso B).hom.map α = (matesDoubleIso B).hom.map α := rfl

/-- The represented inverse cell map is the original inverse mates map on every path
boundary. -/
-- Not `@[simp]`: it would rewrite the left-hand side of `toNatTrans_mates_inv_map` in `Cat`.
theorem representedMatesDoubleIso_inv_map {a b c d : B} {p : Quiver.Path a b}
    {q : Quiver.Path c d} {l : @Quiver.Path B (adjunctionQuiver B) a c}
    {r : @Quiver.Path B (adjunctionQuiver B) b d}
    (β : (rightAdjointDoubleCategory B).Cell p q l r) :
    (representedMatesDoubleIso B).inv.map β = (matesDoubleIso B).inv.map β := rfl

-- Not `@[simp]`: `representedMatesDoubleIso_{hom,inv}_toImplicitDoubleFunctor` rewrite
-- `(representedMatesDoubleIso B).{hom,inv}.toImplicitDoubleFunctor` to `matesFunctor B` /
-- `inverseMatesFunctor B`, making LHS patterns with `(representedMatesDoubleIso B).{hom,inv}.map`
-- non-canonical in `simpNF`.

section

variable {B}

/-- Applying the inverse represented mates functor after the forward one fixes each path cell. -/
theorem representedMatesDoubleIso_inv_map_hom_map {a b c d : B} {p : Quiver.Path a b}
    {q : Quiver.Path c d} {l : @Quiver.Path B (adjunctionQuiver B) a c}
    {r : @Quiver.Path B (adjunctionQuiver B) b d}
    (α : (leftAdjointDoubleCategory B).Cell p q l r) :
    (representedMatesDoubleIso B).inv.map ((representedMatesDoubleIso B).hom.map α) = α :=
  rightAdjointDoubleCategory.mates_inv_map_map α

/-- Applying the forward represented mates functor after its inverse fixes each path cell. -/
theorem representedMatesDoubleIso_hom_map_inv_map {a b c d : B} {p : Quiver.Path a b}
    {q : Quiver.Path c d} {l : @Quiver.Path B (adjunctionQuiver B) a c}
    {r : @Quiver.Path B (adjunctionQuiver B) b d}
    (β : (rightAdjointDoubleCategory B).Cell p q l r) :
    (representedMatesDoubleIso B).hom.map ((representedMatesDoubleIso B).inv.map β) = β :=
  rightAdjointDoubleCategory.mates_map_inv_map β

/-- On singleton boundaries, the represented mates functor acts by Mathlib's `mateEquiv`. -/
theorem representedMatesDoubleIso_hom_map_singletons {a b c d : B}
    (p : a ⟶ b) (q : c ⟶ d) (l : Adj.Hom a c) (r : Adj.Hom b d)
    (α : (leftAdjointDoubleCategory B).Cell p.toPath q.toPath
      (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ l)
      (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ r)) :
    (representedMatesDoubleIso B).hom.map α = CategoryTheory.Bicategory.mateEquiv l.adj r.adj
      (leftAdjointDoubleCategory.pathCellEquiv p.toPath q.toPath _ _ α) :=
  rightAdjointDoubleCategory.mates_map_singletons p q l r α

/-- On singleton boundaries, the inverse represented mates functor acts by the inverse mate. -/
theorem representedMatesDoubleIso_inv_map_singletons {a b c d : B}
    (p : a ⟶ b) (q : c ⟶ d) (l : Adj.Hom a c) (r : Adj.Hom b d)
    (β : (rightAdjointDoubleCategory B).Cell p.toPath q.toPath
      (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ l)
      (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ r)) :
    (representedMatesDoubleIso B).inv.map β =
      (leftAdjointDoubleCategory.pathCellEquiv p.toPath q.toPath
        (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ l)
        (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ r)).symm
        ((CategoryTheory.Bicategory.mateEquiv l.adj r.adj).symm β) :=
  rightAdjointDoubleCategory.mates_inv_map_singletons p q l r β

/-- The represented mates isomorphism preserves horizontal identity cells on arbitrary vertical
paths without boundary casts. -/
theorem representedMatesDoubleIso_hom_map_hId {a b : B}
    (l : @Quiver.Path B (adjunctionQuiver B) a b) :
    (representedMatesDoubleIso B).hom.map ((leftAdjointDoubleCategory B).hId l) =
      (rightAdjointDoubleCategory B).hId l :=
  rightAdjointDoubleCategory.mates_map_hId l

/-- The represented mates isomorphism preserves vertical identity cells on arbitrary horizontal
paths without boundary casts. -/
theorem representedMatesDoubleIso_hom_map_vId {a b : B} (p : Quiver.Path a b) :
    (representedMatesDoubleIso B).hom.map ((leftAdjointDoubleCategory B).vId p) =
      (rightAdjointDoubleCategory B).vId p :=
  rightAdjointDoubleCategory.mates_map_vId p

/-- The represented mates isomorphism preserves horizontal pasting on arbitrary path boundaries
without boundary casts. -/
theorem representedMatesDoubleIso_hom_map_hComp {a b c d e f : B}
    {p : Quiver.Path a b} {q : Quiver.Path b c}
    {r : Quiver.Path d e} {t : Quiver.Path e f}
    {l : @Quiver.Path B (adjunctionQuiver B) a d}
    {m : @Quiver.Path B (adjunctionQuiver B) b e}
    {n : @Quiver.Path B (adjunctionQuiver B) c f}
    (α : (leftAdjointDoubleCategory B).Cell p r l m)
    (β : (leftAdjointDoubleCategory B).Cell q t m n) :
    (representedMatesDoubleIso B).hom.map ((leftAdjointDoubleCategory B).hComp α β) =
      (rightAdjointDoubleCategory B).hComp
        ((representedMatesDoubleIso B).hom.map α)
        ((representedMatesDoubleIso B).hom.map β) :=
  rightAdjointDoubleCategory.mates_map_hComp α β

/-- The represented mates isomorphism preserves vertical pasting on arbitrary path boundaries
without boundary casts. -/
theorem representedMatesDoubleIso_hom_map_vComp {a b c d e f : B}
    {p : Quiver.Path a b} {q : Quiver.Path c d} {r : Quiver.Path e f}
    {l : @Quiver.Path B (adjunctionQuiver B) a c}
    {m : @Quiver.Path B (adjunctionQuiver B) b d}
    {n : @Quiver.Path B (adjunctionQuiver B) c e}
    {t : @Quiver.Path B (adjunctionQuiver B) d f}
    (α : (leftAdjointDoubleCategory B).Cell p q l m)
    (β : (leftAdjointDoubleCategory B).Cell q r n t) :
    (representedMatesDoubleIso B).hom.map ((leftAdjointDoubleCategory B).vComp α β) =
      (rightAdjointDoubleCategory B).vComp
        ((representedMatesDoubleIso B).hom.map α)
        ((representedMatesDoubleIso B).hom.map β) :=
  rightAdjointDoubleCategory.mates_map_vComp α β

/-- Taking mates along `representedMatesDoubleIso` commutes with middle-four interchange on any
`2 × 2` grid of arbitrary path squares. -/
theorem representedMatesDoubleIso_hom_map_interchange {a b c d e f g k i : B}
    {p : Quiver.Path a b} {q : Quiver.Path b c} {r : Quiver.Path d e}
    {t : Quiver.Path e f} {x : Quiver.Path g k} {y : Quiver.Path k i}
    {l : @Quiver.Path B (adjunctionQuiver B) a d}
    {m : @Quiver.Path B (adjunctionQuiver B) b e}
    {n : @Quiver.Path B (adjunctionQuiver B) c f}
    {l' : @Quiver.Path B (adjunctionQuiver B) d g}
    {m' : @Quiver.Path B (adjunctionQuiver B) e k}
    {n' : @Quiver.Path B (adjunctionQuiver B) f i}
    (α : (leftAdjointDoubleCategory B).Cell p r l m)
    (β : (leftAdjointDoubleCategory B).Cell q t m n)
    (γ : (leftAdjointDoubleCategory B).Cell r x l' m')
    (δ : (leftAdjointDoubleCategory B).Cell t y m' n') :
    (representedMatesDoubleIso B).hom.map
        ((leftAdjointDoubleCategory B).vComp
          ((leftAdjointDoubleCategory B).hComp α β)
          ((leftAdjointDoubleCategory B).hComp γ δ)) =
      (rightAdjointDoubleCategory B).hComp
        ((rightAdjointDoubleCategory B).vComp
          ((representedMatesDoubleIso B).hom.map α)
          ((representedMatesDoubleIso B).hom.map γ))
        ((rightAdjointDoubleCategory B).vComp
          ((representedMatesDoubleIso B).hom.map β)
          ((representedMatesDoubleIso B).hom.map δ)) :=
  rightAdjointDoubleCategory.mates_map_interchange α β γ δ

/-- The inverse represented mates isomorphism preserves horizontal identity cells on arbitrary
vertical paths without boundary casts. -/
theorem representedMatesDoubleIso_inv_map_hId {a b : B}
    (l : @Quiver.Path B (adjunctionQuiver B) a b) :
    (representedMatesDoubleIso B).inv.map ((rightAdjointDoubleCategory B).hId l) =
      (leftAdjointDoubleCategory B).hId l :=
  rightAdjointDoubleCategory.mates_inv_map_hId l

/-- The inverse represented mates isomorphism preserves vertical identity cells on arbitrary
horizontal paths without boundary casts. -/
theorem representedMatesDoubleIso_inv_map_vId {a b : B} (p : Quiver.Path a b) :
    (representedMatesDoubleIso B).inv.map ((rightAdjointDoubleCategory B).vId p) =
      (leftAdjointDoubleCategory B).vId p :=
  rightAdjointDoubleCategory.mates_inv_map_vId p

/-- The inverse represented mates isomorphism preserves horizontal pasting on arbitrary path
boundaries without boundary casts. -/
theorem representedMatesDoubleIso_inv_map_hComp {a b c d e f : B}
    {p : Quiver.Path a b} {q : Quiver.Path b c}
    {r : Quiver.Path d e} {t : Quiver.Path e f}
    {l : @Quiver.Path B (adjunctionQuiver B) a d}
    {m : @Quiver.Path B (adjunctionQuiver B) b e}
    {n : @Quiver.Path B (adjunctionQuiver B) c f}
    (α : (rightAdjointDoubleCategory B).Cell p r l m)
    (β : (rightAdjointDoubleCategory B).Cell q t m n) :
    (representedMatesDoubleIso B).inv.map ((rightAdjointDoubleCategory B).hComp α β) =
      (leftAdjointDoubleCategory B).hComp
        ((representedMatesDoubleIso B).inv.map α)
        ((representedMatesDoubleIso B).inv.map β) :=
  rightAdjointDoubleCategory.mates_inv_map_hComp α β

/-- The inverse represented mates isomorphism preserves vertical pasting on arbitrary path
boundaries without boundary casts. -/
theorem representedMatesDoubleIso_inv_map_vComp {a b c d e f : B}
    {p : Quiver.Path a b} {q : Quiver.Path c d} {r : Quiver.Path e f}
    {l : @Quiver.Path B (adjunctionQuiver B) a c}
    {m : @Quiver.Path B (adjunctionQuiver B) b d}
    {n : @Quiver.Path B (adjunctionQuiver B) c e}
    {t : @Quiver.Path B (adjunctionQuiver B) d f}
    (α : (rightAdjointDoubleCategory B).Cell p q l m)
    (β : (rightAdjointDoubleCategory B).Cell q r n t) :
    (representedMatesDoubleIso B).inv.map ((rightAdjointDoubleCategory B).vComp α β) =
      (leftAdjointDoubleCategory B).vComp
        ((representedMatesDoubleIso B).inv.map α)
        ((representedMatesDoubleIso B).inv.map β) :=
  rightAdjointDoubleCategory.mates_inv_map_vComp α β

/-- Taking the inverse mate along `representedMatesDoubleIso` commutes with middle-four
interchange on any `2 × 2` grid of arbitrary path squares. -/
theorem representedMatesDoubleIso_inv_map_interchange {a b c d e f g k i : B}
    {p : Quiver.Path a b} {q : Quiver.Path b c} {r : Quiver.Path d e}
    {t : Quiver.Path e f} {x : Quiver.Path g k} {y : Quiver.Path k i}
    {l : @Quiver.Path B (adjunctionQuiver B) a d}
    {m : @Quiver.Path B (adjunctionQuiver B) b e}
    {n : @Quiver.Path B (adjunctionQuiver B) c f}
    {l' : @Quiver.Path B (adjunctionQuiver B) d g}
    {m' : @Quiver.Path B (adjunctionQuiver B) e k}
    {n' : @Quiver.Path B (adjunctionQuiver B) f i}
    (α : (rightAdjointDoubleCategory B).Cell p r l m)
    (β : (rightAdjointDoubleCategory B).Cell q t m n)
    (γ : (rightAdjointDoubleCategory B).Cell r x l' m')
    (δ : (rightAdjointDoubleCategory B).Cell t y m' n') :
    (representedMatesDoubleIso B).inv.map
        ((rightAdjointDoubleCategory B).vComp
          ((rightAdjointDoubleCategory B).hComp α β)
          ((rightAdjointDoubleCategory B).hComp γ δ)) =
      (leftAdjointDoubleCategory B).hComp
        ((leftAdjointDoubleCategory B).vComp
          ((representedMatesDoubleIso B).inv.map α)
          ((representedMatesDoubleIso B).inv.map γ))
        ((leftAdjointDoubleCategory B).vComp
          ((representedMatesDoubleIso B).inv.map β)
          ((representedMatesDoubleIso B).inv.map δ)) :=
  rightAdjointDoubleCategory.mates_inv_map_interchange α β γ δ

end

/-- The forward functor is the existing generator-preserving mates functor. -/
@[simp]
theorem representedMatesDoubleIso_hom_toImplicitDoubleFunctor :
    (representedMatesDoubleIso B).hom.toImplicitDoubleFunctor = matesFunctor B := (rfl)

/-- The inverse is the existing generator-preserving inverse mates functor. -/
@[simp]
theorem representedMatesDoubleIso_inv_toImplicitDoubleFunctor :
    (representedMatesDoubleIso B).inv.toImplicitDoubleFunctor = inverseMatesFunctor B := (rfl)

namespace rightAdjointDoubleCategory

variable {B}

/-- Taking mates commutes with the four-sided boundary reduction `reduceCellEquiv`, up to the
canonical equalities identifying the left- and right-adjoint representatives. -/
theorem mates_map_reduceCellEquiv_heq {a b c d : B}
    {p : Quiver.Path a b} {q : Quiver.Path c d}
    {l : @Quiver.Path B (adjunctionQuiver B) a c} {r : @Quiver.Path B (adjunctionQuiver B) b d}
    (α : (leftAdjointDoubleCategory B).Cell p q l r) :
    (matesDoubleIso B).hom.map
        ((leftAdjointDoubleCategory.representation B).reduceCellEquiv p q l r α) ≍
      (representation B).reduceCellEquiv p q l r ((matesDoubleIso B).hom.map α) := by
  have hmap := (representedMatesDoubleIso B).hom.mapSquare_reduceCellEquiv α
  rw [ImplicitDoubleFunctor.mapSquare_def, representedMatesDoubleIso_hom_map] at hmap
  -- `representedMatesDoubleIso.hom` shares boundary maps with `matesDoubleIso.hom` (`rfl`).
  exact (heq_of_eq hmap).trans (DoubleCategoryStruct.Cell.cast_heq
    (D := (rightAdjointDoubleCategory B).toDoubleCategoryStruct) ..)

/-- Taking the inverse mate commutes with the four-sided boundary reduction `reduceCellEquiv`,
up to the canonical equalities identifying the left- and right-adjoint representatives. -/
theorem mates_inv_map_reduceCellEquiv_heq {a b c d : B}
    {p : Quiver.Path a b} {q : Quiver.Path c d}
    {l : @Quiver.Path B (adjunctionQuiver B) a c} {r : @Quiver.Path B (adjunctionQuiver B) b d}
    (β : (rightAdjointDoubleCategory B).Cell p q l r) :
    (matesDoubleIso B).inv.map ((representation B).reduceCellEquiv p q l r β) ≍
      (leftAdjointDoubleCategory.representation B).reduceCellEquiv p q l r
        ((matesDoubleIso B).inv.map β) := by
  have hmap := (representedMatesDoubleIso B).inv.mapSquare_reduceCellEquiv β
  rw [ImplicitDoubleFunctor.mapSquare_def] at hmap
  -- `representedMatesDoubleIso.inv` has the same boundary maps as `matesDoubleIso.inv`.
  exact (heq_of_eq hmap).trans (DoubleCategoryStruct.Cell.cast_heq
    (D := (leftAdjointDoubleCategory B).toDoubleCategoryStruct) ..)

/-- Taking mates commutes with the inverse four-sided boundary reduction `reduceCellEquiv.symm`
after transporting the reduced boundaries along the equalities of left and right representatives. -/
theorem mates_map_reduceCellEquiv_symm {a b c d : B}
    {p : Quiver.Path a b} {q : Quiver.Path c d}
    {l : @Quiver.Path B (adjunctionQuiver B) a c} {r : @Quiver.Path B (adjunctionQuiver B) b d}
    (α : (leftAdjointDoubleCategory B).Square
      ((leftAdjointDoubleCategory.horizontalRepresentation B).rep p)
      ((leftAdjointDoubleCategory.horizontalRepresentation B).rep q)
      ((leftAdjointDoubleCategory.verticalRepresentation B).rep l)
      ((leftAdjointDoubleCategory.verticalRepresentation B).rep r)) :
    (matesDoubleIso B).hom.map
        (((leftAdjointDoubleCategory.representation B).reduceCellEquiv p q l r).symm α) =
      ((representation B).reduceCellEquiv p q l r).symm
        (((matesDoubleIso B).hom.map α).cast
          (congrArg Quiver.Hom.toPath ((mates_preservesHorizontalRepresentation B).map_rep p))
          (congrArg Quiver.Hom.toPath ((mates_preservesHorizontalRepresentation B).map_rep q))
          (congrArg (@Quiver.Hom.toPath B (adjunctionQuiver B) a c)
            ((mates_preservesVerticalRepresentation B).map_rep l))
          (congrArg (@Quiver.Hom.toPath B (adjunctionQuiver B) b d)
            ((mates_preservesVerticalRepresentation B).map_rep r))) := by
  apply ((representation B).reduceCellEquiv p q l r).injective
  rw [Equiv.apply_symm_apply]
  apply eq_of_heq
  refine (mates_map_reduceCellEquiv_heq
    (((leftAdjointDoubleCategory.representation B).reduceCellEquiv p q l r).symm α)).symm.trans ?_
  have hα := Equiv.apply_symm_apply
    ((leftAdjointDoubleCategory.representation B).reduceCellEquiv p q l r) α
  -- Unfold `leftAdjointDoubleCategory.representation` fields in `hα` to match the goal.
  erw [hα]
  exact (DoubleCategoryStruct.Cell.cast_heq ..).symm

/-- Taking the inverse mate commutes with the inverse four-sided boundary reduction
`reduceCellEquiv.symm` after transporting the reduced boundaries along the equalities of left
and right representatives. -/
theorem mates_inv_map_reduceCellEquiv_symm {a b c d : B}
    {p : Quiver.Path a b} {q : Quiver.Path c d}
    {l : @Quiver.Path B (adjunctionQuiver B) a c}
    {r : @Quiver.Path B (adjunctionQuiver B) b d}
    (β : (rightAdjointDoubleCategory B).Square
      ((horizontalRepresentation B).rep p)
      ((horizontalRepresentation B).rep q)
      ((verticalRepresentation B).rep l)
      ((verticalRepresentation B).rep r)) :
    (matesDoubleIso B).inv.map (((representation B).reduceCellEquiv p q l r).symm β) =
      ((leftAdjointDoubleCategory.representation B).reduceCellEquiv p q l r).symm
        (((matesDoubleIso B).inv.map β).cast
          (congrArg Quiver.Hom.toPath ((mates_preservesHorizontalRepresentation B).map_rep p).symm)
          (congrArg Quiver.Hom.toPath ((mates_preservesHorizontalRepresentation B).map_rep q).symm)
          (congrArg (@Quiver.Hom.toPath B (adjunctionQuiver B) a c)
            ((mates_preservesVerticalRepresentation B).map_rep l).symm)
          (congrArg (@Quiver.Hom.toPath B (adjunctionQuiver B) b d)
            ((mates_preservesVerticalRepresentation B).map_rep r).symm)) := by
  apply ((leftAdjointDoubleCategory.representation B).reduceCellEquiv p q l r).injective
  rw [Equiv.apply_symm_apply]
  apply eq_of_heq
  refine (mates_inv_map_reduceCellEquiv_heq
    (((representation B).reduceCellEquiv p q l r).symm β)).symm.trans ?_
  have hβ := Equiv.apply_symm_apply ((representation B).reduceCellEquiv p q l r) β
  -- Unfold `rightAdjointDoubleCategory.representation` fields in `hβ` to match the goal.
  erw [hβ]
  exact (DoubleCategoryStruct.Cell.cast_heq ..).symm

/-- Taking mates sends the forward horizontal `repCompIso` cell of arbitrary paths to the
corresponding right-adjoint `repCompIso` cell, up to the equality of representatives. -/
theorem mates_map_horizontalRepresentation_repCompIso_hom_heq {a b c : B}
    (p : Path a b) (q : Path b c) :
    (matesDoubleIso B).hom.map
        ((leftAdjointDoubleCategory.horizontalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩).hom.hom.cell ≍
      ((horizontalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩).hom.hom.cell :=
  (mates_preservesHorizontalRepresentation B).map_repCompIso_hom_heq p q

/-- Taking mates carries the horizontal concatenation comparison `repCompIso` in `L(B)` to
that in `R(B)` up to the canonical equalities of representing arrows. -/
theorem mates_horizontalGlobularFunctor_mapIso_repCompIso {a b c : B}
    (p : Path a b) (q : Path b c) :
    ((matesDoubleIso B).hom.horizontalGlobularFunctor a c).mapIso
        (((leftAdjointDoubleCategory B).singletonFunctor a c).mapIso
          ((leftAdjointDoubleCategory.horizontalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩)) =
      eqToIso (congrArg (fun f : a ⟶ c ↦
          (⟨f.toPath⟩ : (rightAdjointDoubleCategory B).HorizontalGlobular a c))
          ((mates_preservesHorizontalRepresentation B).map_rep (p.comp q))) ≪≫
        ((rightAdjointDoubleCategory B).singletonFunctor a c).mapIso
          ((horizontalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩) ≪≫
        eqToIso (congrArg (fun f : a ⟶ c ↦
          (⟨f.toPath⟩ : (rightAdjointDoubleCategory B).HorizontalGlobular a c))
          (congrArg₂ (· ≫ ·)
            ((mates_preservesHorizontalRepresentation B).map_rep p).symm
            ((mates_preservesHorizontalRepresentation B).map_rep q).symm)) :=
  (mates_preservesHorizontalRepresentation B).map_repCompIso p q

/-- Taking mates sends the inverse horizontal `repCompIso` cell of arbitrary paths to the
inverse right-adjoint `repCompIso` cell, up to the equality of representatives. -/
theorem mates_map_horizontalRepresentation_repCompIso_inv_heq {a b c : B}
    (p : Path a b) (q : Path b c) :
    (matesDoubleIso B).hom.map
        ((leftAdjointDoubleCategory.horizontalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩).inv.hom.cell ≍
      ((horizontalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩).inv.hom.cell :=
  (mates_preservesHorizontalRepresentation B).map_repCompIso_inv_heq p q

/-- Taking mates sends the forward vertical `repCompIso` cell of arbitrary adjunction paths to
the corresponding right-adjoint `repCompIso` cell, up to the equality of representatives. -/
theorem mates_map_verticalRepresentation_repCompIso_hom_heq {a b c : B}
    (p : @Path B (adjunctionQuiver B) a b) (q : @Path B (adjunctionQuiver B) b c) :
    (matesDoubleIso B).hom.map
        ((leftAdjointDoubleCategory.verticalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩).hom.hom.cell ≍
      ((verticalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩).hom.hom.cell :=
  (mates_preservesVerticalRepresentation B).map_repCompIso_hom_heq p q

/-- Taking mates carries the vertical concatenation comparison `repCompIso` in `L(B)` to
that in `R(B)` up to the canonical equalities of representing adjunctions. -/
theorem mates_verticalGlobularFunctor_mapIso_repCompIso {a b c : B}
    (p : @Path B (adjunctionQuiver B) a b) (q : @Path B (adjunctionQuiver B) b c) :
    ((matesDoubleIso B).hom.verticalGlobularFunctor a c).mapIso
        (((leftAdjointDoubleCategory B).transpose.singletonFunctor a c).mapIso
          ((leftAdjointDoubleCategory.verticalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩)) =
      eqToIso (congrArg (fun f : Adj.Hom a c ↦
          (⟨@Hom.toPath B (adjunctionQuiver B) a c f⟩ :
            (rightAdjointDoubleCategory B).VerticalGlobular a c))
          ((mates_preservesVerticalRepresentation B).map_rep
            (@Path.comp B (adjunctionQuiver B) _ _ _ p q))) ≪≫
        ((rightAdjointDoubleCategory B).transpose.singletonFunctor a c).mapIso
          ((verticalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩) ≪≫
        eqToIso (congrArg (fun f : Adj.Hom a c ↦
          (⟨@Hom.toPath B (adjunctionQuiver B) a c f⟩ :
            (rightAdjointDoubleCategory B).VerticalGlobular a c))
          (congrArg₂ (verticalRepresentation B).mul
            ((mates_preservesVerticalRepresentation B).map_rep p).symm
            ((mates_preservesVerticalRepresentation B).map_rep q).symm)) :=
  (mates_preservesVerticalRepresentation B).map_repCompIso p q

/-- Taking mates sends the inverse vertical `repCompIso` cell of arbitrary adjunction paths
to the inverse right-adjoint `repCompIso` cell, up to the equality of representatives. -/
theorem mates_map_verticalRepresentation_repCompIso_inv_heq {a b c : B}
    (p : @Path B (adjunctionQuiver B) a b) (q : @Path B (adjunctionQuiver B) b c) :
    (matesDoubleIso B).hom.map
        ((leftAdjointDoubleCategory.verticalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩).inv.hom.cell ≍
      ((verticalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩).inv.hom.cell :=
  (mates_preservesVerticalRepresentation B).map_repCompIso_inv_heq p q

/-- Taking mates carries the chosen nullary horizontal comparison isomorphism of `L(B)` to
that of `R(B)`. -/
@[simp]
theorem mates_horizontalGlobularFunctor_mapIso_unitIso (a : B) :
    ((matesDoubleIso B).hom.horizontalGlobularFunctor a a).mapIso
        ((leftAdjointDoubleCategory.horizontalRepresentation B).unitIso a) =
      (horizontalRepresentation B).unitIso a :=
  -- `rightAdjointDoubleCategory.horizontalRepresentation` defines `unitIso` as this mates image.
  Iso.ext (HorizontalGlobular.hom_ext (horizontalRepresentation_unitIso_hom B a).symm)

/-- Taking mates carries the chosen binary horizontal comparison isomorphism of `L(B)` to
that of `R(B)`. -/
@[simp]
theorem mates_horizontalGlobularFunctor_mapIso_mulIso {a b c : B}
    (f : a ⟶ b) (g : b ⟶ c) :
    ((matesDoubleIso B).hom.horizontalGlobularFunctor a c).mapIso
        ((leftAdjointDoubleCategory.horizontalRepresentation B).mulIso f g) =
      (horizontalRepresentation B).mulIso f g :=
  -- `rightAdjointDoubleCategory.horizontalRepresentation` defines `mulIso` as this mates image.
  Iso.ext (HorizontalGlobular.hom_ext (horizontalRepresentation_mulIso_hom B f g).symm)

/-- Taking mates carries the chosen nullary vertical comparison isomorphism of `L(B)` to
that of `R(B)`. -/
@[simp]
theorem mates_verticalGlobularFunctor_mapIso_unitIso (a : B) :
    ((matesDoubleIso B).hom.verticalGlobularFunctor a a).mapIso
        ((leftAdjointDoubleCategory.verticalRepresentation B).unitIso a) =
      (verticalRepresentation B).unitIso a :=
  -- `rightAdjointDoubleCategory.verticalRepresentation` defines `unitIso` as this mates image.
  Iso.ext (HorizontalGlobular.hom_ext (verticalRepresentation_unitIso_hom B a).symm)

/-- Taking mates carries the chosen binary vertical comparison isomorphism of `L(B)` to
that of `R(B)`. -/
@[simp]
theorem mates_verticalGlobularFunctor_mapIso_mulIso {a b c : B}
    (f : Adj.Hom a b) (g : Adj.Hom b c) :
    ((matesDoubleIso B).hom.verticalGlobularFunctor a c).mapIso
        ((leftAdjointDoubleCategory.verticalRepresentation B).mulIso f g) =
      (verticalRepresentation B).mulIso f g :=
  -- `rightAdjointDoubleCategory.verticalRepresentation` defines `mulIso` as this mates image.
  Iso.ext (HorizontalGlobular.hom_ext (verticalRepresentation_mulIso_hom B f g).symm)

end rightAdjointDoubleCategory

end TauCeti.Bicategory
