/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Adjunction.Left.Pasting
public import TauCeti.CategoryTheory.DoubleCategory.Transport
public import TauCeti.CategoryTheory.DoubleCategory.Implicit.Functor

/-!
# Right-adjoint squares and the strict double isomorphism of mates

The right-adjoint square on a path boundary is a genuine 2-cell
`G₁ ≫ S ⟶ T ≫ G₂` of the ambient bicategory. Its external vertical boundaries
remain paths of specified adjunctions oriented along their left adjoints.
Transporting the left-adjoint double-category structure through Mathlib's mate
equivalence supplies the strict pastings, including interchange. Taking mates is
then a strict double isomorphism, fixing objects, paths, and generating arrows.

Horizontal pasting is identified with the usual right-adjoint whiskering formula.
Vertical pasting uses the usual reversed right-adjoint whiskering formula and the
right components of the specified-adjunction concatenation comparisons.
The identity formulas, valid also for empty paths, are expressed directly in the
ambient bicategory. No strictness assumption on that bicategory is used.

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied Categorical
  Structures **34** (2026), article 26; Example 3.10.
* G. M. Kelly and R. Street, *Review of the elements of 2-categories*, Category Seminar,
  Lecture Notes in Mathematics **420** (1974), Proposition 2.2. Vertical generators
  here point along left adjoints; their displayed arrows point along right adjoints.

The cell correspondence is Mathlib's `CategoryTheory.Bicategory.mateEquiv`, by
Yuma Mizuno and Joël Riou.
-/

public section

universe w v u

namespace TauCeti.Bicategory

open CategoryTheory CategoryTheory.Bicategory Quiver StrictDoubleCategory

variable (B : Type u) [CategoryTheory.Bicategory.{w, v} B]

/-- On every path boundary, taking mates identifies left-adjoint path squares with
right-adjoint 2-cells of the original bicategory. -/
def leftAdjointDoubleCategory.mateCellEquiv {a b c d : B} {p : Path a b} {q : Path c d}
    {l : @Path B (adjunctionQuiver B) a c} {r : @Path B (adjunctionQuiver B) b d} :
    (leftAdjointDoubleCategory B).Cell p q l r ≃
      (l.evalAdjunction.r ≫ p.eval ⟶ q.eval ≫ r.evalAdjunction.r) :=
  (leftAdjointDoubleCategory.cellEquiv p q l r).trans
    (mateEquiv l.evalAdjunction.adj r.evalAdjunction.adj)

/-- The implicit double category of right-adjoint squares, with genuine ambient
2-cells as its cells. The pastings are transported along the mate equivalence.
Its body is exposed so that the cell types compute on arbitrary path boundaries. -/
@[expose]
def rightAdjointDoubleCategory :
    ImplicitDoubleCategory.{w} B inferInstance (adjunctionQuiver B) :=
  (leftAdjointDoubleCategory B).transport
    (leftAdjointDoubleCategory.mateCellEquiv B)

/-- Taking mates is a strict double isomorphism on all path boundaries. Its
inverse laws are equalities of functors, and it fixes objects and both edge directions. -/
@[expose]
def matesDoubleIso :
    StrictDoubleIso (leftAdjointDoubleCategory B) (rightAdjointDoubleCategory B) :=
  (leftAdjointDoubleCategory B).transportIso
    (leftAdjointDoubleCategory.mateCellEquiv B)

@[simp]
theorem matesDoubleIso_hom_obj (a : B) :
    (matesDoubleIso B).hom.obj a = a := (rfl)

@[simp]
theorem matesDoubleIso_hom_hMap {a b : B} (p : Path a b) :
    (matesDoubleIso B).hom.hMap p = p := (rfl)

@[simp]
theorem matesDoubleIso_hom_vMap {a b : B} (l : @Path B (adjunctionQuiver B) a b) :
    (matesDoubleIso B).hom.vMap l = l := (rfl)

@[simp]
theorem matesDoubleIso_inv_obj (a : B) :
    (matesDoubleIso B).inv.obj a = a := (rfl)

@[simp]
theorem matesDoubleIso_inv_hMap {a b : B} (p : Path a b) :
    (matesDoubleIso B).inv.hMap p = p := (rfl)

@[simp]
theorem matesDoubleIso_inv_vMap {a b : B} (l : @Path B (adjunctionQuiver B) a b) :
    (matesDoubleIso B).inv.vMap l = l := (rfl)

/-- The forward mates functor preserves horizontal and vertical generators. -/
@[expose, simps! -isSimp]
def matesFunctor :
    ImplicitDoubleFunctor (leftAdjointDoubleCategory B) (rightAdjointDoubleCategory B) where
  toStrictDoubleFunctor := (matesDoubleIso B).hom
  hGenerator f := f
  vGenerator f := f
  hMap_toPath _ := rfl
  vMap_toPath _ := rfl

/-- The inverse mates functor also preserves the generating arrows, retaining the
same specified adjunctions, including their units and counits. -/
@[expose, simps! -isSimp]
def inverseMatesFunctor :
    ImplicitDoubleFunctor (rightAdjointDoubleCategory B) (leftAdjointDoubleCategory B) where
  toStrictDoubleFunctor := (matesDoubleIso B).inv
  hGenerator f := f
  vGenerator f := f
  hMap_toPath _ := rfl
  vMap_toPath _ := rfl

attribute [simp] matesFunctor_obj matesFunctor_hGenerator matesFunctor_vGenerator
  inverseMatesFunctor_obj inverseMatesFunctor_hGenerator inverseMatesFunctor_vGenerator

/-- The inverse mates functor after the mates functor is the identity implicit functor. -/
@[simp]
theorem matesFunctor_inverseMatesFunctor :
    (matesFunctor B).comp (inverseMatesFunctor B) =
      ImplicitDoubleFunctor.id (leftAdjointDoubleCategory B) :=
  ImplicitDoubleFunctor.ext (matesDoubleIso B).hom_inv_id

/-- The mates functor after its inverse is the identity implicit functor. -/
@[simp]
theorem inverseMatesFunctor_matesFunctor :
    (inverseMatesFunctor B).comp (matesFunctor B) =
      ImplicitDoubleFunctor.id (rightAdjointDoubleCategory B) :=
  ImplicitDoubleFunctor.ext (matesDoubleIso B).inv_hom_id

namespace rightAdjointDoubleCategory

variable {B} {a b c d : B} {p : Path a b} {q : Path c d}
  {l : @Path B (adjunctionQuiver B) a c} {r : @Path B (adjunctionQuiver B) b d}

/-- The forward square map is Mathlib's mate of the evaluated left-adjoint square. -/
theorem mates_map (α : (leftAdjointDoubleCategory B).Cell p q l r) :
    (matesDoubleIso B).hom.map α =
      mateEquiv l.evalAdjunction.adj r.evalAdjunction.adj
        (leftAdjointDoubleCategory.cellEquiv p q l r α) := (rfl)

/-- The inverse map first takes the inverse mate, then restores the left path square. -/
theorem mates_inv_map (β : (rightAdjointDoubleCategory B).Cell p q l r) :
    (matesDoubleIso B).inv.map β =
      (leftAdjointDoubleCategory.cellEquiv p q l r).symm
        ((mateEquiv l.evalAdjunction.adj r.evalAdjunction.adj).symm β) := (rfl)

/-- On singleton boundaries the square map is precisely the original mate equivalence,
without path comparison factors. -/
theorem mates_map_singletons (p : a ⟶ b) (q : c ⟶ d) (l : Adj.Hom a c) (r : Adj.Hom b d)
    (α : (leftAdjointDoubleCategory B).Cell p.toPath q.toPath
      (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ l)
      (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ r)) :
    (matesDoubleIso B).hom.map α = mateEquiv l.adj r.adj
      (leftAdjointDoubleCategory.pathCellEquiv p.toPath q.toPath _ _ α) := by
  rw [mates_map]
  erw [leftAdjointDoubleCategory.cellEquiv_singletons]
  rfl

/-- The inverse after mates fixes a square on its original boundary, without
heterogeneous equality or additional strictness hypotheses. -/
@[simp]
theorem mates_inv_map_map (α : (leftAdjointDoubleCategory B).Cell p q l r) :
    (matesDoubleIso B).inv.map ((matesDoubleIso B).hom.map α) = α :=
  (leftAdjointDoubleCategory.mateCellEquiv B).symm_apply_apply α

/-- Mates after the inverse fixes every right-adjoint square. -/
@[simp]
theorem mates_map_inv_map (β : (rightAdjointDoubleCategory B).Cell p q l r) :
    (matesDoubleIso B).hom.map ((matesDoubleIso B).inv.map β) = β :=
  (leftAdjointDoubleCategory.mateCellEquiv B).apply_symm_apply β

/-- Mates take the horizontal identity square of a path of adjunctions to the horizontal
identity right-adjoint square, without boundary casts. -/
@[simp↓]
theorem _root_.Quiver.Path.mates_map_hId (l : @Path B (adjunctionQuiver B) a b) :
    (matesDoubleIso B).hom.map ((leftAdjointDoubleCategory B).hId l) =
      (rightAdjointDoubleCategory B).hId l :=
  (leftAdjointDoubleCategory B).transportIso_hom_map_hId _ l

/-- Mates take the vertical identity square of a path to the vertical identity
right-adjoint square, without boundary casts. -/
@[simp↓]
theorem _root_.Quiver.Path.mates_map_vId (p : Path a b) :
    (matesDoubleIso B).hom.map ((leftAdjointDoubleCategory B).vId p) =
      (rightAdjointDoubleCategory B).vId p :=
  (leftAdjointDoubleCategory B).transportIso_hom_map_vId _ p

/-- Horizontal pasting agrees with pasting of the mates, without boundary casts. -/
@[simp↓]
theorem mates_map_hComp {a b c d e f : B} {p : Path a b} {q : Path b c}
    {r : Path d e} {t : Path e f} {l : @Path B (adjunctionQuiver B) a d}
    {m : @Path B (adjunctionQuiver B) b e} {n : @Path B (adjunctionQuiver B) c f}
    (α : (leftAdjointDoubleCategory B).Cell p r l m)
    (β : (leftAdjointDoubleCategory B).Cell q t m n) :
    (matesDoubleIso B).hom.map ((leftAdjointDoubleCategory B).hComp α β) =
      (rightAdjointDoubleCategory B).hComp ((matesDoubleIso B).hom.map α)
        ((matesDoubleIso B).hom.map β) :=
  (leftAdjointDoubleCategory B).transportIso_hom_map_hComp _ α β

/-- Vertical pasting agrees with pasting of the mates, without boundary casts. -/
@[simp↓]
theorem mates_map_vComp {a b c d e f : B} {p : Path a b} {q : Path c d} {r : Path e f}
    {l : @Path B (adjunctionQuiver B) a c} {m : @Path B (adjunctionQuiver B) b d}
    {n : @Path B (adjunctionQuiver B) c e} {t : @Path B (adjunctionQuiver B) d f}
    (α : (leftAdjointDoubleCategory B).Cell p q l m)
    (β : (leftAdjointDoubleCategory B).Cell q r n t) :
    (matesDoubleIso B).hom.map ((leftAdjointDoubleCategory B).vComp α β) =
      (rightAdjointDoubleCategory B).vComp ((matesDoubleIso B).hom.map α)
        ((matesDoubleIso B).hom.map β) :=
  (leftAdjointDoubleCategory B).transportIso_hom_map_vComp _ α β

/-- The inverse square map takes the horizontal identity right-adjoint square back to the
horizontal identity left-adjoint square, without boundary casts. -/
@[simp↓]
theorem _root_.Quiver.Path.mates_inv_map_hId (l : @Path B (adjunctionQuiver B) a b) :
    (matesDoubleIso B).inv.map ((rightAdjointDoubleCategory B).hId l) =
      (leftAdjointDoubleCategory B).hId l :=
  (leftAdjointDoubleCategory B).transportIso_inv_map_hId _ l

/-- The inverse square map takes the vertical identity right-adjoint square back to the
vertical identity left-adjoint square, without boundary casts. -/
@[simp↓]
theorem _root_.Quiver.Path.mates_inv_map_vId (p : Path a b) :
    (matesDoubleIso B).inv.map ((rightAdjointDoubleCategory B).vId p) =
      (leftAdjointDoubleCategory B).vId p :=
  (leftAdjointDoubleCategory B).transportIso_inv_map_vId _ p

/-- The inverse square map preserves horizontal pasting: the inverse mate of a horizontal
composite is the horizontal composite of the inverse mates, without boundary casts. -/
@[simp↓]
theorem mates_inv_map_hComp {a b c d e f : B} {p : Path a b} {q : Path b c}
    {r : Path d e} {t : Path e f} {l : @Path B (adjunctionQuiver B) a d}
    {m : @Path B (adjunctionQuiver B) b e} {n : @Path B (adjunctionQuiver B) c f}
    (α : (rightAdjointDoubleCategory B).Cell p r l m)
    (β : (rightAdjointDoubleCategory B).Cell q t m n) :
    (matesDoubleIso B).inv.map ((rightAdjointDoubleCategory B).hComp α β) =
      (leftAdjointDoubleCategory B).hComp ((matesDoubleIso B).inv.map α)
        ((matesDoubleIso B).inv.map β) :=
  (leftAdjointDoubleCategory B).transportIso_inv_map_hComp _ α β

/-- The inverse square map preserves vertical pasting: the inverse mate of a vertical
composite is the vertical composite of the inverse mates, without boundary casts. -/
@[simp↓]
theorem mates_inv_map_vComp {a b c d e f : B} {p : Path a b} {q : Path c d} {r : Path e f}
    {l : @Path B (adjunctionQuiver B) a c} {m : @Path B (adjunctionQuiver B) b d}
    {n : @Path B (adjunctionQuiver B) c e} {t : @Path B (adjunctionQuiver B) d f}
    (α : (rightAdjointDoubleCategory B).Cell p q l m)
    (β : (rightAdjointDoubleCategory B).Cell q r n t) :
    (matesDoubleIso B).inv.map ((rightAdjointDoubleCategory B).vComp α β) =
      (leftAdjointDoubleCategory B).vComp ((matesDoubleIso B).inv.map α)
        ((matesDoubleIso B).inv.map β) :=
  (leftAdjointDoubleCategory B).transportIso_inv_map_vComp _ α β

/-- On singleton boundaries the inverse square map is the original inverse mate,
without path comparison factors. -/
theorem mates_inv_map_singletons (p : a ⟶ b) (q : c ⟶ d) (l : Adj.Hom a c) (r : Adj.Hom b d)
    (β : (rightAdjointDoubleCategory B).Cell p.toPath q.toPath
      (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ l)
      (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ r)) :
    (matesDoubleIso B).inv.map β =
      (leftAdjointDoubleCategory.pathCellEquiv p.toPath q.toPath
        (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ l)
        (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ r)).symm
        ((mateEquiv l.adj r.adj).symm β) :=
  (Equiv.eq_symm_apply _).mpr <| (Equiv.eq_symm_apply _).mpr <|
    (mates_map_singletons p q l r _).symm.trans (mates_map_inv_map β)

/-- Taking mates commutes with middle-four interchange on any `2 × 2` grid of arbitrary path
squares in a bicategory. -/
theorem mates_map_interchange {a b c d e f g k i : B}
    {p : Path a b} {q : Path b c} {r : Path d e} {t : Path e f}
    {x : Path g k} {y : Path k i}
    {l : @Path B (adjunctionQuiver B) a d} {m : @Path B (adjunctionQuiver B) b e}
    {n : @Path B (adjunctionQuiver B) c f}
    {l' : @Path B (adjunctionQuiver B) d g} {m' : @Path B (adjunctionQuiver B) e k}
    {n' : @Path B (adjunctionQuiver B) f i}
    (α : (leftAdjointDoubleCategory B).Cell p r l m)
    (β : (leftAdjointDoubleCategory B).Cell q t m n)
    (γ : (leftAdjointDoubleCategory B).Cell r x l' m')
    (δ : (leftAdjointDoubleCategory B).Cell t y m' n') :
    (matesDoubleIso B).hom.map
        ((leftAdjointDoubleCategory B).vComp
          ((leftAdjointDoubleCategory B).hComp α β)
          ((leftAdjointDoubleCategory B).hComp γ δ)) =
      (rightAdjointDoubleCategory B).hComp
        ((rightAdjointDoubleCategory B).vComp
          ((matesDoubleIso B).hom.map α) ((matesDoubleIso B).hom.map γ))
        ((rightAdjointDoubleCategory B).vComp
          ((matesDoubleIso B).hom.map β) ((matesDoubleIso B).hom.map δ)) := by
  rw [(leftAdjointDoubleCategory B).interchange, mates_map_hComp, mates_map_vComp, mates_map_vComp]
  -- `(matesDoubleIso B).hom` acts definitionally as the identity on all path boundaries.
  rfl

/-- Taking the inverse mate commutes with middle-four interchange on any `2 × 2` grid of
arbitrary path squares in a bicategory. -/
theorem mates_inv_map_interchange {a b c d e f g k i : B}
    {p : Path a b} {q : Path b c} {r : Path d e} {t : Path e f}
    {x : Path g k} {y : Path k i}
    {l : @Path B (adjunctionQuiver B) a d} {m : @Path B (adjunctionQuiver B) b e}
    {n : @Path B (adjunctionQuiver B) c f}
    {l' : @Path B (adjunctionQuiver B) d g} {m' : @Path B (adjunctionQuiver B) e k}
    {n' : @Path B (adjunctionQuiver B) f i}
    (α : (rightAdjointDoubleCategory B).Cell p r l m)
    (β : (rightAdjointDoubleCategory B).Cell q t m n)
    (γ : (rightAdjointDoubleCategory B).Cell r x l' m')
    (δ : (rightAdjointDoubleCategory B).Cell t y m' n') :
    (matesDoubleIso B).inv.map
        ((rightAdjointDoubleCategory B).vComp
          ((rightAdjointDoubleCategory B).hComp α β)
          ((rightAdjointDoubleCategory B).hComp γ δ)) =
      (leftAdjointDoubleCategory B).hComp
        ((leftAdjointDoubleCategory B).vComp
          ((matesDoubleIso B).inv.map α) ((matesDoubleIso B).inv.map γ))
        ((leftAdjointDoubleCategory B).vComp
          ((matesDoubleIso B).inv.map β) ((matesDoubleIso B).inv.map δ)) := by
  rw [(rightAdjointDoubleCategory B).interchange, mates_inv_map_hComp, mates_inv_map_vComp,
    mates_inv_map_vComp]
  -- `(matesDoubleIso B).inv` acts definitionally as the identity on all path boundaries.
  rfl

/-- Horizontal identity squares have the right and inverse left unitors of the
evaluated right adjoint. This includes empty vertical paths. -/
@[simp]
theorem hId (l : @Path B (adjunctionQuiver B) a b) :
    (rightAdjointDoubleCategory B).hId l =
      (ρ_ l.evalAdjunction.r).hom ≫ (λ_ l.evalAdjunction.r).inv := by
  dsimp only [rightAdjointDoubleCategory, StrictDoubleCategory.transport,
    DoubleCategoryStruct.transport, leftAdjointDoubleCategory.mateCellEquiv,
    Equiv.trans_apply]
  erw [leftAdjointDoubleCategory.cellEquiv_hId,
    mateEquiv_leftUnitor_hom_rightUnitor_inv]

/-- Vertical identity squares use identity adjunctions on the empty vertical paths. -/
@[simp]
theorem vId (p : Path a b) :
    (rightAdjointDoubleCategory B).vId p =
      (λ_ p.eval).hom ≫ (ρ_ p.eval).inv := by
  dsimp only [rightAdjointDoubleCategory, StrictDoubleCategory.transport,
    DoubleCategoryStruct.transport, leftAdjointDoubleCategory.mateCellEquiv,
    Equiv.trans_apply]
  erw [leftAdjointDoubleCategory.cellEquiv_vId]
  -- Normalize identities in the explicitly supplied path category before
  -- applying the ambient identity-adjunction formula.
  change mateEquiv (Bicategory.Adjunction.id a) (Bicategory.Adjunction.id b)
    ((ρ_ p.eval).hom ≫ (λ_ p.eval).inv) = _
  simpa only [Category.id_comp] using mateEquiv_adjunction_id (𝟙 p.eval)

/-- Horizontal pasting is the usual pasting of right-adjoint 2-cells, with the
evaluation comparisons on the two concatenated horizontal paths. -/
theorem hComp_def {a b c d e f : B} {p : Path a b} {q : Path b c}
    {r : Path d e} {t : Path e f} {l : @Path B (adjunctionQuiver B) a d}
    {m : @Path B (adjunctionQuiver B) b e} {n : @Path B (adjunctionQuiver B) c f}
    (α : (rightAdjointDoubleCategory B).Cell p r l m)
    (β : (rightAdjointDoubleCategory B).Cell q t m n) :
    (rightAdjointDoubleCategory B).hComp α β =
      l.evalAdjunction.r ◁ (Path.evalComp p q).hom ≫
        rightAdjointSquare.vcomp α β ≫ (Path.evalComp r t).inv ▷ n.evalAdjunction.r := by
  obtain ⟨α, rfl⟩ := (leftAdjointDoubleCategory.mateCellEquiv B).surjective α
  obtain ⟨β, rfl⟩ := (leftAdjointDoubleCategory.mateCellEquiv B).surjective β
  have h := mates_map_hComp α β
  erw [mates_map, leftAdjointDoubleCategory.cellEquiv_hComp] at h
  exact h.symm.trans (Path.mateEquiv_evalComp p q r t
    l.evalAdjunction m.evalAdjunction n.evalAdjunction
    (leftAdjointDoubleCategory.cellEquiv p r l m α)
    (leftAdjointDoubleCategory.cellEquiv q t m n β))

/-- Vertical pasting is the usual pasting of right-adjoint 2-cells. The comparison
for each evaluated concatenation uses the reversed order of right adjoints, and
retains the full specified adjunctions even when a path is empty. -/
theorem vComp_def {a b c d e f : B} {p : Path a b} {q : Path c d}
    {r : Path e f} {l : @Path B (adjunctionQuiver B) a c}
    {m : @Path B (adjunctionQuiver B) b d} {n : @Path B (adjunctionQuiver B) c e}
    {t : @Path B (adjunctionQuiver B) d f}
    (α : (rightAdjointDoubleCategory B).Cell p q l m)
    (β : (rightAdjointDoubleCategory B).Cell q r n t) :
    (rightAdjointDoubleCategory B).vComp α β =
      (Adj.rIso (Path.evalAdjunctionComp l n)).hom ▷ p.eval ≫
        rightAdjointSquare.hcomp α β ≫
          r.eval ◁ (Adj.rIso (Path.evalAdjunctionComp m t)).inv := by
  obtain ⟨α, rfl⟩ := (leftAdjointDoubleCategory.mateCellEquiv B).surjective α
  obtain ⟨β, rfl⟩ := (leftAdjointDoubleCategory.mateCellEquiv B).surjective β
  have h := mates_map_vComp α β
  erw [mates_map, leftAdjointDoubleCategory.cellEquiv_vComp] at h
  exact h.symm.trans (Path.mateEquiv_evalAdjunctionComp l m n t
    (leftAdjointDoubleCategory.cellEquiv p q l m α)
    (leftAdjointDoubleCategory.cellEquiv q r n t β))

end rightAdjointDoubleCategory

end TauCeti.Bicategory
