/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.CategoryTheory.Bicategory.Adjunction.Mate
public import TauCeti.CategoryTheory.DoubleCategory.Adjunction.Square

/-!
# Triple pasting and concatenation comparisons for mates

In an arbitrary bicategory without strictness, triple horizontal and vertical pasting in both
`leftAdjointDoubleCategory B` and `rightAdjointDoubleCategory B` evaluates to bicategorical
triple pasting conjugated by the parenthesized path concatenation comparisons `Path.evalComp` and
`Path.evalAdjunctionComp`. Taking mates along `matesDoubleIso B` intertwines both bracketings and
respects path associativity.

For singleton squares under the represented operations
`(leftAdjointDoubleCategory.representation B)` and `(rightAdjointDoubleCategory.representation B)`,
triple horizontal and vertical pasting satisfy weak associativity up to the ambient bicategory
associators, without strictness.

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied Categorical
  Structures **34** (2026), article 26; Example 3.10 and Proposition 3.13.

Reuse Mathlib's `CategoryTheory.Bicategory.mateEquiv`, `leftAdjointSquare`,
`rightAdjointSquare`, and `Adj` (by Yuma Mizuno and Joël Riou).
-/

public section

universe w v u

namespace TauCeti.Bicategory

open CategoryTheory CategoryTheory.Bicategory Quiver StrictDoubleCategory
open scoped Bicategory

/-! ### Horizontal triple pasting with `Path.evalComp` -/

namespace leftAdjointDoubleCategory

variable {B : Type u} [CategoryTheory.Bicategory.{w, v} B]

/-- Evaluating a left-associated triple horizontal pasting expands to bicategorical triple
pasting conjugated by the left-associated `Path.evalComp` comparisons. -/
theorem cellEquiv_hComp_hComp_left {a b c d x y z w : B}
    {p : Path a b} {q : Path b c} {r : Path c d}
    {p' : Path x y} {q' : Path y z} {r' : Path z w}
    {l : @Path B (adjunctionQuiver B) a x} {m : @Path B (adjunctionQuiver B) b y}
    {n : @Path B (adjunctionQuiver B) c z} {t : @Path B (adjunctionQuiver B) d w}
    (α : (leftAdjointDoubleCategory B).Cell p p' l m)
    (β : (leftAdjointDoubleCategory B).Cell q q' m n)
    (γ : (leftAdjointDoubleCategory B).Cell r r' n t) :
    cellEquiv ((p.comp q).comp r) ((p'.comp q').comp r') l t
        ((leftAdjointDoubleCategory B).hComp ((leftAdjointDoubleCategory B).hComp α β) γ) =
      ((Path.evalComp (p.comp q) r).hom ≫ (Path.evalComp p q).hom ▷ r.eval) ▷ t.evalAdjunction.l ≫
        leftAdjointSquare.vcomp
          (leftAdjointSquare.vcomp (cellEquiv p p' l m α) (cellEquiv q q' m n β))
          (cellEquiv r r' n t γ) ≫
          l.evalAdjunction.l ◁
            ((Path.evalComp p' q').inv ▷ r'.eval ≫ (Path.evalComp (p'.comp q') r').inv) := by
  rw [cellEquiv_hComp, cellEquiv_hComp, leftAdjointSquare.vcomp_whiskerRight_left]
  simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]

/-- Evaluating a right-associated triple horizontal pasting expands to bicategorical triple
pasting conjugated by the right-associated `Path.evalComp` comparisons. -/
theorem cellEquiv_hComp_hComp_right {a b c d x y z w : B}
    {p : Path a b} {q : Path b c} {r : Path c d}
    {p' : Path x y} {q' : Path y z} {r' : Path z w}
    {l : @Path B (adjunctionQuiver B) a x} {m : @Path B (adjunctionQuiver B) b y}
    {n : @Path B (adjunctionQuiver B) c z} {t : @Path B (adjunctionQuiver B) d w}
    (α : (leftAdjointDoubleCategory B).Cell p p' l m)
    (β : (leftAdjointDoubleCategory B).Cell q q' m n)
    (γ : (leftAdjointDoubleCategory B).Cell r r' n t) :
    cellEquiv (p.comp (q.comp r)) (p'.comp (q'.comp r')) l t
        ((leftAdjointDoubleCategory B).hComp α ((leftAdjointDoubleCategory B).hComp β γ)) =
      ((Path.evalComp p (q.comp r)).hom ≫ p.eval ◁ (Path.evalComp q r).hom) ▷ t.evalAdjunction.l ≫
        leftAdjointSquare.vcomp (cellEquiv p p' l m α)
          (leftAdjointSquare.vcomp (cellEquiv q q' m n β) (cellEquiv r r' n t γ)) ≫
          l.evalAdjunction.l ◁
            (p'.eval ◁ (Path.evalComp q' r').inv ≫ (Path.evalComp p' (q'.comp r')).inv) := by
  rw [cellEquiv_hComp, cellEquiv_hComp, leftAdjointSquare.vcomp_whiskerRight_right]
  simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]

end leftAdjointDoubleCategory

namespace rightAdjointDoubleCategory

variable {B : Type u} [CategoryTheory.Bicategory.{w, v} B]

/-- Left-associated triple horizontal pasting in `rightAdjointDoubleCategory B` expands with
the left-associated `Path.evalComp` comparisons. -/
theorem hComp_hComp_left {a b c d x y z w : B}
    {p : Path a b} {q : Path b c} {r : Path c d}
    {p' : Path x y} {q' : Path y z} {r' : Path z w}
    {l : @Path B (adjunctionQuiver B) a x} {m : @Path B (adjunctionQuiver B) b y}
    {n : @Path B (adjunctionQuiver B) c z} {t : @Path B (adjunctionQuiver B) d w}
    (α : (rightAdjointDoubleCategory B).Cell p p' l m)
    (β : (rightAdjointDoubleCategory B).Cell q q' m n)
    (γ : (rightAdjointDoubleCategory B).Cell r r' n t) :
    (rightAdjointDoubleCategory B).hComp ((rightAdjointDoubleCategory B).hComp α β) γ =
      l.evalAdjunction.r ◁ ((Path.evalComp (p.comp q) r).hom ≫ (Path.evalComp p q).hom ▷ r.eval) ≫
        rightAdjointSquare.vcomp (rightAdjointSquare.vcomp α β) γ ≫
          ((Path.evalComp p' q').inv ▷ r'.eval ≫
            (Path.evalComp (p'.comp q') r').inv) ▷ t.evalAdjunction.r := by
  rw [hComp_def, hComp_def]
  -- `rightAdjointDoubleCategory.Cell` unfolds to a bicategorical 2-cell at `default` transparency.
  erw [rightAdjointSquare.vcomp_whiskerLeft_left]
  simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  -- `edgeComp (pathCategory B _)` is definitionally `Path.comp` in the outer comparison.
  rfl

/-- Right-associated triple horizontal pasting in `rightAdjointDoubleCategory B` expands with
the right-associated `Path.evalComp` comparisons. -/
theorem hComp_hComp_right {a b c d x y z w : B}
    {p : Path a b} {q : Path b c} {r : Path c d}
    {p' : Path x y} {q' : Path y z} {r' : Path z w}
    {l : @Path B (adjunctionQuiver B) a x} {m : @Path B (adjunctionQuiver B) b y}
    {n : @Path B (adjunctionQuiver B) c z} {t : @Path B (adjunctionQuiver B) d w}
    (α : (rightAdjointDoubleCategory B).Cell p p' l m)
    (β : (rightAdjointDoubleCategory B).Cell q q' m n)
    (γ : (rightAdjointDoubleCategory B).Cell r r' n t) :
    (rightAdjointDoubleCategory B).hComp α ((rightAdjointDoubleCategory B).hComp β γ) =
      l.evalAdjunction.r ◁ ((Path.evalComp p (q.comp r)).hom ≫ p.eval ◁ (Path.evalComp q r).hom) ≫
        rightAdjointSquare.vcomp α (rightAdjointSquare.vcomp β γ) ≫
          (p'.eval ◁ (Path.evalComp q' r').inv ≫
            (Path.evalComp p' (q'.comp r')).inv) ▷ t.evalAdjunction.r := by
  rw [hComp_def, hComp_def]
  -- `rightAdjointDoubleCategory.Cell` unfolds to a bicategorical 2-cell at `default` transparency.
  erw [rightAdjointSquare.vcomp_whiskerLeft_right]
  simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  -- `edgeComp (pathCategory B _)` is definitionally `Path.comp` in the outer comparison.
  rfl

/-- Taking mates sends a left-associated triple horizontal pasting to right-adjoint triple pasting
with the left-associated `Path.evalComp` comparisons. -/
theorem mates_map_hComp_hComp_left {a b c d x y z w : B}
    {p : Path a b} {q : Path b c} {r : Path c d}
    {p' : Path x y} {q' : Path y z} {r' : Path z w}
    {l : @Path B (adjunctionQuiver B) a x} {m : @Path B (adjunctionQuiver B) b y}
    {n : @Path B (adjunctionQuiver B) c z} {t : @Path B (adjunctionQuiver B) d w}
    (α : (leftAdjointDoubleCategory B).Cell p p' l m)
    (β : (leftAdjointDoubleCategory B).Cell q q' m n)
    (γ : (leftAdjointDoubleCategory B).Cell r r' n t) :
    (matesDoubleIso B).hom.map
        ((leftAdjointDoubleCategory B).hComp ((leftAdjointDoubleCategory B).hComp α β) γ) =
      l.evalAdjunction.r ◁ ((Path.evalComp (p.comp q) r).hom ≫ (Path.evalComp p q).hom ▷ r.eval) ≫
        rightAdjointSquare.vcomp
          (rightAdjointSquare.vcomp ((matesDoubleIso B).hom.map α) ((matesDoubleIso B).hom.map β))
          ((matesDoubleIso B).hom.map γ) ≫
          ((Path.evalComp p' q').inv ▷ r'.eval ≫
            (Path.evalComp (p'.comp q') r').inv) ▷ t.evalAdjunction.r := by
  -- Semireducible matching aligns the fixed path boundaries in the double-functor laws.
  erw [(matesDoubleIso B).hom.map_hComp, (matesDoubleIso B).hom.map_hComp,
    DoubleCategoryStruct.Cell.cast_rfl, DoubleCategoryStruct.Cell.cast_rfl]
  exact hComp_hComp_left _ _ _

/-- Taking mates sends a right-associated triple horizontal pasting to right-adjoint triple pasting
with the right-associated `Path.evalComp` comparisons. -/
theorem mates_map_hComp_hComp_right {a b c d x y z w : B}
    {p : Path a b} {q : Path b c} {r : Path c d}
    {p' : Path x y} {q' : Path y z} {r' : Path z w}
    {l : @Path B (adjunctionQuiver B) a x} {m : @Path B (adjunctionQuiver B) b y}
    {n : @Path B (adjunctionQuiver B) c z} {t : @Path B (adjunctionQuiver B) d w}
    (α : (leftAdjointDoubleCategory B).Cell p p' l m)
    (β : (leftAdjointDoubleCategory B).Cell q q' m n)
    (γ : (leftAdjointDoubleCategory B).Cell r r' n t) :
    (matesDoubleIso B).hom.map
        ((leftAdjointDoubleCategory B).hComp α ((leftAdjointDoubleCategory B).hComp β γ)) =
      l.evalAdjunction.r ◁ ((Path.evalComp p (q.comp r)).hom ≫ p.eval ◁ (Path.evalComp q r).hom) ≫
        rightAdjointSquare.vcomp ((matesDoubleIso B).hom.map α)
          (rightAdjointSquare.vcomp ((matesDoubleIso B).hom.map β) ((matesDoubleIso B).hom.map γ)) ≫
          (p'.eval ◁ (Path.evalComp q' r').inv ≫
            (Path.evalComp p' (q'.comp r')).inv) ▷ t.evalAdjunction.r := by
  -- Semireducible matching aligns the fixed path boundaries in the double-functor laws.
  erw [(matesDoubleIso B).hom.map_hComp, (matesDoubleIso B).hom.map_hComp,
    DoubleCategoryStruct.Cell.cast_rfl, DoubleCategoryStruct.Cell.cast_rfl]
  exact hComp_hComp_right _ _ _

/-- Casting a left-associated triple horizontal pasting along `Path.comp_assoc` and taking mates
recovers the right-associated triple pasting with `Path.evalComp` comparisons. -/
theorem mates_map_hComp_hComp_cast_assoc {a b c d x y z w : B}
    {p : Path a b} {q : Path b c} {r : Path c d}
    {p' : Path x y} {q' : Path y z} {r' : Path z w}
    {l : @Path B (adjunctionQuiver B) a x} {m : @Path B (adjunctionQuiver B) b y}
    {n : @Path B (adjunctionQuiver B) c z} {t : @Path B (adjunctionQuiver B) d w}
    (α : (leftAdjointDoubleCategory B).Cell p p' l m)
    (β : (leftAdjointDoubleCategory B).Cell q q' m n)
    (γ : (leftAdjointDoubleCategory B).Cell r r' n t) :
    (matesDoubleIso B).hom.map
        (((leftAdjointDoubleCategory B).hComp
          ((leftAdjointDoubleCategory B).hComp α β) γ).cast
            (Path.comp_assoc p q r) (Path.comp_assoc p' q' r') rfl rfl) =
      l.evalAdjunction.r ◁ ((Path.evalComp p (q.comp r)).hom ≫ p.eval ◁ (Path.evalComp q r).hom) ≫
        rightAdjointSquare.vcomp ((matesDoubleIso B).hom.map α)
          (rightAdjointSquare.vcomp ((matesDoubleIso B).hom.map β) ((matesDoubleIso B).hom.map γ)) ≫
          (p'.eval ◁ (Path.evalComp q' r').inv ≫
            (Path.evalComp p' (q'.comp r')).inv) ▷ t.evalAdjunction.r := by
  have ha := (leftAdjointDoubleCategory B).hComp_assoc α β γ
  have hc :
      (((leftAdjointDoubleCategory B).hComp
        ((leftAdjointDoubleCategory B).hComp α β) γ).cast
          (Path.comp_assoc p q r) (Path.comp_assoc p' q' r') rfl rfl) =
        (leftAdjointDoubleCategory B).hComp α ((leftAdjointDoubleCategory B).hComp β γ) :=
    (DoubleCategoryStruct.Cell.cast_eq_iff ..).2 ha
  rw [hc]
  exact mates_map_hComp_hComp_right α β γ

end rightAdjointDoubleCategory

/-! ### Vertical triple pasting with `Path.evalAdjunctionComp` -/

namespace leftAdjointDoubleCategory

variable {B : Type u} [CategoryTheory.Bicategory.{w, v} B]

/-- Evaluating a left-associated triple vertical pasting expands to bicategorical triple pasting
conjugated by the left-adjoint concatenation comparisons `Adj.lIso (Path.evalAdjunctionComp)`. -/
theorem cellEquiv_vComp_vComp_left {a b c d x y z w : B}
    {p : Path a b} {q : Path c d} {r : Path x y} {t : Path z w}
    {l : @Path B (adjunctionQuiver B) a c} {m : @Path B (adjunctionQuiver B) c x}
    {n : @Path B (adjunctionQuiver B) x z}
    {l' : @Path B (adjunctionQuiver B) b d} {m' : @Path B (adjunctionQuiver B) d y}
    {n' : @Path B (adjunctionQuiver B) y w}
    (α : (leftAdjointDoubleCategory B).Cell p q l l')
    (β : (leftAdjointDoubleCategory B).Cell q r m m')
    (γ : (leftAdjointDoubleCategory B).Cell r t n n') :
    cellEquiv p t
        (@Path.comp B (adjunctionQuiver B) _ _ _ (@Path.comp B (adjunctionQuiver B) _ _ _ l m) n)
        (@Path.comp B (adjunctionQuiver B) _ _ _ (@Path.comp B (adjunctionQuiver B) _ _ _ l' m') n')
        ((leftAdjointDoubleCategory B).vComp ((leftAdjointDoubleCategory B).vComp α β) γ) =
      p.eval ◁
          ((Adj.lIso (Path.evalAdjunctionComp
            (@Path.comp B (adjunctionQuiver B) _ _ _ l' m') n')).hom ≫
            (Adj.lIso (Path.evalAdjunctionComp l' m')).hom ▷ n'.evalAdjunction.l) ≫
        leftAdjointSquare.hcomp
          (leftAdjointSquare.hcomp (cellEquiv p q l l' α) (cellEquiv q r m m' β))
          (cellEquiv r t n n' γ) ≫
          ((Adj.lIso (Path.evalAdjunctionComp l m)).inv ▷ n.evalAdjunction.l ≫
            (Adj.lIso (Path.evalAdjunctionComp
              (@Path.comp B (adjunctionQuiver B) _ _ _ l m) n)).inv) ▷ t.eval := by
  rw [cellEquiv_vComp, cellEquiv_vComp, leftAdjointSquare.hcomp_whiskerLeft_left]
  simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]

/-- Evaluating a right-associated triple vertical pasting expands to bicategorical triple pasting
conjugated by the right-associated `Adj.lIso (Path.evalAdjunctionComp)` comparisons. -/
theorem cellEquiv_vComp_vComp_right {a b c d x y z w : B}
    {p : Path a b} {q : Path c d} {r : Path x y} {t : Path z w}
    {l : @Path B (adjunctionQuiver B) a c} {m : @Path B (adjunctionQuiver B) c x}
    {n : @Path B (adjunctionQuiver B) x z}
    {l' : @Path B (adjunctionQuiver B) b d} {m' : @Path B (adjunctionQuiver B) d y}
    {n' : @Path B (adjunctionQuiver B) y w}
    (α : (leftAdjointDoubleCategory B).Cell p q l l')
    (β : (leftAdjointDoubleCategory B).Cell q r m m')
    (γ : (leftAdjointDoubleCategory B).Cell r t n n') :
    cellEquiv p t
        (@Path.comp B (adjunctionQuiver B) _ _ _ l (@Path.comp B (adjunctionQuiver B) _ _ _ m n))
        (@Path.comp B (adjunctionQuiver B) _ _ _ l' (@Path.comp B (adjunctionQuiver B) _ _ _ m' n'))
        ((leftAdjointDoubleCategory B).vComp α ((leftAdjointDoubleCategory B).vComp β γ)) =
      p.eval ◁
          ((Adj.lIso (Path.evalAdjunctionComp l'
            (@Path.comp B (adjunctionQuiver B) _ _ _ m' n'))).hom ≫
            l'.evalAdjunction.l ◁ (Adj.lIso (Path.evalAdjunctionComp m' n')).hom) ≫
        leftAdjointSquare.hcomp (cellEquiv p q l l' α)
          (leftAdjointSquare.hcomp (cellEquiv q r m m' β) (cellEquiv r t n n' γ)) ≫
          (l.evalAdjunction.l ◁ (Adj.lIso (Path.evalAdjunctionComp m n)).inv ≫
            (Adj.lIso (Path.evalAdjunctionComp l
              (@Path.comp B (adjunctionQuiver B) _ _ _ m n))).inv) ▷ t.eval := by
  rw [cellEquiv_vComp, cellEquiv_vComp, leftAdjointSquare.hcomp_whiskerLeft_right]
  simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]

end leftAdjointDoubleCategory

namespace rightAdjointDoubleCategory

variable {B : Type u} [CategoryTheory.Bicategory.{w, v} B]

/-- Left-associated triple vertical pasting in `rightAdjointDoubleCategory B` expands with the
reversed right-adjoint concatenation comparisons `Adj.rIso (Path.evalAdjunctionComp)`. -/
theorem vComp_vComp_left {a b c d x y z w : B}
    {p : Path a b} {q : Path c d} {r : Path x y} {t : Path z w}
    {l : @Path B (adjunctionQuiver B) a c} {m : @Path B (adjunctionQuiver B) c x}
    {n : @Path B (adjunctionQuiver B) x z}
    {l' : @Path B (adjunctionQuiver B) b d} {m' : @Path B (adjunctionQuiver B) d y}
    {n' : @Path B (adjunctionQuiver B) y w}
    (α : (rightAdjointDoubleCategory B).Cell p q l l')
    (β : (rightAdjointDoubleCategory B).Cell q r m m')
    (γ : (rightAdjointDoubleCategory B).Cell r t n n') :
    (rightAdjointDoubleCategory B).vComp ((rightAdjointDoubleCategory B).vComp α β) γ =
      ((Adj.rIso (Path.evalAdjunctionComp
            (@Path.comp B (adjunctionQuiver B) _ _ _ l m) n)).hom ≫
          n.evalAdjunction.r ◁ (Adj.rIso (Path.evalAdjunctionComp l m)).hom) ▷ p.eval ≫
        rightAdjointSquare.hcomp (rightAdjointSquare.hcomp α β) γ ≫
          t.eval ◁ (n'.evalAdjunction.r ◁ (Adj.rIso (Path.evalAdjunctionComp l' m')).inv ≫
            (Adj.rIso (Path.evalAdjunctionComp
              (@Path.comp B (adjunctionQuiver B) _ _ _ l' m') n')).inv) := by
  rw [vComp_def, vComp_def]
  -- `rightAdjointDoubleCategory.Cell` unfolds to a bicategorical 2-cell at `default` transparency.
  erw [rightAdjointSquare.hcomp_whiskerRight_left]
  simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  -- `edgeComp (pathCategory B _)` is definitionally `Path.comp` in the outer comparison.
  rfl

/-- Right-associated triple vertical pasting in `rightAdjointDoubleCategory B` expands with the
reversed right-adjoint concatenation comparisons `Adj.rIso (Path.evalAdjunctionComp)`. -/
theorem vComp_vComp_right {a b c d x y z w : B}
    {p : Path a b} {q : Path c d} {r : Path x y} {t : Path z w}
    {l : @Path B (adjunctionQuiver B) a c} {m : @Path B (adjunctionQuiver B) c x}
    {n : @Path B (adjunctionQuiver B) x z}
    {l' : @Path B (adjunctionQuiver B) b d} {m' : @Path B (adjunctionQuiver B) d y}
    {n' : @Path B (adjunctionQuiver B) y w}
    (α : (rightAdjointDoubleCategory B).Cell p q l l')
    (β : (rightAdjointDoubleCategory B).Cell q r m m')
    (γ : (rightAdjointDoubleCategory B).Cell r t n n') :
    (rightAdjointDoubleCategory B).vComp α ((rightAdjointDoubleCategory B).vComp β γ) =
      ((Adj.rIso (Path.evalAdjunctionComp l
            (@Path.comp B (adjunctionQuiver B) _ _ _ m n))).hom ≫
          (Adj.rIso (Path.evalAdjunctionComp m n)).hom ▷ l.evalAdjunction.r) ▷ p.eval ≫
        rightAdjointSquare.hcomp α (rightAdjointSquare.hcomp β γ) ≫
          t.eval ◁ ((Adj.rIso (Path.evalAdjunctionComp m' n')).inv ▷ l'.evalAdjunction.r ≫
            (Adj.rIso (Path.evalAdjunctionComp l'
              (@Path.comp B (adjunctionQuiver B) _ _ _ m' n'))).inv) := by
  rw [vComp_def, vComp_def]
  -- `rightAdjointDoubleCategory.Cell` unfolds to a bicategorical 2-cell at `default` transparency.
  erw [rightAdjointSquare.hcomp_whiskerRight_right]
  simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  -- `edgeComp (pathCategory B _)` is definitionally `Path.comp` in the outer comparison.
  rfl

/-- Taking mates sends a left-associated triple vertical pasting to right-adjoint triple pasting
with the left-associated `Adj.rIso (Path.evalAdjunctionComp)` comparisons. -/
theorem mates_map_vComp_vComp_left {a b c d x y z w : B}
    {p : Path a b} {q : Path c d} {r : Path x y} {t : Path z w}
    {l : @Path B (adjunctionQuiver B) a c} {m : @Path B (adjunctionQuiver B) c x}
    {n : @Path B (adjunctionQuiver B) x z}
    {l' : @Path B (adjunctionQuiver B) b d} {m' : @Path B (adjunctionQuiver B) d y}
    {n' : @Path B (adjunctionQuiver B) y w}
    (α : (leftAdjointDoubleCategory B).Cell p q l l')
    (β : (leftAdjointDoubleCategory B).Cell q r m m')
    (γ : (leftAdjointDoubleCategory B).Cell r t n n') :
    (matesDoubleIso B).hom.map
        ((leftAdjointDoubleCategory B).vComp ((leftAdjointDoubleCategory B).vComp α β) γ) =
      ((Adj.rIso (Path.evalAdjunctionComp
            (@Path.comp B (adjunctionQuiver B) _ _ _ l m) n)).hom ≫
          n.evalAdjunction.r ◁ (Adj.rIso (Path.evalAdjunctionComp l m)).hom) ▷ p.eval ≫
        rightAdjointSquare.hcomp
          (rightAdjointSquare.hcomp ((matesDoubleIso B).hom.map α) ((matesDoubleIso B).hom.map β))
          ((matesDoubleIso B).hom.map γ) ≫
          t.eval ◁ (n'.evalAdjunction.r ◁ (Adj.rIso (Path.evalAdjunctionComp l' m')).inv ≫
            (Adj.rIso (Path.evalAdjunctionComp
              (@Path.comp B (adjunctionQuiver B) _ _ _ l' m') n')).inv) := by
  -- Semireducible matching aligns the fixed path boundaries in the double-functor laws.
  erw [(matesDoubleIso B).hom.map_vComp, (matesDoubleIso B).hom.map_vComp,
    DoubleCategoryStruct.Cell.cast_rfl, DoubleCategoryStruct.Cell.cast_rfl]
  exact vComp_vComp_left _ _ _

/-- Taking mates sends a right-associated triple vertical pasting to right-adjoint triple pasting
with the right-associated `Adj.rIso (Path.evalAdjunctionComp)` comparisons. -/
theorem mates_map_vComp_vComp_right {a b c d x y z w : B}
    {p : Path a b} {q : Path c d} {r : Path x y} {t : Path z w}
    {l : @Path B (adjunctionQuiver B) a c} {m : @Path B (adjunctionQuiver B) c x}
    {n : @Path B (adjunctionQuiver B) x z}
    {l' : @Path B (adjunctionQuiver B) b d} {m' : @Path B (adjunctionQuiver B) d y}
    {n' : @Path B (adjunctionQuiver B) y w}
    (α : (leftAdjointDoubleCategory B).Cell p q l l')
    (β : (leftAdjointDoubleCategory B).Cell q r m m')
    (γ : (leftAdjointDoubleCategory B).Cell r t n n') :
    (matesDoubleIso B).hom.map
        ((leftAdjointDoubleCategory B).vComp α ((leftAdjointDoubleCategory B).vComp β γ)) =
      ((Adj.rIso (Path.evalAdjunctionComp l
            (@Path.comp B (adjunctionQuiver B) _ _ _ m n))).hom ≫
          (Adj.rIso (Path.evalAdjunctionComp m n)).hom ▷ l.evalAdjunction.r) ▷ p.eval ≫
        rightAdjointSquare.hcomp ((matesDoubleIso B).hom.map α)
          (rightAdjointSquare.hcomp ((matesDoubleIso B).hom.map β) ((matesDoubleIso B).hom.map γ)) ≫
          t.eval ◁ ((Adj.rIso (Path.evalAdjunctionComp m' n')).inv ▷ l'.evalAdjunction.r ≫
            (Adj.rIso (Path.evalAdjunctionComp l'
              (@Path.comp B (adjunctionQuiver B) _ _ _ m' n'))).inv) := by
  -- Semireducible matching aligns the fixed path boundaries in the double-functor laws.
  erw [(matesDoubleIso B).hom.map_vComp, (matesDoubleIso B).hom.map_vComp,
    DoubleCategoryStruct.Cell.cast_rfl, DoubleCategoryStruct.Cell.cast_rfl]
  exact vComp_vComp_right _ _ _

/-- Casting a left-associated triple vertical pasting along `Path.comp_assoc` and taking mates
recovers the right-associated triple vertical pasting with `Path.evalAdjunctionComp` comparisons. -/
theorem mates_map_vComp_vComp_cast_assoc {a b c d x y z w : B}
    {p : Path a b} {q : Path c d} {r : Path x y} {t : Path z w}
    {l : @Path B (adjunctionQuiver B) a c} {m : @Path B (adjunctionQuiver B) c x}
    {n : @Path B (adjunctionQuiver B) x z}
    {l' : @Path B (adjunctionQuiver B) b d} {m' : @Path B (adjunctionQuiver B) d y}
    {n' : @Path B (adjunctionQuiver B) y w}
    (α : (leftAdjointDoubleCategory B).Cell p q l l')
    (β : (leftAdjointDoubleCategory B).Cell q r m m')
    (γ : (leftAdjointDoubleCategory B).Cell r t n n') :
    (matesDoubleIso B).hom.map
        (((leftAdjointDoubleCategory B).vComp
          ((leftAdjointDoubleCategory B).vComp α β) γ).cast rfl rfl
            (@Path.comp_assoc B (adjunctionQuiver B) _ _ _ _ l m n)
            (@Path.comp_assoc B (adjunctionQuiver B) _ _ _ _ l' m' n')) =
      ((Adj.rIso (Path.evalAdjunctionComp l
            (@Path.comp B (adjunctionQuiver B) _ _ _ m n))).hom ≫
          (Adj.rIso (Path.evalAdjunctionComp m n)).hom ▷ l.evalAdjunction.r) ▷ p.eval ≫
        rightAdjointSquare.hcomp ((matesDoubleIso B).hom.map α)
          (rightAdjointSquare.hcomp ((matesDoubleIso B).hom.map β) ((matesDoubleIso B).hom.map γ)) ≫
          t.eval ◁ ((Adj.rIso (Path.evalAdjunctionComp m' n')).inv ▷ l'.evalAdjunction.r ≫
            (Adj.rIso (Path.evalAdjunctionComp l'
              (@Path.comp B (adjunctionQuiver B) _ _ _ m' n'))).inv) := by
  have ha := (leftAdjointDoubleCategory B).vComp_assoc α β γ
  have hc :
      (((leftAdjointDoubleCategory B).vComp
        ((leftAdjointDoubleCategory B).vComp α β) γ).cast rfl rfl
          (@Path.comp_assoc B (adjunctionQuiver B) _ _ _ _ l m n)
          (@Path.comp_assoc B (adjunctionQuiver B) _ _ _ _ l' m' n')) =
        (leftAdjointDoubleCategory B).vComp α ((leftAdjointDoubleCategory B).vComp β γ) :=
    (DoubleCategoryStruct.Cell.cast_eq_iff ..).2 ha
  rw [hc]
  exact mates_map_vComp_vComp_right α β γ

/-! ### Weak associativity of represented squares under mates -/

end rightAdjointDoubleCategory

namespace leftAdjointDoubleCategory

variable {B : Type u} [CategoryTheory.Bicategory.{w, v} B]

/-- Represented triple horizontal pasting in `leftAdjointDoubleCategory B` evaluates to
right-associated represented pasting conjugated by the ambient bicategory associators. -/
theorem cellEquiv_representation_hComp_assoc {a b c d x y z w : B}
    {p : a ⟶ b} {q : b ⟶ c} {r : c ⟶ d}
    {p' : x ⟶ y} {q' : y ⟶ z} {r' : z ⟶ w}
    {l : Adj.Hom a x} {m : Adj.Hom b y} {n : Adj.Hom c z} {t : Adj.Hom d w}
    (α : (leftAdjointDoubleCategory B).Square p p' l m)
    (β : (leftAdjointDoubleCategory B).Square q q' m n)
    (γ : (leftAdjointDoubleCategory B).Square r r' n t) :
    cellEquiv ((p ≫ q) ≫ r).toPath ((p' ≫ q') ≫ r').toPath
        (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ l)
        (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ t)
        ((representation B).hComp ((representation B).hComp α β) γ) =
      (α_ p q r).hom ▷ t.l ≫
        cellEquiv (p ≫ q ≫ r).toPath (p' ≫ q' ≫ r').toPath
          (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ l)
          (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ t)
          ((representation B).hComp α ((representation B).hComp β γ)) ≫
        l.l ◁ (α_ p' q' r').inv := by
  -- `erw` unfolds `(representation B).horizontal.mul p q` to `p ≫ q`
  -- when matching the nested square boundaries.
  erw [cellEquiv_representation_hComp, cellEquiv_representation_hComp,
    cellEquiv_representation_hComp, cellEquiv_representation_hComp]
  exact leftAdjointSquare.vcomp_assoc _ _ _

/-- Represented triple vertical pasting in `leftAdjointDoubleCategory B` evaluates to
right-associated represented pasting conjugated by the ambient bicategory associators on the
left adjoints. -/
theorem cellEquiv_representation_vComp_assoc {a b c d x y z w : B}
    {p : a ⟶ b} {q : c ⟶ d} {r : x ⟶ y} {t : z ⟶ w}
    {l : Adj.Hom a c} {m : Adj.Hom c x} {n : Adj.Hom x z}
    {l' : Adj.Hom b d} {m' : Adj.Hom d y} {n' : Adj.Hom y w}
    (α : (leftAdjointDoubleCategory B).Square p q l l')
    (β : (leftAdjointDoubleCategory B).Square q r m m')
    (γ : (leftAdjointDoubleCategory B).Square r t n n') :
    cellEquiv p.toPath t.toPath
        (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _
          (Adj.Hom.mk ((l.adj.comp m.adj).comp n.adj)))
        (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _
          (Adj.Hom.mk ((l'.adj.comp m'.adj).comp n'.adj)))
        ((representation B).vComp ((representation B).vComp α β) γ) =
      p ◁ (α_ l'.l m'.l n'.l).hom ≫
        cellEquiv p.toPath t.toPath
          (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _
            (Adj.Hom.mk (l.adj.comp (m.adj.comp n.adj))))
          (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _
            (Adj.Hom.mk (l'.adj.comp (m'.adj.comp n'.adj))))
          ((representation B).vComp α ((representation B).vComp β γ)) ≫
        (α_ l.l m.l n.l).inv ▷ t := by
  -- `erw` unfolds represented vertical multiplication to `Adj.Hom.mk` of the
  -- composite adjunction before matching the singleton cell boundaries.
  erw [cellEquiv_representation_vComp ((representation B).vComp α β) γ,
    cellEquiv_representation_vComp α β,
    cellEquiv_representation_vComp α ((representation B).vComp β γ),
    cellEquiv_representation_vComp β γ]
  exact leftAdjointSquare.hcomp_assoc _ _ _

end leftAdjointDoubleCategory

namespace rightAdjointDoubleCategory

variable {B : Type u} [CategoryTheory.Bicategory.{w, v} B]

/-- Represented triple horizontal pasting in `rightAdjointDoubleCategory B` is weakly associative
up to the ambient bicategory associators. -/
theorem representation_hComp_assoc {a b c d x y z w : B}
    {p : a ⟶ b} {q : b ⟶ c} {r : c ⟶ d}
    {p' : x ⟶ y} {q' : y ⟶ z} {r' : z ⟶ w}
    {l : Adj.Hom a x} {m : Adj.Hom b y} {n : Adj.Hom c z} {t : Adj.Hom d w}
    (α : (rightAdjointDoubleCategory B).Square p p' l m)
    (β : (rightAdjointDoubleCategory B).Square q q' m n)
    (γ : (rightAdjointDoubleCategory B).Square r r' n t) :
    (representation B).hComp ((representation B).hComp α β) γ =
      l.r ◁ (α_ p q r).hom ≫ (representation B).hComp α ((representation B).hComp β γ) ≫
        (α_ p' q' r').inv ▷ t.r := by
  rw [representation_hComp, representation_hComp, representation_hComp, representation_hComp]
  exact rightAdjointSquare.vcomp_assoc α β γ

/-- Represented triple vertical pasting in `rightAdjointDoubleCategory B` is weakly associative up
to the ambient bicategory associators on the reversed right adjoints. -/
theorem representation_vComp_assoc {a b c d x y z w : B}
    {p : a ⟶ b} {q : c ⟶ d} {r : x ⟶ y} {t : z ⟶ w}
    {l : Adj.Hom a c} {m : Adj.Hom c x} {n : Adj.Hom x z}
    {l' : Adj.Hom b d} {m' : Adj.Hom d y} {n' : Adj.Hom y w}
    (α : (rightAdjointDoubleCategory B).Square p q l l')
    (β : (rightAdjointDoubleCategory B).Square q r m m')
    (γ : (rightAdjointDoubleCategory B).Square r t n n') :
    (representation B).vComp ((representation B).vComp α β) γ =
      (α_ n.r m.r l.r).inv ▷ p ≫ (representation B).vComp α ((representation B).vComp β γ) ≫
        t ◁ (α_ n'.r m'.r l'.r).hom := by
  rw [representation_vComp, representation_vComp, representation_vComp, representation_vComp]
  exact rightAdjointSquare.hcomp_assoc α β γ

/-- Taking mates sends left-associated represented triple horizontal pasting to right-associated
represented triple horizontal pasting conjugated by the ambient associators. -/
theorem mates_map_representation_hComp_assoc {a b c d x y z w : B}
    {p : a ⟶ b} {q : b ⟶ c} {r : c ⟶ d}
    {p' : x ⟶ y} {q' : y ⟶ z} {r' : z ⟶ w}
    {l : Adj.Hom a x} {m : Adj.Hom b y} {n : Adj.Hom c z} {t : Adj.Hom d w}
    (α : (leftAdjointDoubleCategory B).Square p p' l m)
    (β : (leftAdjointDoubleCategory B).Square q q' m n)
    (γ : (leftAdjointDoubleCategory B).Square r r' n t) :
    (matesDoubleIso B).hom.map
        ((leftAdjointDoubleCategory.representation B).hComp
          ((leftAdjointDoubleCategory.representation B).hComp α β) γ) =
      l.r ◁ (α_ p q r).hom ≫
        (representation B).hComp ((matesDoubleIso B).hom.map α)
          ((representation B).hComp ((matesDoubleIso B).hom.map β) ((matesDoubleIso B).hom.map γ)) ≫
        (α_ p' q' r').inv ▷ t.r := by
  -- The mates functor is definitionally the identity on objects; `erw` unfolds
  -- its object map to match the boundaries of the inner represented composite.
  erw [mates_map_representation_hComp, mates_map_representation_hComp]
  exact representation_hComp_assoc _ _ _

/-- Taking mates sends left-associated represented triple vertical pasting to right-associated
represented triple vertical pasting conjugated by the ambient associators on the reversed right
adjoints. -/
theorem mates_map_representation_vComp_assoc {a b c d x y z w : B}
    {p : a ⟶ b} {q : c ⟶ d} {r : x ⟶ y} {t : z ⟶ w}
    {l : Adj.Hom a c} {m : Adj.Hom c x} {n : Adj.Hom x z}
    {l' : Adj.Hom b d} {m' : Adj.Hom d y} {n' : Adj.Hom y w}
    (α : (leftAdjointDoubleCategory B).Square p q l l')
    (β : (leftAdjointDoubleCategory B).Square q r m m')
    (γ : (leftAdjointDoubleCategory B).Square r t n n') :
    (matesDoubleIso B).hom.map
        ((leftAdjointDoubleCategory.representation B).vComp
          ((leftAdjointDoubleCategory.representation B).vComp α β) γ) =
      (α_ n.r m.r l.r).inv ▷ p ≫
        (representation B).vComp ((matesDoubleIso B).hom.map α)
          ((representation B).vComp ((matesDoubleIso B).hom.map β) ((matesDoubleIso B).hom.map γ)) ≫
        t ◁ (α_ n'.r m'.r l'.r).hom := by
  -- The mates functor is definitionally the identity on objects; `erw` unfolds
  -- its object map to match the boundaries of the inner represented composite.
  erw [mates_map_representation_vComp, mates_map_representation_vComp]
  exact representation_vComp_assoc _ _ _

end rightAdjointDoubleCategory

end TauCeti.Bicategory
