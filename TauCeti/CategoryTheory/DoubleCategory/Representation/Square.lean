/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Implicit.Basic

/-!
# Pasting squares with represented boundaries

A square in an implicit double category has four singleton boundaries. Chosen binary
representations make squares closed under horizontal and vertical pasting: paste the path
cells, then replace the two composite boundaries by their chosen generators. These operations
satisfy middle-four interchange without any strictness assumption on the induced generator
bicategories. The comparisons on the internal boundaries cancel, and the comparisons on the
four external boundaries commute.

The operations here are the square pastings used to extract a double category from a
represented implicit one. Associativity and unit laws additionally require strictness of the
induced bicategories; they are not asserted here.

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied Categorical
  Structures **34** (2026), article 26; Definition 3.12 and Proposition 3.13.
-/

public section

universe s u h v

namespace TauCeti.ImplicitDoubleCategory

open CategoryTheory StrictDoubleCategory

variable {O : Type u} {H : Quiver.{h} O} {V : Quiver.{v} O}
  (D : ImplicitDoubleCategory.{s} O H V)

/-- A square has singleton paths on all four boundaries, with horizontal generators `p,q`
and vertical generators `l,r`. No representation choice is needed to specify its cells. -/
abbrev Square {a b c d : O} (p : @Quiver.Hom O H a b) (q : @Quiver.Hom O H c d)
    (l : @Quiver.Hom O V a c) (r : @Quiver.Hom O V b d) :=
  D.Cell (@Quiver.Hom.toPath O H _ _ p) (@Quiver.Hom.toPath O H _ _ q)
    (@Quiver.Hom.toPath O V _ _ l) (@Quiver.Hom.toPath O V _ _ r)

namespace Representation

variable {D} (R : D.Representation)

/-- Paste squares horizontally and replace the two length-two horizontal boundaries by the
chosen binary composites. -/
def hComp {a b c d e f : O} {p : @Quiver.Hom O H a b} {q : @Quiver.Hom O H b c}
    {r : @Quiver.Hom O H d e} {t : @Quiver.Hom O H e f}
    {l : @Quiver.Hom O V a d} {m : @Quiver.Hom O V b e} {n : @Quiver.Hom O V c f}
    (α : D.Square p r l m) (β : D.Square q t m n) :
    D.Square (R.horizontal.mul p q) (R.horizontal.mul r t) l n :=
  D.changeBottom (R.horizontal.mulIso r t)
    (D.changeTop (R.horizontal.mulIso p q) (D.hComp α β))

/-- Paste squares vertically and replace the two length-two vertical boundaries by the
chosen binary composites. -/
def vComp {a b c d e f : O} {p : @Quiver.Hom O H a b} {q : @Quiver.Hom O H c d}
    {r : @Quiver.Hom O H e f} {l : @Quiver.Hom O V a c} {m : @Quiver.Hom O V b d}
    {n : @Quiver.Hom O V c e} {t : @Quiver.Hom O V d f}
    (α : D.Square p q l m) (β : D.Square q r n t) :
    D.Square p r (R.vertical.mul l n) (R.vertical.mul m t) :=
  D.changeRight (R.vertical.mulIso m t)
    (D.changeLeft (R.vertical.mulIso l n) (D.vComp α β))

/-- The horizontal identity square uses the two chosen nullary horizontal comparisons.
The singleton vertical boundary is retained. -/
def hId {a b : O} (l : @Quiver.Hom O V a b) :
    D.Square (R.horizontal.unit a) (R.horizontal.unit b) l l :=
  D.changeBottom (R.horizontal.unitIso b)
    (D.changeTop (R.horizontal.unitIso a) (D.hId (@Quiver.Hom.toPath O V _ _ l)))

/-- The vertical identity square uses the two chosen nullary vertical comparisons.
The singleton horizontal boundary is retained. -/
def vId {a b : O} (p : @Quiver.Hom O H a b) :
    D.Square p p (R.vertical.unit a) (R.vertical.unit b) :=
  D.changeRight (R.vertical.unitIso b)
    (D.changeLeft (R.vertical.unitIso a) (D.vId (@Quiver.Hom.toPath O H _ _ p)))

/-- The cell formula for horizontal square pasting. -/
theorem hComp_def {a b c d e f : O}
    {p : @Quiver.Hom O H a b} {q : @Quiver.Hom O H b c}
    {r : @Quiver.Hom O H d e} {t : @Quiver.Hom O H e f}
    {l : @Quiver.Hom O V a d} {m : @Quiver.Hom O V b e} {n : @Quiver.Hom O V c f}
    (α : D.Square p r l m) (β : D.Square q t m n) :
    R.hComp α β = D.changeBottom (R.horizontal.mulIso r t)
      (D.changeTop (R.horizontal.mulIso p q) (D.hComp α β)) := (rfl)

/-- The cell formula for vertical square pasting. -/
theorem vComp_def {a b c d e f : O}
    {p : @Quiver.Hom O H a b} {q : @Quiver.Hom O H c d} {r : @Quiver.Hom O H e f}
    {l : @Quiver.Hom O V a c} {m : @Quiver.Hom O V b d}
    {n : @Quiver.Hom O V c e} {t : @Quiver.Hom O V d f}
    (α : D.Square p q l m) (β : D.Square q r n t) :
    R.vComp α β = D.changeRight (R.vertical.mulIso m t)
      (D.changeLeft (R.vertical.mulIso l n) (D.vComp α β)) := (rfl)

/-- The horizontal identity square is obtained from the empty-horizontal identity by
changing its two horizontal boundaries. -/
theorem hId_def {a b : O} (l : @Quiver.Hom O V a b) :
    R.hId l = D.changeBottom (R.horizontal.unitIso b)
      (D.changeTop (R.horizontal.unitIso a) (D.hId (@Quiver.Hom.toPath O V _ _ l))) := (rfl)

/-- The vertical identity square is obtained from the empty-vertical identity by
changing its two vertical boundaries. -/
theorem vId_def {a b : O} (p : @Quiver.Hom O H a b) :
    R.vId p = D.changeRight (R.vertical.unitIso b)
      (D.changeLeft (R.vertical.unitIso a) (D.vId (@Quiver.Hom.toPath O H _ _ p))) := (rfl)

/-- The two represented identity squares at an object agree, including their four chosen
identity generators and both nullary comparison families. -/
@[simp]
theorem hId_unit (a : O) : R.hId (R.vertical.unit a) = R.vId (R.horizontal.unit a) := by
  rw [hId_def, vId_def, ← D.changeRight_changeLeft_hId (R.vertical.unitIso a)]
  rw [← D.changeRight_changeTop, ← D.changeLeft_changeTop,
    ← D.changeRight_changeBottom, ← D.changeLeft_changeBottom,
    D.hId_id, D.changeBottom_changeTop_vId]

/-- Represented square pasting satisfies middle-four interchange. The square boundaries
may be arbitrary generators, and the four cells need not be globular or invertible. -/
theorem interchange {a b c d e f g k i : O}
    {p : @Quiver.Hom O H a b} {q : @Quiver.Hom O H b c}
    {r : @Quiver.Hom O H d e} {t : @Quiver.Hom O H e f}
    {x : @Quiver.Hom O H g k} {y : @Quiver.Hom O H k i}
    {l : @Quiver.Hom O V a d} {m : @Quiver.Hom O V b e} {n : @Quiver.Hom O V c f}
    {l' : @Quiver.Hom O V d g} {m' : @Quiver.Hom O V e k} {n' : @Quiver.Hom O V f i}
    (α : D.Square p r l m) (β : D.Square q t m n)
    (γ : D.Square r x l' m') (δ : D.Square t y m' n') :
    R.vComp (R.hComp α β) (R.hComp γ δ) = R.hComp (R.vComp α γ) (R.vComp β δ) := by
  rw [hComp_def, hComp_def, vComp_def, vComp_def, vComp_def, hComp_def]
  -- The comparison on the shared horizontal boundary cancels between the rows.
  rw [D.changeBottom_changeTop, ← D.changeTop_vComp,
    ← D.changeBottom_vComp, D.vComp_changeBottom_changeTop, D.interchange]
  -- Move the four exterior comparisons past one another.
  rw [D.changeLeft_changeTop, D.changeLeft_changeBottom,
    D.changeRight_changeTop, D.changeRight_changeBottom]
  -- The comparison on the shared vertical boundary cancels between the columns.
  conv_rhs =>
    rw [← D.changeRight_hComp, D.changeRight_changeLeft,
      ← D.changeLeft_hComp, D.hComp_changeRight_changeLeft]
  rw [D.changeBottom_changeTop]

end Representation

end TauCeti.ImplicitDoubleCategory
