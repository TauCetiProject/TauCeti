/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Comparable
public import Mathlib.Order.Fin.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Extension.Linear

/-!
# Linear extensions of a finite poset as words

A linear extension of a finite poset `P` with `n` elements lists the elements of `P` so that smaller
elements come first: it is a bijection `w : Fin n ≃ P` such that `w a < w b` only if `a < b`. This
file names the type of these bijections, `TauCeti.LinExt P n`. It is a reducible abbreviation of the
subtype `{w : Fin n ≃ P // StrictMono w.symm}`, so statements about that subtype apply to it.

The definition makes sense for a preorder `P`, where only the strict order has to be respected.

## Main definitions

* `TauCeti.LinExt P n`: the linear extensions of `P`, as bijections `Fin n ≃ P`.

## Main results

* `TauCeti.LinExt.nonempty`: a finite preorder has a linear extension. For `n = Fintype.card P` this
  is also an instance.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Vol. 1, 2nd ed., Cambridge University Press, 2012,
  §3.5.
-/

public section

namespace TauCeti

/-- The linear extensions of `P`, as bijections `w : Fin n ≃ P` listing the elements of `P` so that
`w a < w b` only if `a < b`; equivalently, the position `w.symm` is strictly monotone. There are
none unless `P` has exactly `n` elements. This is not Mathlib's `LinearExtension P`, a copy of `P`
with one chosen linear order. -/
abbrev LinExt (P : Type*) [Preorder P] (n : ℕ) : Type _ :=
  {w : Fin n ≃ P // StrictMono w.symm}

namespace LinExt

variable {P : Type*} {n : ℕ}

/-- In a linear extension, a smaller element comes earlier. -/
theorem lt_of_apply_lt [Preorder P] (w : LinExt P n) {a b : Fin n} (h : w.val a < w.val b) :
    a < b := by
  simpa using w.property h

/-- Two elements of a partial order are incomparable exactly when the one that comes earlier in a
linear extension is not smaller than the other. -/
theorem incompRel_iff_not_lt [PartialOrder P] (w : LinExt P n) {a b : Fin n} (hab : a < b) :
    IncompRel (· ≤ ·) (w.val a) (w.val b) ↔ ¬ w.val a < w.val b := by
  have hnle : ¬ w.val b ≤ w.val a := fun hle =>
    hab.not_gt (w.lt_of_apply_lt (hle.lt_of_ne (w.val.injective.ne hab.ne')))
  exact ⟨IncompRel.not_lt, (not_le_iff_lt_or_incompRel.1 hnle).resolve_left⟩

/-- **A finite preorder has a linear extension.** Only its strict order has to be respected. -/
theorem nonempty [Preorder P] [Fintype P] (hn : Fintype.card P = n) :
    Nonempty (LinExt P n) := by
  have key (Q : Type _) [PartialOrder Q] [Fintype Q] (hQ : Fintype.card Q = n) :
      Nonempty (LinExt Q n) := by
    -- list the elements in the order of Mathlib's linear order `LinearExtension Q` on `Q`
    let e : Q ≃ LinearExtension Q := Equiv.refl Q
    let : Fintype (LinearExtension Q) := Fintype.ofEquiv Q e
    let o : Fin n ≃o LinearExtension Q :=
      Fintype.orderIsoFinOfCardEq _ ((Fintype.card_congr e).symm.trans hQ)
    exact ⟨⟨o.toEquiv.trans e.symm, fun s t hst => o.symm.strictMono
      (toLinearExtension.monotone.strictMono_of_injective e.injective hst)⟩⟩
  -- a linear extension only sees `<`, which is also the strict order of a partial order on `P`
  exact @key P (partialOrderOfSO (· < ·)) _ hn

/-- A finite preorder `P` has a linear extension, with positions in `Fin (Fintype.card P)`. -/
instance [Preorder P] [Fintype P] : Nonempty (LinExt P (Fintype.card P)) :=
  LinExt.nonempty rfl

end LinExt

end TauCeti
