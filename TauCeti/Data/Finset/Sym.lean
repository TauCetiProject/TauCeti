/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Sym

/-!
# Edge sets of complete graphs on finite sets

For a finite set `s`, the image `s.offDiag.image Sym2.mk.uncurry` is the set of unordered pairs of
distinct elements of `s`, that is, the edge set of the complete graph on `s`. This file shows that
the edge sets of the complete graphs on `s` and `t` meet in the edge set of the complete graph on
`s ∩ t`, so that they are disjoint exactly when `s` and `t` have at most one common element.

## Main statements

* `Finset.image_offDiag_inter`: the edge set of the complete graph on `s ∩ t` is the intersection
  of the edge sets of the complete graphs on `s` and `t`.
* `Finset.disjoint_image_offDiag_iff`: the edge sets of the complete graphs on `s` and `t` are
  disjoint if and only if `#(s ∩ t) ≤ 1`.
-/

public section

namespace Finset

variable {α : Type*} [DecidableEq α]

/-- The unordered pairs of distinct elements of `s ∩ t` are the unordered pairs that come both
from distinct elements of `s` and from distinct elements of `t`. -/
theorem image_offDiag_inter (s t : Finset α) :
    (s ∩ t).offDiag.image Sym2.mk.uncurry =
      s.offDiag.image Sym2.mk.uncurry ∩ t.offDiag.image Sym2.mk.uncurry := by
  ext z
  induction z using Sym2.ind with
  | _ x y => aesop

/-- The edge sets of the complete graphs on `s` and `t` are disjoint if and only if `s` and `t`
have at most one common element. -/
theorem disjoint_image_offDiag_iff {s t : Finset α} :
    Disjoint (s.offDiag.image Sym2.mk.uncurry) (t.offDiag.image Sym2.mk.uncurry) ↔
      #(s ∩ t) ≤ 1 := by
  rw [disjoint_iff_inter_eq_empty, ← image_offDiag_inter, image_eq_empty, card_le_one]
  simp only [eq_empty_iff_forall_notMem, mem_offDiag, mem_inter, Prod.forall]
  aesop

end Finset
