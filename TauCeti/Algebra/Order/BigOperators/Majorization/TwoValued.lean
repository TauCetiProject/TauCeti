/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Order.BigOperators.Majorization
import TauCeti.Algebra.BigOperators.Perm

/-!
# Majorization by a two-valued vector

Let `M` be a linearly ordered cancellative commutative monoid, written additively, and let `y` be a
vector over `M` whose coordinates take only two values `c ≤ d`. If `y` majorizes `x`
(`TauCeti.Majorizes x y`), then the coordinates of `x` lie between `c` and `d`. If none of them lies
strictly between `c` and `d`, then `x` is a two-valued vector with the same sum as `y`, and hence a
permutation of `y` (`TauCeti.exists_perm_eq_comp_of_sum_eq`).

For integer vectors and `d = c + 1` the last condition always holds. These `y` are the minuscule
cocharacters of `GL_n`, and the statement says that they are minimal for the dominance order.

## Main statements

* `TauCeti.Majorizes.exists_perm_eq_comp`: over a linearly ordered cancellative commutative monoid,
  a vector majorized by a vector with values in `{c, d}`, and with no coordinate strictly between
  `c` and `d`, is a permutation of it.

## References

* A. W. Marshall, I. Olkin, B. C. Arnold, *Inequalities: Theory of Majorization and Its
  Applications*, 2nd ed. (2011), Chapter 1.
-/

public section

namespace TauCeti

/-- **A vector majorized by a two-valued vector.** Let `x` and `y` be vectors over a linearly
ordered cancellative commutative monoid. Let `y` take only the values `c ≤ d`, and let `y` majorize
`x`. If no coordinate of `x` lies strictly between `c` and `d`, then `x` is a permutation of `y`. In
particular, an integer vector majorized by a vector with values in `{m, m + 1}` is a permutation of
it. -/
theorem Majorizes.exists_perm_eq_comp {ι M : Type*} [Fintype ι] [AddCommMonoid M] [LinearOrder M]
    [IsOrderedCancelAddMonoid M] {x y : ι → M} {c d : M} (h : Majorizes x y) (hcd : c ≤ d)
    (hy : ∀ i, y i = c ∨ y i = d) (hx : ∀ i, x i ≤ c ∨ d ≤ x i) :
    ∃ τ : Equiv.Perm ι, x = y ∘ τ := by
  have hc := h.le_apply (c := c) fun j ↦ (hy j).elim ge_of_eq fun hj ↦ hcd.trans_eq hj.symm
  have hd := h.apply_le (c := d) fun j ↦ (hy j).elim (fun hj ↦ hj.trans_le hcd) le_of_eq
  exact exists_perm_eq_comp_of_sum_eq
    (fun i ↦ (hx i).imp (·.antisymm (hc i)) ((hd i).antisymm ·)) hy h.sum

end TauCeti
