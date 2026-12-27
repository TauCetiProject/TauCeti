/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Multiset
public import Mathlib.LinearAlgebra.BilinearForm.Basic

/-!
# The value of a bilinear form at a sum of vectors

For a bilinear form `B` over an ordered commutative semiring, if `B c d ≥ 0` for any two members `c`
and `d` of a multiset of vectors, then the sum of the values `B c c` over the multiset is at most
`B t t`, where `t` is the sum of the multiset. For the inner product of a Euclidean space this says
that if no two of the vectors make an obtuse angle, the squared norm of their sum is at least the
sum of their squared norms.

## Main results

* `LinearMap.BilinForm.sum_map_apply_self_le`: the inequality.
-/

public section

namespace LinearMap.BilinForm

variable {R N : Type*} [CommSemiring R] [PartialOrder R] [IsOrderedAddMonoid R] [AddCommMonoid N]
  [Module R N]

/-- If `B c d ≥ 0` for any two members `c` and `d` of a multiset `s`, then `∑ B c c ≤ B t t` for the
sum `t` of `s`. The form need not be symmetric. The condition is on pairs of members at different
places in `s`, so `c = d` is included only when `c` occurs twice. -/
theorem sum_map_apply_self_le (B : LinearMap.BilinForm R N) (s : Multiset N)
    (h : ∀ c d, c ::ₘ {d} ≤ s → 0 ≤ B c d) : (s.map fun c ↦ B c c).sum ≤ B s.sum s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons c s ih =>
    have h1 := ih fun d e hde ↦ h d e (hde.trans (Multiset.le_cons_self s c))
    have h2 {d : N} (hd : d ∈ s) : c ::ₘ {d} ≤ c ::ₘ s :=
      Multiset.cons_le_cons c (Multiset.singleton_le.mpr hd)
    have h3 : 0 ≤ B c s.sum := by
      rw [map_multiset_sum]
      refine Multiset.sum_nonneg fun a ha ↦ ?_
      obtain ⟨d, hd, rfl⟩ := Multiset.mem_map.mp ha
      exact h c d (h2 hd)
    have h4 : 0 ≤ B s.sum c := by
      rw [← LinearMap.flip_apply, map_multiset_sum]
      refine Multiset.sum_nonneg fun a ha ↦ ?_
      obtain ⟨d, hd, rfl⟩ := Multiset.mem_map.mp ha
      exact h d c ((Multiset.cons_swap d c 0).trans_le (h2 hd))
    simp only [Multiset.map_cons, Multiset.sum_cons, map_add, LinearMap.add_apply]
    exact add_le_add (le_add_of_nonneg_right h4) (h1.trans (le_add_of_nonneg_left h3))

end LinearMap.BilinForm
