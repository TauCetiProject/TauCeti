/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Group.List.Lemmas

/-!
# Products of elements satisfying the type-A braid relations

If an element `a` of a monoid semiconjugates `f i` to `g i` for every entry `i` of a list, then it
semiconjugates the ordered product of the `f i` to the ordered product of the `g i`.

Let `f : ℕ → M` satisfy, on the indices `a, …, a + k - 1`, the braid relations
`f m * f (m + 1) * f m = f (m + 1) * f m * f (m + 1)` and the distant commutations
`f m * f m' = f m' * f m` for `m + 1 < m'`, as the standard generators of a braid group or of a
type-A Hecke algebra do. Then the ascending product `f a * f (a + 1) * ⋯ * f (a + k - 1)`
conjugates `f j` to `f (j + 1)`, and the descending product `f (a + k - 1) * ⋯ * f a` conjugates
`f (j + 1)` to `f j`, whenever `j` and `j + 1` both lie in the range.

## Main results

* `SemiconjBy.list_prod_map`: termwise semiconjugation gives semiconjugation of the products.
* `List.semiconjBy_prod_map_range'_of_braid`: the ascending product shifts the indices up.
* `List.semiconjBy_prod_reverse_map_range'_of_braid`: the descending product shifts them down.
-/

public section

variable {ι M : Type*} [Monoid M]

/-- If `a` semiconjugates `f i` to `g i` for every entry `i` of a list, then `a` semiconjugates
the product of the `f i` along the list to the product of the `g i`. -/
theorem SemiconjBy.list_prod_map {a : M} {f g : ι → M} {l : List ι}
    (h : ∀ i ∈ l, SemiconjBy a (f i) (g i)) :
    SemiconjBy a (l.map f).prod (l.map g).prod := by
  induction l with
  | nil => exact SemiconjBy.one_right a
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (h i List.mem_cons_self).mul_right (ih fun j hj => h j (List.mem_cons_of_mem i hj))

namespace List

/-- **Index shift through an ascending braid product.** Suppose `f : ℕ → M` satisfies the braid
relations `f m * f (m + 1) * f m = f (m + 1) * f m * f (m + 1)` and the distant commutations
`f m * f m' = f m' * f m` (`m + 1 < m'`) for all indices in `[a, a + k)`. Then the ascending
product `f a * ⋯ * f (a + k - 1)` semiconjugates `f j` to `f (j + 1)` whenever
`a ≤ j` and `j + 1 < a + k`. -/
theorem semiconjBy_prod_map_range'_of_braid (f : ℕ → M) {a k j : ℕ}
    (hbraid : ∀ m, a ≤ m → m + 1 < a + k →
      f m * f (m + 1) * f m = f (m + 1) * f m * f (m + 1))
    (hcomm : ∀ m m', a ≤ m → m + 1 < m' → m' < a + k → Commute (f m) (f m'))
    (hj : a ≤ j) (hjk : j + 1 < a + k) :
    SemiconjBy ((range' a k).map f).prod (f j) (f (j + 1)) := by
  induction k generalizing a with
  | zero => omega
  | succ k ih =>
    rw [range'_succ, map_cons, prod_cons]
    rcases Nat.eq_or_lt_of_le hj with rfl | hj
    · obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rw [range'_succ, map_cons, prod_cons]
      have hc : Commute (f a) ((range' (a + 1 + 1) k).map f).prod :=
        Commute.list_prod_right _ _ fun x hx => by
          obtain ⟨m, hm, rfl⟩ := mem_map.1 hx
          rw [mem_range'_1] at hm
          exact hcomm a m (Nat.le_refl a) (by omega) (by omega)
      rw [SemiconjBy, mul_assoc, mul_assoc, ← hc.eq, ← mul_assoc, ← mul_assoc,
        hbraid a (Nat.le_refl a) (by omega)]
      simp only [mul_assoc]
    · refine SemiconjBy.mul_left (hcomm a (j + 1) (Nat.le_refl a) (by omega) (by omega))
        (ih (fun m hm hmk => hbraid m (by omega) (by omega))
          (fun m m' hm hmm' hm' => hcomm m m' (by omega) hmm' (by omega)) hj (by omega))

/-- **Index shift through a descending braid product.** Under the hypotheses of
`List.semiconjBy_prod_map_range'_of_braid`, the descending product `f (a + k - 1) * ⋯ * f a`
semiconjugates `f (j + 1)` to `f j` whenever `a ≤ j` and `j + 1 < a + k`. -/
theorem semiconjBy_prod_reverse_map_range'_of_braid (f : ℕ → M) {a k j : ℕ}
    (hbraid : ∀ m, a ≤ m → m + 1 < a + k →
      f m * f (m + 1) * f m = f (m + 1) * f m * f (m + 1))
    (hcomm : ∀ m m', a ≤ m → m + 1 < m' → m' < a + k → Commute (f m) (f m'))
    (hj : a ≤ j) (hjk : j + 1 < a + k) :
    SemiconjBy ((range' a k).map f).reverse.prod (f (j + 1)) (f j) := by
  have h := semiconjBy_prod_map_range'_of_braid (fun m => MulOpposite.op (f m))
    (fun m hm hmk => by
      have h := congrArg MulOpposite.op (hbraid m hm hmk)
      simpa only [MulOpposite.op_mul, mul_assoc] using h)
    (fun m m' hm hmm' hm' => (hcomm m m' hm hmm' hm').op) hj hjk
  have hop : ((range' a k).map fun m => MulOpposite.op (f m)).prod =
      MulOpposite.op ((range' a k).map f).reverse.prod := by
    rw [MulOpposite.op_list_prod, map_reverse, reverse_reverse, map_map]
    rfl
  rw [hop] at h
  exact MulOpposite.semiconjBy_op.1 h

end List
