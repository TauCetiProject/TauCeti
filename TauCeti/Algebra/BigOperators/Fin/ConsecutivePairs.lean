/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin

/-!
# Products over the consecutive pairs of `Fin (n + 2)`

A product `∏ j, f j.castSucc j.succ` over the consecutive pairs of `Fin (n + 2)` is the weight of
the path through all indices. Deleting an interior index `i` replaces the two factors `f (i - 1) i`
and `f i (i + 1)` by the single factor `f (i - 1) (i + 1)` and changes nothing else. This is how an
intermediate time is integrated out of a product of transition densities.

## Main results

* `Fin.prod_castSucc_succ_eq_mul_prod_erase`: the product over the consecutive pairs splits off the
  two factors at an interior index; the other factors are those of the path without this index.
* `Fin.succAbove_castSucc_succ_indices`: identify both neighbours and endpoints after deleting
  an interior index.
-/

public section

namespace Fin

/-- Skipping the interior index `k.castSucc.succ` preserves the endpoints and sends the
ends of edge `k` to the two neighbours of the skipped index. -/
theorem succAbove_castSucc_succ_indices {n : ℕ} (k : Fin n) :
    k.castSucc.castSucc = k.castSucc.succ.succAbove k.castSucc ∧
    k.succ.succ = k.castSucc.succ.succAbove k.succ ∧
    (0 : Fin (n + 2)) = k.castSucc.succ.succAbove 0 ∧
    Fin.last (n + 1) = k.castSucc.succ.succAbove (Fin.last n) := by
  set i := k.castSucc.succ with hi
  have hprev : k.castSucc.castSucc = i.succAbove k.castSucc := by
    rw [hi, Fin.succ_castSucc, Fin.castSucc_succAbove_castSucc, Fin.succAbove_succ_self]
  have hnext : k.succ.succ = i.succAbove k.succ := by
    rw [hi, Fin.succ_succAbove_succ, Fin.succAbove_castSucc_self]
  have hzero : (0 : Fin (n + 2)) = i.succAbove 0 := (Fin.succ_succAbove_zero _).symm
  have hlast : Fin.last (n + 1) = i.succAbove (Fin.last n) := by
    refine (Fin.succAbove_ne_last_last ?_).symm
    rw [hi, Fin.succ_castSucc]
    exact (Fin.castSucc_lt_last _).ne
  exact ⟨hprev, hnext, hzero, hlast⟩

/-- The product of `f` over the consecutive pairs of `Fin (n + 2)` splits off the two factors at the
interior index `k.castSucc.succ`. The remaining factors are those of the sequence without this
index, except the one at the pair `(k, k + 1)` which joins its two neighbours. -/
@[to_additive /-- The sum of `f` over the consecutive pairs of `Fin (n + 2)` splits off the two
terms at the interior index `k.castSucc.succ`. The remaining terms are those of the sequence without
this index, except the one at the pair `(k, k + 1)` which joins its two neighbours. -/]
theorem prod_castSucc_succ_eq_mul_prod_erase {M : Type*} [CommMonoid M] {n : ℕ}
    (f : Fin (n + 2) → Fin (n + 2) → M) (k : Fin n) :
    ∏ j : Fin (n + 1), f j.castSucc j.succ =
      f k.castSucc.castSucc k.castSucc.succ * f k.castSucc.succ k.succ.succ *
        ∏ j ∈ Finset.univ.erase k,
          f (k.castSucc.succ.succAbove j.castSucc) (k.castSucc.succ.succAbove j.succ) := by
  have h (j : Fin n) (hj : j ≠ k) :
      (k.castSucc.succAbove j).castSucc = k.castSucc.succ.succAbove j.castSucc := by
    rw [succ_castSucc, castSucc_succAbove_castSucc]
    rcases lt_or_gt_of_ne hj with hj | hj
    · rw [succAbove_castSucc_of_lt _ _ hj, succAbove_succ_of_le _ _ hj.le]
    · rw [succAbove_castSucc_of_le _ _ hj.le, succAbove_succ_of_lt _ _ hj]
  rw [prod_univ_succAbove _ k.castSucc, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
    succAbove_castSucc_self, ← mul_assoc, succ_castSucc]
  refine congrArg _ (Finset.prod_congr rfl fun j hj ↦ ?_)
  rw [← succ_castSucc, succ_succAbove_succ, h j (Finset.ne_of_mem_erase hj)]

end Fin
