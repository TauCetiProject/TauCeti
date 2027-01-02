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

In a commutative group the product of the ratios `t j.castSucc / t j.succ` of consecutive entries
telescopes, also when the `j`-th ratio is raised to the power `j + 1`: then the numerators and
denominators leave one factor `t j` for every index, up to a power of the last entry.

## Main results

* `Fin.prod_castSucc_succ_eq_mul_prod_erase`: the product over the consecutive pairs splits off the
  two factors at an interior index; the other factors are those of the path without this index.
* `Fin.prod_castSucc_div_succ_pow_mul`: the weighted telescoping product of the ratios of
  consecutive entries.
-/

public section

namespace Fin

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

/-- The product `∏ⱼ (tⱼ / tⱼ₊₁) ^ (j + 1)` of powers of the ratios of consecutive entries telescopes
to `(∏ⱼ tⱼ) / tₙ ^ (n + 1)`. -/
@[to_additive /-- The sum `∑ⱼ (j + 1) • (tⱼ - tⱼ₊₁)` of multiples of the differences of consecutive
entries telescopes to `(∑ⱼ tⱼ) - (n + 1) • tₙ`. -/]
theorem prod_castSucc_div_succ_pow_mul {G : Type*} [CommGroup G] {n : ℕ} (t : Fin (n + 1) → G) :
    (∏ j : Fin n, (t j.castSucc / t j.succ) ^ (j + 1 : ℕ)) * t (last n) ^ (n + 1) =
      ∏ j, t j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_univ_castSucc, prod_univ_castSucc (f := t), ← ih fun j ↦ t j.castSucc]
    simp only [val_castSucc, val_last, succ_castSucc, succ_last, div_pow]
    rw [pow_succ (t (last (n + 1))) (n + 1), mul_assoc, ← mul_assoc (_ / _), div_mul_cancel,
      mul_assoc]

end Fin
