/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Order.Interval.Finset.Fin
import TauCeti.Algebra.BigOperators.Finset.Pairs

/-!
# Products over prefixes of `Fin`

Products of powers of prefixes collect into powers of the individual
factors. For prefixes indexed by `Fin n`, the exponent of `f j` is
`p * (n - 1 - j.val)`; including the full prefix gives `p * (n - j.val)`.
These formulas evaluate diagonal products of triangular matrices whose
entries are prefix products, such as Krylov matrices and moment Jacobians.
The file also splits the first factor off an interval product.
-/

public section

namespace Fin

/-- Split off the first factor of an interval product indexed by `Fin n`. -/
theorem prod_filter_val_Ico_eq_mul_prod_succ_bot {M : Type*} [CommMonoid M] {n : ℕ} (f : Fin n → M)
    (i k : ℕ) (hin : i < n) (hik : i < k) :
    ∏ j ∈ Finset.univ.filter (fun j : Fin n => i ≤ j.val ∧ j.val < k), f j =
      f ⟨i, hin⟩ * ∏ j ∈ Finset.univ.filter (fun j : Fin n => i + 1 ≤ j.val ∧ j.val < k),
        f j := by
  rw [← Finset.prod_insert (a := (⟨i, hin⟩ : Fin n)) (by simp)]
  refine Finset.prod_congr ?_ fun _ _ => rfl
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega

/-- In a product of proper prefix products raised to `p`, the exponent of
`f j` is `p * (n - 1 - j.val)`. -/
theorem prod_prefix_pow {M : Type*} [CommMonoid M] {n : ℕ} (f : Fin n → M) (p : ℕ) :
    ∏ k : Fin n,
      (∏ j ∈ Finset.Iio k, f j) ^ p =
      ∏ j : Fin n, f j ^ (p * (n - 1 - j.val)) := by
  simp_rw [← Finset.prod_pow]
  rw [Finset.prod_prod_Iio_eq_prod_prod_Ioi]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finset.prod_const, Fin.card_Ioi, ← pow_mul]

/-- Including the full prefix changes the exponent of `f j` to
`p * (n - j.val)`. -/
theorem prod_prefix_pow_succ {M : Type*} [CommMonoid M] {n : ℕ} (f : Fin n → M) (p : ℕ) :
    ∏ k : Fin (n + 1),
      (∏ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k.val), f j) ^ p =
      ∏ j : Fin n, f j ^ (p * (n - j.val)) := by
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.val_castSucc]
  have hprefix (k : Fin n) :
      Finset.univ.filter (fun j : Fin n => j.val < k.val) = Finset.Iio k := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]; exact Fin.lt_def.symm
  simp_rw [hprefix]
  rw [prod_prefix_pow]
  have hlast :
      Finset.univ.filter (fun j : Fin n => j.val < (Fin.last n).val) = Finset.univ :=
    Finset.filter_eq_self.mpr fun j _ => j.isLt
  rw [hlast, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← pow_add]
  congr 1
  calc
    p * (n - 1 - j.val) + p = p * ((n - 1 - j.val) + 1) := by simp [Nat.mul_add]
    _ = p * (n - j.val) := by congr 1; have := j.isLt; omega

end Fin
