/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Bounded-degree monomial counts

`monomialCount` counts exponent vectors valued in `Fin q` by total degree. Over a field
with `q` elements, these index the monomials spanning the reduced polynomials of degree at most
the cutoff, for dimension bounds in polynomial-method arguments.

`monomialCount_mono` gives monotonicity in the real cutoff. The endpoint formulas are
`monomialCount_eq_zero_of_neg`, `monomialCount_eq_one_of_lt_one`, and
`monomialCount_eq_pow_of_sub_one_mul_le`.
-/

public section

open scoped BigOperators

namespace TauCeti.Combinatorics.Additive.Polynomial

open Classical in
/-- The number of exponent vectors in `Fin n → Fin q` of total degree at most `d`.
For positive `q`, these represent the monomials with each exponent at most `q - 1`. -/
noncomputable def monomialCount (q n : ℕ) (d : ℝ) : ℕ :=
  (Finset.univ.filter fun e : Fin n → Fin q ↦ ((∑ i, (e i : ℕ) : ℕ) : ℝ) ≤ d).card

open Classical in
/-- `monomialCount` is the cardinality of the set of exponent vectors that satisfy the
total degree bound. -/
theorem monomialCount_eq_card_filter (q n : ℕ) (d : ℝ) :
    monomialCount q n d =
      (Finset.univ.filter fun e : Fin n → Fin q ↦ ((∑ i, (e i : ℕ) : ℕ) : ℝ) ≤ d).card := by
  rfl

/-- Increasing the degree cutoff cannot decrease `monomialCount`. -/
theorem monomialCount_mono (q n : ℕ) : Monotone (monomialCount q n) := by
  classical
  intro a b hab
  simp only [monomialCount_eq_card_filter]
  exact Finset.card_le_card (Finset.monotone_filter_right _ fun _ _ he ↦ he.trans hab)

/-- At a negative cutoff, no exponent vector is counted, so `monomialCount` is zero. -/
@[simp] theorem monomialCount_eq_zero_of_neg {q n : ℕ} {d : ℝ} (hd : d < 0) :
    monomialCount q n d = 0 := by
  classical
  rw [monomialCount_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro e _ he
  exact he.not_gt (hd.trans_le (Nat.cast_nonneg _))

/-- At a nonnegative cutoff below one, the constant monomial is the only one counted by
`monomialCount`, provided `q` is positive. -/
@[simp] theorem monomialCount_eq_one_of_lt_one {q n : ℕ} {d : ℝ} (hq : 0 < q)
    (hd₀ : 0 ≤ d) (hd₁ : d < 1) : monomialCount q n d = 1 := by
  classical
  let : NeZero q := ⟨Nat.ne_of_gt hq⟩
  rw [monomialCount_eq_card_filter]
  refine Finset.card_eq_one.mpr ⟨0, ?_⟩
  ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro he
    have hsum : (∑ i, (e i : ℕ)) < 1 :=
      Nat.cast_lt.mp (by simpa only [Nat.cast_one] using he.trans_lt hd₁)
    funext i
    apply Fin.ext
    have hi : (e i : ℕ) ≤ ∑ j, (e j : ℕ) :=
      Finset.single_le_sum (fun j _ ↦ Nat.zero_le (e j).val) (Finset.mem_univ i)
    simpa only [Pi.zero_apply, Fin.val_zero] using Nat.lt_one_iff.mp (hi.trans_lt hsum)
  · rintro rfl
    simpa using hd₀

/-- A cutoff of at least `(q - 1) * n` counts all `q ^ n` exponent vectors,
including when `q` is zero. -/
@[simp] theorem monomialCount_eq_pow_of_sub_one_mul_le {q n : ℕ} {d : ℝ}
    (hd : ((q : ℝ) - 1) * n ≤ d) : monomialCount q n d = q ^ n := by
  classical
  rw [monomialCount_eq_card_filter]
  have hall (e : Fin n → Fin q) : ((∑ i, (e i : ℕ) : ℕ) : ℝ) ≤ d := by
    push_cast
    have hsum : ∑ i : Fin n, ((e i : ℕ) : ℝ) ≤ ∑ _i : Fin n, ((q : ℝ) - 1) := by
      refine Finset.sum_le_sum fun i _ ↦ le_sub_iff_add_le.mpr ?_
      exact_mod_cast (e i).isLt
    have hbound : ∑ i : Fin n, ((e i : ℕ) : ℝ) ≤ ((q : ℝ) - 1) * n := by
      simpa [nsmul_eq_mul, mul_sub, sub_mul, mul_comm] using hsum
    exact hbound.trans hd
  rw [Finset.filter_true_of_mem (fun e _ ↦ hall e)]
  simp

end TauCeti.Combinatorics.Additive.Polynomial
