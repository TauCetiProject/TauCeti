/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.ZMod.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.BigOperators.Ring.Finset

/-!
# Diagonal residue families modulo eight

The units of `ℤ/8` are `1, 3, 5, 7`, each squaring to `1`. Fix a unit `y`. Suppose two families `dᵢ`
and `vᵢ` of the same length `N` have residues in `{y, 5y}` and `{-y, -5y}` respectively. Their
products and sums agree only when `4 ∣ N`, so nonempty such families have `N ≥ 4`. A unit
diagonal of a dyadic form is read modulo `8` through its product (the determinant square class) and
its sum (the oddity). So this counting statement shows that a target diagonal whose entries all have
the opposite residue modulo `4` forces rank at least four.

## Main results

* `ZMod.four_dvd_card_of_forall_eq_or_eq`: finite families in `{y, 5y}` and `{-y, -5y}` modulo
  `8` with the same product and the same sum have a multiple of four members.
* `ZMod.add_add_eq_neg_or_eq_neg_five_mul`: the sum of three residues from `{y, 5y}` lies in
  `{-y, -5y}` modulo `8`.
* `ZMod.four_mul_natCast`: `(4 : ZMod (2 ^ 3)) * k` equals `4` when `k` is odd and `0` when `k`
  is even.
* `ZMod.sum_ite_eq_neg_one_eq_ite_prod_eq_neg_one`: for a family of integers equal to `1` or `-1`,
  the sum of `4 : ZMod 8` over the members equal to `-1` is `4` exactly when their product is `-1`.
* `ZMod.intCast_sq_eq_one_of_odd_eight`, `ZMod.natCast_sq_eq_one_of_odd_eight`: an odd square is
  `1` in `ZMod 8`.
-/

public section

namespace ZMod

/-- **The determinant class and oddity of a diagonal force a multiple of four entries.** Let the
residues `dᵢ` all lie in `{y, 5y}` and the residues `vᵢ` all lie in `{-y, -5y}` modulo `8`, for `i`
ranging over a finset `s`. If the two families have the same product and the same sum over `s`,
then the number of elements of `s` is divisible by four; in particular it is at least four when
`s` is nonempty. -/
theorem four_dvd_card_of_forall_eq_or_eq {ι : Type*} {s : Finset ι}
    {y : ZMod (2 ^ 3)} (hy : y * y = 1) {d v : ι → ZMod (2 ^ 3)}
    (hd : ∀ i ∈ s, d i = y ∨ d i = 5 * y) (hv : ∀ i ∈ s, v i = -y ∨ v i = -(5 * y))
    (hP : ∏ i ∈ s, d i = ∏ i ∈ s, v i) (hS : ∑ i ∈ s, d i = ∑ i ∈ s, v i) : 4 ∣ s.card := by
  -- A product of factors `1 + e` with `2 e = 0` is `1` plus the sum of the `e`.
  have hprod (e : ι → ZMod (2 ^ 3)) (t : Finset ι) (he : ∀ i ∈ t, 2 * e i = 0) :
      ∏ i ∈ t, (1 + e i) = 1 + ∑ i ∈ t, e i ∧ 2 * ∑ i ∈ t, e i = 0 := by
    induction t using Finset.cons_induction with
    | empty => simp
    | cons a t ha ih =>
      obtain ⟨ih₁, ih₂⟩ := ih fun i hi ↦ he i (Finset.mem_cons_of_mem hi)
      rw [Finset.prod_cons, Finset.sum_cons, ih₁]
      have key : ∀ x z : ZMod (2 ^ 3), 2 * x = 0 → 2 * z = 0 →
          (1 + x) * (1 + z) = 1 + (x + z) ∧ 2 * (x + z) = 0 := by decide
      exact key _ _ (he a (Finset.mem_cons_self a t)) ih₂
  -- Write `y dᵢ = 1 + eᵢ` and `-y vᵢ = 1 + fᵢ`, where `eᵢ` and `fᵢ` are `0` or `4`.
  let e : ι → ZMod (2 ^ 3) := fun i ↦ y * d i - 1
  let f : ι → ZMod (2 ^ 3) := fun i ↦ -y * v i - 1
  have he (i : ι) (hi : i ∈ s) : 2 * e i = 0 := by
    have key : ∀ y a : ZMod (2 ^ 3), y * y = 1 → (a = y ∨ a = 5 * y) → 2 * (y * a - 1) = 0 := by
      decide
    exact key y (d i) hy (hd i hi)
  have hf (i : ι) (hi : i ∈ s) : 2 * f i = 0 := by
    have key : ∀ y a : ZMod (2 ^ 3), y * y = 1 → (a = -y ∨ a = -(5 * y)) →
        2 * (-y * a - 1) = 0 := by decide
    exact key y (v i) hy (hv i hi)
  obtain ⟨hpe, hE⟩ := hprod e s he
  obtain ⟨hpf, hF⟩ := hprod f s hf
  have h1e (i : ι) : 1 + e i = y * d i := by simp [e]
  have h1f (i : ι) : 1 + f i = -y * v i := by simp [f]
  simp only [h1e, h1f, Finset.prod_mul_distrib, Finset.prod_const] at hpe hpf
  have hse : y * ∑ i ∈ s, d i = s.card + ∑ i ∈ s, e i := by
    simp [Finset.mul_sum, ← h1e, Finset.sum_add_distrib]
  have hsf : -y * ∑ i ∈ s, v i = s.card + ∑ i ∈ s, f i := by
    simp [Finset.mul_sum, ← h1f, Finset.sum_add_distrib]
  rcases Nat.even_or_odd s.card with hN2 | hN2
  · -- For even `#s`, the products force `∑ e = ∑ f`, and then the sums force `8 ∣ 2 #s`.
    rw [hN2.neg_pow, ← hP, hpe] at hpf
    have hef : ∑ i ∈ s, e i = ∑ i ∈ s, f i := add_left_cancel hpf
    have h2N : ((2 * s.card : ℕ) : ZMod (2 ^ 3)) = 0 := by
      have := congrArg₂ (· + ·) hse hsf
      simp only [← hS, ← hef] at this
      push_cast
      linear_combination -this - hE
    have := (ZMod.natCast_eq_zero_iff _ _).mp h2N
    omega
  · -- For odd `#s`, the products force `-(1 + ∑ e) = 1 + ∑ f`, which is impossible.
    rw [hN2.neg_pow, ← hP, neg_mul, hpe] at hpf
    have key : ∀ x z : ZMod (2 ^ 3), 2 * x = 0 → 2 * z = 0 → -(1 + x) ≠ 1 + z := by decide
    exact (key _ _ hE hF hpf).elim

/-- Modulo `8`, the sum of three residues from `{y, 5 y}` lies in `{-y, -5 y}`. -/
theorem add_add_eq_neg_or_eq_neg_five_mul {y a b c : ZMod (2 ^ 3)}
    (ha : a = y ∨ a = 5 * y) (hb : b = y ∨ b = 5 * y) (hc : c = y ∨ c = 5 * y) :
    a + b + c = -y ∨ a + b + c = -(5 * y) := by
  have key₂ : ∀ y a b : ZMod (2 ^ 3), (a = y ∨ a = 5 * y) → (b = y ∨ b = 5 * y) →
      (a + b = 2 * y ∨ a + b = 6 * y) := by decide
  have key₃ : ∀ y s c : ZMod (2 ^ 3), (s = 2 * y ∨ s = 6 * y) →
      (c = y ∨ c = 5 * y) → (s + c = -y ∨ s + c = -(5 * y)) := by decide
  exact key₃ y _ _ (key₂ y _ _ ha hb) hc

/-- Multiplying `4 : ZMod 8` by a natural number `k` gives `4` if `k` is odd and `0` if `k` is
even. -/
theorem four_mul_natCast (k : ℕ) :
    (4 : ZMod (2 ^ 3)) * k = if k % 2 = 1 then 4 else 0 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.cast_succ, mul_add, mul_one, ih]
    rcases Nat.mod_two_eq_zero_or_one k with hk | hk <;>
      (rw [Nat.add_mod, hk]; decide)

/-- **Counting `-1`s modulo eight.** If `f` takes only the values `1` and `-1` on a finset `s`,
then the sum over `s` of `4 : ZMod 8` at the indices where `f` is `-1` is `4` when the product of
`f` over `s` is `-1`, and `0` otherwise. -/
theorem sum_ite_eq_neg_one_eq_ite_prod_eq_neg_one {ι : Type*} (s : Finset ι) {f : ι → ℤ}
    (hf : ∀ j ∈ s, f j = 1 ∨ f j = -1) :
    (∑ j ∈ s, if f j = -1 then (4 : ZMod (2 ^ 3)) else 0) =
      if ∏ j ∈ s, f j = -1 then 4 else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]
    rcases hf a (Finset.mem_insert_self a s) with h1 | h1 <;>
      rcases Finset.prod_eq_one_or_neg_one s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj) with
        h2 | h2 <;>
      (rw [h1, h2]; decide)

/-- The square of an odd integer is `1` modulo eight. -/
theorem intCast_sq_eq_one_of_odd_eight {c : ℤ} (hc : Odd c) : (c : ZMod 8) ^ 2 = 1 := by
  obtain ⟨u, rfl⟩ := hc
  push_cast
  generalize (u : ZMod 8) = U
  revert U
  decide

/-- The square of an odd natural number is `1` modulo eight. -/
theorem natCast_sq_eq_one_of_odd_eight {n : ℕ} (hn : Odd n) : (n : ZMod 8) ^ 2 = 1 := by
  exact_mod_cast intCast_sq_eq_one_of_odd_eight (by exact_mod_cast hn : Odd (n : ℤ))

end ZMod
