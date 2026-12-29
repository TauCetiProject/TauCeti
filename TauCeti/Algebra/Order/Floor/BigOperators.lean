/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Floor.BigOperators
public import Mathlib.RingTheory.Int.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.Algebra.BigOperators.ModEq
import Mathlib.Tactic.LinearCombination
public import Mathlib.Data.ZMod.Basic
import TauCeti.Data.ZMod.FinEquiv

/-!
# Floor sums and their differences over rational grids

Mathlib's `Int.sum_floor_add_div` evaluates sums of floors on an equally spaced grid. In a
difference of such sums, integer translates of individual grid points cancel. Multiplication of the
indices by any integer coprime to the grid size leaves the same formula. This form is useful
for counting points of rational rotations, including intervals crossing an integer.

For an integer progression with step coprime to the modulus, `Int.sum_range_add_mul_ediv`
evaluates the sum of the Euclidean quotients over one period.
`Int.two_mul_sum_range_add_mul_ediv` gives the doubled formula without division by two.

For an integer `a`, the floor of an average of numbers in `[a, a + 1]`, not all equal to `a + 1`,
is `a` (`Int.floor_sum_div_card_eq`).
-/

public section

open Finset

namespace Int

/-- If finitely many numbers all lie in `[a, a + 1]` for an integer `a` and one of them is less than
`a + 1`, then the integer part of their average is `a`. -/
theorem floor_sum_div_card_eq {ι K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [FloorRing K] {s : Finset ι} {f : ι → K} {a : ℤ} (h : ∀ i ∈ s, (a : K) ≤ f i ∧ f i ≤ a + 1)
    (ha : ∃ i ∈ s, f i < a + 1) : ⌊(∑ i ∈ s, f i) / #s⌋ = a := by
  have hpos : (0 : K) < #s := by exact_mod_cast card_pos.2 (ha.imp fun _ ↦ And.left)
  rw [Int.floor_eq_iff, le_div_iff₀ hpos, div_lt_iff₀ hpos, mul_comm, mul_comm (_ + _),
    ← nsmul_eq_mul, ← nsmul_eq_mul, ← sum_const, ← sum_const]
  exact ⟨sum_le_sum fun i hi ↦ (h i hi).1, sum_lt_sum (fun i hi ↦ (h i hi).2) ha⟩

/-- Hermite's identity for a difference of floors along a reduced rational rotation.
The integer parts contributed by the numerator cancel between the two sums. -/
theorem sum_floor_sub_floor_mul_div {K : Type*} [Field K] [LinearOrder K]
    [IsOrderedRing K] [FloorRing K] (p : ℤ) (q : ℕ) (hpq : IsCoprime p (q : ℤ))
    (x y : K) :
    ∑ j ∈ range q, (⌊x + j * p / q⌋ - ⌊y + j * p / q⌋) =
      ⌊(q : K) * x⌋ - ⌊(q : K) * y⌋ := by
  by_cases hq : q = 0
  · subst q
    simp
  have hqK : (q : K) ≠ 0 := Nat.cast_ne_zero.mpr hq
  let a := (p % q).natAbs
  have ha : (a : ℤ) = p % q := Int.natAbs_of_nonneg (Int.emod_nonneg _ (by omega))
  have hcop : a.Coprime q := by
    have h := (Int.isCoprime_iff_gcd_eq_one.mp hpq)
    rw [← Int.gcd_emod p q] at h
    simpa [a, Int.gcd, Nat.Coprime] using h
  have hshift (j : ℕ) (z : K) :
      ⌊z + j * p / q⌋ = ⌊z + (a * j % q : ℕ) / q⌋ +
        ((j : ℤ) * p / q) := by
    have hmod : ((a * j % q : ℕ) : ℤ) = (j : ℤ) * p % q := by
      rw [Int.natCast_emod, Nat.cast_mul, ha]
      simp [Int.mul_emod, mul_comm]
    have heq : z + (j : K) * p / q =
        (z + (a * j % q : ℕ) / q) + (((j : ℤ) * p / q : ℤ) : K) := by
      have h := Int.emod_add_mul_ediv ((j : ℤ) * p) q
      have hcast := congrArg (fun n : ℤ ↦ (n : K)) h
      rw [← hmod] at hcast
      push_cast only [Int.cast_add, Int.cast_mul, Int.cast_natCast] at hcast
      field_simp
      nlinarith [hcast]
    rw [heq, Int.floor_add_intCast]
  calc
    _ = ∑ j ∈ range q, (⌊x + (a * j % q : ℕ) / q⌋ -
        ⌊y + (a * j % q : ℕ) / q⌋) := by
      apply sum_congr rfl
      intro j _
      rw [hshift j x, hshift j y]
      omega
    _ = ∑ j ∈ range q, (⌊x + j / (q : K)⌋ - ⌊y + j / (q : K)⌋) :=
      hcop.sum_range_mul_mod (fun j : ℕ ↦ ⌊x + j / (q : K)⌋ - ⌊y + j / (q : K)⌋)
    _ = _ := by rw [sum_sub_distrib, Int.sum_floor_add_div, Int.sum_floor_add_div]

/-- Doubled Hermite floor sum for an arithmetic progression of step `a` prime to its length.
The offset `s` and step may both be negative. -/
theorem two_mul_sum_range_add_mul_ediv {m : ℕ} [NeZero m] {a : ℤ} (ha : IsUnit (a : ZMod m))
    (s : ℤ) :
    2 * ∑ i ∈ range m, (s + i * a) / (m : ℤ) = 2 * s + (a - 1) * (m - 1 : ℤ) := by
  let e := ha.unit.mulRight.trans (Equiv.addLeft (s : ZMod m))
  have hr : ∑ i ∈ range m, (s + i * a) % (m : ℤ) = ∑ i ∈ range m, (i : ℤ) := by
    rw [← ZMod.sum_val_eq_sum_range (n := m) (fun i ↦ (s + i * a) % (m : ℤ)),
      ← ZMod.sum_val_eq_sum_range (n := m) (fun i ↦ (i : ℤ))]
    refine Eq.trans (Finset.sum_congr rfl ?_) (Equiv.sum_comp e (fun j ↦ (j.val : ℤ)))
    intro i _
    rw [← ZMod.val_intCast]
    simp [e]
  have hm := congrArg (fun x : ℤ ↦ 2 * x) (Finset.sum_congr (s₁ := range m) rfl
    (fun i _ ↦ Int.mul_ediv_add_emod (s + i * a) (m : ℤ)))
  simp only [sum_add_distrib, ← mul_sum, hr, ← sum_mul, sum_const, card_range, nsmul_eq_mul] at hm
  have ht : 2 * ∑ i ∈ range m, (i : ℤ) = m * (m - 1 : ℤ) := by
    rw [mul_comm, Finset.sum_range_natCast_mul_two]
  have he : 2 * ((∑ i ∈ range m, (s + i * a) / (m : ℤ)) - s) = (a - 1) * (m - 1 : ℤ) := by
    apply mul_left_cancel₀ (Int.natCast_ne_zero.mpr (NeZero.ne m))
    linear_combination hm + (a - 1) * ht
  omega

/-- Hermite's floor sum for an arithmetic progression of step `a` prime to its length.
The offset `s` and step may both be negative. -/
theorem sum_range_add_mul_ediv {m : ℕ} [NeZero m] {a : ℤ} (ha : IsUnit (a : ZMod m))
    (s : ℤ) :
    ∑ i ∈ range m, (s + i * a) / (m : ℤ) = s + (a - 1) * (m - 1 : ℤ) / 2 := by
  have := two_mul_sum_range_add_mul_ediv ha s
  omega

end Int
