/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic

/-!
# Optimizing the parameters of Stepanov interpolation

Kummer and Artin–Schreier point counts use the same number of interpolation conditions
and unknowns. Choosing the multiplicity proportional to the square root of the field order
turns either parameterized zero count into a uniform estimate.
-/

public section

open Finset

namespace Nat

/-- With `M = e*k` vanishing conditions and `J = k+1` outer coefficients, a quadratic
bound on the inner coefficient degrees leaves a nonzero interpolation kernel. -/
private theorem stepanov_interpolation_count {e k m : ℕ} (he : 0 < e) :
    let D := (e * m + 2) * (k + 1) ^ 2
    ∑ ℓ ∈ range (e * k), (ℓ * m + D + (k + 1)) <
      e * (k + 1) * (D + 1) := by
  dsimp only
  calc
    _ ≤ ∑ _ℓ ∈ range (e * k), ((e * k) * m + (e * m + 2) * (k + 1) ^ 2 + (k + 1)) := by
      apply sum_le_sum
      intro ℓ hℓ
      gcongr
      exact (mem_range.mp hℓ).le
    _ < _ := by
      simp only [sum_const, card_range, Nat.nsmul_eq_mul]
      ring_nf
      omega

/-- The interpolation degree budget fits whenever `4(e+1)(m+2)k` is at most the square
root of the field order. -/
private theorem stepanov_degree_budget {e k m q : ℕ} (hk : 0 < k)
    (hq : (4 * (e + 1) * (m + 2) * k) ^ 2 ≤ q) :
    e * ((e * m + 2) * (k + 1) ^ 2) + (e - 1) * m < q := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  apply lt_of_lt_of_le _ hq
  calc
    _ ≤ e * ((e * m + 2) * (k.succ + 1) ^ 2) + e * m := by gcongr; omega
    _ < _ := by simp only [Nat.succ_eq_add_one]; ring_nf; omega

/-- Optimize a Stepanov zero-count inequality. Here `U` bounds the degree cost of the
powers of the polynomial and `S` counts the points at which it takes the desired values. -/
theorem mul_le_add_sqrt_of_stepanov {q e m S U : ℕ} (he0 : 0 < e) (hU : U ≤ q * m)
    (hq : (4 * (e + 1) * (m + 2)) ^ 2 ≤ q)
    (hparam : ∀ D J M : ℕ, M ≤ q → e * D + (e - 1) * m < q →
      ∑ ℓ ∈ range M, (ℓ * m + D + J) < e * J * (D + 1) →
      M * S ≤ D + U + (J - 1) * q) :
    e * S ≤ q + 8 * (e + 1) * (m + 2) * (m + 1) * (q.sqrt + 1) := by
  let L := 4 * (e + 1) * (m + 2)
  let k := q.sqrt / L
  let D := (e * m + 2) * (k + 1) ^ 2
  have hL : 0 < L := by dsimp [L]; positivity
  have hLq : L ≤ q.sqrt := Nat.le_sqrt.mpr (by simpa only [← sq] using hq)
  have hk : 0 < k := Nat.div_pos hLq hL
  have hLk : L * k ≤ q.sqrt := Nat.mul_div_le _ _
  have heL : e ≤ L := by dsimp [L]; ring_nf; omega
  have hM : e * k ≤ q := ((Nat.mul_le_mul_right k heL).trans hLk).trans (Nat.sqrt_le_self _)
  have hD : e * D + (e - 1) * m < q := stepanov_degree_budget hk
    ((Nat.pow_le_pow_left hLk 2).trans (Nat.sqrt_le' _))
  have hcount := hparam D (k + 1) (e * k) hM hD
    (stepanov_interpolation_count (m := m) (k := k) he0)
  have hDq : D ≤ q := by
    have : 1 * D ≤ e * D := Nat.mul_le_mul_right _ he0
    omega
  have hs : q.sqrt + 1 ≤ (k + 1) * L :=
    (Nat.div_lt_iff_lt_mul hL).mp (Nat.lt_succ_self k)
  have hqk : q ≤ (2 * L * k) * (q.sqrt + 1) := by
    apply (Nat.lt_succ_sqrt' q).le.trans
    rw [sq]
    apply Nat.mul_le_mul_right
    calc
      _ ≤ (k + 1) * L := hs
      _ ≤ (2 * k) * L := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  have hsum : (e * k) * S ≤ (m + 1) * q + k * q := by
    calc
      _ ≤ D + U + ((k + 1) - 1) * q := hcount
      _ ≤ q + q * m + k * q := by simp only [Nat.add_sub_cancel]; gcongr
      _ = _ := by ring
  apply Nat.le_of_mul_le_mul_left _ hk
  calc
    k * (e * S) = e * k * S := by ring
    _ ≤ (m + 1) * q + k * q := hsum
    _ ≤ (m + 1) * ((2 * L * k) * (q.sqrt + 1)) + k * q := by gcongr
    _ = _ := by dsimp [L]; ring

end Nat
