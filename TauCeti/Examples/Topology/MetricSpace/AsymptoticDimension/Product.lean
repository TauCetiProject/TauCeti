/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Order.Interval.Set.Basic
import TauCeti.Topology.MetricSpace.AsymptoticDimension.Kolmogorov
import TauCeti.Topology.MetricSpace.AsymptoticDimension.Product

/-!
# The Kolmogorov form for the integers, and lattices

Three families of intervals of the integers such that every integer lies in two of them, which is
the Kolmogorov form of `asdim ℤ ≤ 1` with three families, and the bounds on the asymptotic
dimension of lattices given by the product theorem.
-/

open Metric Set
open scoped NNReal

-- The `j`-th family consists of the intervals of `2 * R` consecutive integers starting at the
-- multiples of `R` that are congruent to `j * R` modulo `3 * R`. Its members are more than `r`
-- apart for `r < R`, and every integer lies in members of two of the three families.
example (R : ℕ) (r : ℝ≥0) (hr : (r : ℝ) < R) :
    let 𝒰 (j : Fin 3) := range fun k : ℤ ↦ Ico (R * (3 * k + j)) (R * (3 * k + j) + 2 * R)
    (∀ j, ∀ U ∈ 𝒰 j, ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ 2 * R) ∧
      (∀ j, (𝒰 j).Pairwise fun U V ↦ ∀ x ∈ U, ∀ y ∈ V, (r : ℝ) < dist x y) ∧
      ∀ x, (Nat.card (Fin 3) : ℕ∞) ≤ {j | x ∈ ⋃₀ 𝒰 j}.encard + (1 : ℕ) := by
  have hR : (0 : ℤ) < R := by exact_mod_cast r.coe_nonneg.trans_lt hr
  refine ⟨?_, ?_, fun x ↦ ?_⟩
  · rintro j _ ⟨k, rfl⟩ x ⟨hx, hx'⟩ y ⟨hy, hy'⟩
    have : |x - y| ≤ 2 * (R : ℤ) := abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
    rw [Int.dist_eq']
    exact_mod_cast this
  · rintro j _ ⟨k, rfl⟩ _ ⟨l, rfl⟩ hne x ⟨hx, hx'⟩ y ⟨hy, hy'⟩
    have hkl : k ≠ l := by
      rintro rfl
      exact hne rfl
    rw [Int.dist_eq']
    refine hr.trans_le ?_
    suffices (R : ℤ) ≤ |x - y| by exact_mod_cast this
    rcases (by omega : k + 1 ≤ l ∨ l + 1 ≤ k) with h | h
    · exact le_trans (by nlinarith) (neg_le_abs (x - y))
    · exact le_trans (by nlinarith) (le_abs_self (x - y))
  · -- `x` is missed only by the family whose index is congruent to `x / R + 1` modulo `3`.
    have hx := Int.mul_ediv_self_le (x := x) hR.ne'
    have hx' := Int.lt_mul_ediv_self_add (x := x) hR
    have hmem (j : Fin 3) (hj : (x / R - j) % 3 ≠ 2) :
        x ∈ ⋃₀ range fun k : ℤ ↦ Ico (R * (3 * k + j)) (R * (3 * k + j) + 2 * R) := by
      refine mem_sUnion.2 ⟨_, mem_range_self ((x / R - j) / 3), ?_⟩
      obtain h | h : 3 * ((x / R - j) / 3) + j = x / R ∨
          3 * ((x / R - j) / 3) + j = x / R - 1 := by omega
      all_goals
        rw [h, mem_Ico]
        constructor <;> linarith
    obtain ⟨a, b, hab, ha, hb⟩ : ∃ a b : Fin 3, a ≠ b ∧ (x / R - a) % 3 ≠ 2 ∧
        (x / R - b) % 3 ≠ 2 := by
      rcases (by omega : x / R % 3 = 0 ∨ x / R % 3 = 1 ∨ x / R % 3 = 2) with h | h | h
      exacts [⟨0, 2, by decide, by simp; omega, by simp; omega⟩,
        ⟨0, 1, by decide, by simp; omega, by simp; omega⟩,
        ⟨1, 2, by decide, by simp; omega, by simp; omega⟩]
    have hsub : {a, b} ⊆ {j : Fin 3 | x ∈ ⋃₀ range fun k : ℤ ↦
        Ico (R * (3 * k + j)) (R * (3 * k + j) + 2 * R)} := by
      rintro j (rfl | rfl)
      exacts [hmem _ ha, hmem _ hb]
    calc (Nat.card (Fin 3) : ℕ∞) = ({a, b} : Set (Fin 3)).encard + (1 : ℕ) := by
          rw [encard_pair hab, Nat.card_fin]
          norm_num
      _ ≤ _ := by gcongr

-- The two-dimensional lattice has asymptotic dimension at most `2`. Pairs of colours would only
-- give the bound `(1 + 1) * (1 + 1) - 1 = 3`.
example : asdim (ℤ × ℤ) ≤ 2 :=
  asdim_prod_le.trans (by simp; norm_num)

-- The lattice of rank `n` has asymptotic dimension at most `n`.
example (n : ℕ) : asdim (Fin n → ℤ) ≤ n :=
  asdim_pi_le.trans (by simp)

-- The hypothesis `n < Nat.card ι` of the Kolmogorov form is needed: with only `n` sets, empty sets
-- satisfy its right-hand side in every space.
example (X : Type*) [PseudoMetricSpace X] (n : ℕ) (r : ℝ≥0) :
    ∃ s : Fin n → Set X, (∀ i, HasDimZeroAtScale (s i) r) ∧ ∀ x, {i | x ∉ s i}.encard ≤ n :=
  ⟨fun _ ↦ ∅, fun _ ↦ hasDimZeroAtScale_empty r, fun _ ↦ encard_le_card.trans (by simp)⟩
