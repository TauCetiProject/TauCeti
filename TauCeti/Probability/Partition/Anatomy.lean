/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
import TauCeti.Data.Multiset.Powerset

/-!
# Five events for integer partitions

These events separate the combinatorics of partition parts from the distributional
estimates used to exclude cycle types of small transitive subgroups. All selections retain
multiplicity. In particular two equal parts must come from distinct occurrences.

See Bary-Soroker, Koukoulopoulos and Kozma, *Irreducibility of random polynomials:
general measures*, [Lemmas 12.2–12.6 and 12.9](https://arxiv.org/abs/2007.14567v3),
pp. 59–63. The last event requires four witnesses so that even after discarding three
block orbits containing large cycles there is still a witness.
-/

public section

namespace TauCeti

open Classical in
/-- In order, the events control pairwise gcds, forbidden subsums, long parts,
parts with a large prime divisor, and long parts avoiding each divisor. -/
def goodEvent (i : Fin 5) (n : ℕ) (t κ δ α : ℝ) : Set (Nat.Partition n) :=
  match i with
  | 0 => {ρ | ∀ k l : ℕ, (k : ℝ) ≤ n / 4 → (l : ℝ) ≤ n / 4 →
      ({k, l} : Multiset ℕ) ≤ ρ.parts → (k.gcd l : ℝ) < (n : ℝ) ^ (κ * α)}
  | 1 => {ρ | ∀ r : ℕ, r ∣ n → 2 ≤ r → (r : ℝ) ≤ (n : ℝ) ^ (δ / 2) →
      ∀ j : ℕ, 1 ≤ j → j < r → ∀ u ≤ ρ.parts, (u.sum : ℝ) ≠ n * j / r}
  | 2 => {ρ | α * t / 2 * Real.log n ≤
      ((ρ.parts.filter fun (k : ℕ) ↦ (n : ℝ) ^ (1 - α) ≤ k ∧
        (k : ℝ) ≤ n / Real.log n).card : ℝ)}
  | 3 => {ρ | t / 4 * Real.log n ≤
      ((ρ.parts.filter fun (k : ℕ) ↦ (k : ℝ) ≤ Real.sqrt n / 3 ∧
        ∃ p : ℕ, p.Prime ∧ p ∣ k ∧ (n : ℝ) ^ (1 / 8 : ℝ) < p).card : ℝ)}
  | 4 => {ρ | ∀ r : ℕ, 2 ≤ r → 4 ≤
      (ρ.parts.filter fun (k : ℕ) ↦ (n : ℝ) ^ (1 - 2 * α) ≤ k ∧
        (k : ℝ) ≤ n / Real.log n ∧ ¬ r ∣ k).card}

variable {n : ℕ} {t κ δ α : ℝ} {ρ : Nat.Partition n}

@[simp] theorem mem_goodEvent_zero :
    ρ ∈ goodEvent 0 n t κ δ α ↔
      ∀ k l : ℕ, (k : ℝ) ≤ n / 4 → (l : ℝ) ≤ n / 4 →
      ({k, l} : Multiset ℕ) ≤ ρ.parts → (k.gcd l : ℝ) < (n : ℝ) ^ (κ * α) :=
  (Iff.rfl)

@[simp] theorem mem_goodEvent_one :
    ρ ∈ goodEvent 1 n t κ δ α ↔
      ∀ r : ℕ, r ∣ n → 2 ≤ r → (r : ℝ) ≤ (n : ℝ) ^ (δ / 2) →
      ∀ j : ℕ, 1 ≤ j → j < r → ∀ u ≤ ρ.parts, (u.sum : ℝ) ≠ n * j / r :=
  (Iff.rfl)

@[simp] theorem mem_goodEvent_two :
    ρ ∈ goodEvent 2 n t κ δ α ↔
      α * t / 2 * Real.log n ≤
      ((ρ.parts.filter fun (k : ℕ) ↦ (n : ℝ) ^ (1 - α) ≤ k ∧
        (k : ℝ) ≤ n / Real.log n).card : ℝ) :=
  (Iff.rfl)

open Classical in
@[simp] theorem mem_goodEvent_three :
    ρ ∈ goodEvent 3 n t κ δ α ↔
      t / 4 * Real.log n ≤
      ((ρ.parts.filter fun (k : ℕ) ↦ (k : ℝ) ≤ Real.sqrt n / 3 ∧
        ∃ p : ℕ, p.Prime ∧ p ∣ k ∧ (n : ℝ) ^ (1 / 8 : ℝ) < p).card : ℝ) :=
  (Iff.rfl)

@[simp] theorem mem_goodEvent_four :
    ρ ∈ goodEvent 4 n t κ δ α ↔
      ∀ r : ℕ, 2 ≤ r → 4 ≤
      (ρ.parts.filter fun (k : ℕ) ↦ (n : ℝ) ^ (1 - 2 * α) ≤ k ∧
        (k : ℝ) ≤ n / Real.log n ∧ ¬ r ∣ k).card :=
  (Iff.rfl)

/-- A part in the controlled range above the gcd threshold cannot be repeated. -/
theorem count_le_one_of_mem_goodEvent_zero (h : ρ ∈ goodEvent 0 n t κ δ α) {k : ℕ}
    (hlo : (n : ℝ) ^ (κ * α) ≤ k) (hhi : (k : ℝ) ≤ n / 4) : ρ.parts.count k ≤ 1 := by
  by_contra! hcount
  have hpair := Multiset.le_count_iff_replicate_le.mp (show 2 ≤ ρ.parts.count k from hcount)
  have := mem_goodEvent_zero.mp h k k hhi hhi (by simpa [Multiset.replicate_succ] using hpair)
  exact hlo.not_gt (by simpa using this)

/-- Extract four qualifying occurrences, without assuming their values are distinct. -/
theorem exists_le_parts_of_mem_goodEvent_four (h : ρ ∈ goodEvent 4 n t κ δ α)
    {r : ℕ} (hr : 2 ≤ r) :
    ∃ u ≤ ρ.parts, u.card = 4 ∧ ∀ k ∈ u, (n : ℝ) ^ (1 - 2 * α) ≤ k ∧
      (k : ℝ) ≤ n / Real.log n ∧ ¬ r ∣ k := by
  obtain ⟨u, hu, hc⟩ := Multiset.exists_le_card_eq (mem_goodEvent_four.mp h r hr)
  obtain ⟨hle, hall⟩ := Multiset.le_filter.mp hu
  exact ⟨u, hle, hc, hall⟩

end TauCeti
