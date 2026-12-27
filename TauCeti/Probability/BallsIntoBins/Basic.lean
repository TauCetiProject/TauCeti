/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Load vectors of balls in bins

A load vector `L : Fin n → ℕ` records the number of balls in each of `n` bins.

## Main definitions

* `TauCeti.Probability.maxLoad L`: the largest load of `L` (`0` for `n = 0`), with its
  characterisations `TauCeti.Probability.maxLoad_le_iff` and `TauCeti.Probability.lt_maxLoad_iff`.
-/

public section

open Finset

namespace TauCeti.Probability

variable {n : ℕ}

/-- The largest load of a load vector `L : Fin n → ℕ`, and `0` when there are no bins. -/
def maxLoad (L : Fin n → ℕ) : ℕ :=
  univ.sup L

/-- The largest load is the supremum of the loads. -/
theorem maxLoad_def (L : Fin n → ℕ) : maxLoad L = univ.sup L := (rfl)

/-- Every load is at most the largest load. -/
theorem le_maxLoad (L : Fin n → ℕ) (i : Fin n) : L i ≤ maxLoad L :=
  le_sup (mem_univ i)

/-- The largest load is at most `k` exactly when every load is at most `k`. -/
@[simp] theorem maxLoad_le_iff {L : Fin n → ℕ} {k : ℕ} : maxLoad L ≤ k ↔ ∀ i, L i ≤ k := by
  simp [maxLoad]

/-- The largest load exceeds `k` exactly when some load exceeds `k`. -/
@[simp] theorem lt_maxLoad_iff {L : Fin n → ℕ} {k : ℕ} : k < maxLoad L ↔ ∃ i, k < L i := by
  simp [maxLoad]

/-- With at least one bin, the largest load reaches a threshold exactly when some bin does. -/
@[simp] theorem le_maxLoad_iff [NeZero n] {L : Fin n → ℕ} {k : ℕ} :
    k ≤ maxLoad L ↔ ∃ i, k ≤ L i := by
  cases k <;> simp [Nat.succ_le_iff]

/-- With no balls, the largest load is `0`. -/
@[simp] theorem maxLoad_zero : maxLoad (0 : Fin n → ℕ) = 0 :=
  Nat.le_zero.1 (maxLoad_le_iff.2 fun _ ↦ le_rfl)

end TauCeti.Probability
