/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finsupp.Basic

/-!
# Finitely supported sequences

A finitely supported sequence `f : ℕ →₀ M` vanishes from some index on. We also separate its first
term `f 0` from the sequence `f 1, f 2, …` of the other terms, `Finsupp.natTail f`, and put a first
term and a sequence together, `Finsupp.natCons m g`. These are the analogues for `ℕ` of
`Finsupp.tail` and `Finsupp.cons`, which treat families indexed by `Fin (n + 1)`.

## Main definitions

* `Finsupp.natTail f`: the finitely supported sequence `f 1, f 2, f 3, …`.
* `Finsupp.natCons m g`: the finitely supported sequence `m, g 0, g 1, g 2, …`.

## Main results

* `Finsupp.exists_forall_le_eq_zero`: a finitely supported sequence vanishes from some index on.
* `Finsupp.natTail_natCons`, `Finsupp.natCons_natTail`: the two constructions are inverse to each
  other.
-/

public section

namespace Finsupp

variable {M : Type*}

/-- A finitely supported sequence vanishes from some index on. -/
theorem exists_forall_le_eq_zero [Zero M] (f : ℕ →₀ M) : ∃ n, ∀ i, n ≤ i → f i = 0 := by
  obtain ⟨n, hn⟩ := f.support.exists_nat_subset_range
  exact ⟨n, fun i hi ↦ notMem_support_iff.1 fun h ↦ (Finset.mem_range.1 (hn h)).not_ge hi⟩

section Zero

variable [Zero M]

/-- The terms `f 1, f 2, f 3, …` of a finitely supported sequence `f`. -/
noncomputable def natTail (f : ℕ →₀ M) : ℕ →₀ M :=
  f.comapDomain (· + 1) (add_left_injective 1).injOn

@[simp]
theorem natTail_apply (f : ℕ →₀ M) (n : ℕ) : f.natTail n = f (n + 1) := by
  simp [natTail]

@[simp]
theorem natTail_zero : natTail (0 : ℕ →₀ M) = 0 := by
  ext
  simp

@[simp]
theorem natTail_single_zero (m : M) : natTail (single 0 m) = 0 := by
  ext
  simp

@[simp]
theorem natTail_single_succ (n : ℕ) (m : M) : natTail (single (n + 1) m) = single n m := by
  ext
  simp [single_apply]

/-- The finitely supported sequence `m, g 0, g 1, g 2, …` with first term `m` and other terms those
of `g`. -/
noncomputable def natCons (m : M) (g : ℕ →₀ M) : ℕ →₀ M :=
  (g.embDomain ⟨(· + 1), add_left_injective 1⟩).update 0 m

@[simp]
theorem natCons_zero (m : M) (g : ℕ →₀ M) : natCons m g 0 = m := by
  simp [natCons]

@[simp]
theorem natCons_succ (m : M) (g : ℕ →₀ M) (n : ℕ) : natCons m g (n + 1) = g n := by
  simpa [natCons] using embDomain_apply_self ⟨(· + 1), add_left_injective 1⟩ g n

@[simp]
theorem natTail_natCons (m : M) (g : ℕ →₀ M) : (natCons m g).natTail = g := by
  ext
  simp

/-- A finitely supported sequence consists of its first term and the other terms. -/
@[simp]
theorem natCons_natTail (f : ℕ →₀ M) : natCons (f 0) f.natTail = f := by
  ext n
  cases n <;> simp

@[simp]
theorem natCons_zero_zero : natCons (0 : M) 0 = 0 := by
  simpa using natCons_natTail (0 : ℕ →₀ M)

end Zero

@[simp]
theorem natTail_add [AddZeroClass M] (f g : ℕ →₀ M) :
    (f + g).natTail = f.natTail + g.natTail := by
  ext
  simp

/-- Putting a first term in front of a sequence, as a sum. -/
theorem natCons_eq_single_add_mapDomain [AddCommMonoid M] (m : M) (g : ℕ →₀ M) :
    natCons m g = single 0 m + g.mapDomain (· + 1) := by
  ext n
  cases n with
  | zero => simp [mapDomain_of_notMem_range]
  | succ n => simp [mapDomain_apply_of_injective (add_left_injective 1)]

end Finsupp
