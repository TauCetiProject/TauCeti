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
term `f 0` from the sequence `f 1, f 2, …` of the other terms, `Finsupp.natTail f`. This is the
analogue for `ℕ` of `Finsupp.tail`, which treats families indexed by `Fin (n + 1)`.

## Main definitions

* `Finsupp.natTail f`: the finitely supported sequence `f 1, f 2, f 3, …`.

## Main results

* `Finsupp.exists_forall_le_eq_zero`: a finitely supported sequence vanishes from some index on.
* `Finsupp.exists_natTail_eq`: the first term and the other terms can be prescribed.
-/

public section

namespace Finsupp

variable {M : Type*}

/-- A finitely supported sequence vanishes after the largest index in its support. -/
theorem eq_zero_of_support_sup_le [Zero M] {f : ℕ →₀ M} {i : ℕ}
    (hi : f.support.sup (· + 1) ≤ i) : f i = 0 := by
  by_contra h
  have := (Finset.le_sup (f := (· + 1)) (mem_support_iff.2 h)).trans hi
  omega

/-- A finitely supported sequence vanishes from some index on. -/
theorem exists_forall_le_eq_zero [Zero M] (f : ℕ →₀ M) : ∃ n, ∀ i, n ≤ i → f i = 0 :=
  ⟨_, fun _ ↦ eq_zero_of_support_sup_le⟩

/-- The terms `f 1, f 2, f 3, …` of a finitely supported sequence `f`. -/
noncomputable def natTail [Zero M] (f : ℕ →₀ M) : ℕ →₀ M :=
  f.comapDomain (· + 1) (add_left_injective 1).injOn

@[simp]
theorem natTail_apply [Zero M] (f : ℕ →₀ M) (n : ℕ) : f.natTail n = f (n + 1) := by
  simp [natTail]

/-- The first term and the other terms of a finitely supported sequence can be prescribed. -/
theorem exists_natTail_eq [AddCommMonoid M] (m : M) (g : ℕ →₀ M) :
    ∃ f : ℕ →₀ M, f 0 = m ∧ f.natTail = g := by
  have h : Function.Injective (· + 1 : ℕ → ℕ) := add_left_injective 1
  refine ⟨single 0 m + g.mapDomain (· + 1), ?_, ?_⟩
  · simp [mapDomain_of_notMem_range]
  · ext n
    simpa using DFunLike.congr_fun (comapDomain_mapDomain (· + 1) h g) n

end Finsupp
