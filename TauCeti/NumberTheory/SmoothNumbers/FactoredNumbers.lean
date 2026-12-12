/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.SmoothNumbers

/-!
# Powers and coprimality of factored numbers

Mathlib's `Nat.factoredNumbers S` is the set of positive integers all of whose prime factors lie
in the finite set `S`. It is closed under powers. For `S = Q.primeFactors` its elements are
coprime to every number coprime to `Q`, because a common prime factor would divide both `Q` and a
number coprime to `Q`.

## Main results

* `Nat.pow_mem_factoredNumbers`: powers of `S`-factored numbers are `S`-factored.
* `Nat.coprime_of_mem_factoredNumbers`: an element of `Nat.factoredNumbers Q.primeFactors` is
  coprime to every number coprime to `Q`.

## References

* A. Hildebrand, G. Tenenbaum, *Integers without large prime factors*, J. Théor. Nombres
  Bordeaux 5 (1993), 411–484.
-/

public section

namespace Nat

/-- Powers of `S`-factored numbers are `S`-factored. -/
theorem pow_mem_factoredNumbers {S : Finset ℕ} {n : ℕ} (hn : n ∈ factoredNumbers S) (j : ℕ) :
    n ^ j ∈ factoredNumbers S := by
  induction j with
  | zero => simp [mem_factoredNumbers]
  | succ j ih => exact pow_succ n j ▸ mul_mem_factoredNumbers ih hn

/-- An element of `Nat.factoredNumbers Q.primeFactors`, a nonzero number whose prime factors are
prime factors of `Q`, is coprime to every number coprime to `Q`: a common prime factor would divide
both `Q` and a number coprime to it. -/
theorem coprime_of_mem_factoredNumbers {Q m r : ℕ} (hm : m ∈ factoredNumbers Q.primeFactors)
    (hr : r.Coprime Q) : m.Coprime r := by
  rw [mem_factoredNumbers_iff_primeFactors_subset] at hm
  refine Nat.coprime_of_dvd fun p hp hpm hpr ↦ hp.one_lt.ne' ?_
  exact (Nat.Coprime.coprime_dvd_left hpr hr).eq_one_of_dvd
    (dvd_of_mem_primeFactors (hm.2 (mem_primeFactors.mpr ⟨hp, hpm, hm.1⟩)))

end Nat
