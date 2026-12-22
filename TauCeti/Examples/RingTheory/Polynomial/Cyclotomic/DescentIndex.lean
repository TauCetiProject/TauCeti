/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.Quasicategory.Nerve
public import Mathlib.Tactic.Simproc.Factors
public import TauCeti.RingTheory.Polynomial.Cyclotomic.DescentIndex

/-!
# Checks for the prime-chain index of cyclotomic descent

The index at levels `1`, `4`, `6` and `12` is computed: it has one, four, eight and eleven
vertices. Chains are maximal: `{1, 4}` is not a vertex at level `4`, as the chain through `1` also
contains `2`, and at level `12` the chains have different lengths `{3, 6, 12}` and `{2, 6}`. The
order is inclusion rather than divisibility: the vertices `{1}` and `{2}` at level `2` are
incomparable. A vertex at level `12` containing the consecutive pair `3`, `6` is the chain
`{3, 6, 12}`. The total definition of `primeChain` is also evaluated at degenerate arguments, and
the nerve of the index is a quasicategory.
-/

public section

open TauCeti.CyclotomicIndex

namespace TauCeti.Examples.CyclotomicDescentIndex

-- Chains, including the values of the total definition at degenerate arguments.
example : primeChain 4 1 2 = {1, 2, 4} ∧ primeChain 1 3 2 = {3} ∧ primeChain 0 1 2 = {1} ∧
    primeChain 4 0 2 = {0} ∧ primeChain 4 3 0 = {3} := by
  simp only [primeChain_def, ← Nat.primeFactorsList_count_eq, Nat.primeFactorsList_ofNat]
  decide

-- At level `12` the chains through `3` for `p = 2` and through `2` for `p = 3` have different
-- lengths; extending both to the same length would produce the nondivisor `18`.
example : primeChain 12 3 2 = {3, 6, 12} ∧ primeChain 12 2 3 = {2, 6} := by
  simp only [primeChain_def, ← Nat.primeFactorsList_count_eq, Nat.primeFactorsList_ofNat]
  decide

example : vertices 0 = ∅ := vertices_zero

example : vertices 1 = {{1}} := by
  simp only [vertices_def, primeChain_def, Nat.primeFactors, ← Nat.primeFactorsList_count_eq,
    Nat.primeFactorsList_ofNat]
  decide

example : vertices 4 = {{1}, {2}, {4}, {1, 2, 4}} := by
  simp only [vertices_def, primeChain_def, Nat.primeFactors, ← Nat.primeFactorsList_count_eq,
    Nat.primeFactorsList_ofNat]
  decide

-- The two-element subset `{1, 4}` of the divisors of `4` is not a vertex: the chain through `1`
-- also contains `2`.
example : ({1, 4} : Finset ℕ) ∉ vertices 4 := by
  simp only [vertices_def, primeChain_def, Nat.primeFactors, ← Nat.primeFactorsList_count_eq,
    Nat.primeFactorsList_ofNat]
  decide

-- The four singleton divisors and the four two-element chains of level `6`.
example : vertices 6 = {{1}, {2}, {3}, {6}, {1, 2}, {3, 6}, {1, 3}, {2, 6}} := by
  simp only [vertices_def, primeChain_def, Nat.primeFactors, ← Nat.primeFactorsList_count_eq,
    Nat.primeFactorsList_ofNat]
  decide

example : (vertices 12).card = 11 := by
  simp only [vertices_def, primeChain_def, Nat.primeFactors, ← Nat.primeFactorsList_count_eq,
    Nat.primeFactorsList_ofNat]
  decide

-- The order is inclusion, not divisibility of singleton members: although `1 ∣ 2`, the vertices
-- `{1}` and `{2}` at level `2` are incomparable.
example (h₁ : {1} ∈ vertices 2) (h₂ : {2} ∈ vertices 2) :
    ¬(⟨{1}, h₁⟩ : vertices 2) ≤ ⟨{2}, h₂⟩ ∧ ¬(⟨{2}, h₂⟩ : vertices 2) ≤ ⟨{1}, h₁⟩ := by
  simp

-- The consecutive pair `3`, `6` lies only in the chain `{3, 6, 12}` of level `12`.
example (S : Finset ℕ) (hS : S ∈ vertices 12) (h₃ : 3 ∈ S) (h₆ : 6 ∈ S) : S = {3, 6, 12} := by
  rw [eq_primeChain_of_mem_of_mul_mem (p := 2) hS Nat.prime_two h₃ h₆]
  simp only [primeChain_def, ← Nat.primeFactorsList_count_eq, Nat.primeFactorsList_ofNat]
  decide

-- The nerve of the index is a quasicategory.
example (m : ℕ) : (CategoryTheory.nerve (vertices m)).Quasicategory := inferInstance

end TauCeti.Examples.CyclotomicDescentIndex
