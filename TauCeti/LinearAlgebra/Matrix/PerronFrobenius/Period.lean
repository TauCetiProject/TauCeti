/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.NumberTheory.FrobeniusNumber
public import TauCeti.Data.Matrix.Mul

/-!
# Periods of nonnegative matrices

The period of an index is the gcd of the positive exponents for which the corresponding
diagonal entry of the matrix power is positive. For nonnegative matrices these are precisely
the lengths of nonempty closed paths in the quiver of positive entries. The period is zero
exactly when there is no such exponent. It is constant on mutually reachable indices, and
therefore on all indices of an irreducible matrix. This is the numerical invariant used to
decompose an irreducible matrix into cyclic classes.

The round-trip argument follows `ProbabilityTheory.Kernel.period_dvd_period_of_pos` in
`TauCeti.Probability.MarkovChain.Period`, with matrix powers in place of kernel powers.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, §2.2 (period of an irreducible matrix).
-/

public section

namespace Matrix

variable {n R : Type*} [Fintype n] [DecidableEq n]

section PartialOrder

variable [Semiring R] [PartialOrder R] {A : Matrix n n R} {i j : n} {k : ℕ}

/-- The positive return lengths at an index of a matrix. -/
def returnLengths (A : Matrix n n R) (i : n) : Set ℕ :=
  {k | 0 < k ∧ 0 < (A ^ k) i i}

/-- Membership in the set of positive return lengths. -/
@[simp]
theorem mem_returnLengths : k ∈ A.returnLengths i ↔ 0 < k ∧ 0 < (A ^ k) i i := Iff.rfl

/-- The gcd of the positive return lengths at an index. No sign condition on the matrix is
required to define it; an index with no positive return length has period zero. -/
noncomputable def period (A : Matrix n n R) (i : n) : ℕ :=
  Nat.setGcd (A.returnLengths i)

/-- The period is the gcd of the positive return lengths. -/
theorem period_def : A.period i = Nat.setGcd (A.returnLengths i) := (rfl)

/-- The period divides every positive return length. -/
theorem period_dvd_of_mem_returnLengths (hk : k ∈ A.returnLengths i) : A.period i ∣ k :=
  Nat.setGcd_dvd_of_mem hk

/-- The universal property of the period as a greatest common divisor. -/
theorem dvd_period_iff {d : ℕ} :
    d ∣ A.period i ↔ ∀ k ∈ A.returnLengths i, d ∣ k :=
  Nat.dvd_setGcd_iff

/-- An index has period zero exactly when it has no positive return length. -/
theorem period_eq_zero_iff : A.period i = 0 ↔ A.returnLengths i = ∅ := by
  rw [period_def, Nat.setGcd_eq_zero_iff, Set.eq_empty_iff_forall_notMem]
  exact ⟨fun h k hk ↦ hk.1.ne' (h hk), fun h k hk ↦ (h k hk).elim⟩

/-- An index with a positive diagonal entry has period one. -/
theorem period_eq_one_of_pos (hi : 0 < A i i) : A.period i = 1 :=
  Nat.dvd_one.mp (period_dvd_of_mem_returnLengths ⟨one_pos, by simpa using hi⟩)

/-- The zero matrix has period zero at every index. -/
@[simp]
theorem period_zero (i : n) : (0 : Matrix n n R).period i = 0 := by
  apply period_eq_zero_iff.mpr
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro k hk
  have hzero : (0 : Matrix n n R) ^ k = 0 := zero_pow (Nat.ne_of_gt hk.1)
  simpa [hzero] using hk.2

variable [IsStrictOrderedRing R]

/-- The identity matrix over a strictly ordered semiring has period one at every index. -/
@[simp]
theorem period_one (i : n) : (1 : Matrix n n R).period i = 1 :=
  period_eq_one_of_pos (by simp)

/-- Return lengths of a nonnegative matrix are closed under addition. -/
theorem add_mem_returnLengths (hA : ∀ i j, 0 ≤ A i j) {a b : ℕ}
    (ha : a ∈ A.returnLengths i) (hb : b ∈ A.returnLengths i) :
    a + b ∈ A.returnLengths i :=
  ⟨Nat.add_pos_left ha.1 b, pow_add_apply_pos hA ha.2 hb.2⟩

/-- Mutual reachability makes the period of the first index divide that of the second. -/
theorem period_dvd_period_of_pos (hA : ∀ i j, 0 ≤ A i j) {a b : ℕ}
    (hij : 0 < (A ^ a) i j) (hji : 0 < (A ^ b) j i) : A.period i ∣ A.period j := by
  -- Compare a round trip with the same trip containing an additional return at `j`.
  have hab : A.period i ∣ a + b := by
    rcases Nat.eq_zero_or_pos (a + b) with h | h
    · simp [h]
    · exact period_dvd_of_mem_returnLengths ⟨h, pow_add_apply_pos hA hij hji⟩
  refine dvd_period_iff.mpr fun k hk ↦ ?_
  have hlong : a + k + b ∈ A.returnLengths i :=
    ⟨by have := hk.1; omega, pow_add_apply_pos hA (pow_add_apply_pos hA hij hk.2) hji⟩
  have hdvd := period_dvd_of_mem_returnLengths hlong
  have heq : a + k + b = k + (a + b) := by omega
  rw [heq] at hdvd
  exact (Nat.dvd_add_left hab).mp hdvd

/-- The period is constant on mutually reachable indices of a nonnegative matrix. -/
theorem period_eq_period_of_pos (hA : ∀ i j, 0 ≤ A i j) {a b : ℕ}
    (hij : 0 < (A ^ a) i j) (hji : 0 < (A ^ b) j i) : A.period i = A.period j :=
  Nat.dvd_antisymm (period_dvd_period_of_pos hA hij hji)
    (period_dvd_period_of_pos hA hji hij)

end PartialOrder

section LinearOrder

variable [Ring R] [LinearOrder R] [IsStrictOrderedRing R]
    {A : Matrix n n R}

/-- For a nonnegative matrix, the positive return lengths are the lengths of nonempty closed
paths in its quiver of positive entries. -/
theorem returnLengths_eq_path_lengths (hA : ∀ i j, 0 ≤ A i j) (i : n) :
    letI := A.toQuiver
    A.returnLengths i = {k | 0 < k ∧
      Nonempty {p : Quiver.Path i i // p.length = k}} := by
  let := A.toQuiver
  ext k
  rw [mem_returnLengths, Set.mem_ofPred_eq, pow_apply_pos_iff_nonempty_path hA]

/-- All indices of an irreducible matrix have the same period. -/
theorem period_eq_period_of_isIrreducible (hA : A.IsIrreducible) (i j : n) :
    A.period i = A.period j := by
  obtain ⟨a, -, ha⟩ := (isIrreducible_iff_exists_pow_pos hA.nonneg).mp hA i j
  obtain ⟨b, -, hb⟩ := (isIrreducible_iff_exists_pow_pos hA.nonneg).mp hA j i
  exact period_eq_period_of_pos hA.nonneg ha hb

/-- The period of every index of an irreducible matrix is positive. -/
theorem IsIrreducible.period_pos (hA : A.IsIrreducible) (i : n) : 0 < A.period i := by
  obtain ⟨k, hk, hki⟩ := (isIrreducible_iff_exists_pow_pos hA.nonneg).mp hA i i
  exact Nat.pos_of_ne_zero fun h ↦
    Set.eq_empty_iff_forall_notMem.mp (period_eq_zero_iff.mp h) k ⟨hk, hki⟩

end LinearOrder

end Matrix
