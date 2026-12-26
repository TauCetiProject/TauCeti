/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import TauCeti.RingTheory.Polynomial.Monic.PartitionFamily
import TauCeti.Combinatorics.Enumerative.Partition.Small

/-!
# Examples: families of partitions indexed by monic irreducible polynomials

Over a field with `q` elements, the families of total size `1` and `2` counted by
`TauCeti.Polynomial.natCard_monicIrreducible_partitionFamily` number `q` and `q² + q`. Over `𝔽₂`
there are six of size `2`. With `X` and `X + 1` the monic irreducible polynomials of degree `1`,
and `X² + X + 1` the one of degree `2`, they are the partitions `(2)` and `(1, 1)` at `X`, the same
two at `X + 1`, the partition `(1)` at both `X` and `X + 1`, and the partition `(1)` at
`X² + X + 1`.
-/

public section

namespace TauCeti.Polynomial

private theorem univ_partition_two : (Finset.univ : Finset (Nat.Partition 2)) =
    {Nat.Partition.indiscrete 2, ⟨{1, 1}, by simp, by simp⟩} := by
  symm
  rw [Finset.eq_univ_iff_forall]
  intro μ
  simp only [Finset.mem_insert, Finset.mem_singleton, Nat.Partition.ext_iff,
    Nat.Partition.indiscrete_parts two_ne_zero]
  rw [← Multiset.sort_eq μ.parts (· ≥ ·)]
  rcases μ.sort_parts_two with h | h <;> simp [h, ← Multiset.cons_coe]

variable (F : Type*) [Field F] [Finite F]

example : Nat.card {Φ : MonicIrreducible F → Σ m, Nat.Partition m //
    {f | (Φ f).1 ≠ 0}.Finite ∧ ∑ᶠ f, (Φ f).1 * f.val.natDegree = 1} = Nat.card F := by
  simp [natCard_monicIrreducible_partitionFamily]

/-- Over a field with `q` elements there are `q² + q` families of total size `2`. -/
theorem natCard_monicIrreducible_partitionFamily_two :
    Nat.card {Φ : MonicIrreducible F → Σ m, Nat.Partition m //
      {f | (Φ f).1 ≠ 0}.Finite ∧ ∑ᶠ f, (Φ f).1 * f.val.natDegree = 2} =
        Nat.card F ^ 2 + Nat.card F := by
  rw [natCard_monicIrreducible_partitionFamily, univ_partition_two,
    Finset.sum_pair (by simp [Nat.Partition.ext_iff]), add_comm]
  simp

example : Nat.card {Φ : MonicIrreducible (ZMod 2) → Σ m, Nat.Partition m //
    {f | (Φ f).1 ≠ 0}.Finite ∧ ∑ᶠ f, (Φ f).1 * f.val.natDegree = 2} = 6 := by
  norm_num [natCard_monicIrreducible_partitionFamily_two]

end TauCeti.Polynomial
