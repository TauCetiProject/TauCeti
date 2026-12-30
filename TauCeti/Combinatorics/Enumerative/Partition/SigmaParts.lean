/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Multiset.Fintype
import Mathlib.Basic.Finite.Sigma
import Mathlib.Data.Set.Finite.Range
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.Combinatorics.Enumerative.Partition.Basic

/-!
# The parts of a family of partitions

Let `Φ` assign a partition, of any number, to each element `a` of a type `α`. The type
`Σ a, (Φ a).2.parts` lists all parts of all these partitions, with multiplicity. It is finite
exactly when only finitely many of the partitions are nonempty (`TauCeti.finite_sigma_parts_iff`),
and then a sum of the parts, those of `Φ a` having weight `w a`, is the sum of the sizes
`|Φ a|` with these weights (`TauCeti.sum_sigma_mul_parts`).

Such families index the similarity classes of matrices, `α` being the set of monic irreducible
polynomials and the parts of `Φ f` the exponents of the elementary divisors that are powers of `f`.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Cambridge University Press, 2012,
  §1.10, pp. 90–91.
* `TauCeti.sum_sigma_mul_parts` generalizes a step in the proof of `exists_orbitType_eq` in
  `EnumerativeCombinatorics/FiniteFieldMatrix/OrbitType.lean` (C. Defant) of
  [AxiomMath/EnumerativeCombinatorics](https://github.com/AxiomMath/EnumerativeCombinatorics),
  commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, Apache-2.0.
-/

public section

namespace TauCeti

variable {α : Type*} {Φ : α → Σ m : ℕ, m.Partition}

/-- A family of partitions has finitely many parts altogether exactly when all but finitely many of
its members are partitions of `0`. -/
theorem finite_sigma_parts_iff :
    Finite (Σ a, (Φ a).2.parts) ↔ {a | (Φ a).1 ≠ 0}.Finite := by
  have hne (a : α) : (Φ a).1 ≠ 0 ↔ Nonempty (Φ a).2.parts := by
    rw [← Fintype.card_pos_iff, Multiset.card_coe, Multiset.card_pos, Ne, Ne,
      (Φ a).2.parts_eq_zero_iff]
  constructor
  · intro h
    exact (Set.finite_range (Sigma.fst : (Σ a, (Φ a).2.parts) → α)).subset fun a ha ↦
      (hne a).1 ha |>.elim fun m ↦ ⟨⟨a, m⟩, rfl⟩
  · intro h
    have : Finite {a | (Φ a).1 ≠ 0} := h
    exact Finite.of_surjective
      (fun x : Σ a : {a | (Φ a).1 ≠ 0}, (Φ a.val).2.parts ↦ (⟨x.1, x.2⟩ : Σ a, (Φ a).2.parts))
      fun ⟨a, m⟩ ↦ ⟨⟨⟨a, (hne a).2 ⟨m⟩⟩, m⟩, rfl⟩

/-- For a family of partitions `Φ` with finitely many parts altogether, the sum of all parts, each
part of `Φ a` multiplied by the weight `w a`, is the sum of the sizes of the partitions `Φ a`
multiplied by the weights. -/
theorem sum_sigma_mul_parts [Fintype (Σ a, (Φ a).2.parts)] (w : α → ℕ) :
    ∑ x : Σ a, (Φ a).2.parts, w x.1 * (x.2 : ℕ) = ∑ᶠ a, w a * (Φ a).1 := by
  rw [← finsum_eq_sum_of_fintype, finsum_sigma _ (Set.toFinite _)]
  refine finsum_congr fun a ↦ ?_
  have h : ∑ m : (Φ a).2.parts, w a * (m : ℕ) = w a * (Φ a).1 := by
    rw [← Finset.mul_sum, ← Multiset.sum_eq_sum_coe, (Φ a).2.parts_sum]
  exact (finsum_eq_sum_of_fintype _).trans h

end TauCeti
