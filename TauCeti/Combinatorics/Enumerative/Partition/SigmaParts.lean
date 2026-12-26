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
import TauCeti.Combinatorics.Enumerative.Partition.Basic

/-!
# The parts of a family of partitions

Let `Φ` assign a partition, of any number, to each element `a` of a type `α`. The type
`Σ a, (Φ a).2.parts` lists all parts of all these partitions, with multiplicity. It is finite
exactly when only finitely many of the partitions are nonempty (`TauCeti.finite_sigma_parts_iff`),
and then a sum of the parts, those of `Φ a` having weight `w a`, is the sum of the sizes
`|Φ a|` with these weights (`TauCeti.sum_sigma_parts_mul`).

Such families index the similarity classes of matrices, `α` being the set of monic irreducible
polynomials and the parts of `Φ f` the exponents of the elementary divisors that are powers of `f`.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Cambridge University Press, 2012,
  §1.10, pp. 90–91.
* `TauCeti.sum_sigma_parts_mul` generalizes a step in the proof of `exists_orbitType_eq` in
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
theorem sum_sigma_parts_mul [Fintype (Σ a, (Φ a).2.parts)] (w : α → ℕ) :
    ∑ x : Σ a, (Φ a).2.parts, (x.2 : ℕ) * w x.1 = ∑ᶠ a, (Φ a).1 * w a := by
  classical
  have hΦ : {a | (Φ a).1 ≠ 0}.Finite := finite_sigma_parts_iff.1 inferInstance
  rw [finsum_eq_sum_of_support_subset (s := hΦ.toFinset) _ fun a ha ↦ by
    simpa using left_ne_zero_of_mul ha]
  -- The parts of `Φ a`, multiplied by `w a`, add up to `|Φ a| * w a`.
  have h (a : α) : ∑ m : (Φ a).2.parts, (m : ℕ) * w a = (Φ a).1 * w a := by
    rw [← Finset.sum_mul, ← Multiset.sum_eq_sum_coe, (Φ a).2.parts_sum]
  -- A partition with a part is a partition of a nonzero number.
  have hs : (Finset.univ : Finset (Σ a, (Φ a).2.parts)) =
      hΦ.toFinset.sigma fun _ ↦ Finset.univ := by
    ext x
    have hx : (Φ x.1).1 ≠ 0 := (((Φ x.1).2.parts_pos Multiset.coe_mem).trans_le
      ((Φ x.1).2.le_of_mem_parts (Multiset.coe_mem (x := x.2)))).ne'
    simp [hx]
  calc ∑ x : Σ a, (Φ a).2.parts, (x.2 : ℕ) * w x.1
      = ∑ a ∈ hΦ.toFinset, ∑ m : (Φ a).2.parts, (m : ℕ) * w a := by rw [hs, Finset.sum_sigma]
    _ = ∑ a ∈ hΦ.toFinset, (Φ a).1 * w a := Finset.sum_congr rfl fun a _ ↦ h a

end TauCeti
