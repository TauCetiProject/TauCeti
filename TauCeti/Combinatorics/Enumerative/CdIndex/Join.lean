/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.CdIndex.AbIndex
public import TauCeti.Combinatorics.Enumerative.CdIndex.Basic
public import TauCeti.Order.PosetJoin.Basic
import TauCeti.Algebra.BigOperators.Finset.Powerset
import TauCeti.Order.PosetJoin.FlagVector

/-!
# The ab-index and the cd-index of a join of graded posets

Let `P` be a graded poset with a greatest element, of rank `p`, and `Q` a bounded graded poset of
rank `q ≥ 1`. Their join `P * Q` (`TauCeti.PosetJoin`) is `P \ {⊤}` followed by `Q \ {⊥}`, of rank
`p - 1 + q`. Its flag h-vector is the product of those of `P` and `Q`
(`TauCeti.PosetJoin.flagH_union_image_add`), and the words of the rank sets concatenate
(`TauCeti.abWord_union_image_add`), so the ab-index is multiplicative: `Ψ_{P * Q} = Ψ_P Ψ_Q`.

Since the substitution `c ↦ a + b`, `d ↦ ab + ba` is an algebra map, the cd-index of a join of two
Eulerian posets is the product of their cd-indices. The cd-indices of joins of the boolean algebra
of rank `2` (cd-index `c`) and of polygons (cd-index `c² + (m - 2) d`) therefore span all
cd-polynomials of a given positive degree, which is what gives the flag h-vectors of Eulerian
posets of rank `n ≥ 1` a span of dimension `Nat.fib n`.

## Main results

* `TauCeti.PosetJoin.abIndex_eq_mul`: `Ψ_{P * Q} = Ψ_P Ψ_Q`.
* `TauCeti.PosetJoin.cdIndex_eq_mul`: `Φ_{P * Q} = Φ_P Φ_Q` for Eulerian posets `P` and `Q`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §3.17, (3.86) and the proof
  of Theorem 3.17.2.
-/

public section

namespace TauCeti

namespace PosetJoin

open Finset

variable {P Q : Type*} [PartialOrder P] [PartialOrder Q] [OrderTop P] [BoundedOrder Q]
  [Nontrivial Q] [GradeOrder ℕ P] [GradeMinOrder ℕ Q]

/-- **The ab-index of a join** is the product of the ab-indices: `Ψ_{P * Q} = Ψ_P Ψ_Q`. -/
theorem abIndex_eq_mul (R : Type*) [CommRing R] :
    abIndex (PosetJoin P Q) R = abIndex P R * abIndex Q R := by
  set p := grade ℕ (⊤ : P)
  set q := grade ℕ (⊤ : Q)
  have hq : 0 < q := by
    simpa [q] using (grade_strictMono (bot_lt_top : (⊥ : Q) < ⊤) : grade ℕ (⊥ : Q) < q)
  -- The interior ranks of the join are those of `P` followed by those of `Q`, shifted by `p - 1`.
  have hIoo : Ioo 0 (p - 1 + q) = Ioo 0 p ∪ (Ioo 0 q).image (· + (p - 1)) := by
    ext i
    simp only [mem_Ioo, mem_union, mem_image]
    refine ⟨fun h => ?_, by rintro (h | ⟨j, hj, rfl⟩) <;> omega⟩
    by_cases hi : i < p
    · exact Or.inl ⟨h.1, hi⟩
    · exact Or.inr ⟨i - (p - 1), by omega, by omega⟩
  have hdisj : Disjoint (Ioo 0 p) ((Ioo 0 q).image (· + (p - 1))) := by
    refine disjoint_left.2 fun i hi hi' => ?_
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hi'
    have := mem_Ioo.1 hi
    have := mem_Ioo.1 hj
    omega
  rw [abIndex_def, abIndex_def, abIndex_def, top_eq_inr, grade_inr, hIoo,
    sum_powerset_union hdisj, sum_mul_sum, powerset_image]
  refine sum_congr rfl fun S₁ hS₁ => ?_
  rw [sum_image (image_injective (add_left_injective (p - 1))).injOn]
  refine sum_congr rfl fun S₂ hS₂ => ?_
  have h₁ : ∀ i ∈ S₁, i < p := fun i hi => (mem_Ioo.1 (mem_powerset.1 hS₁ hi)).2
  have h₂ : 0 ∉ S₂ := fun h => by simpa using (mem_Ioo.1 (mem_powerset.1 hS₂ h)).1
  rw [flagH_union_image_add h₁ h₂, abWord_union_image_add _ _ hq h₁ h₂, smul_mul_smul_comm]

/-- **The cd-index of a join** of two Eulerian posets, the second with more than one element, is the
product of the cd-indices: `Φ_{P * Q} = Φ_P Φ_Q`. -/
theorem cdIndex_eq_mul {P Q : Type*} [PartialOrder P] [PartialOrder Q] [LocallyFiniteOrder P]
    [LocallyFiniteOrder Q] [DecidableEq P] [DecidableEq Q] [BoundedOrder P] [BoundedOrder Q]
    [Nontrivial Q] [GradeMinOrder ℕ P] [GradeMinOrder ℕ Q] (hP : IsEulerian P)
    (hQ : IsEulerian Q) (R : Type*) [CommRing R] :
    cdIndex (PosetJoin P Q) R = cdIndex P R * cdIndex Q R :=
  cdIndex_eq_of_cdSubst_eq <| by
    rw [map_mul, hP.cdSubst_cdIndex, hQ.cdSubst_cdIndex, abIndex_eq_mul]

end PosetJoin

end TauCeti
