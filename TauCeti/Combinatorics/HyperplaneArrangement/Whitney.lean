/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.HyperplaneArrangement.Basic
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra
import TauCeti.Data.Finset.Basic

/-!
# Whitney's formula for the characteristic polynomial of an arrangement

For a hyperplane arrangement `A` and an element `X` of its intersection poset, the sets `B` of
indices whose flat contains `X` are exactly the subsets of the set of indices of the hyperplanes
containing `X`, and this set is empty only for the whole space. So the alternating sums
`∑ (-1)^|B|` over the `B` with `∩B = X` satisfy the recursion that defines the Möbius function
`μ(V, ·)` of the intersection poset, and they are its values
(`TauCeti.Arrangement.mu_space_eq_sum`). Summing over the intersection poset gives Whitney's
formula (`TauCeti.Arrangement.charPoly_eq_sum`)

`χ_A(q) = ∑_B (-1)^|B| q^(dim ∩B)`,

the sum over the sets `B` of indices whose hyperplanes have a common point. Repeated hyperplanes
need no separate treatment. In particular the empty arrangement in `d → K` has `χ = q^|d|`
(`TauCeti.Arrangement.charPoly_of_isEmpty`).

## References

* R. P. Stanley, *An introduction to hyperplane arrangements*, in *Geometric combinatorics*,
  IAS/Park City Math. Ser. 13, Amer. Math. Soc., 2007, Theorem 2.4.
* F. Ardila, *Algebraic and geometric methods in enumerative combinatorics*, in *Handbook of
  enumerative combinatorics*, CRC Press, 2015, Theorem 6.3.1.
-/

public section

open Finset OrderDual Polynomial

namespace TauCeti.Arrangement

section Semiring

variable {K ι d : Type*} [Semiring K] [Fintype ι] [Fintype d] (A : Arrangement K ι d)

omit [Fintype ι] in
/-- Summing over the fibres of `B ↦ ∩B` above a finite set `t` of the intersection poset that
contains the flat of every `B ∈ s`. -/
private lemma sum_sum_flat_eq_sum {M : Type*} [AddCommMonoid M] [DecidableEq (Set (d → K))ᵒᵈ]
    {s : Finset (Finset ι)} {t : Finset A.IntersectionPoset}
    (ht : ∀ B ∈ s, ∃ X ∈ t, X.val = toDual (A.flat B)) (f : Finset ι → M) :
    ∑ X ∈ t, ∑ B ∈ s with toDual (A.flat B) = X.val, f B = ∑ B ∈ s, f B := by
  rw [← sum_fiberwise_of_maps_to (t := t.map (Function.Embedding.subtype _))
    (g := fun B ↦ toDual (A.flat B)) fun B hB ↦ ?_, sum_map]
  · -- `Function.Embedding.subtype _ X` is `X.val` by definition, also inside the decidability
    -- instance of the filter, which `simp only [Function.Embedding.coe_subtype]` cannot rewrite.
    rfl
  · obtain ⟨X, hX, hXB⟩ := ht B hB
    exact mem_map.2 ⟨X, hX, hXB⟩

open Classical in
/-- The set of indices of the hyperplanes containing `X` is empty only for the whole space. -/
private lemma filter_subset_hyperplane_eq_empty_iff (X : A.IntersectionPoset) :
    ({i | ofDual X.val ⊆ A.hyperplane i} : Finset ι) = ∅ ↔ IntersectionPoset.space A = X := by
  rw [filter_eq_empty_iff]
  constructor
  · intro h
    obtain ⟨B, hB⟩ := IntersectionPoset.exists_flat_eq X
    have hB' : B = ∅ := eq_empty_of_forall_notMem fun i hi ↦
      h (mem_univ i) (hB ▸ subset_flat_iff.1 le_rfl i hi)
    subst hB'
    ext1
    rw [← hB, IntersectionPoset.val_space, flat_empty, ofDual_toDual]
  · rintro rfl i - h
    exact A.hyperplane_ne_univ i (Set.univ_subset_iff.1 (by simpa using h))

open Classical in
/-- The sets `B` of indices whose flat contains `X` are the subsets of the set of indices of the
hyperplanes containing `X`. -/
private lemma filter_subset_flat_eq_powerset (X : A.IntersectionPoset) :
    ({B | ofDual X.val ⊆ A.flat B} : Finset (Finset ι)) =
      ({i | ofDual X.val ⊆ A.hyperplane i} : Finset ι).powerset := by
  ext B
  simp [subset_flat_iff, Finset.subset_iff]

open Classical in
/-- The sum of the alternating sums over the fibres of `B ↦ ∩B` above the interval `[V, X]` is the
alternating sum over the `B` whose flat contains `X`. -/
private lemma sum_Icc_sum_eq {R : Type*} [Ring R] (X : A.IntersectionPoset) :
    ∑ Y ∈ Icc (IntersectionPoset.space A) X,
        ∑ B ∈ (univ : Finset (Finset ι)) with toDual (A.flat B) = Y.val, (-1 : R) ^ #B =
      ∑ B ∈ (univ : Finset (Finset ι)) with ofDual X.val ⊆ A.flat B, (-1 : R) ^ #B := by
  rw [← sum_sum_flat_eq_sum A fun B hB ↦ ?_]
  · refine sum_congr rfl fun Y hY ↦ ?_
    rw [filter_filter]
    refine sum_congr (filter_congr fun B _ ↦ ?_) fun _ _ ↦ rfl
    refine ⟨fun h ↦ ⟨?_, h⟩, fun h ↦ h.2⟩
    -- A flat equal to `Y ≤ X` contains `X`.
    rw [← ofDual_toDual (A.flat B), h]
    exact IntersectionPoset.le_iff.1 (mem_Icc.1 hY).2
  · have hB' : ofDual X.val ⊆ A.flat B := (mem_filter.1 hB).2
    exact ⟨IntersectionPoset.ofFlat A B ((IntersectionPoset.nonempty X).mono hB'),
      mem_Icc.2 ⟨IntersectionPoset.space_le _, IntersectionPoset.le_iff.2 (by simpa using hB')⟩,
      IntersectionPoset.val_ofFlat _⟩

open Classical in
/-- The Möbius value `μ(V, X)` from the whole space to an element `X` of the intersection poset is
the alternating sum `∑ (-1)^|B|` over the sets `B` of indices whose flat is `X`. -/
theorem mu_space_eq_sum {R : Type*} [Ring R] [DecidableEq A.IntersectionPoset]
    (X : A.IntersectionPoset) :
    IncidenceAlgebra.mu R (IntersectionPoset.space A) X =
      ∑ B ∈ (univ : Finset (Finset ι)) with toDual (A.flat B) = X.val, (-1 : R) ^ #B := by
  refine IncidenceAlgebra.mu_eq_of_sum_Icc_eq (IntersectionPoset.space_le X)
    (g := fun Y ↦ ∑ B ∈ (univ : Finset (Finset ι)) with toDual (A.flat B) = Y.val, (-1 : R) ^ #B)
    fun Y _ _ ↦ ?_
  rw [sum_Icc_sum_eq, filter_subset_flat_eq_powerset, sum_powerset_neg_one_pow_card_of_ring]
  exact if_congr (filter_subset_hyperplane_eq_empty_iff A Y) rfl rfl

end Semiring

section Field

variable {K ι d : Type*} [Field K] [Fintype ι] [Fintype d] (A : Arrangement K ι d)

open Classical in
/-- **Whitney's formula** for the characteristic polynomial of an arrangement:
`χ_A(q) = ∑_B (-1)^|B| q^(dim ∩B)`, the sum over the sets `B` of indices whose hyperplanes have a
common point. -/
theorem charPoly_eq_sum :
    A.charPoly = ∑ B ∈ (univ : Finset (Finset ι)) with (A.flat B).Nonempty,
      (-1) ^ #B * Polynomial.X ^ Module.finrank K (vectorSpan K (A.flat B)) := by
  rw [charPoly_def, ← sum_sum_flat_eq_sum A fun B hB ↦
    ⟨IntersectionPoset.ofFlat A B (mem_filter.1 hB).2, mem_univ _,
      IntersectionPoset.val_ofFlat _⟩]
  refine sum_congr rfl fun X _ ↦ ?_
  rw [mu_space_eq_sum, map_sum, sum_mul, filter_filter]
  refine sum_congr (filter_congr fun B _ ↦ ?_) fun B hB ↦ ?_
  · refine ⟨fun h ↦ ⟨?_, h⟩, fun h ↦ h.2⟩
    rw [← ofDual_toDual (A.flat B), h]
    exact IntersectionPoset.nonempty X
  · rw [← (mem_filter.1 hB).2.2, ofDual_toDual, map_pow, map_neg, map_one]

end Field

/-- The empty arrangement in `d → K` has characteristic polynomial `q^|d|`. -/
theorem charPoly_of_isEmpty {K ι d : Type*} [Field K] [IsEmpty ι] [Fintype d]
    (A : Arrangement K ι d) : A.charPoly = Polynomial.X ^ Fintype.card d := by
  classical
  have : Fintype ι := Fintype.ofIsEmpty
  -- The flat of `∅` is the whole space, whose direction is the whole space.
  have hV : Module.finrank K (vectorSpan K (A.flat ∅)) = Fintype.card d := by
    rw [flat_empty, AffineSubspace.vectorSpan_eq_top_of_affineSpan_eq_top K _ _
      (AffineSubspace.span_univ K _ _)]
    simp
  simp [charPoly_eq_sum, Subsingleton.elim (default : Finset ι) ∅, filter_singleton, hV]

end TauCeti.Arrangement
