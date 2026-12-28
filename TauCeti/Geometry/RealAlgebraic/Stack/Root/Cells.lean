/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.RealAlgebraic.Stack.Root.Index
import TauCeti.Algebra.Polynomial.RealClosed.Sign

/-!
# Stack cells from the roots of individual members

A point lies in a given sector of a delineation if and only if it avoids the roots of every
member and has the prescribed number of distinct roots of each member below it. The counts
recover comparisons with every section via `Finset.lt_card_filter_iff_apply_orderEmbOfFin_of_imp`,
even when several members share a root. A nullified member contributes no roots, in accordance
with `Polynomial.roots`. On a section, in the same way, the height is a root of a member exactly
at its root positions, and the distinct roots below it are counted by the root positions below
the section (`Delineation.mem_roots_toFinset_iff_of_mem_sectionSet`,
`Delineation.card_filter_lt_of_mem_sectionSet`).

Alternatively, only the adjacent sections are needed: `Delineation.sectorSet_eq_setOf_lt_lt`
and its one-sided variants give the bounds by indexed roots of individual members. These are
the open cells of Ábrahám–Davenport–England–Kremer, *Deciding the consistency of non-linear
real arithmetic constraints with a conflict driven search using cylindrical algebraic coverings*,
Definition 6. With no sections, the sole sector is the whole cylinder, as shown by
`TauCeti.sectorSet_eq_univ_of_eq_zero` and its ambient form
`TauCeti.image_cylinder_sectorSet_eq_setOf_tail_mem_of_eq_zero` applied to `D.root`.

For signs, in contrast to membership, we count roots *with* multiplicity. On each cell the
sign of a member away from its roots is the sign of its leading coefficient times `-1` for
each root above the cell, by `Polynomial.sign_eval_of_notMem_roots_toFinset`.
-/

public section

open Finset Polynomial SignType

namespace TauCeti.Delineation

variable {X ι : Type*} [TopologicalSpace X] {P : ι → X → ℝ[X]} (D : Delineation P)

/-- A sector is determined by root avoidance and the number of distinct roots below the
point for each member separately. No finiteness or nonemptiness of the family is required. -/
theorem mem_sectorSet_iff {j : Fin (D.count + 1)} {z : X × ℝ} :
    z ∈ sectorSet D.root j ↔ ∀ k, z.2 ∉ (P k z.1).roots.toFinset ∧
      #{r ∈ (P k z.1).roots.toFinset | r < z.2} = #{i ∈ D.rootIndices k | i.castSucc < j} := by
  constructor
  · intro hz k
    refine ⟨?_, ?_⟩
    · rw [Multiset.mem_toFinset, mem_roots']
      exact fun h ↦ D.eval_ne_zero_of_mem_sectorSet h.1 hz h.2
    · rw [D.roots_toFinset_eq_image, filter_image, card_image_of_injective _
        (D.strictMono_root z.1).injective]
      obtain ⟨hlo, hhi⟩ := mem_sectorSet.1 hz
      refine congrArg card (filter_congr fun i _ ↦ ⟨fun hi ↦ ?_, hlo i⟩)
      exact lt_of_not_ge fun h ↦ (hhi i h).not_gt hi
  · intro h
    -- Read both initial segments at the rank of a member witnessing section `i`.
    have hcmp (i : Fin D.count) : D.root i z.1 ≠ z.2 ∧
        (D.root i z.1 < z.2 ↔ i.castSucc < j) := by
      obtain ⟨k, b, rfl⟩ := D.exists_rootOrderEmb_eq i
      rw [← D.orderEmbOfFin_roots_toFinset, D.rootOrderEmb_def]
      refine ⟨ne_of_mem_of_not_mem (orderEmbOfFin_mem _ _ b) (h k).1, ?_⟩
      rw [← lt_card_filter_iff_apply_orderEmbOfFin_of_imp _ _ b (· < z.2)
        (fun _ _ _ _ hle hlt ↦ hle.trans_lt hlt), (h k).2]
      exact lt_card_filter_iff_apply_orderEmbOfFin_of_imp _ rfl b (fun i ↦ i.castSucc < j)
        fun _ _ _ _ hle hlt ↦ (Fin.castSucc_le_castSucc_iff.2 hle).trans_lt hlt
    refine mem_sectorSet.2 ⟨fun i hi ↦ (hcmp i).2.2 hi, fun i hi ↦ ?_⟩
    exact lt_of_le_of_ne (le_of_not_gt fun hlt ↦ hi.not_gt ((hcmp i).2.1 hlt)) (hcmp i).1.symm

/-- On section `i` the height is a root of the `k`-th member exactly when `i` is one of its root
positions. -/
theorem mem_roots_toFinset_iff_of_mem_sectionSet {i : Fin D.count} {z : X × ℝ}
    (hz : z ∈ sectionSet D.root i) (k : ι) :
    z.2 ∈ (P k z.1).roots.toFinset ↔ i ∈ D.rootIndices k := by
  rw [D.roots_toFinset_eq_image, ← mem_sectionSet.1 hz,
    (D.strictMono_root z.1).injective.mem_finset_image]

/-- On section `i` the number of distinct roots of the `k`-th member below the height is the
number of its root positions below `i`. -/
theorem card_filter_lt_of_mem_sectionSet {i : Fin D.count} {z : X × ℝ}
    (hz : z ∈ sectionSet D.root i) (k : ι) :
    #{r ∈ (P k z.1).roots.toFinset | r < z.2} = #{l ∈ D.rootIndices k | l < i} := by
  rw [D.roots_toFinset_eq_image, filter_image,
    card_image_of_injective _ (D.strictMono_root z.1).injective, ← mem_sectionSet.1 hz]
  simp only [(D.strictMono_root z.1).lt_iff_lt]

/-- A bounded sector lies strictly between the indexed roots labelling its two adjacent
sections. The labels need not be roots of the same member. -/
theorem sectorSet_eq_setOf_lt_lt {j : Fin (D.count + 1)} {k l : ι}
    {a : Fin #(D.rootIndices k)} {b : Fin #(D.rootIndices l)}
    (ha : (D.rootOrderEmb k a).succ = j) (hb : (D.rootOrderEmb l b).castSucc = j) :
    sectorSet D.root j = {z : X × ℝ |
      (P k z.1).roots.toFinset.orderEmbOfFin (D.card_roots_toFinset k z.1) a < z.2 ∧
      z.2 < (P l z.1).roots.toFinset.orderEmbOfFin (D.card_roots_toFinset l z.1) b} := by
  ext z
  rw [mem_sectorSet_iff_of_monotone fun x ↦ (D.strictMono_root x).monotone]
  simp only [Set.mem_ofPred_eq, D.orderEmbOfFin_roots_toFinset]
  exact and_congr (by simp only [← ha, Fin.succ_inj, forall_eq])
    (by simp only [← hb, Fin.castSucc_inj, forall_eq])

/-- The bottom sector lies below the indexed root labelling the first section. -/
theorem sectorSet_zero_eq_setOf_lt {k : ι} {b : Fin #(D.rootIndices k)}
    (hb : (D.rootOrderEmb k b).castSucc = 0) :
    sectorSet D.root 0 = {z : X × ℝ |
      z.2 < (P k z.1).roots.toFinset.orderEmbOfFin (D.card_roots_toFinset k z.1) b} := by
  ext z
  rw [mem_sectorSet_iff_of_monotone fun x ↦ (D.strictMono_root x).monotone]
  simp only [Set.mem_ofPred_eq, D.orderEmbOfFin_roots_toFinset, Fin.succ_ne_zero,
    false_implies, implies_true, true_and]
  simp only [← hb, Fin.castSucc_inj, forall_eq]

/-- The top sector lies above the indexed root labelling the last section. -/
theorem sectorSet_last_eq_setOf_lt {k : ι} {a : Fin #(D.rootIndices k)}
    (ha : (D.rootOrderEmb k a).succ = Fin.last D.count) :
    sectorSet D.root (Fin.last D.count) = {z : X × ℝ |
      (P k z.1).roots.toFinset.orderEmbOfFin (D.card_roots_toFinset k z.1) a < z.2} := by
  ext z
  rw [mem_sectorSet_iff_of_monotone fun x ↦ (D.strictMono_root x).monotone]
  simp only [Set.mem_ofPred_eq, D.orderEmbOfFin_roots_toFinset, Fin.castSucc_ne_last,
    false_implies, implies_true, and_true]
  simp only [← ha, Fin.succ_inj, forall_eq]

section Cylinder

variable {n : ℕ} {S : Set (Fin n → ℝ)} {P : ι → S → ℝ[X]} (D : Delineation P)

/-- In ambient coordinates a section is cut out by the root and rank conditions on one
member, evaluated over the tail of the point. -/
theorem mem_image_cylinder_sectionSet_rootOrderEmb_iff {k : ι} {b : Fin #(D.rootIndices k)}
    {y : Fin (n + 1) → ℝ} :
    y ∈ cylinder S '' sectionSet D.root (D.rootOrderEmb k b) ↔ ∃ h : Fin.tail y ∈ S,
      y 0 ∈ (P k ⟨Fin.tail y, h⟩).roots.toFinset ∧
      #{r ∈ (P k ⟨Fin.tail y, h⟩).roots.toFinset | r < y 0} = b.val := by
  simp only [mem_image_cylinder, D.mem_sectionSet_rootOrderEmb_iff]

/-- In ambient coordinates a sector is cut out by root avoidance and the individual counts
below the distinguished coordinate. -/
theorem mem_image_cylinder_sectorSet_iff {j : Fin (D.count + 1)} {y : Fin (n + 1) → ℝ} :
    y ∈ cylinder S '' sectorSet D.root j ↔ ∃ h : Fin.tail y ∈ S, ∀ k,
      y 0 ∉ (P k ⟨Fin.tail y, h⟩).roots.toFinset ∧
      #{r ∈ (P k ⟨Fin.tail y, h⟩).roots.toFinset | r < y 0} =
        #{i ∈ D.rootIndices k | i.castSucc < j} := by
  simp only [mem_image_cylinder, D.mem_sectorSet_iff]

/-- Ambient bounds for a sector between two indexed roots. -/
theorem image_cylinder_sectorSet_eq_setOf_lt_lt {j : Fin (D.count + 1)} {k l : ι}
    {a : Fin #(D.rootIndices k)} {b : Fin #(D.rootIndices l)}
    (ha : (D.rootOrderEmb k a).succ = j) (hb : (D.rootOrderEmb l b).castSucc = j) :
    cylinder S '' sectorSet D.root j = {y : Fin (n + 1) → ℝ | ∃ h : Fin.tail y ∈ S,
      let x : S := ⟨Fin.tail y, h⟩
      (P k x).roots.toFinset.orderEmbOfFin (D.card_roots_toFinset k x) a < y 0 ∧
      y 0 < (P l x).roots.toFinset.orderEmbOfFin (D.card_roots_toFinset l x) b} := by
  ext y
  simp only [mem_image_cylinder, D.sectorSet_eq_setOf_lt_lt ha hb, Set.mem_ofPred_eq]

/-- Ambient description of the sector below the first indexed root. -/
theorem image_cylinder_sectorSet_zero_eq_setOf_lt {k : ι} {b : Fin #(D.rootIndices k)}
    (hb : (D.rootOrderEmb k b).castSucc = 0) :
    cylinder S '' sectorSet D.root 0 = {y : Fin (n + 1) → ℝ | ∃ h : Fin.tail y ∈ S,
      let x : S := ⟨Fin.tail y, h⟩
      y 0 < (P k x).roots.toFinset.orderEmbOfFin (D.card_roots_toFinset k x) b} := by
  ext y
  simp only [mem_image_cylinder, D.sectorSet_zero_eq_setOf_lt hb, Set.mem_ofPred_eq]

/-- Ambient description of the sector above the last indexed root. -/
theorem image_cylinder_sectorSet_last_eq_setOf_lt {k : ι} {a : Fin #(D.rootIndices k)}
    (ha : (D.rootOrderEmb k a).succ = Fin.last D.count) :
    cylinder S '' sectorSet D.root (Fin.last D.count) =
      {y : Fin (n + 1) → ℝ | ∃ h : Fin.tail y ∈ S,
        let x : S := ⟨Fin.tail y, h⟩
        (P k x).roots.toFinset.orderEmbOfFin (D.card_roots_toFinset k x) a < y 0} := by
  ext y
  simp only [mem_image_cylinder, D.sectorSet_last_eq_setOf_lt ha, Set.mem_ofPred_eq]

end Cylinder

/-- The number of roots above `t`, counted with multiplicity, is the sum of the member's
multiplicities on all sections above `t`, including zero contributions. -/
theorem sum_rootMultiplicity_filter_lt (k : ι) (x : X) (t : ℝ) :
    ∑ r ∈ (P k x).roots.toFinset with t < r, (P k x).rootMultiplicity r =
      ∑ i : Fin D.count with t < D.root i x, D.multiplicity k i := by
  rw [D.roots_toFinset_eq_image, filter_image, sum_image (D.strictMono_root x).injective.injOn]
  simp only [D.rootMultiplicity_root]
  refine sum_subset (filter_subset_filter _ (subset_univ _)) fun i hi hnot ↦ ?_
  exact Nat.eq_zero_of_not_pos fun hpos ↦
    hnot (mem_filter.2 ⟨D.mem_rootIndices.2 hpos, (mem_filter.1 hi).2⟩)

/-- On sector `j` the sign of a member is determined by its leading coefficient and its
multiplicities on sections `j` and higher. This also gives zero for a nullified member. -/
theorem sign_eval_of_mem_sectorSet {j : Fin (D.count + 1)} {z : X × ℝ}
    (hz : z ∈ sectorSet D.root j) (k : ι) :
    sign ((P k z.1).eval z.2) = sign (P k z.1).leadingCoeff *
      (-1 : SignType) ^ ∑ i : Fin D.count with j ≤ i.castSucc, D.multiplicity k i := by
  obtain ⟨hlo, hhi⟩ := mem_sectorSet.1 hz
  have hlt (i : Fin D.count) : z.2 < D.root i z.1 ↔ j ≤ i.castSucc :=
    ⟨fun h ↦ le_of_not_gt fun hi ↦ (hlo i hi).not_gt h, hhi i⟩
  rw [sign_eval_of_notMem_roots_toFinset _ ((D.mem_sectorSet_iff.1 hz k).1),
    D.sum_rootMultiplicity_filter_lt]
  simp only [hlt]

/-- On a section a member vanishes exactly when it is nullified or the section is one of
its root positions. -/
theorem eval_eq_zero_iff_of_mem_sectionSet {i : Fin D.count} {z : X × ℝ}
    (hz : z ∈ sectionSet D.root i) (k : ι) :
    (P k z.1).eval z.2 = 0 ↔ P k z.1 = 0 ∨ i ∈ D.rootIndices k := by
  rw [D.mem_rootIndices, D.multiplicity_pos_iff z.1, mem_sectionSet.1 hz, IsRoot.def]
  by_cases hk : P k z.1 = 0 <;> simp [hk]

/-- On a section the sign is zero at a root of the member. Otherwise only multiplicities
on strictly higher sections enter the sign formula. -/
theorem sign_eval_of_mem_sectionSet {i : Fin D.count} {z : X × ℝ}
    (hz : z ∈ sectionSet D.root i) (k : ι) :
    sign ((P k z.1).eval z.2) = if i ∈ D.rootIndices k then 0 else
      sign (P k z.1).leadingCoeff *
        (-1 : SignType) ^ ∑ l : Fin D.count with i < l, D.multiplicity k l := by
  by_cases hi : i ∈ D.rootIndices k
  · rw [ite_eq_left hi, sign_eq_zero_iff, D.eval_eq_zero_iff_of_mem_sectionSet hz]
    exact .inr hi
  have ht : z.2 ∉ (P k z.1).roots.toFinset := by
    rw [Multiset.mem_toFinset, mem_roots', IsRoot.def, D.eval_eq_zero_iff_of_mem_sectionSet hz]
    exact fun h ↦ hi (h.2.resolve_left h.1)
  rw [ite_eq_right hi, sign_eval_of_notMem_roots_toFinset _ ht, D.sum_rootMultiplicity_filter_lt,
    ← mem_sectionSet.1 hz]
  simp only [(D.strictMono_root z.1).lt_iff_lt]

end TauCeti.Delineation
