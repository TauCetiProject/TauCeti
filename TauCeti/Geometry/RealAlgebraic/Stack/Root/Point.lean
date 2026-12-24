/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.RealAlgebraic.Stack.Root.Cells

/-!
# The cell of a point

For a family `P k x` of real polynomials over a base `X`, the *root data* of a member `k` at a
point `(x, t)` of `X × ℝ` consist of whether `t` belongs to `(P k x).roots.toFinset` and of the
number of elements of `(P k x).roots.toFinset` below `t`. A nullified member, whose fiber is the
zero polynomial, has no roots and so imposes no condition. The set `TauCeti.rootDataSet P w` of
points at which every member has the root data it has at `w` depends only on the fiber over the
base point of `w`.

For a delineation `D` of `P`, this set is the cell of the stack containing `w`
(`TauCeti.Delineation.rootDataSet_eq_sectionSet`,
`TauCeti.Delineation.rootDataSet_eq_sectorSet`). It is described by indexed root expressions
computed at `w` alone:

* if `w.2` is a root of the member `k` with exactly `a` distinct roots below it, then `a` is a
  valid rank of the roots of `P k y` at every point `y`, and the cell is the section where the
  height is the `a`-th distinct root of `P k`
  (`TauCeti.Delineation.rootDataSet_eq_setOf_snd_eq`). Every member having `w.2` as a root
  gives the same section;
* otherwise, the cell is the region strictly between the indexed roots that label the largest
  root of any member below `w.2` and the smallest root of any member above it
  (`TauCeti.Delineation.rootDataSet_eq_setOf_lt_lt`), with a missing bound omitted
  (`TauCeti.Delineation.rootDataSet_eq_setOf_snd_lt`,
  `TauCeti.Delineation.rootDataSet_eq_setOf_lt_snd`), and the whole of `X × ℝ` when no member
  has a real root over `w.1` (`TauCeti.Delineation.rootDataSet_eq_univ`).

These are the locally cylindrical cells described by indexed root expressions in
Ábrahám–Davenport–England–Kremer, *Deciding the consistency of non-linear real arithmetic
constraints with a conflict driven search using cylindrical algebraic coverings*, Definition 6.
-/

public section

open Finset Polynomial

namespace TauCeti

variable {X ι : Type*}

/-- The set of points `z` of `X × ℝ` at which every member of the family `P` has the root data it
has at `w`: the height `z.2` belongs to `(P k z.1).roots.toFinset` exactly when `w.2` belongs to
`(P k w.1).roots.toFinset`, and `(P k z.1).roots.toFinset` has as many elements below `z.2` as
`(P k w.1).roots.toFinset` has below `w.2`. -/
def rootDataSet (P : ι → X → ℝ[X]) (w : X × ℝ) : Set (X × ℝ) :=
  {z | ∀ k, (z.2 ∈ (P k z.1).roots.toFinset ↔ w.2 ∈ (P k w.1).roots.toFinset) ∧
    #{r ∈ (P k z.1).roots.toFinset | r < z.2} = #{r ∈ (P k w.1).roots.toFinset | r < w.2}}

variable {P : ι → X → ℝ[X]}

@[simp]
theorem mem_rootDataSet {w z : X × ℝ} :
    z ∈ rootDataSet P w ↔ ∀ k, (z.2 ∈ (P k z.1).roots.toFinset ↔
      w.2 ∈ (P k w.1).roots.toFinset) ∧
      #{r ∈ (P k z.1).roots.toFinset | r < z.2} = #{r ∈ (P k w.1).roots.toFinset | r < w.2} :=
  Iff.rfl

theorem mem_rootDataSet_self (w : X × ℝ) : w ∈ rootDataSet P w :=
  fun _ ↦ ⟨Iff.rfl, rfl⟩

/-- Every point of `rootDataSet P w` has the same root data set as `w`. -/
theorem rootDataSet_eq_of_mem {w z : X × ℝ} (hz : z ∈ rootDataSet P w) :
    rootDataSet P z = rootDataSet P w := by
  ext u
  simp only [mem_rootDataSet]
  refine forall_congr' fun k ↦ ?_
  rw [(hz k).1, (hz k).2]

namespace Delineation

variable [TopologicalSpace X] (D : Delineation P)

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

/-- The root data set of a point of section `i` is section `i`. -/
theorem rootDataSet_eq_sectionSet {i : Fin D.count} {w : X × ℝ}
    (hw : w ∈ sectionSet D.root i) : rootDataSet P w = sectionSet D.root i := by
  ext z
  refine ⟨fun hz ↦ ?_, fun hz k ↦ ?_⟩
  · -- read the section off a member having a root there
    obtain ⟨k, b, rfl⟩ := D.exists_rootOrderEmb_eq i
    have hw' := D.mem_sectionSet_rootOrderEmb_iff.1 hw
    exact D.mem_sectionSet_rootOrderEmb_iff.2 ⟨(hz k).1.2 hw'.1, (hz k).2.trans hw'.2⟩
  · rw [D.mem_roots_toFinset_iff_of_mem_sectionSet hz,
      D.mem_roots_toFinset_iff_of_mem_sectionSet hw, D.card_filter_lt_of_mem_sectionSet hz,
      D.card_filter_lt_of_mem_sectionSet hw]
    exact ⟨Iff.rfl, rfl⟩

/-- The root data set of a point of sector `j` is sector `j`. -/
theorem rootDataSet_eq_sectorSet {j : Fin (D.count + 1)} {w : X × ℝ}
    (hw : w ∈ sectorSet D.root j) : rootDataSet P w = sectorSet D.root j := by
  ext z
  rw [mem_rootDataSet, D.mem_sectorSet_iff]
  refine forall_congr' fun k ↦ ?_
  rw [((D.mem_sectorSet_iff.1 hw) k).2]
  simp only [((D.mem_sectorSet_iff.1 hw) k).1, iff_false]

/-- The root data set of every point is a section or a sector of the stack. -/
theorem exists_rootDataSet_eq (w : X × ℝ) :
    (∃ i, rootDataSet P w = sectionSet D.root i) ∨ ∃ j, rootDataSet P w = sectorSet D.root j := by
  have hw : w ∈ (⋃ i, sectionSet D.root i) ∪ ⋃ j, sectorSet D.root j := by
    rw [iUnion_sectionSet_union_iUnion_sectorSet fun x ↦ (D.strictMono_root x).monotone]
    trivial
  rcases hw with hw | hw
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hw
    exact .inl ⟨i, D.rootDataSet_eq_sectionSet hi⟩
  · obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hw
    exact .inr ⟨j, D.rootDataSet_eq_sectorSet hj⟩

/-- **The section of a point.** If `w.2` is a root of the `k`-th member over `w.1` with exactly
`a` distinct roots of that member below it, then `a` is a valid rank of the distinct roots of
`P k` at every point, and the root data set of `w` is the section where the height is the `a`-th
distinct root of `P k`. -/
theorem rootDataSet_eq_setOf_snd_eq {k : ι} {w : X × ℝ} {a : ℕ}
    (ht : w.2 ∈ (P k w.1).roots.toFinset) (ha : #{r ∈ (P k w.1).roots.toFinset | r < w.2} = a) :
    ∃ h : a < #(D.rootIndices k), rootDataSet P w = {z : X × ℝ |
      z.2 = (P k z.1).roots.toFinset.orderEmbOfFin (D.card_roots_toFinset k z.1) ⟨a, h⟩} := by
  obtain ⟨h, hroot⟩ := D.mem_roots_toFinset_and_card_filter_lt_iff.1 ⟨ht, ha⟩
  refine ⟨h, ?_⟩
  rw [D.rootDataSet_eq_sectionSet (mem_sectionSet.2 hroot)]
  ext z
  simp only [mem_sectionSet, D.orderEmbOfFin_roots_toFinset, Set.mem_ofPred_eq, eq_comm]

/-- A point that is not a root of any member, lying above the stack value at `i` with no root of
any member in between, lies in the sector just above section `i`. -/
private theorem mem_sectorSet_succ_of_isGreatest {i : Fin D.count} {w : X × ℝ}
    (hnot : ∀ k, w.2 ∉ (P k w.1).roots.toFinset)
    (hlo : IsGreatest ((⋃ k, ((P k w.1).roots.toFinset : Set ℝ)) ∩ Set.Iio w.2) (D.root i w.1)) :
    w ∈ sectorSet D.root i.succ := by
  refine mem_sectorSet.2 ⟨fun l hl ↦ ?_, fun l hl ↦ ?_⟩
  · exact ((D.strictMono_root w.1).monotone (Fin.castSucc_lt_succ_iff.1 hl)).trans_lt hlo.1.2
  · rcases lt_trichotomy (D.root l w.1) w.2 with h | h | h
    · exact absurd (hlo.2 ⟨Set.mem_iUnion.2 (D.exists_root_mem_roots_toFinset l w.1), h⟩)
        (not_le.2 (D.strictMono_root w.1 (Fin.succ_le_castSucc_iff.1 hl)))
    · obtain ⟨k, hk⟩ := D.exists_root_mem_roots_toFinset l w.1
      exact absurd (h ▸ hk) (hnot k)
    · exact h

/-- A point that is not a root of any member, lying below the stack value at `i` with no root of
any member in between, lies in the sector just below section `i`. -/
private theorem mem_sectorSet_castSucc_of_isLeast {i : Fin D.count} {w : X × ℝ}
    (hnot : ∀ k, w.2 ∉ (P k w.1).roots.toFinset)
    (hhi : IsLeast ((⋃ k, ((P k w.1).roots.toFinset : Set ℝ)) ∩ Set.Ioi w.2) (D.root i w.1)) :
    w ∈ sectorSet D.root i.castSucc := by
  refine mem_sectorSet.2 ⟨fun l hl ↦ ?_, fun l hl ↦ ?_⟩
  · rcases lt_trichotomy (D.root l w.1) w.2 with h | h | h
    · exact h
    · obtain ⟨k, hk⟩ := D.exists_root_mem_roots_toFinset l w.1
      exact absurd (h ▸ hk) (hnot k)
    · exact absurd (hhi.2 ⟨Set.mem_iUnion.2 (D.exists_root_mem_roots_toFinset l w.1), h⟩)
        (not_le.2 (D.strictMono_root w.1 (Fin.castSucc_lt_castSucc_iff.1 hl)))
  · exact hhi.1.2.trans_le ((D.strictMono_root w.1).monotone (Fin.castSucc_le_castSucc_iff.1 hl))

/-- **The bounded sector of a point.** Suppose `w.2` is not a root of any member over `w.1`. Let
`t₁` be the largest root over `w.1` of any member below `w.2`, the `a₁`-th distinct root of the
member `k₁`, and `t₂` the smallest root over `w.1` of any member above `w.2`, the `a₂`-th
distinct root of the member `k₂`. Then `a₁` and `a₂` are valid ranks at every point, and the root
data set of `w` is the region strictly between the `a₁`-th distinct root of `P k₁` and the
`a₂`-th distinct root of `P k₂`. -/
theorem rootDataSet_eq_setOf_lt_lt {k₁ k₂ : ι} {w : X × ℝ} {t₁ t₂ : ℝ} {a₁ a₂ : ℕ}
    (hnot : ∀ k, w.2 ∉ (P k w.1).roots.toFinset)
    (hlo : IsGreatest ((⋃ k, ((P k w.1).roots.toFinset : Set ℝ)) ∩ Set.Iio w.2) t₁)
    (ht₁ : t₁ ∈ (P k₁ w.1).roots.toFinset) (ha₁ : #{r ∈ (P k₁ w.1).roots.toFinset | r < t₁} = a₁)
    (hhi : IsLeast ((⋃ k, ((P k w.1).roots.toFinset : Set ℝ)) ∩ Set.Ioi w.2) t₂)
    (ht₂ : t₂ ∈ (P k₂ w.1).roots.toFinset) (ha₂ : #{r ∈ (P k₂ w.1).roots.toFinset | r < t₂} = a₂) :
    ∃ (h₁ : a₁ < #(D.rootIndices k₁)) (h₂ : a₂ < #(D.rootIndices k₂)),
      rootDataSet P w = {z : X × ℝ |
        (P k₁ z.1).roots.toFinset.orderEmbOfFin (D.card_roots_toFinset k₁ z.1) ⟨a₁, h₁⟩ < z.2 ∧
        z.2 < (P k₂ z.1).roots.toFinset.orderEmbOfFin (D.card_roots_toFinset k₂ z.1) ⟨a₂, h₂⟩} := by
  obtain ⟨h₁, rfl⟩ := D.mem_roots_toFinset_and_card_filter_lt_iff.1 ⟨ht₁, ha₁⟩
  obtain ⟨h₂, rfl⟩ := D.mem_roots_toFinset_and_card_filter_lt_iff.1 ⟨ht₂, ha₂⟩
  have hw₁ := D.mem_sectorSet_succ_of_isGreatest hnot hlo
  have hw₂ := D.mem_sectorSet_castSucc_of_isLeast hnot hhi
  -- the two sectors containing `w` coincide
  have hj : (D.rootOrderEmb k₂ ⟨a₂, h₂⟩).castSucc = (D.rootOrderEmb k₁ ⟨a₁, h₁⟩).succ := by
    by_contra hne
    exact Set.disjoint_left.1 (pairwise_disjoint_sectorSet D.root hne) hw₂ hw₁
  exact ⟨h₁, h₂, (D.rootDataSet_eq_sectorSet hw₁).trans (D.sectorSet_eq_setOf_lt_lt rfl hj)⟩

/-- **The bottom sector of a point.** If no root over `w.1` of any member lies at or below `w.2`,
and `t₂`, the smallest root over `w.1` of any member, is the `a₂`-th distinct root of the member
`k₂`, then `a₂` is a valid rank at every point, and the root data set of `w` is the region below
the `a₂`-th distinct root of `P k₂`. -/
theorem rootDataSet_eq_setOf_snd_lt {k₂ : ι} {w : X × ℝ} {t₂ : ℝ} {a₂ : ℕ}
    (hlo : ∀ k, ∀ r ∈ (P k w.1).roots.toFinset, w.2 < r)
    (hhi : IsLeast ((⋃ k, ((P k w.1).roots.toFinset : Set ℝ)) ∩ Set.Ioi w.2) t₂)
    (ht₂ : t₂ ∈ (P k₂ w.1).roots.toFinset) (ha₂ : #{r ∈ (P k₂ w.1).roots.toFinset | r < t₂} = a₂) :
    ∃ h₂ : a₂ < #(D.rootIndices k₂), rootDataSet P w = {z : X × ℝ |
      z.2 < (P k₂ z.1).roots.toFinset.orderEmbOfFin (D.card_roots_toFinset k₂ z.1) ⟨a₂, h₂⟩} := by
  obtain ⟨h₂, rfl⟩ := D.mem_roots_toFinset_and_card_filter_lt_iff.1 ⟨ht₂, ha₂⟩
  have hw := D.mem_sectorSet_castSucc_of_isLeast (fun k h ↦ (hlo k _ h).false) hhi
  -- no stack value lies at or below `w.2`, so the sector is the bottom one
  have hw₀ : w ∈ sectorSet D.root 0 := by
    refine mem_sectorSet.2 ⟨fun l hl ↦ absurd hl (Fin.not_lt_zero _), fun l _ ↦ ?_⟩
    obtain ⟨k, hk⟩ := D.exists_root_mem_roots_toFinset l w.1
    exact hlo k _ hk
  have hj : (D.rootOrderEmb k₂ ⟨a₂, h₂⟩).castSucc = 0 := by
    by_contra hne
    exact Set.disjoint_left.1 (pairwise_disjoint_sectorSet D.root hne) hw hw₀
  exact ⟨h₂, (D.rootDataSet_eq_sectorSet hw₀).trans (D.sectorSet_zero_eq_setOf_lt hj)⟩

/-- **The top sector of a point.** If no root over `w.1` of any member lies at or above `w.2`,
and `t₁`, the largest root over `w.1` of any member, is the `a₁`-th distinct root of the member
`k₁`, then `a₁` is a valid rank at every point, and the root data set of `w` is the region above
the `a₁`-th distinct root of `P k₁`. -/
theorem rootDataSet_eq_setOf_lt_snd {k₁ : ι} {w : X × ℝ} {t₁ : ℝ} {a₁ : ℕ}
    (hhi : ∀ k, ∀ r ∈ (P k w.1).roots.toFinset, r < w.2)
    (hlo : IsGreatest ((⋃ k, ((P k w.1).roots.toFinset : Set ℝ)) ∩ Set.Iio w.2) t₁)
    (ht₁ : t₁ ∈ (P k₁ w.1).roots.toFinset) (ha₁ : #{r ∈ (P k₁ w.1).roots.toFinset | r < t₁} = a₁) :
    ∃ h₁ : a₁ < #(D.rootIndices k₁), rootDataSet P w = {z : X × ℝ |
      (P k₁ z.1).roots.toFinset.orderEmbOfFin (D.card_roots_toFinset k₁ z.1) ⟨a₁, h₁⟩ < z.2} := by
  obtain ⟨h₁, rfl⟩ := D.mem_roots_toFinset_and_card_filter_lt_iff.1 ⟨ht₁, ha₁⟩
  have hw := D.mem_sectorSet_succ_of_isGreatest (fun k h ↦ (hhi k _ h).false) hlo
  -- no stack value lies at or above `w.2`, so the sector is the top one
  have hw₀ : w ∈ sectorSet D.root (Fin.last D.count) := by
    refine mem_sectorSet.2 ⟨fun l _ ↦ ?_, fun l hl ↦ absurd hl (not_le.2 (Fin.castSucc_lt_last l))⟩
    obtain ⟨k, hk⟩ := D.exists_root_mem_roots_toFinset l w.1
    exact hhi k _ hk
  have hj : (D.rootOrderEmb k₁ ⟨a₁, h₁⟩).succ = Fin.last D.count := by
    by_contra hne
    exact Set.disjoint_left.1 (pairwise_disjoint_sectorSet D.root hne) hw hw₀
  exact ⟨h₁, (D.rootDataSet_eq_sectorSet hw₀).trans (D.sectorSet_last_eq_setOf_lt hj)⟩

include D in
/-- **The sector of a point over a fiber without roots.** If no member has a real root over
`w.1`, then no member has a real root anywhere, and the root data set of `w` is the whole of
`X × ℝ`. -/
theorem rootDataSet_eq_univ {w : X × ℝ} (h : ∀ k, (P k w.1).roots.toFinset = ∅) :
    rootDataSet P w = Set.univ := by
  have hz (k : ι) (x : X) : (P k x).roots.toFinset = ∅ := by
    rw [← card_eq_zero, D.card_roots_toFinset, ← D.card_roots_toFinset k w.1, h k, card_empty]
  ext z
  simp [hz]

section Cylinder

variable {n : ℕ} {S : Set (Fin n → ℝ)} {P : ι → S → ℝ[X]} (D : Delineation P)

/-- The root data set of a point, placed in `ℝ^(n + 1)` by `TauCeti.cylinder`, is a cell of the
stack. -/
theorem image_cylinder_rootDataSet_mem_stackCells (w : S × ℝ) :
    cylinder S '' rootDataSet P w ∈ stackCells S D.root := by
  rcases D.exists_rootDataSet_eq w with ⟨i, h⟩ | ⟨j, h⟩ <;> rw [h]
  exacts [image_cylinder_sectionSet_mem_stackCells i, image_cylinder_sectorSet_mem_stackCells j]

end Cylinder

end Delineation

end TauCeti
