/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Order.SymmetricChainDecomposition.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Antichain

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import TauCeti.Order.Dilworth.Basic

/-!
# Sperner-type consequences of a symmetric chain decomposition

Let `α` be a finite `ℕ`-graded order with a symmetric chain decomposition `P` of total rank `R`.
Write `N k = #{x : α | grade ℕ x = k}` for the size of level `k`. Since each part of `P` meets each
level at most once, `N k` is the number of parts meeting level `k`; this turns statements about
levels into statements about parts, whose shape is known. We deduce:

* the **Sperner property**: every antichain has at most `N (R / 2)` elements, and `P` has exactly
  `N (R / 2)` parts;
* **symmetry and unimodality** of the rank numbers: `N (R - k) = N k` for `k ≤ R`, and `N` is
  monotone on `[0, R / 2]` and antitone from `R / 2` on;
* the **strong Sperner property**: a set containing no chain of `k + 1` elements has at most
  `∑ j ∈ Icc 1 k, N ((R + 1 - j) / 2)` elements, the total size of the `k` largest levels when
  `k ≤ R + 1`.

## Main results

* `Finpartition.IsSymmetricChainDecomposition.card_filter_grade_eq`: the size of level `k` is the
  number of parts meeting level `k`.
* `Finpartition.IsSymmetricChainDecomposition.card_parts`: the number of parts is the size of the
  middle level.
* `Finpartition.IsSymmetricChainDecomposition.card_le_of_isAntichain`: the Sperner property.
* `Finpartition.IsSymmetricChainDecomposition.card_filter_grade_eq_sub`: symmetry of the rank
  numbers.
* `Finpartition.IsSymmetricChainDecomposition.monotoneOn_card_filter_grade_eq` and
  `Finpartition.IsSymmetricChainDecomposition.antitoneOn_card_filter_grade_eq`: unimodality of the
  rank numbers.
* `Finpartition.IsSymmetricChainDecomposition.card_le_sum_of_forall_isChain`: the strong Sperner
  property.

## References

* R. P. Stanley, *Algebraic Combinatorics: Walks, Trees, Tableaux, and More*, Springer, 2013,
  Chapter 4, Proposition 4.4 and Exercise 4.6.
* C. Greene, D. J. Kleitman, *Strong versions of Sperner's theorem*, J. Combin. Theory Ser. A 20
  (1976), 80–88.
-/

public section

open Finset

namespace Finpartition.IsSymmetricChainDecomposition

variable {α : Type*} [PartialOrder α] [GradeOrder ℕ α] [Fintype α] [DecidableEq α]
  {P : Finpartition (univ : Finset α)} {R : ℕ} (hP : P.IsSymmetricChainDecomposition R)
include hP

/-- The size of level `k` is the number of parts of a symmetric chain decomposition meeting
level `k`. -/
theorem card_filter_grade_eq (k : ℕ) :
    #{x : α | grade ℕ x = k} = #{c ∈ P.parts | ∃ x ∈ c, grade ℕ x = k} := by
  refine card_bij (fun x _ ↦ P.part x) (fun x hx ↦ ?_) (fun x hx y hy hxy ↦ ?_) fun c hc ↦ ?_
  · exact mem_filter.2 ⟨P.part_mem.2 (mem_univ x), x, P.mem_part_self.2 (mem_univ x),
      (mem_filter.1 hx).2⟩
  · have hxc : x ∈ P.part x := P.mem_part_self.2 (mem_univ x)
    have hyc : y ∈ P.part x := hxy ▸ P.mem_part_self.2 (mem_univ y)
    exact hP.injOn_grade (P.part_mem.2 (mem_univ x)) hxc hyc
      ((mem_filter.1 hx).2.trans (mem_filter.1 hy).2.symm)
  · obtain ⟨hc, x, hxc, hxk⟩ := mem_filter.1 hc
    exact ⟨x, mem_filter.2 ⟨mem_univ x, hxk⟩, P.part_eq_of_mem hc hxc⟩

/-- The number of parts of a symmetric chain decomposition of total rank `R` is the size of the
middle level `R / 2`. -/
theorem card_parts : #P.parts = #{x : α | grade ℕ x = R / 2} := by
  rw [hP.card_filter_grade_eq, filter_true_of_mem fun c hc ↦
    (hP.existsUnique_mem_grade_eq_half hc).exists.imp fun _ ↦ id]

/-- **Sperner property.** In a finite graded order with a symmetric chain decomposition of total
rank `R`, no antichain has more elements than the middle level `R / 2`. -/
theorem card_le_of_isAntichain {s : Finset α} (hs : IsAntichain (· ≤ ·) (s : Set α)) :
    #s ≤ #{x : α | grade ℕ x = R / 2} :=
  (hs.card_le_card_of_chainCover hP.isChain fun x _ ↦
    ⟨P.part x, P.part_mem.2 (mem_univ x), P.mem_part_self.2 (mem_univ x)⟩).trans_eq hP.card_parts

/-- **Symmetry of the rank numbers.** For `k ≤ R`, the levels `k` and `R - k` have the same
size. -/
theorem card_filter_grade_eq_sub {k : ℕ} (hk : k ≤ R) :
    #{x : α | grade ℕ x = R - k} = #{x : α | grade ℕ x = k} := by
  rw [hP.card_filter_grade_eq, hP.card_filter_grade_eq]
  refine congrArg card (filter_congr fun c hc ↦ ?_)
  obtain ⟨x, hx⟩ := hP.exists_isLeast hc
  rw [hP.exists_mem_grade_eq_iff hc hx, hP.exists_mem_grade_eq_iff hc hx]
  omega

/-- **Unimodality of the rank numbers, lower half.** The size of level `k` is monotone in `k` for
`k ≤ R / 2`. -/
theorem monotoneOn_card_filter_grade_eq :
    MonotoneOn (fun k ↦ #{x : α | grade ℕ x = k}) (Set.Iic (R / 2)) := by
  intro k _ l hl hkl
  simp only [hP.card_filter_grade_eq]
  refine card_le_card fun c hc ↦ ?_
  obtain ⟨hc, hck⟩ := mem_filter.1 hc
  obtain ⟨x, hx⟩ := hP.exists_isLeast hc
  have := hP.grade_le_half hc hx
  rw [hP.exists_mem_grade_eq_iff hc hx] at hck
  refine mem_filter.2 ⟨hc, (hP.exists_mem_grade_eq_iff hc hx).2 ?_⟩
  simp only [Set.mem_Iic] at hl
  omega

/-- **Unimodality of the rank numbers, upper half.** The size of level `k` is antitone in `k` for
`k ≥ R / 2`. -/
theorem antitoneOn_card_filter_grade_eq :
    AntitoneOn (fun k ↦ #{x : α | grade ℕ x = k}) (Set.Ici (R / 2)) := by
  intro k hk l _ hkl
  simp only [hP.card_filter_grade_eq]
  refine card_le_card fun c hc ↦ ?_
  obtain ⟨hc, hcl⟩ := mem_filter.1 hc
  obtain ⟨x, hx⟩ := hP.exists_isLeast hc
  have := hP.grade_le_half hc hx
  rw [hP.exists_mem_grade_eq_iff hc hx] at hcl
  refine mem_filter.2 ⟨hc, (hP.exists_mem_grade_eq_iff hc hx).2 ?_⟩
  simp only [Set.mem_Ici] at hk
  omega

/-- The parts with at least `j ≥ 1` elements are among the parts meeting level `(R + 1 - j) / 2`,
so there are at most as many of them as elements of that level. -/
private theorem card_filter_le_card_le {j : ℕ} (hj : 1 ≤ j) :
    #{c ∈ P.parts | j ≤ #c} ≤ #{x : α | grade ℕ x = (R + 1 - j) / 2} := by
  rw [hP.card_filter_grade_eq]
  refine card_le_card fun c hc ↦ ?_
  obtain ⟨hc, hjc⟩ := mem_filter.1 hc
  obtain ⟨x, hx⟩ := hP.exists_isLeast hc
  have := hP.grade_le_half hc hx
  rw [hP.card_of_mem_parts hc hx] at hjc
  exact mem_filter.2 ⟨hc, (hP.exists_mem_grade_eq_iff hc hx).2 (by omega)⟩

/-- **Strong Sperner property.** In a finite graded order with a symmetric chain decomposition of
total rank `R`, a set `s` containing no chain of `k + 1` elements has at most
`∑ j ∈ Icc 1 k, #{x : α | grade ℕ x = (R + 1 - j) / 2}` elements. For `k ≤ R + 1` the right-hand
side is the total size of the `k` largest levels. -/
theorem card_le_sum_of_forall_isChain {s : Finset α} {k : ℕ}
    (hs : ∀ t ⊆ s, IsChain (· ≤ ·) (t : Set α) → #t ≤ k) :
    #s ≤ ∑ j ∈ Icc 1 k, #{x : α | grade ℕ x = (R + 1 - j) / 2} := by
  -- Each part `c` meets `s` in a chain, so in at most `min k #c` elements.
  have hpart (c) (hc : c ∈ P.parts) : #{x ∈ s | P.part x = c} ≤ #{j ∈ Icc 1 k | j ≤ #c} := by
    have hsub : {x ∈ s | P.part x = c} ⊆ c := fun x hx ↦
      (mem_filter.1 hx).2 ▸ P.mem_part_self.2 (mem_univ x)
    have hk := hs _ (filter_subset _ s) ((hP.isChain c hc).mono (coe_subset.2 hsub))
    have hc' := card_le_card hsub
    have : {j ∈ Icc 1 k | j ≤ #c} = Icc 1 (min k #c) := by
      ext j
      simp only [mem_filter, mem_Icc]
      omega
    rw [this, Nat.card_Icc]
    omega
  -- Count the pairs `(c, j)` with `1 ≤ j ≤ min k #c` by `j` instead of by `c`.
  calc #s = ∑ c ∈ P.parts, #{x ∈ s | P.part x = c} :=
        card_eq_sum_card_fiberwise fun x _ ↦ P.part_mem.2 (mem_univ x)
    _ ≤ ∑ c ∈ P.parts, #{j ∈ Icc 1 k | j ≤ #c} := sum_le_sum hpart
    _ = ∑ j ∈ Icc 1 k, #{c ∈ P.parts | j ≤ #c} := by
        simp only [card_eq_sum_ones, sum_filter]
        exact sum_comm
    _ ≤ ∑ j ∈ Icc 1 k, #{x : α | grade ℕ x = (R + 1 - j) / 2} :=
        sum_le_sum fun j hj ↦ hP.card_filter_le_card_le (mem_Icc.1 hj).1

end Finpartition.IsSymmetricChainDecomposition
