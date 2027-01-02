/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Order.Flag.Basic
public import TauCeti.Order.Grade
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.SetLike.Fintype
import Mathlib.Order.LatticeIntervals
import TauCeti.Order.Chain
import TauCeti.Order.Chain.Maximal
import TauCeti.Order.Interval.Set.OrdConnected

/-!
# Grades along a flag

In an order graded by `ℕ`, a flag has exactly one element of each grade between the grades of two of
its elements. In particular a flag of a closed interval `[a, b]` with `a ≤ b` has exactly one
element of each grade between those of `a` and `b`, so the flags of `[a, b]` can be counted by the
element of a given grade that they contain. If the order has an infinite ascending chain, then a
flag containing it gives such a chain in which the grade increases by one at each step.

## Main results

* `Flag.exists_mem_grade_eq`, `Flag.injOn_grade`: a flag has an element of each intermediate grade,
  and distinct elements of a flag have distinct grades.
* `Flag.existsUnique_mem_Icc_grade_eq`: the form for flags of a closed interval.
* `Flag.ofIsChainOfGrade`: a chain of an interval containing an element of every intermediate grade
  is a flag.
* `Flag.imageOfGrade`: the image of a flag under a monotone, grade-preserving map between intervals
  is a flag.
* `OrderEmbedding.exists_grade_eq_add`: an order with an infinite ascending chain has one whose
  grades are `m, m + 1, m + 2, …`, for every `m` from the grade of the first element on.
* `natCard_flag_Icc_eq_sum_of_existsUnique`: the number of flags of `[a, b]` is the sum, over the
  elements of a set meeting every flag exactly once, of the products of the flag counts below and
  above them.
* `LE.le.natCard_flag_Icc_eq_sum`: the number of flags of `[a, b]` is the sum, over the elements `u`
  of a given intermediate grade, of the number of flags of `[a, u]` times that of `[u, b]`.
* `LT.lt.natCard_flag_Icc_eq_sum_covBy`: the number of flags of `[a, b]` is the sum, over the
  elements `u` covering `a`, of the number of flags of `[u, b]`.
* `LE.le.natCard_flag_Icc_eq_card_filter_grade`: for an interval of length two, the flags are
  counted by their element of the middle grade.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §3.18.
* `Flag.existsUnique_mem_Icc_grade_eq` corresponds to
  `IsBinomialPoset.existsUnique_intervalLength_eq` in
  `EnumerativeCombinatorics/IncidenceAlgebra/BinomialPoset.lean` of
  `AxiomMath/EnumerativeCombinatorics` (Colin Defant, Apache-2.0), commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`. The double count in
  `natCard_flag_Icc_eq_sum_of_existsUnique` is adapted from
  `IsBinomialPoset.card_filter_intervalLength_mul` in the same file.
-/

public section

open Set
open scoped Finset

variable {α : Type*} [PartialOrder α]

namespace Flag

/-- Distinct elements of a flag have distinct grades. -/
theorem injOn_grade {𝕆 : Type*} [Preorder 𝕆] [GradeOrder 𝕆 α] (F : Flag α) :
    (F : Set α).InjOn (grade 𝕆) :=
  F.chain_le.injOn_of_strictMonoOn (grade_strictMono.strictMonoOn _)

/-- A chain of an interval `[a, b]` of a graded partial order that has an element of every
intermediate grade between `a` and `b` is a flag of `[a, b]`. -/
def ofIsChainOfGrade {𝕆 : Type*} [Preorder 𝕆] [GradeOrder 𝕆 α] {a b : α}
    (C : Set (Icc a b)) (hC : IsChain (· ≤ ·) C)
    (hgrade : ∀ k, grade 𝕆 a ≤ k → k ≤ grade 𝕆 b → ∃ x ∈ C, grade 𝕆 (x : α) = k) :
    Flag (Icc a b) :=
  Flag.ofIsChain C hC fun x hx => by
    obtain ⟨y, hyC, hy⟩ := hgrade (grade 𝕆 (x : α)) (grade_mono x.property.1)
      (grade_mono x.property.2)
    rcases hx y hyC with hxy | hyx
    · have hval : (x : α) = (y : α) := by
        by_contra hne
        exact (grade_strictMono
          (lt_of_le_of_ne (show (x : α) ≤ (y : α) from hxy) hne)).ne hy.symm
      rw [Subtype.ext hval]
      exact hyC
    · have hval : (y : α) = (x : α) := by
        by_contra hne
        exact (grade_strictMono
          (lt_of_le_of_ne (show (y : α) ≤ (x : α) from hyx) hne)).ne hy
      rw [← Subtype.ext hval]
      exact hyC

@[simp, norm_cast]
theorem coe_ofIsChainOfGrade {𝕆 : Type*} [Preorder 𝕆] [GradeOrder 𝕆 α] {a b : α}
    (C : Set (Icc a b)) (hC : IsChain (· ≤ ·) C)
    (hgrade : ∀ k, grade 𝕆 a ≤ k → k ≤ grade 𝕆 b → ∃ x ∈ C, grade 𝕆 (x : α) = k) :
    (ofIsChainOfGrade C hC hgrade : Set (Icc a b)) = C := by
  rw [ofIsChainOfGrade, Flag.coe_ofIsChain]

@[simp]
theorem mem_ofIsChainOfGrade {𝕆 : Type*} [Preorder 𝕆] [GradeOrder 𝕆 α] {a b : α}
    (C : Set (Icc a b)) (hC : IsChain (· ≤ ·) C)
    (hgrade : ∀ k, grade 𝕆 a ≤ k → k ≤ grade 𝕆 b → ∃ x ∈ C, grade 𝕆 (x : α) = k)
    {x : Icc a b} : x ∈ ofIsChainOfGrade C hC hgrade ↔ x ∈ C := by
  unfold ofIsChainOfGrade
  rw [Flag.mem_ofIsChain]

variable [GradeOrder ℕ α]

/-- A flag of an order graded by `ℕ` has an element of every grade between the grades of two of its
elements. -/
theorem exists_mem_grade_eq (F : Flag α) {a b : α} (ha : a ∈ F) (hb : b ∈ F) {k : ℕ}
    (hak : grade ℕ a ≤ k) (hkb : k ≤ grade ℕ b) : ∃ c ∈ F, grade ℕ c = k := by
  rcases F.le_or_le ha hb with hab | hba
  · -- The flag is itself an order graded by `ℕ`, with the grade of `α`.
    obtain ⟨c, -, hc⟩ :=
      LE.le.exists_mem_Icc_grade_eq (a := (⟨a, ha⟩ : F)) (b := ⟨b, hb⟩) hab hak hkb
    exact ⟨c, c.property, hc⟩
  · exact ⟨a, ha, hak.antisymm (hkb.trans (grade_mono hba))⟩

/-- For `a ≤ b` in an order graded by `ℕ`, a flag of `[a, b]` has exactly one element of each grade
between the grades of `a` and `b`. -/
theorem existsUnique_mem_Icc_grade_eq {a b : α} (F : Flag (Icc a b)) (hab : a ≤ b) {k : ℕ}
    (hak : grade ℕ a ≤ k) (hkb : k ≤ grade ℕ b) : ∃! u, u ∈ F ∧ grade ℕ (u : α) = k := by
  let : GradeOrder ℕ (Icc a b) := .liftRight Subtype.val (Subtype.val_strictMono _) fun x y h ↦
    (OrdConnected.apply_covBy_apply_iff (OrderEmbedding.subtype (· ∈ Icc a b))
      (by simpa [← mem_Icc] using ordConnected_Icc)).2 h
  -- The interval is graded by the restriction of the grade of `α`.
  have hgrade (x : Icc a b) : grade ℕ (x : α) = grade ℕ x := rfl
  have : Fact (a ≤ b) := ⟨hab⟩
  obtain ⟨u, hu, huk⟩ := F.exists_mem_grade_eq (k := k) F.bot_mem F.top_mem
    (by rwa [← hgrade, Icc.coe_bot]) (by rwa [← hgrade, Icc.coe_top])
  simp only [hgrade]
  exact ⟨u, ⟨hu, huk⟩, fun v hv ↦ F.injOn_grade hv.1 hu (hv.2.trans huk.symm)⟩

/-- The image of a flag of `[s, t]` under a monotone map to `[a, b]` that preserves grades and
whose endpoint grades are compatible with those of `s` and `t` is a flag of `[a, b]`. -/
def imageOfGrade {β : Type*} [PartialOrder β] [GradeOrder ℕ β] {s t : α} {a b : β}
    (f : Set.Icc s t →o Set.Icc a b)
    (hf : ∀ x, grade ℕ (f x : β) = grade ℕ (x : α))
    (hsa : grade ℕ s ≤ grade ℕ a) (hbt : grade ℕ b ≤ grade ℕ t)
    (hst : s ≤ t) (F : Flag (Set.Icc s t)) : Flag (Set.Icc a b) :=
  Flag.ofIsChainOfGrade (f '' (F : Set (Set.Icc s t)))
    (F.chain_le.image f) fun k hak hkb => by
      obtain ⟨x, ⟨hxF, hxgrade⟩, -⟩ :=
        F.existsUnique_mem_Icc_grade_eq hst (hsa.trans hak) (hkb.trans hbt)
      exact ⟨f x, ⟨x, hxF, rfl⟩, by rw [hf x, hxgrade]⟩

@[simp, norm_cast]
theorem coe_imageOfGrade {β : Type*} [PartialOrder β] [GradeOrder ℕ β] {s t : α} {a b : β}
    (f : Set.Icc s t →o Set.Icc a b)
    (hf : ∀ x, grade ℕ (f x : β) = grade ℕ (x : α))
    (hsa : grade ℕ s ≤ grade ℕ a) (hbt : grade ℕ b ≤ grade ℕ t)
    (hst : s ≤ t) (F : Flag (Set.Icc s t)) :
    (imageOfGrade f hf hsa hbt hst F : Set (Set.Icc a b)) =
      f '' (F : Set (Set.Icc s t)) := by
  rw [imageOfGrade]
  exact coe_ofIsChainOfGrade _ _ _

@[simp]
theorem mem_imageOfGrade {β : Type*} [PartialOrder β] [GradeOrder ℕ β] {s t : α} {a b : β}
    (f : Set.Icc s t →o Set.Icc a b)
    (hf : ∀ x, grade ℕ (f x : β) = grade ℕ (x : α))
    (hsa : grade ℕ s ≤ grade ℕ a) (hbt : grade ℕ b ≤ grade ℕ t)
    (hst : s ≤ t) (F : Flag (Set.Icc s t)) {y : Icc a b} :
    y ∈ imageOfGrade f hf hsa hbt hst F ↔ ∃ x ∈ F, f x = y := by
  unfold imageOfGrade
  rw [mem_ofIsChainOfGrade]
  rfl

end Flag

/-- If an order graded by `ℕ` contains an infinite ascending chain `f 0 < f 1 < ⋯`, then for every
`m ≥ grade ℕ (f 0)` it contains one whose elements have grades `m, m + 1, m + 2, …`. -/
theorem OrderEmbedding.exists_grade_eq_add [GradeOrder ℕ α] (f : ℕ ↪o α) {m : ℕ}
    (hm : grade ℕ (f 0) ≤ m) : ∃ e : ℕ ↪o α, ∀ n, grade ℕ (e n) = m + n := by
  -- A flag containing the chain has an element of every grade from that of `f 0` on.
  obtain ⟨F, hF⟩ := f.monotone.isChain_range.exists_subset_flag
  have hex (n : ℕ) : ∃ c ∈ F, grade ℕ c = m + n :=
    F.exists_mem_grade_eq (hF (mem_range_self 0)) (hF (mem_range_self (m + n)))
      (hm.trans (Nat.le_add_right m n)) (grade_strictMono.comp f.strictMono).le_apply
  choose e heF he using hex
  exact ⟨.ofMapLEIff e fun i j ↦ (F.chain_le.le_iff_le_of_strictMonoOn
    ((grade_strictMono (𝕆 := ℕ)).strictMonoOn _) (heF i) (heF j)).trans (by simp [he]), he⟩

/-- If a set of elements of `[a, b]` meets every flag of `[a, b]` in exactly one element `u`, then
the number of flags of `[a, b]` is the sum over `u` of the number of flags of `[a, u]` times the
number of flags of `[u, b]`. -/
theorem natCard_flag_Icc_eq_sum_of_existsUnique {α : Type*} [Preorder α] [LocallyFiniteOrder α]
    {a b : α} (p : α → Prop) [DecidablePred p]
    (hp : ∀ F : Flag (Icc a b), ∃! u : Icc a b, u ∈ F ∧ p (u : α)) :
    Nat.card (Flag (Icc a b)) =
      ∑ u ∈ (Finset.Icc a b).filter p,
        Nat.card (Flag (Icc a (u : α))) * Nat.card (Flag (Icc (u : α) b)) := by
  classical
  have : Fintype (Flag (Icc a b)) := .ofFinite _
  let S : Finset α := (Finset.Icc a b).filter p
  let r (u : α) (F : Flag (Icc a b)) : Prop := ∃ hu : u ∈ Icc a b, ⟨u, hu⟩ ∈ F
  calc Nat.card (Flag (Icc a b))
    _ = ∑ F : Flag (Icc a b), #(S.bipartiteBelow r F) := by
      rw [Nat.card_eq_fintype_card, ← Finset.card_univ, Finset.card_eq_sum_ones]
      refine Finset.sum_congr rfl fun F _ ↦ (Finset.card_eq_one_iff_existsUnique.2 ?_).symm
      obtain ⟨u, ⟨huF, hpu⟩, huniq⟩ := hp F
      refine ⟨(u : α), ?_, fun v hv ↦ ?_⟩
      · exact Finset.mem_filter.2
          ⟨Finset.mem_filter.2 ⟨Finset.mem_Icc.2 u.property, hpu⟩, u.property, huF⟩
      · obtain ⟨hvS, hvIcc, hvF⟩ := Finset.mem_filter.1 hv
        obtain ⟨_, hpv⟩ := Finset.mem_filter.1 hvS
        exact congrArg Subtype.val
          (huniq (⟨v, hvIcc⟩ : Icc a b) ⟨by simpa using hvF, hpv⟩)
    _ = ∑ u ∈ S, #(Finset.univ.bipartiteAbove r u) :=
      (Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r).symm
    _ = ∑ u ∈ S,
        Nat.card (Flag (Icc a (u : α))) * Nat.card (Flag (Icc (u : α) b)) := by
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have hu' : a ≤ u ∧ u ≤ b := Finset.mem_Icc.1 (Finset.mem_filter.1 hu).1
      rw [← Flag.natCard_subtype_mem_Icc (⟨u, hu'⟩ : Icc a b), Nat.card_eq_fintype_card,
        Fintype.card_subtype]
      simp [Finset.bipartiteAbove, r, hu']

/-- For `a ≤ b` in a locally finite order graded by `ℕ` and `k` between the grades of `a` and `b`,
the number of flags of `[a, b]` is the sum, over the elements `u` of `[a, b]` of grade `k`, of the
number of flags of `[a, u]` times the number of flags of `[u, b]`. -/
theorem LE.le.natCard_flag_Icc_eq_sum [LocallyFiniteOrder α] [GradeOrder ℕ α] {a b : α}
    (hab : a ≤ b) {k : ℕ} (hak : grade ℕ a ≤ k) (hkb : k ≤ grade ℕ b) :
    Nat.card (Flag (Icc a b)) =
      ∑ u ∈ Finset.Icc a b with grade ℕ u = k,
        Nat.card (Flag (Icc a u)) * Nat.card (Flag (Icc u b)) :=
  natCard_flag_Icc_eq_sum_of_existsUnique (fun u => grade ℕ u = k)
    fun F => F.existsUnique_mem_Icc_grade_eq hab hak hkb

/-- For `a < b` in a locally finite order, the number of flags of `[a, b]` is the sum, over the
elements `u` covering `a`, of the number of flags of `[u, b]`. -/
theorem LT.lt.natCard_flag_Icc_eq_sum_covBy {α : Type*} [PartialOrder α]
    [LocallyFiniteOrder α] {a b : α} (hab : a < b) [DecidablePred (a ⋖ ·)] :
    Nat.card (Flag (Icc a b)) =
      ∑ u ∈ Finset.Icc a b with a ⋖ u, Nat.card (Flag (Icc u b)) := by
  classical
  rw [natCard_flag_Icc_eq_sum_of_existsUnique (fun u => a ⋖ u)
    fun F => F.existsUnique_mem_Icc_covBy hab]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hcov : a ⋖ u := (Finset.mem_filter.1 hu).2
  rw [hcov.wcovBy.natCard_flag_Icc, one_mul]

/-- For an interval `[a, b]` of length two in an order graded by `ℕ`, the flags are determined by
their unique element of the middle grade, so there are as many flags as elements of that grade. -/
theorem LE.le.natCard_flag_Icc_eq_card_filter_grade {α : Type*} [PartialOrder α]
    [LocallyFiniteOrder α] [GradeOrder ℕ α] {a b : α} (hab : a ≤ b)
    (h : grade ℕ b = grade ℕ a + 2) :
    Nat.card (Flag (Icc a b)) = #{u ∈ Finset.Icc a b | grade ℕ u = grade ℕ a + 1} := by
  rw [hab.natCard_flag_Icc_eq_sum (k := grade ℕ a + 1) (by omega) (by omega),
    Finset.sum_filter, Finset.card_filter]
  refine Finset.sum_congr rfl fun u hu => ?_
  split_ifs with hgu
  · obtain ⟨hau, hub⟩ := Finset.mem_Icc.1 hu
    have hgb : grade ℕ b = grade ℕ u + 1 := by omega
    rw [((LE.le.covBy_iff_grade_eq_add_one hau).2 hgu).wcovBy.natCard_flag_Icc,
      ((LE.le.covBy_iff_grade_eq_add_one hub).2 hgb).wcovBy.natCard_flag_Icc, mul_one]
  · rfl
