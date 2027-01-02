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
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`. The double count in `LE.le.natCard_flag_Icc_eq_sum` is
  adapted from `IsBinomialPoset.card_filter_intervalLength_mul` in the same file.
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

/-- A chain of an interval `[a, b]` of an `ℕ`-graded partial order that has an element of every
intermediate grade between `a` and `b` is a flag of `[a, b]`. -/
def ofIsChainOfGrade {a b : α} (C : Set (Icc a b)) (hC : IsChain (· ≤ ·) C)
    (hgrade : ∀ k, grade ℕ a ≤ k → k ≤ grade ℕ b → ∃ x ∈ C, grade ℕ (x : α) = k) :
    Flag (Icc a b) :=
  Flag.ofIsChain C hC fun x hx => by
    obtain ⟨y, hyC, hy⟩ := hgrade (grade ℕ (x : α)) (grade_mono x.property.1)
      (grade_mono x.property.2)
    rcases hx y hyC with hxy | hyx
    · have hval : (x : α) = (y : α) :=
        (show (x : α) ≤ (y : α) from hxy).grade_sub_grade_eq_zero_iff.1 (by omega)
      rw [Subtype.ext hval]
      exact hyC
    · have hval : (y : α) = (x : α) :=
        (show (y : α) ≤ (x : α) from hyx).grade_sub_grade_eq_zero_iff.1 (by omega)
      rw [← Subtype.ext hval]
      exact hyC

@[simp]
theorem mem_ofIsChainOfGrade {a b : α} (C : Set (Icc a b)) (hC : IsChain (· ≤ ·) C)
    (hgrade : ∀ k, grade ℕ a ≤ k → k ≤ grade ℕ b → ∃ x ∈ C, grade ℕ (x : α) = k)
    {x : Icc a b} : x ∈ ofIsChainOfGrade C hC hgrade ↔ x ∈ C := by
  unfold ofIsChainOfGrade
  rw [Flag.mem_ofIsChain]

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

/-- For `a ≤ b` in a locally finite order graded by `ℕ` and `k` between the grades of `a` and `b`,
the number of flags of `[a, b]` is the sum, over the elements `u` of `[a, b]` of grade `k`, of the
number of flags of `[a, u]` times the number of flags of `[u, b]`. -/
theorem LE.le.natCard_flag_Icc_eq_sum [LocallyFiniteOrder α] [GradeOrder ℕ α] {a b : α}
    (hab : a ≤ b) {k : ℕ} (hak : grade ℕ a ≤ k) (hkb : k ≤ grade ℕ b) :
    Nat.card (Flag (Icc a b)) =
      ∑ u ∈ Finset.Icc a b with grade ℕ u = k,
        Nat.card (Flag (Icc a u)) * Nat.card (Flag (Icc u b)) := by
  classical
  have : Fintype (Flag (Icc a b)) := .ofFinite _
  let r (u : α) (F : Flag (Icc a b)) : Prop := ∃ hu : u ∈ Icc a b, ⟨u, hu⟩ ∈ F
  -- Count the pairs of a flag of `[a, b]` and an element of grade `k` of it.
  calc Nat.card (Flag (Icc a b))
    _ = ∑ F : Flag (Icc a b), #({u ∈ Finset.Icc a b | grade ℕ u = k}.bipartiteBelow r F) := by
      rw [Nat.card_eq_fintype_card, ← Finset.card_univ, Finset.card_eq_sum_ones]
      refine Finset.sum_congr rfl fun F _ ↦ (Finset.card_eq_one_iff_existsUnique.2 ?_).symm
      obtain ⟨u, ⟨huF, hu⟩, huniq⟩ := F.existsUnique_mem_Icc_grade_eq hab hak hkb
      refine ⟨u, ?_, fun v hv ↦ ?_⟩
      · exact Finset.mem_filter.2
          ⟨Finset.mem_filter.2 ⟨Finset.mem_Icc.2 u.property, hu⟩, u.property, huF⟩
      · obtain ⟨hv, hv', hvF⟩ := Finset.mem_filter.1 hv
        exact congrArg Subtype.val (huniq ⟨v, hv'⟩ ⟨hvF, (Finset.mem_filter.1 hv).2⟩)
    _ = ∑ u ∈ Finset.Icc a b with grade ℕ u = k, #(Finset.univ.bipartiteAbove r u) :=
      (Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r).symm
    _ = _ := Finset.sum_congr rfl fun u hu ↦ by
      have hu' : a ≤ u ∧ u ≤ b := Finset.mem_Icc.1 (Finset.mem_filter.1 hu).1
      rw [← Flag.natCard_subtype_mem_Icc ⟨u, hu'⟩, Nat.card_eq_fintype_card, Fintype.card_subtype]
      simp [Finset.bipartiteAbove, r, hu']

private lemma existsUnique_covBy_of_flag {α : Type*} [PartialOrder α] [LocallyFiniteOrder α]
    {a b : α} (hab : a < b) (F : Flag (Icc a b)) :
    ∃! x : Icc a b, x ∈ F ∧ a ⋖ (x : α) := by
  have haF : (⟨a, le_rfl, hab.le⟩ : Icc a b) ∈ F :=
    F.mem_iff_forall_le_or_ge.2 fun y _ => Or.inl y.property.1
  obtain hmax | ⟨x, hxF, hax⟩ :=
    IsMaxChain.isMax_or_exists_covBy F.maxChain (Set.toFinite (F : Set (Icc a b))) haF
  · have hba : (⟨b, hab.le, le_rfl⟩ : Icc a b) ≤ ⟨a, le_rfl, hab.le⟩ :=
      hmax (show (⟨a, le_rfl, hab.le⟩ : Icc a b) ≤ ⟨b, hab.le, le_rfl⟩ from hab.le)
    exact ((not_le_of_gt hab) hba).elim
  · have hcov : a ⋖ (x : α) := by
      simpa using (OrdConnected.coe_covBy_coe (s := Set.Icc a b)).2 hax
    refine ⟨x, ⟨hxF, hcov⟩, fun y hy => ?_⟩
    have hval : a ⋖ (y : α) := hy.2
    rcases F.le_or_le hy.1 hxF with hxy | hyx
    · rcases hcov.eq_or_eq hval.le (show (y : α) ≤ (x : α) from hxy) with hya | hyx'
      · exact (hval.lt.ne' hya).elim
      · exact Subtype.ext hyx'
    · rcases hval.eq_or_eq hcov.le (show (x : α) ≤ (y : α) from hyx) with hxa | hxy'
      · exact (hcov.lt.ne' hxa).elim
      · exact Subtype.ext hxy'.symm

/-- For `a < b` in a locally finite order, the number of flags of `[a, b]` is the sum, over the
elements `u` covering `a`, of the number of flags of `[u, b]`. -/
theorem LT.lt.natCard_flag_Icc_eq_sum_covBy {α : Type*} [PartialOrder α]
    [LocallyFiniteOrder α] {a b : α} (hab : a < b) [DecidablePred (a ⋖ ·)] :
    Nat.card (Flag (Icc a b)) =
      ∑ u ∈ Finset.Icc a b with a ⋖ u, Nat.card (Flag (Icc u b)) := by
  classical
  have : Fintype (Flag (Icc a b)) := .ofFinite _
  let S : Finset α := (Finset.Icc a b).filter (fun u => a ⋖ u)
  let r (u : α) (F : Flag (Icc a b)) : Prop := ∃ hu : u ∈ Icc a b, ⟨u, hu⟩ ∈ F
  -- Each flag of `[a, b]` contains exactly one element covering `a`.
  have hatom (F : Flag (Icc a b)) : #(S.bipartiteBelow r F) = 1 := by
    obtain ⟨x, ⟨hxF, hcov⟩, huniq⟩ := existsUnique_covBy_of_flag hab F
    refine Finset.card_eq_one.2 ⟨(x : α), ?_⟩
    ext u
    simp only [Finset.mem_bipartiteBelow, Finset.mem_singleton, S, Finset.mem_filter, r]
    constructor
    · rintro ⟨⟨huIcc, hcovu⟩, ⟨_, huF⟩⟩
      have huSet : u ∈ Set.Icc a b := Finset.mem_Icc.1 huIcc
      exact congrArg Subtype.val (huniq ⟨u, huSet⟩ ⟨by simpa using huF, hcovu⟩)
    · rintro rfl
      exact ⟨⟨Finset.mem_Icc.2 ⟨x.property.1, x.property.2⟩, hcov⟩, x.property,
        by simpa using hxF⟩
  calc Nat.card (Flag (Icc a b))
    _ = ∑ F : Flag (Icc a b), #(S.bipartiteBelow r F) := by
      rw [Nat.card_eq_fintype_card, ← Finset.card_univ, Finset.card_eq_sum_ones]
      exact Finset.sum_congr rfl fun F _ => (hatom F).symm
    _ = ∑ u ∈ S, #(Finset.univ.bipartiteAbove r u) :=
      (Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r).symm
    _ = ∑ u ∈ S, Nat.card (Flag (Icc u b)) := by
      refine Finset.sum_congr rfl fun u hu => ?_
      obtain ⟨huIccFinset, hcov⟩ := Finset.mem_filter.1 hu
      have hu' : u ∈ Set.Icc a b := Finset.mem_Icc.1 huIccFinset
      have hset : Finset.univ.bipartiteAbove r u =
          Finset.univ.filter (fun F : Flag (Icc a b) => (⟨u, hu'⟩ : Icc a b) ∈ F) := by
        ext F
        simp only [Finset.mem_bipartiteAbove, Finset.mem_univ, true_and, Finset.mem_filter, r]
        exact ⟨fun ⟨_, hF⟩ => by simpa using hF, fun hF => ⟨hu', hF⟩⟩
      rw [hset]
      have hcard : #(Finset.univ.filter (fun F : Flag (Icc a b) =>
          (⟨u, hu'⟩ : Icc a b) ∈ F)) = Nat.card (Flag (Icc u b)) := by
        rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
          Flag.natCard_subtype_mem_Icc ⟨u, hu'⟩, hcov.wcovBy.natCard_flag_Icc, one_mul]
      exact hcard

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
