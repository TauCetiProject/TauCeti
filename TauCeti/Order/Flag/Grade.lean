/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Order.Flag.Basic
public import TauCeti.Order.Grade
import TauCeti.Data.Fin.FlagRange
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.SetLike.Fintype
import Mathlib.Order.LatticeIntervals
import TauCeti.Order.Chain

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
open scoped Finset SetRel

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

private abbrev covByRel (α : Type*) [Preorder α] : SetRel α α :=
  {(x, y) : α × α | x ⋖ y}

private lemma covBySeries_head_le_last {α : Type*} [PartialOrder α]
    (q : RelSeries (covByRel α)) : q.head ≤ q.last := by
  let q' : LTSeries α := q.map ⟨id, fun h => (show _ ⋖ _ from h).lt⟩
  have h := q'.head_le_last
  simpa [q'] using h

private lemma covBySeries_length_ne_zero {α : Type*} [PartialOrder α] {a b : α}
    (hab : a < b) (p : RelSeries (covByRel α)) (hp : p.head = a ∧ p.last = b) :
    p.length ≠ 0 := by
  intro h0
  have hh : p.head = p.last := by
    unfold RelSeries.head RelSeries.last
    congr 1
    ext
    simp [h0]
  rw [hp.1, hp.2] at hh
  exact hab.ne hh

private lemma covBySeries_head_step {α : Type*} [PartialOrder α] {a : α}
    (p : RelSeries (covByRel α)) (hlen : p.length ≠ 0) (hp : p.head = a) :
    a ⋖ (p.tail hlen).head := by
  have h := p.step ⟨0, Nat.pos_of_ne_zero hlen⟩
  have h0 : p (Fin.castSucc ⟨0, Nat.pos_of_ne_zero hlen⟩) = a := hp
  have h1 : p (Fin.succ ⟨0, Nat.pos_of_ne_zero hlen⟩) = (p.tail hlen).head := rfl
  rw [h0, h1] at h
  simpa using h

private noncomputable def splitSeries {α : Type*} [PartialOrder α] [LocallyFiniteOrder α]
    {a b : α} (hab : a < b) [DecidablePred (a ⋖ ·)]
    (p : {p : RelSeries (covByRel α) // p.head = a ∧ p.last = b}) :
    Sigma (fun u : {u : α // u ∈ (Finset.Icc a b).filter (fun u => a ⋖ u)} =>
      {q : RelSeries (covByRel α) // q.head = u.val ∧ q.last = b}) := by
  let hlen := covBySeries_length_ne_zero hab p.val p.property
  let q := p.val.tail hlen
  have hcov : a ⋖ q.head := covBySeries_head_step p.val hlen p.property.1
  have hlast : q.last = b := by simp [q, RelSeries.last_tail, p.property.2]
  have hub : q.head ≤ b := by
    have h := covBySeries_head_le_last q
    rwa [hlast] at h
  let u : {u : α // u ∈ (Finset.Icc a b).filter (fun u => a ⋖ u)} :=
    ⟨q.head, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hcov.le, hub⟩, hcov⟩⟩
  exact ⟨u, ⟨q, rfl, hlast⟩⟩

private noncomputable def joinSeries {α : Type*} [PartialOrder α] [LocallyFiniteOrder α]
    {a b : α} [DecidablePred (a ⋖ ·)]
    (x : Sigma (fun u : {u : α // u ∈ (Finset.Icc a b).filter (fun u => a ⋖ u)} =>
      {q : RelSeries (covByRel α) // q.head = u.val ∧ q.last = b})) :
    {p : RelSeries (covByRel α) // p.head = a ∧ p.last = b} := by
  rcases x with ⟨u, q⟩
  have hrel : a ~[covByRel α] q.val.head := by
    have hcov := (Finset.mem_filter.1 u.property).2
    rw [q.property.1]
    exact hcov
  exact ⟨q.val.cons a hrel, by simp [RelSeries.head_cons],
    by rw [RelSeries.last_cons]; exact q.property.2⟩

private theorem joinSeries_splitSeries {α : Type*} [PartialOrder α] [LocallyFiniteOrder α]
    {a b : α} (hab : a < b) [DecidablePred (a ⋖ ·)]
    (p : {p : RelSeries (covByRel α) // p.head = a ∧ p.last = b}) :
    joinSeries (splitSeries hab p) = p := by
  apply Subtype.ext
  dsimp only [joinSeries, splitSeries]
  let hlen := covBySeries_length_ne_zero hab p.val p.property
  have hcons := RelSeries.cons_self_tail (p := p.val) hlen
  simpa [p.property.1] using hcons

private theorem splitSeries_joinSeries {α : Type*} [PartialOrder α] [LocallyFiniteOrder α]
    {a b : α} (hab : a < b) [DecidablePred (a ⋖ ·)]
    (x : Sigma (fun u : {u : α // u ∈ (Finset.Icc a b).filter (fun u => a ⋖ u)} =>
      {q : RelSeries (covByRel α) // q.head = u.val ∧ q.last = b})) :
    splitSeries hab (joinSeries x) = x := by
  rcases x with ⟨u, q⟩
  dsimp only [joinSeries, splitSeries]
  have hrel : a ~[covByRel α] q.val.head := by
    have hcov := (Finset.mem_filter.1 u.property).2
    rw [q.property.1]
    exact hcov
  have hlen : (q.val.cons a hrel).length ≠ 0 := by simp
  have htail : (q.val.cons a hrel).tail hlen = q.val := RelSeries.tail_cons _ _ _
  have huval : ((q.val.cons a hrel).tail hlen).head = u.val := by
    rw [htail]
    exact q.property.1
  refine Sigma.ext ?_ ?_
  · apply Subtype.ext
    exact huval
  · refine (Subtype.heq_iff_coe_eq ?_).2 ?_
    · intro s
      simp only [huval]
    · exact htail

private noncomputable def covBySeriesEquiv {α : Type*} [PartialOrder α] [LocallyFiniteOrder α]
    {a b : α} (hab : a < b) [DecidablePred (a ⋖ ·)] :
    {p : RelSeries (covByRel α) // p.head = a ∧ p.last = b} ≃
      Sigma (fun u : {u : α // u ∈ (Finset.Icc a b).filter (fun u => a ⋖ u)} =>
        {q : RelSeries (covByRel α) // q.head = u.val ∧ q.last = b}) :=
  { toFun := splitSeries hab
    invFun := joinSeries
    left_inv := joinSeries_splitSeries hab
    right_inv := splitSeries_joinSeries hab }

/-- For `a < b` in a locally finite order, the number of flags of `[a, b]` is the sum, over the
elements `u` covering `a`, of the number of flags of `[u, b]`. -/
theorem LT.lt.natCard_flag_Icc_eq_sum_covBy {α : Type*} [PartialOrder α]
    [LocallyFiniteOrder α] {a b : α} (hab : a < b) [DecidablePred (a ⋖ ·)] :
    Nat.card (Flag (Icc a b)) =
      ∑ u ∈ Finset.Icc a b with a ⋖ u, Nat.card (Flag (Icc u b)) := by
  classical
  let S : Finset α := (Finset.Icc a b).filter (fun u => a ⋖ u)
  let P := {p : RelSeries (covByRel α) // p.head = a ∧ p.last = b}
  let Q (u : {u : α // u ∈ S}) := {q : RelSeries (covByRel α) // q.head = u.val ∧ q.last = b}
  have hfinQ : ∀ u : {u : α // u ∈ S}, Finite (Q u) := fun u => by
    have hflag_fin : Finite (Flag (Icc u.val b)) :=
      Finite.of_injective (fun F : Flag (Icc u.val b) => (F : Set (Icc u.val b)))
        (fun F G h => Flag.ext h)
    have hflag_ne : Nonempty (Flag (Icc u.val b)) := by
      have : Fact (u.val ≤ b) := ⟨(Finset.mem_Icc.1 (Finset.mem_filter.1 u.property).1).2⟩
      obtain ⟨s, hs, -⟩ := (IsChain.empty (α := Icc u.val b) (r := (· ≤ ·))).exists_maxChain
      exact ⟨Flag.ofIsMaxChain s hs⟩
    have hpos : Nat.card (Flag (Icc u.val b)) ≠ 0 :=
      Nat.card_ne_zero.2 ⟨hflag_ne, hflag_fin⟩
    have heq : Nat.card (Q u) = Nat.card (Flag (Icc u.val b)) := by
      change Nat.card ↑{q : RelSeries (covByRel α) | q.head = u.val ∧ q.last = b} = _
      exact (TauCeti.natCard_flag_Icc_eq_natCard_relSeries
        (Finset.mem_Icc.1 (Finset.mem_filter.1 u.property).1).2).symm
    exact (Nat.card_ne_zero.1 (by rw [heq]; exact hpos)).2
  rw [TauCeti.natCard_flag_Icc_eq_natCard_relSeries hab.le]
  change Nat.card P = ∑ u ∈ S, Nat.card (Flag (Icc u b))
  rw [Nat.card_congr (covBySeriesEquiv hab)]
  have : ∀ u : {u : α // u ∈ S}, Finite (Q u) := hfinQ
  rw [Nat.card_sigma]
  rw [← Finset.sum_coe_sort S (fun u => Nat.card (Flag (Icc u b)))]
  refine Finset.sum_congr rfl fun u _ => ?_
  exact (TauCeti.natCard_flag_Icc_eq_natCard_relSeries
    (Finset.mem_Icc.1 (Finset.mem_filter.1 u.property).1).2).symm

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
