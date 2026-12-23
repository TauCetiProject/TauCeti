/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Interval.Finset.Defs
public import TauCeti.Order.Partition.Finpartition
public import TauCeti.Data.Finset.Basic

/-!
# Noncrossing partitions

Let `s` be a finite set of positions in a linear order. A finite partition `P` of `s` is
*noncrossing* if there are no positions `a < b < c < d` with `a` and `c` in one part of `P`
and `b` and `d` in a different part. For `s = Finset.univ : Finset (Fin n)` these are the
noncrossing partitions of `n` ordered positions, which index the moment–cumulant formula of free
probability.

The noncrossing partitions of `s`, ordered by refinement, form a finite lattice `NC(s)`. Its
meet is the common refinement of `Finpartition`, its bottom element is the partition into
singletons and its top element is the partition with one part (no parts when `s = ∅`). Its join
is the least noncrossing partition coarser than both arguments; mathematically it can be strictly
coarser than their join among all partitions, which may cross. Mathlib's `Finpartition s` has
only a meet, not a join, so the join in `NC(s)` is characterised by its universal property
(`le_sup_left`, `le_sup_right`, `sup_le`) rather than by a comparison lemma.

## Main definitions

* `Finpartition.IsNoncrossing P` — the finite partition `P` of `s` is noncrossing.
* `TauCeti.NoncrossingPartition s` — the noncrossing partitions of `s`, with the refinement order
  inherited from `Finpartition s`.
* `TauCeti.NoncrossingPartition.restrict σ hB` — the restriction `σ|_B` of a noncrossing
  partition of `s` to a subset `B ⊆ s`.
* `TauCeti.NoncrossingPartition.singletonPartEquiv` — the noncrossing partitions of `s` in which
  `i` forms a part on its own correspond to the noncrossing partitions of `s.erase i`.

## Main results

* `Finpartition.isNoncrossing_bot`, `Finpartition.isNoncrossing_top` — the partitions into
  singletons and into one part are noncrossing.
* `Finpartition.IsNoncrossing.part_eq_part` — in a noncrossing partition, positions
  `a < b < c < d` with `a, c` in one part and `b, d` in one part all lie in one part.
* `Finpartition.IsNoncrossing.inf` — common refinements of noncrossing partitions are
  noncrossing.
* `Finpartition.IsNoncrossing.restrict` — restricting a noncrossing partition of `s` to a subset
  of `s` gives a noncrossing partition.
* `Finpartition.IsNoncrossing.bind` — juxtaposing noncrossing partitions of the parts of a
  noncrossing partition gives a noncrossing partition.
* `Finpartition.IsNoncrossing.extend_singleton` — adding a singleton part to a noncrossing
  partition gives a noncrossing partition.
* `Finpartition.IsNoncrossing.exists_interval_mem_parts` — a noncrossing partition of a nonempty
  set has a part containing every position between two of its elements; hence
  `Finpartition.IsNoncrossing.exists_mem_parts_card_eq_one_or_adjacent` — it has a singleton part
  or a part containing two positions that are adjacent in `s`.
* `Finpartition.IsNoncrossing.le_and_lt_of_mem_part` — for noncrossing `P ≤ Q`, the positions
  from the first position of a part `B` of `P` up to the next position after `B` of the part of `Q`
  containing `B` form a union of parts of `P`.
* `Finpartition.IsNoncrossing.exists_part_eq_union` — merging the parts through two adjacent
  positions of a noncrossing partition gives a noncrossing partition.
* `Finpartition.isNoncrossing_pairPartition`, `Finpartition.isNoncrossing_splitPartition` — the
  partition with one pair part and singletons elsewhere is noncrossing, and so is a cut along
  `C` when `s ∩ C` is convex relative to `s`.
* `TauCeti.NoncrossingPartition.instLattice` — the noncrossing partitions of `s` form a lattice,
  with meets computed in `Finpartition s`; it is bounded, and locally finite so that its
  incidence algebra is available.
* `TauCeti.NoncrossingPartition.univ_eq_bot_top_of_card_le_two` — a set with at most two elements
  has only the finest and coarsest partitions, which differ by
  `TauCeti.NoncrossingPartition.bot_ne_top_of_one_lt_card` once it has two elements; a
  one-element set has a unique noncrossing partition, and
  `TauCeti.NoncrossingPartition.bot_eq_top_iff_card_le_one` says that these two partitions
  coincide exactly for sets with at most one element.
* `TauCeti.NoncrossingPartition.sup_pairPartition_eq_top_iff` — for positions `i ≤ j` adjacent
  in `s`, a noncrossing partition joins with the pair part `{i, j}` to the partition into one part
  exactly when its parts through `i` and `j` cover `s`; the converse direction,
  `TauCeti.NoncrossingPartition.sup_pairPartition_eq_top_of_union_eq`, needs no adjacency.
* `TauCeti.NoncrossingPartition.part_union_eq_of_sup_pairPartition_eq_top` and
  `TauCeti.NoncrossingPartition.splitPartition_mem_erase_top_sup_pairPartition` — for the two first
  positions `m₁ < m₂` of `s`, the noncrossing partitions other than `1̂` joining with the pair part
  `{m₁, m₂}` to `1̂` have distinct parts through `m₁` and `m₂` covering `s`. Any noncrossing split
  separating these positions gives such a partition.
* `TauCeti.NoncrossingPartition.sum_erase_top_eq_sum_splitPartition` — sum over these proper
  partitions by indexing the initial segments of `s.erase m₁` by their last positions.

## References

* A. Nica, R. Speicher, *Lectures on the Combinatorics of Free Probability*, Lecture 9.
* G. Kreweras, *Sur les partitions non croisées d'un cycle*, Discrete Math. 1 (1972), 333–350.
-/

public section

open Finset

namespace Finpartition

variable {α : Type*} [LinearOrder α] {s t : Finset α} {P Q : Finpartition s}

/-- A finite partition of a set of positions in a linear order is *noncrossing* if whenever
`a < b < c < d` with `a, c` in a part `B` and `b, d` in a part `C`, the parts coincide. -/
def IsNoncrossing (P : Finpartition s) : Prop :=
  ∀ B ∈ P.parts, ∀ C ∈ P.parts, ∀ a ∈ B, ∀ b ∈ C, ∀ c ∈ B, ∀ d ∈ C,
    a < b → b < c → c < d → B = C

/-- Unfolds `IsNoncrossing`. -/
theorem isNoncrossing_iff :
    P.IsNoncrossing ↔ ∀ B ∈ P.parts, ∀ C ∈ P.parts, ∀ a ∈ B, ∀ b ∈ C, ∀ c ∈ B, ∀ d ∈ C,
      a < b → b < c → c < d → B = C :=
  Iff.rfl

instance : DecidablePred (IsNoncrossing (s := s)) := fun _ =>
  decidable_of_iff _ isNoncrossing_iff.symm

/-- Noncrossingness in terms of the part `P.part a` containing each position: if `a < b < c < d`
are positions of `s` with `c` in the part of `a` and `d` in the part of `b`, then `a` and `b`
lie in the same part. -/
theorem isNoncrossing_iff_part :
    P.IsNoncrossing ↔ ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ P.part a, ∀ d ∈ P.part b,
      a < b → b < c → c < d → P.part a = P.part b := by
  refine ⟨fun h a ha b hb c hc d hd => h _ (P.part_mem.2 ha) _ (P.part_mem.2 hb) a
    (P.mem_part_self.2 ha) b (P.mem_part_self.2 hb) c hc d hd, fun h B hB C hC a ha b hb c hc d hd
    hab hbc hcd => ?_⟩
  rw [← P.part_eq_of_mem hB ha] at hc
  rw [← P.part_eq_of_mem hC hb] at hd
  rw [← P.part_eq_of_mem hB ha, ← P.part_eq_of_mem hC hb]
  exact h a (P.le hB ha) b (P.le hC hb) c hc d hd hab hbc hcd

/-- In a noncrossing partition, positions `a < b < c < d` with `a, c` in a common part and `b, d`
in a common part all lie in one part. -/
theorem IsNoncrossing.part_eq_part (hP : P.IsNoncrossing) {a b c d : α} (ha : a ∈ s)
    (hb : b ∈ s) (hac : P.part a = P.part c) (hbd : P.part b = P.part d) (hab : a < b)
    (hbc : b < c) (hcd : c < d) : P.part a = P.part b :=
  isNoncrossing_iff_part.1 hP a ha b hb c
    (hac ▸ P.mem_part_self.2 (P.part_nonempty.1 (hac ▸ P.part_nonempty.2 ha))) d
    (hbd ▸ P.mem_part_self.2 (P.part_nonempty.1 (hbd ▸ P.part_nonempty.2 hb))) hab hbc hcd

/-- The partition into singletons is noncrossing. -/
@[simp]
theorem isNoncrossing_bot : (⊥ : Finpartition s).IsNoncrossing := by
  intro B hB C _ a ha b _ c hc _ _ hab hbc _
  obtain ⟨x, -, rfl⟩ := mem_bot_iff.1 hB
  rw [mem_singleton] at ha hc
  subst ha hc
  exact absurd (hab.trans hbc) (lt_irrefl _)

/-- The partition with at most one part is noncrossing. -/
@[simp]
theorem isNoncrossing_top : (⊤ : Finpartition s).IsNoncrossing :=
  fun _ hB _ hC _ _ _ _ _ _ _ _ _ _ _ => parts_top_subsingleton s hB hC

/-- Common refinements of noncrossing partitions are noncrossing. -/
theorem IsNoncrossing.inf (hP : P.IsNoncrossing) (hQ : Q.IsNoncrossing) :
    (P ⊓ Q).IsNoncrossing := by
  intro B hB C hC a ha b hb c hc d hd hab hbc hcd
  simp only [parts_inf, mem_erase, mem_image, mem_product, Prod.exists] at hB hC
  obtain ⟨-, B₁, B₂, ⟨hB₁, hB₂⟩, rfl⟩ := hB
  obtain ⟨-, C₁, C₂, ⟨hC₁, hC₂⟩, rfl⟩ := hC
  rw [mem_inter] at ha hb hc hd
  rw [hP B₁ hB₁ C₁ hC₁ a ha.1 b hb.1 c hc.1 d hd.1 hab hbc hcd,
    hQ B₂ hB₂ C₂ hC₂ a ha.2 b hb.2 c hc.2 d hd.2 hab hbc hcd]

/-- Restricting a noncrossing partition of `s` to a subset `t ⊆ s`, by intersecting each part
with `t`, gives a noncrossing partition of `t`. -/
theorem IsNoncrossing.restrict (hP : P.IsNoncrossing) (hts : t ≤ s) :
    (P.restrict hts).IsNoncrossing := by
  intro B hB C hC a ha b hb c hc d hd hab hbc hcd
  simp only [parts_restrict, mem_erase, mem_image] at hB hC
  obtain ⟨-, B, hB, rfl⟩ := hB
  obtain ⟨-, C, hC, rfl⟩ := hC
  rw [mem_inter] at ha hb hc hd
  rw [hP B hB C hC a ha.1 b hb.1 c hc.1 d hd.1 hab hbc hcd]

/-- Juxtaposing noncrossing partitions of the parts of a noncrossing partition gives a noncrossing
partition. -/
theorem IsNoncrossing.bind {Q : ∀ B ∈ P.parts, Finpartition B} (hP : P.IsNoncrossing)
    (hQ : ∀ B hB, (Q B hB).IsNoncrossing) : (P.bind Q).IsNoncrossing := by
  refine isNoncrossing_iff.2 fun X hX Y hY a ha b hb c hc d hd hab hbc hcd => ?_
  obtain ⟨B, hB, hXB⟩ := mem_bind.1 hX
  obtain ⟨C, hC, hYC⟩ := mem_bind.1 hY
  obtain rfl := isNoncrossing_iff.1 hP B hB C hC a ((Q B hB).le hXB ha) b ((Q C hC).le hYC hb) c
    ((Q B hB).le hXB hc) d ((Q C hC).le hYC hd) hab hbc hcd
  exact isNoncrossing_iff.1 (hQ B hB) X hXB Y hYC a ha b hb c hc d hd hab hbc hcd

/-- Adding a singleton part to a noncrossing partition gives a noncrossing partition. -/
theorem IsNoncrossing.extend_singleton {P : Finpartition t} (hP : P.IsNoncrossing) {i : α}
    (hi : ({i} : Finset α) ≠ ⊥) (hti : Disjoint t {i}) (hts : t ⊔ {i} = s) :
    (P.extend hi hti hts).IsNoncrossing := by
  intro B hB C hC a ha b hb c hc d hd hab hbc hcd
  rw [extend_parts, mem_insert] at hB hC
  obtain rfl | hB := hB
  · rw [mem_singleton] at ha hc
    exact absurd (hab.trans hbc) (ha ▸ hc ▸ lt_irrefl i)
  obtain rfl | hC := hC
  · rw [mem_singleton] at hb hd
    exact absurd (hbc.trans hcd) (hb ▸ hd ▸ lt_irrefl i)
  exact hP B hB C hC a ha b hb c hc d hd hab hbc hcd

/-- A noncrossing partition of a nonempty set has an *interval part*: a part containing every
position of `s` that lies between two of its elements. -/
theorem IsNoncrossing.exists_interval_mem_parts (hP : P.IsNoncrossing) (hs : s.Nonempty) :
    ∃ B ∈ P.parts, ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ s, x < z → z < y → z ∈ B := by
  -- A part `B` with the fewest positions of `s` strictly between two of its elements.
  obtain ⟨B, hB, hmin⟩ := P.parts.exists_min_image
    (fun B => #{z ∈ s | ∃ x ∈ B, ∃ y ∈ B, x < z ∧ z < y}) (P.parts_nonempty hs.ne_empty)
  refine ⟨B, hB, fun x hx y hy z hz hxz hzy => by_contra fun hzB => ?_⟩
  have hxs := P.le hB hx
  have hxy : P.part x = P.part y := by
    rw [P.part_eq_of_mem hB hx, P.part_eq_of_mem hB hy]
  have hzx : P.part z ≠ P.part x := fun h => hzB (P.part_eq_of_mem hB hx ▸ h ▸ P.mem_part_self.2 hz)
  -- The part `C` through `z` lies strictly between `x` and `y`, so fewer positions lie inside `C`.
  have hbetween : ∀ w ∈ P.part z, x < w ∧ w < y := by
    intro w hw
    have hws : w ∈ s := P.part_subset z hw
    have hwz : P.part w = P.part z := P.part_eq_of_mem (P.part_mem.2 hz) hw
    refine ⟨lt_of_not_ge fun hwx => ?_, lt_of_not_ge fun hyw => ?_⟩
    · obtain rfl | hwx := hwx.eq_or_lt
      · exact hzx hwz.symm
      exact hzx (hwz.symm.trans (hP.part_eq_part hws hxs hwz hxy hwx hxz hzy))
    · obtain rfl | hyw := hyw.eq_or_lt
      · exact hzx (hwz.symm.trans hxy.symm)
      exact hzx (hP.part_eq_part hxs hz hxy hwz.symm hxz hzy hyw).symm
  have hCne : (P.part z).Nonempty := ⟨z, P.mem_part_self.2 hz⟩
  refine (hmin _ (P.part_mem.2 hz)).not_gt (card_lt_card ?_)
  refine ssubset_iff_of_subset (fun w hw => ?_) |>.2 ⟨(P.part z).min' hCne, ?_, ?_⟩
  · simp only [mem_filter] at hw ⊢
    obtain ⟨hws, u, hu, v, hv, huw, hwv⟩ := hw
    exact ⟨hws, x, hx, y, hy, (hbetween u hu).1.trans huw, hwv.trans (hbetween v hv).2⟩
  · have hm := (P.part z).min'_mem hCne
    exact mem_filter.2 ⟨P.part_subset z hm, x, hx, y, hy, hbetween _ hm⟩
  · simp only [mem_filter, not_and, not_exists]
    exact fun _ u hu _ _ hum _ => (hum.not_ge ((P.part z).min'_le u hu)).elim

/-- A noncrossing partition of a nonempty set has a part that is a singleton or that contains two
positions with no position of `s` strictly between them. -/
theorem IsNoncrossing.exists_mem_parts_card_eq_one_or_adjacent (hP : P.IsNoncrossing)
    (hs : s.Nonempty) :
    ∃ B ∈ P.parts, #B = 1 ∨ ∃ x ∈ B, ∃ y ∈ B, x < y ∧ ∀ z ∈ s, z ≤ x ∨ y ≤ z := by
  obtain ⟨B, hB, hint⟩ := hP.exists_interval_mem_parts hs
  refine ⟨B, hB, ?_⟩
  obtain ⟨x, rfl⟩ | hnt := (P.nonempty_of_mem_parts hB).exists_eq_singleton_or_nontrivial
  · exact Or.inl (card_singleton x)
  -- The two smallest elements of an interval part are adjacent in `s`.
  have hne : (B.erase (B.min' (P.nonempty_of_mem_parts hB))).Nonempty := by
    rw [← card_pos, card_erase_of_mem (B.min'_mem _)]
    have := one_lt_card_iff_nontrivial.2 hnt
    omega
  have hy := mem_erase.1 ((B.erase _).min'_mem hne)
  refine Or.inr ⟨_, B.min'_mem _, _, hy.2, lt_of_le_of_ne (B.min'_le _ hy.2) (Ne.symm hy.1),
    fun z hz => ?_⟩
  by_contra! h
  have hzB := hint _ (B.min'_mem _) _ hy.2 z hz h.1 h.2
  exact h.2.not_ge ((B.erase _).min'_le z (mem_erase.2 ⟨h.1.ne', hzB⟩))

/-- Let `P ≤ Q` be noncrossing partitions, let `m` and `M` be the first and the last position of
the part of `P` through `m`, and let `t` be the first position after `M` of the part of `Q` through
`m`. Then `[m, t)` is a union of parts of `P`: a part of `P` leaving it would cross the part of `P`
through `m` or the part of `Q` through `m`. -/
theorem IsNoncrossing.le_and_lt_of_mem_part (hP : P.IsNoncrossing) (hQ : Q.IsNoncrossing)
    (hPQ : P ≤ Q) {m M t : α} (hM : M ∈ P.part m) (hmin : ∀ z ∈ P.part m, m ≤ z)
    (hmax : ∀ z ∈ P.part m, z ≤ M) (ht : t ∈ Q.part m) (hMt : M < t)
    (htmin : ∀ z ∈ Q.part m, M < z → t ≤ z) {a b : α} (hb : b ∈ P.part a) (hma : m ≤ a)
    (hat : a < t) : m ≤ b ∧ b < t := by
  have hm : m ∈ s := P.part_nonempty.1 ⟨M, hM⟩
  have has : a ∈ s := P.part_nonempty.1 ⟨b, hb⟩
  have hbs : b ∈ s := P.part_subset a hb
  have hMs : M ∈ s := P.part_subset m hM
  have hba : P.part b = P.part a := (P.mem_part_iff_part_eq_part hbs has).1 hb
  have hMm : P.part M = P.part m := (P.mem_part_iff_part_eq_part hMs hm).1 hM
  by_cases haB : P.part a = P.part m
  · have hbB : b ∈ P.part m := (P.mem_part_iff_part_eq_part hbs hm).2 (hba.trans haB)
    exact ⟨hmin b hbB, (hmax b hbB).trans_lt hMt⟩
  by_cases haM : a ≤ M
  · -- `m < a < M`, so the part of `P` through `a` stays in `(m, M)`.
    have hma' : m < a := lt_of_le_of_ne hma fun h => haB (h ▸ rfl)
    have haM' : a < M := lt_of_le_of_ne haM fun h => haB (h ▸ hMm)
    refine ⟨le_of_not_gt fun hbm => haB ?_, lt_of_le_of_lt (le_of_not_gt fun hMb => haB ?_) hMt⟩
    · rw [← hba, hP.part_eq_part hbs hm hba hMm.symm hbm hma' haM']
    · exact (hP.part_eq_part hm has hMm.symm hba.symm hma' haM' hMb).symm
  · -- `M < a < t`, so `a` lies outside the part of `Q` through `m`, and the part of `Q` through `a`
    -- stays in `(M, t)`.
    replace haM := lt_of_not_ge haM
    have hQa : Q.part a ≠ Q.part m := fun h =>
      (htmin a ((Q.mem_part_iff_part_eq_part has hm).2 h) haM).not_gt hat
    have hba' : Q.part b = Q.part a := (Q.mem_part_iff_part_eq_part hbs has).1 (part_mono hPQ a hb)
    have hQM : Q.part M = Q.part m := (Q.mem_part_iff_part_eq_part hMs hm).1 (part_mono hPQ m hM)
    have hQt : Q.part t = Q.part m := (Q.mem_part_iff_part_eq_part (Q.part_subset m ht) hm).1 ht
    refine ⟨(hmin M hM).trans (lt_of_not_ge fun hbM => hQa ?_).le, lt_of_not_ge fun htb => hQa ?_⟩
    · rcases hbM.lt_or_eq with hbM | rfl
      · rw [← hba', hQ.part_eq_part hbs hMs hba' (hQM.trans hQt.symm) hbM haM hat, hQM]
      · rw [← hba', hQM]
    · rcases htb.lt_or_eq with htb | rfl
      · rw [← hQ.part_eq_part hMs has (hQM.trans hQt.symm) hba'.symm haM hat htb, hQM]
      · rw [← hba', hQt]

/-- In a noncrossing partition, let the part through `y` differ from the parts through `p` and
`q` and lie entirely before both or after both of `p` and `q`. Then it does not cross the union of
the parts through `p` and `q`: no `u < y < v` with `u` in the part of `p` and `v` in the part of `q`
can have a position `w` in the part of `y` outside `[u, v]`. -/
private theorem IsNoncrossing.false_of_lt_of_lt (hP : P.IsNoncrossing) {p q u v y w : α}
    (hu : u ∈ P.part p) (hv : v ∈ P.part q) (hw : w ∈ P.part y) (hyp : P.part y ≠ P.part p)
    (hyq : P.part y ≠ P.part q) (hD : ∀ z ∈ P.part y, z < p ∧ z < q ∨ p < z ∧ q < z)
    (huy : u < y) (hyv : y < v) (hw' : w < u ∨ v < w) : False := by
  have hp : p ∈ s := P.part_nonempty.1 ⟨u, hu⟩
  have hq : q ∈ s := P.part_nonempty.1 ⟨v, hv⟩
  have hy : y ∈ s := P.part_nonempty.1 ⟨w, hw⟩
  have hus := P.part_subset p hu
  have hws := P.part_subset y hw
  have hup : P.part u = P.part p := P.part_eq_of_mem (P.part_mem.2 hp) hu
  have hvq : P.part v = P.part q := P.part_eq_of_mem (P.part_mem.2 hq) hv
  have hwy : P.part w = P.part y := P.part_eq_of_mem (P.part_mem.2 hy) hw
  rcases hD y (P.mem_part_self.2 hy) with ⟨hyp', -⟩ | ⟨-, hqy⟩
  · rcases hw' with hwu | hvw
    · exact hyp (hwy.symm.trans ((hP.part_eq_part hws hus hwy hup hwu huy hyp').trans hup))
    · rcases hD w hw with ⟨-, hwq⟩ | ⟨hpw, -⟩
      · exact hyq ((hP.part_eq_part hy (P.part_subset q hv) hwy.symm hvq hyv hvw hwq).trans hvq)
      · exact hyp ((hP.part_eq_part hus hy hup hwy.symm huy hyp' hpw).symm.trans hup)
  · rcases hw' with hwu | hvw
    · rcases hD w hw with ⟨-, hwq⟩ | ⟨hpw, -⟩
      · exact hyq (hwy.symm.trans (hP.part_eq_part hws hq hwy hvq.symm hwq hqy hyv))
      · exact hyp ((hP.part_eq_part hp hws hup.symm hwy hpw hwu huy).trans hwy).symm
    · exact hyq (hP.part_eq_part hq hy hvq.symm hwy.symm hqy hyv hvw).symm

/-- In a noncrossing partition, let `i ≤ j` be positions of `s` with no position of `s` strictly
between them. The part through a position `y` outside the union of the parts through `i` and `j`
does not cross that union: no `u < y < v` with `u` and `v` in the union can have a position `w`
in the part of `y` outside `[u, v]`. -/
private theorem IsNoncrossing.false_of_mem_union (hP : P.IsNoncrossing) {i j : α} (hi : i ∈ s)
    (hj : j ∈ s) (hij : i ≤ j) (hadj : ∀ z ∈ s, z ≤ i ∨ j ≤ z) {u v y w : α}
    (hu : u ∈ P.part i ∪ P.part j) (hv : v ∈ P.part i ∪ P.part j) (hy : y ∈ s)
    (hyM : y ∉ P.part i ∪ P.part j) (hw : w ∈ P.part y) (huy : u < y) (hyv : y < v)
    (hw' : w < u ∨ v < w) : False := by
  have hpart : ∀ {x}, x ∈ P.part i ∪ P.part j → ∃ p, (p = i ∨ p = j) ∧ x ∈ P.part p := by
    intro x hx
    rcases mem_union.1 hx with hx | hx
    exacts [⟨i, Or.inl rfl, hx⟩, ⟨j, Or.inr rfl, hx⟩]
  obtain ⟨p, hp, hup⟩ := hpart hu
  obtain ⟨q, hq, hvq⟩ := hpart hv
  have hne : ∀ {p}, p = i ∨ p = j → P.part y ≠ P.part p := by
    rintro p (rfl | rfl) h
    exacts [hyM (mem_union_left _ ((P.mem_part_iff_part_eq_part hy hi).2 h)),
      hyM (mem_union_right _ ((P.mem_part_iff_part_eq_part hy hj).2 h))]
  -- The part through `y` avoids `i` and `j`, so it lies before `i` or after `j`.
  refine hP.false_of_lt_of_lt hup hvq hw (hne hp) (hne hq) (fun z hz => ?_) huy hyv hw'
  have hzy : P.part z = P.part y := P.part_eq_of_mem (P.part_mem.2 hy) hz
  have hzi : z ≠ i := fun h => hne (Or.inl rfl) (hzy.symm.trans (h ▸ rfl))
  have hzj : z ≠ j := fun h => hne (Or.inr rfl) (hzy.symm.trans (h ▸ rfl))
  rcases hadj z (P.part_subset y hz) with hz' | hz'
  · have hzi' := lt_of_le_of_ne hz' hzi
    have hzj' := hzi'.trans_le hij
    left
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> exact ⟨‹_›, ‹_›⟩
  · have hzj' := lt_of_le_of_ne hz' (Ne.symm hzj)
    have hzi' := hij.trans_lt hzj'
    right
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> exact ⟨‹_›, ‹_›⟩

/-- Merging the parts through two adjacent positions `i ≤ j` of a noncrossing partition `P` keeps
it noncrossing: a partition `Q` in which two positions share a part exactly when they lie in a
common part of `P` or both lie in the union of the parts through `i` and `j` is noncrossing. -/
private theorem IsNoncrossing.of_mem_part_iff (hP : P.IsNoncrossing) {i j : α} (hi : i ∈ s)
    (hj : j ∈ s) (hij : i ≤ j) (hadj : ∀ z ∈ s, z ≤ i ∨ j ≤ z) {Q : Finpartition s}
    (hQ : ∀ {x y}, y ∈ Q.part x ↔ x ∈ s ∧ y ∈ s ∧
      (P.part x = P.part y ∨ x ∈ P.part i ∪ P.part j ∧ y ∈ P.part i ∪ P.part j)) :
    Q.IsNoncrossing := by
  refine isNoncrossing_iff_part.2 fun a ha b hb c hc d hd hab hbc hcd => ?_
  obtain ⟨-, hcs, hac⟩ := hQ.1 hc
  obtain ⟨-, hds, hbd⟩ := hQ.1 hd
  refine (Q.mem_part_iff_part_eq_part ha hb).1 (hQ.2 ⟨hb, ha, ?_⟩)
  -- Unless `a` and `b` both lie in the merged part, each of the pairs `a, c` and `b, d` lies in a
  -- part of `P` or in the merged part; a crossing would cross `P` or the merged part.
  by_cases habM : b ∈ P.part i ∪ P.part j ∧ a ∈ P.part i ∪ P.part j
  · exact Or.inr habM
  rcases hac with hac | ⟨haM, hcM⟩ <;> rcases hbd with hbd | ⟨hbM, hdM⟩
  · exact Or.inl (hP.part_eq_part ha hb hac hbd hab hbc hcd).symm
  · have haM : a ∉ P.part i ∪ P.part j := fun haM => habM ⟨hbM, haM⟩
    refine (hP.false_of_mem_union hi hj hij hadj hbM hdM hcs ?_ ?_ hbc hcd (Or.inl hab)).elim
    · rwa [P.mem_part_union_part_iff hi hj, ← hac, ← P.mem_part_union_part_iff hi hj]
    · exact P.mem_part_iff_part_eq_part ha hcs |>.2 hac
  · have hbM : b ∉ P.part i ∪ P.part j := fun hbM => habM ⟨hbM, haM⟩
    exact (hP.false_of_mem_union hi hj hij hadj haM hcM hb hbM
      (P.mem_part_iff_part_eq_part hds hb |>.2 hbd.symm) hab hbc (Or.inr hcd)).elim
  · exact Or.inr ⟨hbM, haM⟩


/-- Merging the parts through two positions `i ≤ j` of `s` with no position of `s` strictly
between them keeps a noncrossing partition noncrossing: there is a coarser noncrossing partition
whose part through `i` is the union of the parts through `i` and `j`. (If `j ∉ s`, its part is
empty and `P` itself works.) -/
theorem IsNoncrossing.exists_part_eq_union (hP : P.IsNoncrossing) {i j : α} (hi : i ∈ s)
    (hij : i ≤ j) (hadj : ∀ z ∈ s, z ≤ i ∨ j ≤ z) :
    ∃ Q : Finpartition s, Q.IsNoncrossing ∧ P ≤ Q ∧ Q.part i = P.part i ∪ P.part j := by
  classical
  by_cases hj : j ∈ s
  swap
  · -- the part through a position outside `s` is empty
    exact ⟨P, hP, le_rfl, by rw [(P.part_eq_empty).2 hj, union_empty]⟩
  -- Label each position by its part, relabelling the part through `j` as the part through `i`.
  let key : α → Finset α := fun x => if P.part x = P.part j then P.part i else P.part x
  let Q := ofSetSetoid (Setoid.ker key) s
  have hkey : ∀ {x y}, key x = key y ↔
      P.part x = P.part y ∨ x ∈ P.part i ∪ P.part j ∧ y ∈ P.part i ∪ P.part j := by
    intro x y
    rw [P.mem_part_union_part_iff hi hj, P.mem_part_union_part_iff hi hj]
    simp only [key]
    split_ifs <;> grind
  have hQ : ∀ {x y}, y ∈ Q.part x ↔ x ∈ s ∧ y ∈ s ∧
      (P.part x = P.part y ∨ x ∈ P.part i ∪ P.part j ∧ y ∈ P.part i ∪ P.part j) := fun {x y} => by
    rw [mem_part_ofSetSetoid_iff_rel, Setoid.ker_def]
    exact and_congr_right fun _ => and_congr_right fun _ => hkey
  refine ⟨Q, hP.of_mem_part_iff hi hj hij hadj hQ, ?_, ?_⟩
  · refine fun B hB => ?_
    obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts hB
    refine ⟨Q.part x, Q.part_mem.2 (P.le hB hx), fun y hy => hQ.2 ⟨P.le hB hx, P.le hB hy, ?_⟩⟩
    exact Or.inl ((P.part_eq_of_mem hB hx).trans (P.part_eq_of_mem hB hy).symm)
  · ext x
    rw [hQ]
    refine ⟨fun ⟨_, hx, h⟩ => ?_, fun h => ?_⟩
    · rcases h with h | ⟨-, h⟩
      · exact mem_union_left _ (h ▸ P.mem_part_self.2 hx)
      · exact h
    · have hxs : x ∈ s := by
        rcases mem_union.1 h with h | h <;> exact P.part_subset _ h
      exact ⟨hi, hxs, Or.inr ⟨mem_union_left _ (P.mem_part_self.2 hi), h⟩⟩

/-- The partition with one pair part `{i, j}` and singletons elsewhere is noncrossing. -/
theorem isNoncrossing_pairPartition {i j : α} (hij : {i, j} ⊆ s) :
    (pairPartition s i j hij).IsNoncrossing :=
  isNoncrossing_iff.2 fun _ hB _ hC _ ha _ hb _ hc _ hd hab hbc hcd =>
    (eq_pair_of_mem_parts_pairPartition hB ha hc (hab.trans hbc).ne).trans
      (eq_pair_of_mem_parts_pairPartition hC hb hd (hbc.trans hcd).ne).symm

/-- Cutting `s` along `C` gives a noncrossing partition if `s ∩ C` contains every position of `s`
between two of its elements. Points of `C` outside `s` impose no condition. -/
theorem isNoncrossing_splitPartition {C : Finset α}
    (hconv : ∀ a ∈ s ∩ C, ∀ c ∈ s ∩ C, ∀ b ∈ s, a < b → b < c → b ∈ C) :
    (splitPartition s C).IsNoncrossing := by
  refine isNoncrossing_iff_part.2 fun a ha b hb c hc d hd hab hbc hcd => ?_
  by_cases haC : a ∈ C <;> by_cases hbC : b ∈ C
  · rw [part_splitPartition_of_mem ha haC, part_splitPartition_of_mem hb hbC]
  · rw [part_splitPartition_of_mem ha haC] at hc
    exact absurd (hconv a (mem_inter.2 ⟨ha, haC⟩) c hc b hb hab hbc) hbC
  · rw [part_splitPartition_of_mem hb hbC] at hd
    rw [part_splitPartition_of_notMem ha haC] at hc
    obtain ⟨hcs, hcC⟩ := mem_sdiff.1 hc
    exact absurd (hconv b (mem_inter.2 ⟨hb, hbC⟩) d hd c hcs hbc hcd) hcC
  · rw [part_splitPartition_of_notMem ha haC, part_splitPartition_of_notMem hb hbC]

/-- If `m` is a lower bound of `s`, splitting off the positions of `s.erase m` up to `y` gives a
noncrossing partition of `s`. -/
theorem isNoncrossing_splitPartition_filter_erase_le {m : α} (hmin : ∀ z ∈ s, m ≤ z) (y : α) :
    (splitPartition s {z ∈ s.erase m | z ≤ y}).IsNoncrossing :=
  isNoncrossing_splitPartition fun a ha c hc =>
    convex_filter_erase_le hmin y a (mem_inter.1 ha).2 c (mem_inter.1 hc).2

end Finpartition

namespace TauCeti

variable {α : Type*} [LinearOrder α] {s : Finset α}

variable (s) in
/-- The noncrossing partitions of a finite set `s` of positions in a linear order, ordered by
refinement. For `s = Finset.univ : Finset (Fin n)` this is the lattice `NC(n)` of noncrossing
partitions of `n` ordered positions. -/
abbrev NoncrossingPartition : Type _ :=
  {P : Finpartition s // P.IsNoncrossing}

namespace NoncrossingPartition

/-- The noncrossing partitions of `s` form a lattice. The meet is the common refinement, and the
join of `P` and `Q` is the meet of all noncrossing partitions coarser than both. -/
instance instLattice : Lattice (NoncrossingPartition s) where
  __ := Subtype.partialOrder _
  inf P Q := ⟨P.val ⊓ Q.val, P.property.inf Q.property⟩
  inf_le_left _ _ := inf_le_left (α := Finpartition s)
  inf_le_right _ _ := inf_le_right (α := Finpartition s)
  le_inf _ _ _ := le_inf (α := Finpartition s)
  sup P Q :=
    ⟨(univ.filter fun R : Finpartition s => R.IsNoncrossing ∧ P.val ≤ R ∧ Q.val ≤ R).inf id,
      Finset.inf_induction Finpartition.isNoncrossing_top (fun _ h₁ _ h₂ => h₁.inf h₂)
        fun _ hR => (mem_filter.1 hR).2.1⟩
  le_sup_left _ _ :=
    Subtype.coe_le_coe.1 <| Finset.le_inf fun _ hR => (mem_filter.1 hR).2.2.1
  le_sup_right _ _ :=
    Subtype.coe_le_coe.1 <| Finset.le_inf fun _ hR => (mem_filter.1 hR).2.2.2
  sup_le _ _ R hPR hQR :=
    Subtype.coe_le_coe.1 <| Finset.inf_le (f := id) (mem_filter.2 ⟨mem_univ R.val, R.property, hPR,
        hQR⟩)

instance : BoundedOrder (NoncrossingPartition s) where
  __ := Subtype.orderBot Finpartition.isNoncrossing_bot
  __ := Subtype.orderTop Finpartition.isNoncrossing_top

/-- The meet of noncrossing partitions is their meet as partitions. -/
@[simp, norm_cast]
theorem coe_inf (P Q : NoncrossingPartition s) :
    ((P ⊓ Q : NoncrossingPartition s) : Finpartition s) = (P : Finpartition s) ⊓ Q :=
  rfl

/-- The least noncrossing partition is the least partition. -/
@[simp, norm_cast]
theorem coe_bot : ((⊥ : NoncrossingPartition s) : Finpartition s) = ⊥ :=
  rfl

/-- The greatest noncrossing partition is the greatest partition. -/
@[simp, norm_cast]
theorem coe_top : ((⊤ : NoncrossingPartition s) : Finpartition s) = ⊤ :=
  rfl

/-- The restriction `σ|_B` of a noncrossing partition `σ` of `s` to a subset `B` of `s`: its parts
are the nonempty traces on `B` of the parts of `σ`. -/
def restrict (σ : NoncrossingPartition s) {B : Finset α} (hB : B ≤ s) : NoncrossingPartition B :=
  ⟨σ.val.restrict hB, σ.property.restrict hB⟩

@[simp, norm_cast]
theorem coe_restrict (σ : NoncrossingPartition s) {B : Finset α} (hB : B ≤ s) :
    ((σ.restrict hB : NoncrossingPartition B) : Finpartition B) =
      (σ : Finpartition s).restrict hB :=
  (rfl)

/-- Restriction to a subset is monotone. -/
theorem restrict_mono {σ τ : NoncrossingPartition s} {B : Finset α} (hB : B ≤ s) (h : σ ≤ τ) :
    σ.restrict hB ≤ τ.restrict hB := by
  rw [← Subtype.coe_le_coe, coe_restrict, coe_restrict]
  exact Finpartition.restrict_mono hB h

/-- The restriction of the partition into one part is the partition into one part. -/
@[simp]
theorem restrict_top {B : Finset α} (hB : B ≤ s) : (⊤ : NoncrossingPartition s).restrict hB = ⊤ :=
  Subtype.ext <| (coe_restrict _ hB).trans (Finpartition.restrict_top hB)

/-- The restriction of the partition into singletons is the partition into singletons. -/
@[simp]
theorem restrict_bot {B : Finset α} (hB : B ≤ s) : (⊥ : NoncrossingPartition s).restrict hB = ⊥ :=
  Subtype.ext <| (coe_restrict _ hB).trans (Finpartition.restrict_bot hB)

/-- The restriction of a noncrossing partition to one of its parts is the partition of that part
into one part. -/
@[simp]
theorem restrict_of_mem_parts (π : NoncrossingPartition s) {B : Finset α}
    (hB : B ∈ π.val.parts) : π.restrict (π.val.le hB) = ⊤ :=
  Subtype.ext <| (coe_restrict π _).trans (Finpartition.restrict_of_mem_parts hB)

/-- The noncrossing partitions of `s` form a finite poset with decidable order, hence a locally
finite order; this makes its incidence algebra, with its zeta and Möbius functions, available. -/
instance : LocallyFiniteOrder (NoncrossingPartition s) :=
  letI := decidableLTOfDecidableLE (α := NoncrossingPartition s)
  Fintype.toLocallyFiniteOrder

/-- A noncrossing partition of the empty set is the partition into no parts. -/
theorem eq_bot_of_eq_empty (hs : s = ∅) (P : NoncrossingPartition s) : P = ⊥ := by
  rw [← Finset.bot_eq_empty] at hs
  subst hs
  exact Subtype.ext (Subsingleton.elim _ _)

/-- The partition of the empty set into no parts is its only noncrossing partition. -/
instance : Unique (NoncrossingPartition (∅ : Finset α)) where
  default := ⊥
  uniq := eq_bot_of_eq_empty rfl

/-- Over an empty type of positions, such as `Fin 0`, the partition into no parts is the only
noncrossing partition; in particular `NC(0)` has a single element. -/
instance [IsEmpty α] : Unique (NoncrossingPartition s) where
  default := ⊥
  uniq := eq_bot_of_eq_empty s.eq_empty_of_isEmpty

/-- The partition of a one-element set into its single part is its only noncrossing
partition. -/
instance (i : α) : Unique (NoncrossingPartition ({i} : Finset α)) where
  default := ⊥
  uniq P := le_bot_iff.1 <| le_top.trans_eq <| Subtype.ext <| Finpartition.ext <| by
    simp [Finpartition.parts_top (singleton_nonempty i).ne_empty]

/-- If `s` has at least two elements, the partition into singletons and the partition into one
part are different noncrossing partitions of `s`. -/
theorem bot_ne_top_of_one_lt_card (hs : 1 < #s) : (⊥ : NoncrossingPartition s) ≠ ⊤ := fun h => by
  have := congrArg (fun P : NoncrossingPartition s => #P.val.parts) h
  simp only [coe_bot, coe_top, Finpartition.card_bot,
    Finpartition.parts_top (card_pos.1 (zero_lt_one.trans hs)).ne_empty, card_singleton] at this
  omega

/-- The partition into singletons and the partition into one part are the same noncrossing
partition of `s` exactly when `s` has at most one element. -/
theorem bot_eq_top_iff_card_le_one : (⊥ : NoncrossingPartition s) = ⊤ ↔ #s ≤ 1 := by
  refine ⟨fun h => not_lt.1 fun hs => bot_ne_top_of_one_lt_card hs h, fun h => ?_⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h with h | h
  · obtain rfl := card_eq_zero.1 h
    exact Subsingleton.elim _ _
  · obtain ⟨i, rfl⟩ := card_eq_one.1 h
    exact Subsingleton.elim _ _

/-- A noncrossing partition of a set with at most two elements is either the finest partition `⊥`
(into singletons) or the coarsest partition `⊤` (which has a single part when `s` is nonempty). -/
theorem eq_bot_or_eq_top_of_card_le_two (P : NoncrossingPartition s) (hs : #s ≤ 2) :
    P = ⊥ ∨ P = ⊤ :=
  (Finpartition.eq_bot_or_eq_top_of_card_le_two P.val hs).imp Subtype.ext Subtype.ext

/-- The noncrossing partitions of a set with at most two elements are the finest partition `⊥` and
the coarsest partition `⊤` (which has a single part when `s` is nonempty). -/
theorem univ_eq_bot_top_of_card_le_two (hs : #s ≤ 2) :
    (univ : Finset (NoncrossingPartition s)) = {⊥, ⊤} := by
  ext P
  simpa using eq_bot_or_eq_top_of_card_le_two P hs

open Finpartition in
/-- If the parts of a noncrossing partition `x` through two positions `i` and `j` of `s` cover
`s`, then `x` joins with `pairPartition s i j` to the partition into one part. This direction of
`sup_pairPartition_eq_top_iff` needs no adjacency of `i` and `j`. -/
theorem sup_pairPartition_eq_top_of_union_eq {i j : α} (hij : {i, j} ⊆ s)
    (x : NoncrossingPartition s) (hx : x.val.part i ∪ x.val.part j = s) :
    x ⊔ ⟨pairPartition s i j hij, isNoncrossing_pairPartition hij⟩ = ⊤ := by
  have hi : i ∈ s := hij (mem_insert_self i _)
  have hj : j ∈ s := hij (mem_insert_of_mem (mem_singleton_self j))
  set R := x ⊔ ⟨pairPartition s i j hij, isNoncrossing_pairPartition hij⟩
  have hjR : j ∈ R.val.part i :=
    (pairPartition_le_iff (hij := hij)).1 (le_sup_right : _ ≤ R)
  have hsR : s ⊆ R.val.part i := calc
    s = x.val.part i ∪ x.val.part j := hx.symm
    _ ⊆ R.val.part i ∪ R.val.part j := union_subset_union
      (Finpartition.part_mono (le_sup_left : x ≤ R) i)
      (Finpartition.part_mono (le_sup_left : x ≤ R) j)
    _ = R.val.part i := by rw [(R.val.mem_part_iff_part_eq_part hj hi).1 hjR, union_self]
  have hR := R.val.part_mem.2 hi
  rw [(R.val.part_subset i).antisymm hsR] at hR
  exact Subtype.ext (Finpartition.eq_top_of_mem_parts hR)

open Finpartition in
/-- Let `i ≤ j` be positions of `s` with no position of `s` strictly between them. A noncrossing
partition `x` joins with `pairPartition s i j` to the partition into one part exactly when the
parts of `x` through `i` and `j` cover `s`. -/
theorem sup_pairPartition_eq_top_iff {i j : α} (hij : {i, j} ⊆ s) (hle : i ≤ j)
    (hadj : ∀ z ∈ s, z ≤ i ∨ j ≤ z) (x : NoncrossingPartition s) :
    x ⊔ ⟨pairPartition s i j hij, isNoncrossing_pairPartition hij⟩ = ⊤ ↔
      x.val.part i ∪ x.val.part j = s := by
  have hi : i ∈ s := hij (mem_insert_self i _)
  have hj : j ∈ s := hij (mem_insert_of_mem (mem_singleton_self j))
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · -- Merging the parts of `x` through `i` and `j` gives an upper bound of `x` and the atom.
    obtain ⟨Q, hQ, hxQ, hQi⟩ := x.property.exists_part_eq_union hi hle hadj
    have hsup : x ⊔ ⟨pairPartition s i j hij, isNoncrossing_pairPartition hij⟩ ≤ ⟨Q, hQ⟩ :=
      sup_le (Subtype.coe_le_coe.1 hxQ)
        (pairPartition_le_iff.2 (hQi ▸ mem_union_right _ (x.val.mem_part_self.2 hj)))
    rw [hx, top_le_iff] at hsup
    exact hQi.symm.trans ((congrArg (fun P : NoncrossingPartition s => P.val.part i) hsup).trans
      (Finpartition.part_top hi))
  · exact sup_pairPartition_eq_top_of_union_eq hij x hx

/-- The noncrossing partitions of `s` in which `i` forms a part on its own correspond to the
noncrossing partitions of `s.erase i`: delete the part `{i}`, or insert it back. -/
def singletonPartEquiv {i : α} (hi : i ∈ s) :
    {π : NoncrossingPartition s // {i} ∈ π.val.parts} ≃ NoncrossingPartition (s.erase i) where
  toFun π := π.val.restrict (s.erase_subset i)
  invFun τ :=
    ⟨⟨τ.val.extend (singleton_nonempty i).ne_empty (disjoint_singleton_right.2 (s.notMem_erase i))
        (by rw [union_singleton, insert_erase hi]),
      τ.property.extend_singleton _ _ _⟩, mem_insert_self _ _⟩
  left_inv π := Subtype.ext <| Subtype.ext <| Finpartition.ext <| by
    dsimp only
    rw [Finpartition.extend_parts, coe_restrict,
      Finpartition.parts_restrict_erase_of_singleton_mem π.property, insert_erase π.property]
  right_inv τ := Subtype.ext <| by simp

/-- Deleting the singleton part `{i}` leaves the other parts. -/
@[simp]
theorem parts_singletonPartEquiv_apply {i : α} (hi : i ∈ s)
    (π : {π : NoncrossingPartition s // {i} ∈ π.val.parts}) :
    (singletonPartEquiv hi π).val.parts = π.val.val.parts.erase {i} :=
  Finpartition.parts_restrict_erase_of_singleton_mem π.property

/-- Inserting the singleton part `{i}` adds it to the parts. -/
@[simp]
theorem parts_singletonPartEquiv_symm_apply {i : α} (hi : i ∈ s)
    (τ : NoncrossingPartition (s.erase i)) :
    ((singletonPartEquiv hi).symm τ).val.val.parts = insert {i} τ.val.parts := by
  simp [singletonPartEquiv]

open Finpartition in
/-- For positions `m₁ ≤ m₂` adjacent in `s` (every position of `s` is `≤ m₁` or `≥ m₂`), a
noncrossing partition other than the partition into one part, whose join with the part
`{m₁, m₂}` is the partition into one part, has distinct parts through `m₁` and `m₂` that cover
`s`. -/
theorem part_union_eq_of_sup_pairPartition_eq_top {m₁ m₂ : α} (hpair : {m₁, m₂} ⊆ s)
    (hle : m₁ ≤ m₂) (hadj : ∀ z ∈ s, z ≤ m₁ ∨ m₂ ≤ z) {x : NoncrossingPartition s} (hxtop : x ≠ ⊤)
    (hx : x ⊔ ⟨pairPartition s m₁ m₂ hpair, isNoncrossing_pairPartition hpair⟩ = ⊤) :
    x.val.part m₁ ∪ x.val.part m₂ = s ∧ x.val.part m₁ ≠ x.val.part m₂ := by
  have hu := (sup_pairPartition_eq_top_iff hpair hle hadj x).1 hx
  refine ⟨hu, fun h => hxtop (Subtype.ext (Finpartition.eq_top_of_mem_parts ?_))⟩
  rw [← h, union_self] at hu
  have hpart := x.val.part_mem.2 (hpair (mem_insert_self _ _))
  rwa [hu] at hpart

open Finpartition in
/-- If a noncrossing split of `s` separates `m₁` and `m₂`, it differs from `⊤` and its join
with the pair partition `{m₁, m₂}` is `⊤`. -/
theorem splitPartition_mem_erase_top_sup_pairPartition {m₁ m₂ : α} (hpair : {m₁, m₂} ⊆ s)
    {T : Finset α} (hnc : (splitPartition s T).IsNoncrossing) (hm₂T : m₂ ∈ T) (hm₁T : m₁ ∉ T) :
    (⟨splitPartition s T, hnc⟩ : NoncrossingPartition s) ∈
      ({x | x ⊔ ⟨pairPartition s m₁ m₂ hpair, isNoncrossing_pairPartition hpair⟩ = ⊤} :
        Finset (NoncrossingPartition s)).erase ⊤ := by
  have hm₁ : m₁ ∈ s := hpair (mem_insert_self _ _)
  have hm₂ : m₂ ∈ s := hpair (mem_insert_of_mem (mem_singleton_self _))
  rw [mem_erase, mem_filter]
  refine ⟨fun h => ?_, mem_univ _, sup_pairPartition_eq_top_of_union_eq hpair _ ?_⟩
  swap
  · dsimp only
    rw [part_splitPartition_of_mem hm₂ hm₂T, part_splitPartition_of_notMem hm₁ hm₁T]
    exact sdiff_union_inter s T
  have h₁ := congrArg (fun P : NoncrossingPartition s => P.val.part m₁) h
  dsimp only at h₁
  rw [part_splitPartition_of_notMem hm₁ hm₁T, coe_top, Finpartition.part_top hm₁] at h₁
  exact (mem_sdiff.1 (h₁.symm ▸ hm₂ : m₂ ∈ s \ T)).2 hm₂T

/-- Let `m₁` be a lower bound of `s` and `m₂` the least position of `s.erase m₁`. If the parts
through these points are distinct and cover `s`, the part through `m₂` is an initial segment of
`s.erase m₁`. -/
private theorem filter_le_max'_eq_part {m₁ m₂ : α} {x : NoncrossingPartition s}
    (hm₂ : m₂ ∈ s) (hx : x.val.part m₁ ∪ x.val.part m₂ = s) (hne : x.val.part m₁ ≠ x.val.part m₂)
    (hmin₁ : ∀ z ∈ s, m₁ ≤ z) (hmin₂ : ∀ z ∈ s.erase m₁, m₂ ≤ z) :
    {z ∈ s.erase m₁ | z ≤ (x.val.part m₂).max' ⟨m₂, x.val.mem_part_self.2 hm₂⟩} =
      x.val.part m₂ := by
  have hm₁C : m₁ ∉ x.val.part m₂ := fun h =>
    hne ((x.val.mem_part_iff_part_eq_part (x.val.part_subset m₂ h) hm₂).1 h)
  set y := (x.val.part m₂).max' ⟨m₂, x.val.mem_part_self.2 hm₂⟩
  have hyC : y ∈ x.val.part m₂ := max'_mem _ _
  have hys : y ∈ s := x.val.part_subset m₂ hyC
  ext z
  simp only [mem_filter, mem_erase]
  refine ⟨fun ⟨⟨hz₁, hzs⟩, hzy⟩ => by_contra fun hzC => ?_,
    fun hz => ⟨⟨fun h => hm₁C (h ▸ hz), x.val.part_subset m₂ hz⟩, le_max' _ _ hz⟩⟩
  -- Otherwise `m₁ < m₂ < z < y` with `m₁, z` in one part and `m₂, y` in another.
  have hzB : z ∈ x.val.part m₁ := (mem_union.1 (hx.symm ▸ hzs)).resolve_right hzC
  have hm₁ := x.val.part_nonempty.1 ⟨z, hzB⟩
  have h₁₂ : m₁ < m₂ := (hmin₁ m₂ hm₂).lt_of_ne (mt (congrArg x.val.part) hne)
  have h₂z : m₂ < z := (hmin₂ z (mem_erase.2 ⟨hz₁, hzs⟩)).lt_of_ne
    fun h => hzC (h ▸ x.val.mem_part_self.2 hm₂)
  have hzy' : z < y := hzy.lt_of_ne fun h => hzC (h ▸ hyC)
  exact hne (x.property.part_eq_part hm₁ hm₂ ((x.val.mem_part_iff_part_eq_part hzs hm₁).1 hzB).symm
    ((x.val.mem_part_iff_part_eq_part hys hm₂).1 hyC).symm h₁₂ h₂z hzy')

open Finpartition in
/-- Let `m₁ < m₂` be the first two positions of `s`. Sum over the proper partitions whose
join with the pair partition is top by splitting off each initial segment of `s.erase m₁`
that contains `m₂`. -/
theorem sum_erase_top_eq_sum_splitPartition {M : Type*} [AddCommMonoid M] {m₁ m₂ : α}
    (hpair : {m₁, m₂} ⊆ s) (hmin₁ : ∀ z ∈ s, m₁ ≤ z) (hm₂ : m₂ ∈ s.erase m₁)
    (hmin₂ : ∀ z ∈ s.erase m₁, m₂ ≤ z) (g : NoncrossingPartition s → M) :
    ∑ x ∈ ({x | x ⊔ ⟨pairPartition s m₁ m₂ hpair, isNoncrossing_pairPartition hpair⟩ = ⊤} :
        Finset (NoncrossingPartition s)).erase ⊤, g x =
    ∑ y ∈ s.erase m₁, g ⟨splitPartition s _,
      isNoncrossing_splitPartition_filter_erase_le hmin₁ y⟩ := by
  have hm₁ : m₁ ∈ s := hpair (mem_insert_self _ _)
  have hm₂s := mem_of_mem_erase hm₂
  have hle : m₁ ≤ m₂ := hmin₁ m₂ hm₂s
  have hadj (z : α) (hz : z ∈ s) : z ≤ m₁ ∨ m₂ ≤ z :=
    if h : z = m₁ then Or.inl h.le else Or.inr (hmin₂ z (mem_erase.2 ⟨h, hz⟩))
  have hC {y : α} (hy : y ∈ s.erase m₁) : y ∈ {z ∈ s.erase m₁ | z ≤ y} := mem_filter.2 ⟨hy, le_rfl⟩
  have hm₂C {y : α} (hy : y ∈ s.erase m₁) : m₂ ∈ {z ∈ s.erase m₁ | z ≤ y} :=
    mem_filter.2 ⟨hm₂, hmin₂ y hy⟩
  have hCs (y : α) : {z ∈ s.erase m₁ | z ≤ y} ⊆ s := (filter_subset _ _).trans (erase_subset _ _)
  have hm₁C (y : α) : m₁ ∉ {z ∈ s.erase m₁ | z ≤ y} :=
    fun h => ne_of_mem_erase (mem_filter.1 h).1 rfl
  have hX (x : NoncrossingPartition s) (hx : x ∈ ({x | x ⊔ ⟨pairPartition s m₁ m₂ hpair,
      isNoncrossing_pairPartition hpair⟩ = ⊤} : Finset (NoncrossingPartition s)).erase ⊤) :
      x.val.part m₁ ∪ x.val.part m₂ = s ∧ x.val.part m₁ ≠ x.val.part m₂ :=
    part_union_eq_of_sup_pairPartition_eq_top hpair hle hadj (mem_erase.1 hx).1
      (mem_filter.1 (mem_erase.1 hx).2).2
  -- Biject `y` with the partition splitting off the positions after `m₁` up to `y`; the inverse
  -- sends `x` to the last position of its part through `m₂`.
  symm
  refine sum_bij'
    (fun y _ => ⟨splitPartition s _,
      isNoncrossing_splitPartition_filter_erase_le hmin₁ y⟩)
    (fun x _ => (x.val.part m₂).max' ⟨m₂, x.val.mem_part_self.2 hm₂s⟩)
    (fun y hy => ?_) (fun x hx => ?_) (fun y hy => ?_) (fun x hx => ?_) (fun _ _ => rfl)
  · -- The split partition joins with the atom to the top, and is not the top itself.
    exact splitPartition_mem_erase_top_sup_pairPartition hpair
      (isNoncrossing_splitPartition_filter_erase_le hmin₁ y) (hm₂C hy) (hm₁C y)
  · -- The last position of the part through `m₂` is not `m₁`.
    obtain ⟨_, hne⟩ := hX x hx
    have hmax := max'_mem (x.val.part m₂) ⟨m₂, x.val.mem_part_self.2 hm₂s⟩
    refine mem_erase.2 ⟨fun h => hne ?_, x.val.part_subset m₂ hmax⟩
    exact (x.val.mem_part_iff_part_eq_part hm₁ hm₂s).1 (h ▸ hmax)
  · -- The last position of the split-off part is `y`.
    dsimp only
    simp only [part_splitPartition_of_subset_of_mem (hCs y) (hm₂C hy)]
    exact le_antisymm (max'_le _ _ _ fun z hz => (mem_filter.1 hz).2) (le_max' _ _ (hC hy))
  · -- A partition `x` is the split at the last position of its part through `m₂`.
    obtain ⟨hu, hne⟩ := hX x hx
    have hCx := filter_le_max'_eq_part hm₂s hu hne hmin₁ hmin₂
    refine Subtype.ext (Finpartition.ext_of_part fun z hz => ?_)
    dsimp only
    by_cases hzC : z ∈ x.val.part m₂
    · rw [part_splitPartition_of_subset_of_mem (hCx.symm ▸ x.val.part_subset m₂) (hCx.symm ▸ hzC),
        hCx, (x.val.mem_part_iff_part_eq_part hz hm₂s).1 hzC]
    · rw [part_splitPartition_of_notMem hz (hCx.symm ▸ hzC), hCx,
        ← x.val.part_eq_sdiff_part hu hne,
        (x.val.mem_part_iff_part_eq_part hz hm₁).1
          ((mem_union.1 (hu.symm ▸ hz)).resolve_right hzC)]

end NoncrossingPartition

end TauCeti
