/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.StrandsAlgebra.Grading.Matched
public import TauCeti.LowDimTopology.Bordered.StrandsAlgebra.Reverse
import TauCeti.Order.Disjoint

/-!
# Strong boundary monotonicity of sequences of Reeb chords

The holomorphic curves counted by the bordered invariants of Lipshitz, Ozsváth and Thurston leave
the Heegaard surface at its boundary along a sequence `ρs = (ρ₁, …, ρₙ)` of sets of Reeb chords of
the pointed matched circle `Z`, the chords of each `ρᵢ` sitting at one height. Starting from the
set `s = o(x)` of `α`-arcs occupied by the generator `x`, each set `ρᵢ` of chords moves the
occupied arcs: it leaves the arcs `M(ρᵢ⁻)` at which its chords start and enters the arcs
`M(ρᵢ⁺)` at which they end, giving the occupancy `(s \ M(ρᵢ⁻)) ∪ M(ρᵢ⁺)`
(`TauCeti.StrandsAlgebra.chordOccupancy`). The pair `(s, ρs)` is *strongly boundary monotone*
(`TauCeti.StrandsAlgebra.IsStronglyBoundaryMonotone`) when at each step the chords of `ρᵢ` start
at distinct occupied arcs and end at distinct arcs which are not occupied after they have left
(`TauCeti.StrandsAlgebra.IsBoundaryMonotoneStep`). This is the condition on the boundary
behaviour of the curves that the counts defining the type `A` module `CFA` and the type `D`
structure `CFD` impose, and the compatibility of a domain with a sequence of Reeb chords includes
it.

Here `Z` is recorded by a matching `M : α → β` of its points by the arcs ending there, as in the
matched subalgebra `TauCeti.StrandsAlgebra.matchedSubalgebra R M`, and a set of Reeb chords by a
strand diagram without horizontal strands, a chord from `i` up to `j` being a strand from `i` to
`j`.

* **The algebra element of a set of chords.** The element `a(ρ)` of the algebra `A(Z)`
  (`TauCeti.StrandsAlgebra.chordElement`) is the sum of the generators `a(ρ, h)` over the sets
  `h` of arcs avoiding the ends of the chords, when no two chords start or end at matched points,
  and zero otherwise. Multiplying it on the left by the idempotent `I(s)` selects one generator:
  `I(s) a(ρ) = a(ρ, s \ M(ρ⁻))` when `M(ρ⁻) ⊆ s` and `M(ρ⁺)` avoids `s \ M(ρ⁻)`, and
  `I(s) a(ρ) = 0` otherwise (`TauCeti.StrandsAlgebra.matchedIdem_mul_chordElement`). So for a
  set `s` of pairs of the matching, `I(s) a(ρ) ≠ 0` exactly when `ρ` is a boundary monotone step
  from `s`
  (`TauCeti.StrandsAlgebra.matchedIdem_mul_chordElement_ne_zero_iff_isBoundaryMonotoneStep`),
  and its right idempotent is `I(o(s, ρ))`
  (`TauCeti.StrandsAlgebra.matchedIdem_mul_chordElement_mul_matchedIdem_chordOccupancy`).
* **Strong boundary monotonicity and the idempotents.** A pair `(s, ρs)` is strongly boundary
  monotone exactly when each `I(o(s, ρ₁, …, ρᵢ)) a(ρᵢ₊₁)` is nonzero
  (`TauCeti.StrandsAlgebra.isStronglyBoundaryMonotone_iff`). Lipshitz, Ozsváth and Thurston
  phrase this as the nonvanishing of `I(s) ⊗ a(ρ₁) ⊗ ⋯ ⊗ a(ρₙ)` in the tensor product over the
  idempotents, whose consecutive factors meet through these idempotents. This is why the operations
  `m(x, a(ρ₁), …, a(ρₙ))` of `CFA` only need to be defined for strongly boundary monotone
  pairs `(o(x), ρs)`. Along a strongly boundary monotone sequence the occupancy keeps its
  number of arcs (`TauCeti.StrandsAlgebra.IsStronglyBoundaryMonotone.card_chordsOccupancy`).
* **The type `D` side.** The type `D` structure of a diagram lives over the algebra `A(-Z)` of
  the reversed circle, read here on the order dual `αᵒᵈ` with the matching `M ∘ ofDual`; a chord
  `ρ` of `Z` is the chord `-ρ = ρ.reverse` of `-Z`, which starts where `ρ` ends
  (`TauCeti.StrandsAlgebra.chordOccupancy_reverse`). From disjoint sets `s` and `t`, as `s = o(x)`
  and the set `t = o(x)ᶜ` of the type `D` idempotent, chords starting at distinct pairs of `s` and
  ending at distinct pairs of `t` are boundary monotone steps on both sides
  (`TauCeti.StrandsAlgebra.isBoundaryMonotoneStep_and_reverse_of_image_subset`). If `(s, ρs)` and
  `(t, -ρs)` are strongly boundary monotone, then no chord of a set `ρᵢ` ends at a pair where a
  chord of `ρᵢ` starts
  (`TauCeti.StrandsAlgebra.IsStronglyBoundaryMonotone.disjoint_image_source_image_target`), and
  the two occupancies stay disjoint along the sequence, so they stay complementary when `t = sᶜ`
  (`TauCeti.StrandsAlgebra.chordOccupancy_reverse_compl` for one set of chords,
  `TauCeti.StrandsAlgebra.IsStronglyBoundaryMonotone.chordsOccupancy_map_reverse_compl`).

## Main definitions

* `TauCeti.StrandsAlgebra.chordElement`: the algebra element `a(ρ)` of a set of Reeb chords.
* `TauCeti.StrandsAlgebra.chordOccupancy`, `TauCeti.StrandsAlgebra.chordsOccupancy`: the
  occupancies `o(s, ρ)` and `o(s, ρs)`.
* `TauCeti.StrandsAlgebra.IsBoundaryMonotoneStep`,
  `TauCeti.StrandsAlgebra.IsStronglyBoundaryMonotone`: strong boundary monotonicity.

## Main results

* `TauCeti.StrandsAlgebra.chordElement_mem_gradedPart`: `a(ρ)` has the grading of `ρ`.
* `TauCeti.StrandsAlgebra.matchedIdem_mul_chordElement`,
  `TauCeti.StrandsAlgebra.matchedIdem_mul_chordElement_ne_zero_iff_isBoundaryMonotoneStep`:
  `I(s) a(ρ)`, and when it is nonzero.
* `TauCeti.StrandsAlgebra.isStronglyBoundaryMonotone_iff`: strong boundary monotonicity in terms
  of the idempotents.
* `TauCeti.StrandsAlgebra.IsStronglyBoundaryMonotone.exists_eq_single_of_mem`: from a single
  occupied pair, the sets of chords of a strongly boundary monotone sequence, none of which is
  made of horizontal strands alone, are single chords.
* `TauCeti.StrandsAlgebra.IsStronglyBoundaryMonotone.disjoint_image_source_image_target`: the
  chords of a sequence monotone on both sides do not end where they start.
* `TauCeti.StrandsAlgebra.IsStronglyBoundaryMonotone.chordsOccupancy_map_reverse_compl`: the
  occupancies on the two sides stay complementary.

## References

* R. Lipshitz, P. Ozsváth and D. Thurston, *Bordered Heegaard Floer homology*, Mem. Amer. Math.
  Soc. **254** (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687):
  Definitions 3.8 and 3.23 (the elements `a₀(ρ)` and `a(ρ)`), Definition 5.52 (strong boundary
  monotonicity), Lemmas 6.8 and 6.9 (sequences monotone for `Z` and for `-Z`), and Lemma 7.2
  (strong boundary monotonicity and the tensor products over the idempotents).
-/

public section

noncomputable section

open Finset OrderDual

namespace TauCeti

namespace StrandsAlgebra

open StrandDiagram

variable {R α β : Type*} [CommSemiring R] [LinearOrder α] [Fintype α] [DecidableEq β]

/-! ### The algebra element of a set of Reeb chords -/

section ChordElement

variable [Fintype β] {M : α → β} {ρ : StrandDiagram α}

variable (R M) in
open scoped Classical in
/-- **The algebra element `a(ρ)` of a set of Reeb chords**, recorded as a strand diagram `ρ`. When
`ρ` has no horizontal strands and no two of its chords start, or end, at matched points
(`IsMatchedGenerator M ρ ∅`), it is the sum of the generators `a(ρ, h)` over the sets `h` of pairs
avoiding the pairs at the ends of the chords: the sum of all ways of completing `ρ` by horizontal
strands at one point of each of some pairs. Otherwise it is zero. This agrees with the projection
`1 a₀(ρ) 1` by which Lipshitz, Ozsváth and Thurston define `a(ρ)`, where `a₀(ρ)` adds horizontal
strands at arbitrary points avoiding the ends of the chords and `1` is the sum of the idempotents
`I(s)`. -/
def chordElement (ρ : StrandDiagram α) : StrandsAlgebra R α :=
  if IsMatchedGenerator M ρ ∅ then
    ∑ h with Disjoint (ρ.source.image M ∪ ρ.target.image M) h, horizontalCompletion M ρ h
  else 0

theorem chordElement_of_isMatchedGenerator (hρ : IsMatchedGenerator M ρ ∅) :
    chordElement R M ρ =
      ∑ h with Disjoint (ρ.source.image M ∪ ρ.target.image M) h, horizontalCompletion M ρ h := by
  classical
  simp only [chordElement, hρ, ↓reduceIte]

theorem chordElement_of_not_isMatchedGenerator (hρ : ¬IsMatchedGenerator M ρ ∅) :
    chordElement R M ρ = 0 := by
  classical
  simp only [chordElement, hρ, ↓reduceIte]

/-- `a(ρ)` lies in the algebra of the matching. -/
theorem chordElement_mem_matchedAlgebra (ρ : StrandDiagram α) :
    chordElement R M ρ ∈ matchedAlgebra R M := by
  by_cases hρ : IsMatchedGenerator M ρ ∅
  · rw [chordElement_of_isMatchedGenerator hρ]
    exact sum_mem fun h hh ↦
      horizontalCompletion_mem_matchedAlgebra (hρ.of_disjoint (mem_filter.1 hh).2)
  · rw [chordElement_of_not_isMatchedGenerator hρ]
    exact zero_mem _

/-- **`a(ρ)` has the grading of `ρ`**: each of its summands is `ρ` completed by horizontal strands
at pairs avoiding the ends of the chords, which does not change the grading. -/
theorem chordElement_mem_gradedPart (ρ : StrandDiagram α) :
    chordElement R M ρ ∈ gradedPart R ρ.grading := by
  by_cases hρ : IsMatchedGenerator M ρ ∅
  · rw [chordElement_of_isMatchedGenerator hρ]
    refine sum_mem fun h hh ↦ ?_
    have hAB := disjoint_union_left.1 (mem_filter.1 hh).2
    exact horizontalCompletion_mem_gradedPart hAB.1 hAB.2
  · rw [chordElement_of_not_isMatchedGenerator hρ]
    exact zero_mem _

/-- **The idempotent `I(s)` selects one generator of `a(ρ)`.** The product `I(s) a(ρ)` is the
generator `a(ρ, s \ M(ρ⁻))` when the chords start at pairs of `s` and end at pairs outside
`s \ M(ρ⁻)`, and zero otherwise. -/
theorem matchedIdem_mul_chordElement (hρ : IsMatchedGenerator M ρ ∅) (s : Finset β) :
    matchedIdem R M s * chordElement R M ρ =
      if ρ.source.image M ⊆ s ∧ Disjoint (ρ.target.image M) (s \ ρ.source.image M) then
        horizontalCompletion M ρ (s \ ρ.source.image M)
      else 0 := by
  set A := ρ.source.image M
  set B := ρ.target.image M
  rw [chordElement_of_isMatchedGenerator hρ, mul_sum]
  -- The summand of `h` is `a(ρ, h)` exactly when `A ⊆ s` and `h = s \ A`.
  have hsum : ∀ h ∈ ({h | Disjoint (A ∪ B) h} : Finset (Finset β)),
      matchedIdem R M s * horizontalCompletion M ρ h =
        if A ⊆ s ∧ s \ A = h then horizontalCompletion M ρ h else 0 := by
    intro h hh
    have hAB := (mem_filter.1 hh).2
    rw [matchedIdem_mul_horizontalCompletion s (hρ.of_disjoint hAB)]
    exact if_congr (disjoint_union_left.1 hAB).1.eq_sup_iff rfl rfl
  rw [sum_congr rfl hsum]
  by_cases hA : A ⊆ s
  · have hmem : s \ A ∈ ({h | Disjoint (A ∪ B) h} : Finset (Finset β)) ↔
        Disjoint B (s \ A) := by
      simp [disjoint_sdiff, disjoint_comm (a := B)]
    simp only [hA, true_and, sum_ite_eq, hmem]
  · simp [hA]

/-- **When `I(s) a(ρ)` is nonzero.** For a set `s` of pairs of the matching, `I(s) a(ρ) ≠ 0`
exactly when the chords start at pairs of `s` and end at pairs which are not in `s` once the
starting pairs are removed. -/
theorem matchedIdem_mul_chordElement_ne_zero_iff [Nontrivial R] (hρ : IsMatchedGenerator M ρ ∅)
    {s : Finset β} (hs : (s : Set β) ⊆ Set.range M) :
    matchedIdem R M s * chordElement R M ρ ≠ 0 ↔
      ρ.source.image M ⊆ s ∧ Disjoint (ρ.target.image M) (s \ ρ.source.image M) := by
  rw [matchedIdem_mul_chordElement hρ s]
  split_ifs with hC
  · refine iff_of_true (horizontalCompletion_ne_zero ?_ ?_) hC
    · exact hρ.of_disjoint (disjoint_union_left.2
        ⟨disjoint_sdiff, hC.2⟩)
    · exact fun b hb ↦ hs (mem_sdiff.1 hb).1
  · exact iff_of_false (fun h ↦ h rfl) hC

end ChordElement

/-! ### Occupancies and strong boundary monotonicity -/

section Monotone

variable (M : α → β)

/-- The occupancy `o(s, ρ) = (s \ M(ρ⁻)) ∪ M(ρ⁺)` after a set `ρ` of Reeb chords, starting from
the set `s` of occupied pairs: the chords leave the pairs at which they start and enter those at
which they end. -/
def chordOccupancy (s : Finset β) (ρ : StrandDiagram α) : Finset β :=
  (s \ ρ.source.image M) ∪ ρ.target.image M

theorem chordOccupancy_def (s : Finset β) (ρ : StrandDiagram α) :
    chordOccupancy M s ρ = (s \ ρ.source.image M) ∪ ρ.target.image M :=
  (rfl)

/-- A pair is occupied after `ρ` when it was occupied and no chord starts there, or a chord ends
there. -/
@[simp]
theorem mem_chordOccupancy {s : Finset β} {ρ : StrandDiagram α} {b : β} :
    b ∈ chordOccupancy M s ρ ↔ (b ∈ s ∧ b ∉ ρ.source.image M) ∨ b ∈ ρ.target.image M := by
  rw [chordOccupancy_def, mem_union, mem_sdiff]

/-- The occupancy `o(s, ρs)` after a sequence `ρs = (ρ₁, …, ρₙ)` of sets of Reeb chords: the
occupancy after each set in turn. -/
def chordsOccupancy (s : Finset β) (ρs : List (StrandDiagram α)) : Finset β :=
  ρs.foldl (chordOccupancy M) s

@[simp]
theorem chordsOccupancy_nil (s : Finset β) : chordsOccupancy M s [] = s :=
  (rfl)

@[simp]
theorem chordsOccupancy_cons (s : Finset β) (ρ : StrandDiagram α) (ρs : List (StrandDiagram α)) :
    chordsOccupancy M s (ρ :: ρs) = chordsOccupancy M (chordOccupancy M s ρ) ρs :=
  (rfl)

@[simp]
theorem chordsOccupancy_append (s : Finset β) (ρs σs : List (StrandDiagram α)) :
    chordsOccupancy M s (ρs ++ σs) = chordsOccupancy M (chordsOccupancy M s ρs) σs :=
  List.foldl_append ..

/-- One step of strong boundary monotonicity: the chords of `ρ` start at distinct pairs, all of
them occupied in `s`, and end at distinct pairs, none of them occupied once the starting pairs are
vacated. -/
structure IsBoundaryMonotoneStep (s : Finset β) (ρ : StrandDiagram α) : Prop where
  injOn_source : Set.InjOn M ρ.source
  injOn_target : Set.InjOn M ρ.target
  image_source_subset : ρ.source.image M ⊆ s
  disjoint_image_target : Disjoint (ρ.target.image M) (s \ ρ.source.image M)

/-- **Strong boundary monotonicity** of a pair `(s, ρs)` of a set `s` of occupied pairs and a
sequence `ρs = (ρ₁, …, ρₙ)` of sets of Reeb chords: each `ρᵢ` is a boundary monotone step from
the occupancy `o(s, ρ₁, …, ρᵢ₋₁)`. Lipshitz, Ozsváth and Thurston record occupancies as multisets
and ask that none of them repeats a pair; here they are sets, and the injectivity and disjointness
conditions of each step say that no pair is ever occupied twice. Empty sets of chords, which do not
occur in the counts, are boundary monotone steps that change nothing. -/
def IsStronglyBoundaryMonotone : Finset β → List (StrandDiagram α) → Prop
  | _, [] => True
  | s, ρ :: ρs =>
    IsBoundaryMonotoneStep M s ρ ∧ IsStronglyBoundaryMonotone (chordOccupancy M s ρ) ρs

variable {M}

/-- The four conditions of a boundary monotone step. -/
theorem isBoundaryMonotoneStep_iff {s : Finset β} {ρ : StrandDiagram α} :
    IsBoundaryMonotoneStep M s ρ ↔ Set.InjOn M ρ.source ∧ Set.InjOn M ρ.target ∧
      ρ.source.image M ⊆ s ∧ Disjoint (ρ.target.image M) (s \ ρ.source.image M) :=
  ⟨fun h ↦ ⟨h.injOn_source, h.injOn_target, h.image_source_subset, h.disjoint_image_target⟩,
    fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, h₃, h₄⟩⟩

@[simp]
theorem isStronglyBoundaryMonotone_nil (s : Finset β) : IsStronglyBoundaryMonotone M s [] :=
  trivial

@[simp]
theorem isStronglyBoundaryMonotone_cons {s : Finset β} {ρ : StrandDiagram α}
    {ρs : List (StrandDiagram α)} :
    IsStronglyBoundaryMonotone M s (ρ :: ρs) ↔
      IsBoundaryMonotoneStep M s ρ ∧ IsStronglyBoundaryMonotone M (chordOccupancy M s ρ) ρs :=
  Iff.rfl

/-- A concatenation of two sequences of sets of Reeb chords is strongly boundary monotone exactly
when the first is, and the second is from the occupancy after the first. -/
@[simp]
theorem isStronglyBoundaryMonotone_append {s : Finset β} {ρs σs : List (StrandDiagram α)} :
    IsStronglyBoundaryMonotone M s (ρs ++ σs) ↔
      IsStronglyBoundaryMonotone M s ρs ∧
        IsStronglyBoundaryMonotone M (chordsOccupancy M s ρs) σs := by
  induction ρs generalizing s with
  | nil => simp
  | cons ρ ρs ih => simp [ih, and_assoc]

/-- A boundary monotone step keeps the number of occupied pairs: as many pairs are vacated as
entered. -/
theorem IsBoundaryMonotoneStep.card_chordOccupancy {s : Finset β} {ρ : StrandDiagram α}
    (hρ : IsBoundaryMonotoneStep M s ρ) : #(chordOccupancy M s ρ) = #s := by
  have hA : #(ρ.source.image M) = #ρ.source := card_image_of_injOn hρ.injOn_source
  have hB : #(ρ.target.image M) = #ρ.target := card_image_of_injOn hρ.injOn_target
  have hle : #(ρ.source.image M) ≤ #s := card_le_card hρ.image_source_subset
  rw [chordOccupancy_def, card_union_of_disjoint (disjoint_comm.1 hρ.disjoint_image_target),
    card_sdiff_of_subset hρ.image_source_subset, hB, card_target, ← hA]
  omega

/-- The occupancy after a set of Reeb chords stays among the pairs of the matching. -/
theorem chordOccupancy_subset_range {s : Finset β} (hs : (s : Set β) ⊆ Set.range M)
    (ρ : StrandDiagram α) : (chordOccupancy M s ρ : Set β) ⊆ Set.range M := by
  intro b hb
  rcases mem_union.1 hb with hb | hb
  · exact hs (mem_sdiff.1 hb).1
  · obtain ⟨a, -, rfl⟩ := mem_image.1 hb
    exact ⟨a, rfl⟩

/-- Along a strongly boundary monotone sequence the number of occupied pairs does not change. -/
theorem IsStronglyBoundaryMonotone.card_chordsOccupancy {s : Finset β}
    {ρs : List (StrandDiagram α)} (h : IsStronglyBoundaryMonotone M s ρs) :
    #(chordsOccupancy M s ρs) = #s := by
  induction ρs generalizing s with
  | nil => rfl
  | cons ρ ρs ih => exact (ih h.2).trans h.1.card_chordOccupancy

end Monotone

/-! ### Chords from a single occupied pair -/

section Single

variable {M : α → β}

/-- **From a single occupied pair, a boundary monotone step is one chord.** A boundary monotone
step from the occupancy `{b}` that is not made of horizontal strands alone is a single chord from
`i` up to `j > i`, starting at the pair `b`. -/
theorem IsBoundaryMonotoneStep.exists_eq_single {b : β} {ρ : StrandDiagram α}
    (h : IsBoundaryMonotoneStep M {b} ρ) (hρ : ρ ≠ idOn ρ.source) :
    ∃ i j, ∃ hij : i < j, ρ = single i j hij.le ∧ M i = b := by
  have hcard : #ρ.source ≤ 1 := by
    simpa [card_image_of_injOn h.injOn_source] using card_le_card h.image_source_subset
  have hne : ρ.source.Nonempty := by
    rw [← ne_empty_iff_nonempty]
    intro hemp
    refine hρ (ext fun i ↦ ?_)
    rw [apply_eq_none_of_notMem_source (by simp [hemp]), hemp, idOn_apply]
    simp
  obtain ⟨i, j, hij, rfl⟩ := exists_eq_single_of_card_source_eq_one (le_antisymm hcard hne.card_pos)
  refine ⟨i, j, lt_of_le_of_ne hij fun hij' ↦ hρ ?_, rfl, ?_⟩
  · subst hij'
    rw [single_self, source_idOn]
  · simpa [source_single] using h.image_source_subset

/-- A single chord is a boundary monotone step from a single occupied pair exactly when it starts
at that pair. -/
@[simp]
theorem isBoundaryMonotoneStep_singleton_single_iff {b : β} {i j : α} (h : i ≤ j) :
    IsBoundaryMonotoneStep M {b} (single i j h) ↔ M i = b := by
  refine ⟨fun hs ↦ by simpa [source_single] using hs.image_source_subset, fun hi ↦ ?_⟩
  exact
    { injOn_source := by simp [source_single]
      injOn_target := by simp [target_single]
      image_source_subset := by simp [source_single, hi]
      disjoint_image_target := by simp [source_single, hi] }

/-- A single chord starting at the only occupied pair moves the occupancy to the pair at which it
ends. -/
@[simp]
theorem chordOccupancy_singleton_single {b : β} {i j : α} (h : i ≤ j) (hi : M i = b) :
    chordOccupancy M {b} (single i j h) = {M j} := by
  simp [chordOccupancy_def, source_single, target_single, hi]

/-- Along a strongly boundary monotone sequence from a single occupied pair, if no set of Reeb
chords of the sequence is made of horizontal strands alone, each set is a single chord. -/
theorem IsStronglyBoundaryMonotone.exists_eq_single_of_mem {b : β} {ρs : List (StrandDiagram α)}
    (h : IsStronglyBoundaryMonotone M {b} ρs) (hρs : ∀ ρ ∈ ρs, ρ ≠ idOn ρ.source)
    {ρ : StrandDiagram α} (hρ : ρ ∈ ρs) : ∃ i j, ∃ hij : i < j, ρ = single i j hij.le := by
  induction ρs generalizing b with
  | nil => simp at hρ
  | cons σ ρs ih =>
    rw [isStronglyBoundaryMonotone_cons] at h
    obtain ⟨i, j, hij, rfl, hi⟩ := h.1.exists_eq_single (hρs _ List.mem_cons_self)
    rw [chordOccupancy_singleton_single _ hi] at h
    rcases List.mem_cons.1 hρ with rfl | hρ
    · exact ⟨i, j, hij, rfl⟩
    · exact ih h.2 (fun ρ hρ ↦ hρs ρ (List.mem_cons_of_mem _ hρ)) hρ

end Single

/-! ### Strong boundary monotonicity and the idempotents -/

section Idempotents

variable [Fintype β] {M : α → β}

/-- **One step of strong boundary monotonicity is a nonzero product with an idempotent.** For a
set `ρ` of Reeb chords and a set `s` of pairs of the matching, `I(s) a(ρ) ≠ 0` exactly when `ρ` is
a boundary monotone step from `s`. -/
theorem matchedIdem_mul_chordElement_ne_zero_iff_isBoundaryMonotoneStep [Nontrivial R]
    {ρ : StrandDiagram α} (hρ : ∀ i, i ∉ ρ i) {s : Finset β} (hs : (s : Set β) ⊆ Set.range M) :
    matchedIdem R M s * chordElement R M ρ ≠ 0 ↔ IsBoundaryMonotoneStep M s ρ := by
  by_cases hg : IsMatchedGenerator M ρ ∅
  · rw [matchedIdem_mul_chordElement_ne_zero_iff hg hs]
    exact ⟨fun h ↦ ⟨hg.injOn_source, hg.injOn_target, h.1, h.2⟩,
      fun h ↦ ⟨h.image_source_subset, h.disjoint_image_target⟩⟩
  · rw [chordElement_of_not_isMatchedGenerator hg, mul_zero]
    exact iff_of_false (fun h ↦ h rfl) fun h ↦
      hg ((isMatchedGenerator_empty_iff hρ).2 ⟨h.injOn_source, h.injOn_target⟩)

/-- **The right idempotent of `I(s) a(ρ)`** is that of the occupancy `o(s, ρ)`. When `(ρ, ∅)`
does not index a generator both sides are zero. -/
theorem matchedIdem_mul_chordElement_mul_matchedIdem_chordOccupancy (ρ : StrandDiagram α)
    (s : Finset β) :
    matchedIdem R M s * chordElement R M ρ * matchedIdem R M (chordOccupancy M s ρ) =
      matchedIdem R M s * chordElement R M ρ := by
  by_cases hρ : IsMatchedGenerator M ρ ∅
  · rw [matchedIdem_mul_chordElement hρ s]
    split_ifs with hC
    · have hg : IsMatchedGenerator M ρ (s \ ρ.source.image M) :=
        hρ.of_disjoint (disjoint_union_left.2 ⟨disjoint_sdiff, hC.2⟩)
      simp [horizontalCompletion_mul_matchedIdem hg, chordOccupancy_def, union_comm]
    · exact zero_mul _
  · simp [chordElement_of_not_isMatchedGenerator hρ]

/-- **Strong boundary monotonicity in terms of the idempotents.** For a set `s` of pairs of the
matching and a sequence `ρs = (ρ₁, …, ρₙ)` of sets of Reeb chords, `(s, ρs)` is strongly boundary
monotone exactly when every product `I(o(s, ρ₁, …, ρᵢ)) a(ρᵢ₊₁)` is nonzero. Since the right
idempotent of a nonzero `I(o(s, ρ₁, …, ρᵢ)) a(ρᵢ₊₁)` is `I(o(s, ρ₁, …, ρᵢ₊₁))`
(`matchedIdem_mul_chordElement_mul_matchedIdem_chordOccupancy`), this says that
`I(s) ⊗ a(ρ₁) ⊗ ⋯ ⊗ a(ρₙ)` is nonzero in the tensor product over the idempotents. -/
theorem isStronglyBoundaryMonotone_iff [Nontrivial R] {ρs : List (StrandDiagram α)}
    (hρs : ∀ ρ ∈ ρs, ∀ i, i ∉ ρ i) {s : Finset β} (hs : (s : Set β) ⊆ Set.range M) :
    IsStronglyBoundaryMonotone M s ρs ↔ ∀ (i : ℕ) (hi : i < ρs.length),
      matchedIdem R M (chordsOccupancy M s (ρs.take i)) * chordElement R M ρs[i] ≠ 0 := by
  induction ρs generalizing s with
  | nil => simp
  | cons ρ ρs ih =>
    have hρ := hρs ρ List.mem_cons_self
    rw [isStronglyBoundaryMonotone_cons,
      ← matchedIdem_mul_chordElement_ne_zero_iff_isBoundaryMonotoneStep (R := R) hρ hs,
      ih (fun σ hσ ↦ hρs σ (List.mem_cons_of_mem ρ hσ)) (chordOccupancy_subset_range hs ρ)]
    constructor
    · rintro ⟨h₀, h⟩ (_ | i) hi
      · simpa using h₀
      · simpa using h i (by simpa using hi)
    · intro h
      refine ⟨?_, fun i hi ↦ ?_⟩
      · have h₀ := h 0 (by simp)
        rwa [List.getElem_cons_zero, List.take_zero, chordsOccupancy_nil] at h₀
      · have hi' := h (i + 1) (by simpa using hi)
        rwa [List.getElem_cons_succ, List.take_succ_cons, chordsOccupancy_cons] at hi'

end Idempotents

/-! ### Sequences monotone for `Z` and for `-Z` -/

section Reverse

variable {M : α → β}

/-- The chord `-ρ` of the reversed circle starts at the pairs where `ρ` ends. -/
theorem image_source_reverse (ρ : StrandDiagram α) :
    ρ.reverse.source.image (M ∘ ofDual) = ρ.target.image M := by
  simp [map_eq_image, image_image, Function.comp_def]

/-- The chord `-ρ` of the reversed circle ends at the pairs where `ρ` starts. -/
theorem image_target_reverse (ρ : StrandDiagram α) :
    ρ.reverse.target.image (M ∘ ofDual) = ρ.source.image M := by
  simp [map_eq_image, image_image, Function.comp_def]

omit [DecidableEq β] in
/-- The chords of `-ρ` start at distinct pairs exactly when those of `ρ` end at distinct pairs. -/
theorem injOn_source_reverse (ρ : StrandDiagram α) :
    Set.InjOn (M ∘ ofDual) ρ.reverse.source ↔ Set.InjOn M ρ.target := by
  rw [source_reverse, coe_map, ← toDual.toEmbedding.injective.injOn.comp_iff]
  simp [Function.comp_def]

omit [DecidableEq β] in
/-- The chords of `-ρ` end at distinct pairs exactly when those of `ρ` start at distinct pairs. -/
theorem injOn_target_reverse (ρ : StrandDiagram α) :
    Set.InjOn (M ∘ ofDual) ρ.reverse.target ↔ Set.InjOn M ρ.source := by
  rw [target_reverse, coe_map, ← toDual.toEmbedding.injective.injOn.comp_iff]
  simp [Function.comp_def]

/-- The occupancy after the reversed chords `-ρ` vacates the pairs where `ρ` ends and enters those
where it starts. -/
theorem chordOccupancy_reverse (t : Finset β) (ρ : StrandDiagram α) :
    chordOccupancy (M ∘ ofDual) t ρ.reverse = (t \ ρ.target.image M) ∪ ρ.source.image M := by
  rw [chordOccupancy_def, image_source_reverse, image_target_reverse]

/-- **The boundary monotone steps of `-ρ`.** The reversed chords `-ρ` form a boundary monotone step
from `t` exactly when the chords of `ρ` end at distinct pairs of `t`, start at distinct pairs, and
start at pairs outside `t` once the end pairs are vacated. -/
theorem isBoundaryMonotoneStep_reverse_iff {t : Finset β} {ρ : StrandDiagram α} :
    IsBoundaryMonotoneStep (M ∘ ofDual) t ρ.reverse ↔
      Set.InjOn M ρ.target ∧ Set.InjOn M ρ.source ∧ ρ.target.image M ⊆ t ∧
        Disjoint (ρ.source.image M) (t \ ρ.target.image M) := by
  rw [isBoundaryMonotoneStep_iff, injOn_source_reverse, injOn_target_reverse,
    image_source_reverse, image_target_reverse]

/-- **Starting at occupied pairs on both sides is enough.** If the chords of `ρ` start at distinct
pairs of `s`, end at distinct pairs of `t`, and `s` and `t` are disjoint, then `ρ` is a boundary
monotone step from `s` and `-ρ` one from `t`: the pairs at which `ρ` ends lie in `t`, so they
avoid `s`, and symmetrically. This is the inductive step of the statement that a sequence
satisfying the starting conditions for `Z` and for `-Z` from complementary sets is strongly
boundary monotone on both sides. -/
theorem isBoundaryMonotoneStep_and_reverse_of_image_subset {s t : Finset β} {ρ : StrandDiagram α}
    (hst : Disjoint s t) (hs : Set.InjOn M ρ.source) (ht : Set.InjOn M ρ.target)
    (hA : ρ.source.image M ⊆ s) (hB : ρ.target.image M ⊆ t) :
    IsBoundaryMonotoneStep M s ρ ∧ IsBoundaryMonotoneStep (M ∘ ofDual) t ρ.reverse :=
  ⟨⟨hs, ht, hA, disjoint_of_subset_left hB (disjoint_of_subset_right sdiff_subset hst.symm)⟩,
    isBoundaryMonotoneStep_reverse_iff.2 ⟨ht, hs, hB,
      disjoint_of_subset_left hA (disjoint_of_subset_right sdiff_subset hst)⟩⟩

/-- The pairs at the two ends of the chords of `ρ` are disjoint when `ρ` is a boundary monotone
step from `s` and `-ρ` one from a set `t` disjoint from `s`, and the two occupancies after them
are again disjoint. -/
theorem IsBoundaryMonotoneStep.disjoint_of_reverse {s t : Finset β} {ρ : StrandDiagram α}
    (hρ : IsBoundaryMonotoneStep M s ρ)
    (hρ' : IsBoundaryMonotoneStep (M ∘ ofDual) t ρ.reverse) (hst : Disjoint s t) :
    Disjoint (ρ.source.image M) (ρ.target.image M) ∧
      Disjoint (chordOccupancy M s ρ) (chordOccupancy (M ∘ ofDual) t ρ.reverse) := by
  have hA := hρ.image_source_subset
  have hB : ρ.target.image M ⊆ t := image_source_reverse (M := M) ρ ▸ hρ'.image_source_subset
  have hAB : Disjoint (ρ.source.image M) (ρ.target.image M) :=
    disjoint_of_subset_left hA (disjoint_of_subset_right hB hst)
  refine ⟨hAB, ?_⟩
  rw [chordOccupancy_reverse, chordOccupancy_def]
  refine disjoint_union_left.2 ⟨disjoint_union_right.2 ⟨?_, disjoint_sdiff_self_left⟩,
    disjoint_union_right.2 ⟨disjoint_sdiff_self_right, disjoint_comm.1 hAB⟩⟩
  exact disjoint_of_subset_left sdiff_subset (disjoint_of_subset_right sdiff_subset hst)

/-- **The reversed chords vacate the complement.** When no chord of `ρ` ends at a pair where a
chord of `ρ` starts, the occupancy after `-ρ` from the complement `sᶜ` is the complement of the
occupancy after `ρ` from `s`. -/
theorem chordOccupancy_reverse_compl [Fintype β] {ρ : StrandDiagram α}
    (hAB : Disjoint (ρ.source.image M) (ρ.target.image M)) (s : Finset β) :
    chordOccupancy (M ∘ ofDual) sᶜ ρ.reverse = (chordOccupancy M s ρ)ᶜ := by
  ext b
  have hb : b ∈ ρ.source.image M → b ∉ ρ.target.image M := fun hb ↦ disjoint_left.1 hAB hb
  simp only [chordOccupancy_reverse, mem_union, mem_sdiff, mem_compl, mem_chordOccupancy]
  tauto

/-- **Chords monotone for `Z` and for `-Z` do not end where they start.** If `(s, ρs)` is strongly
boundary monotone for `Z` and `(t, -ρs)` for `-Z`, with `s` and `t` disjoint, then no chord of a
set `ρᵢ` ends at a pair where a chord of `ρᵢ` starts. For `s = o(x)` and `t = o(x)ᶜ` these are the
conditions that `I_A(x) ⊗ a(ρ₁) ⊗ ⋯ ⊗ a(ρₙ)` and `I_D(x) ⊗ a(-ρ₁) ⊗ ⋯ ⊗ a(-ρₙ)` are nonzero. -/
theorem IsStronglyBoundaryMonotone.disjoint_image_source_image_target {s t : Finset β}
    {ρs : List (StrandDiagram α)} (h : IsStronglyBoundaryMonotone M s ρs)
    (h' : IsStronglyBoundaryMonotone (M ∘ ofDual) t (ρs.map reverse)) (hst : Disjoint s t) :
    ∀ ρ ∈ ρs, Disjoint (ρ.source.image M) (ρ.target.image M) := by
  induction ρs generalizing s t with
  | nil => simp
  | cons ρ ρs ih =>
    obtain ⟨hAB, hst'⟩ := h.1.disjoint_of_reverse h'.1 hst
    rintro σ (_ | ⟨_, hσ⟩)
    · exact hAB
    · exact ih h.2 h'.2 hst' σ hσ

/-- **The occupancies on the two sides stay complementary.** If `(s, ρs)` is strongly boundary
monotone for `Z` and `(sᶜ, -ρs)` for `-Z`, then after any part of the sequence the occupancy on the
side of `-Z` is the complement of that on the side of `Z`. This is the relation `I_D = I(o(·)ᶜ)`
between the type `A` and type `D` idempotents, carried along the sequence. -/
theorem IsStronglyBoundaryMonotone.chordsOccupancy_map_reverse_compl [Fintype β] {s : Finset β}
    {ρs : List (StrandDiagram α)} (h : IsStronglyBoundaryMonotone M s ρs)
    (h' : IsStronglyBoundaryMonotone (M ∘ ofDual) sᶜ (ρs.map reverse)) :
    chordsOccupancy (M ∘ ofDual) sᶜ (ρs.map reverse) = (chordsOccupancy M s ρs)ᶜ := by
  induction ρs generalizing s with
  | nil => rfl
  | cons ρ ρs ih =>
    obtain ⟨hAB, -⟩ := h.1.disjoint_of_reverse h'.1 disjoint_compl_right
    have hocc := chordOccupancy_reverse_compl hAB s
    rw [List.map_cons, chordsOccupancy_cons, chordsOccupancy_cons, hocc]
    exact ih h.2 (hocc ▸ h'.2)

end Reverse

end StrandsAlgebra

end TauCeti
