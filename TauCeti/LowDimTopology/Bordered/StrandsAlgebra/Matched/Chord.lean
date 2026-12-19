/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.StrandsAlgebra.BoundaryMonotone
public import TauCeti.LowDimTopology.Bordered.StrandsAlgebra.Differential

/-!
# Products and differentials of chords in the algebra of a matching

Let `M : α → β` be a matching of the points of a finite linear order `α` by the pairs `β`, as for
the algebra `A(Z)` of a pointed matched circle (`TauCeti.StrandsAlgebra.matchedSubalgebra`). A
chord from `i` up to `j` has the algebra element `a(i ↦ j)` (`TauCeti.StrandsAlgebra.chordElement`
of the single strand `i ↦ j`), the sum of the generators `a(i ↦ j, h)` which complete the chord by
horizontal strands over sets `h` of pairs avoiding its ends. This file computes the products and
differentials of these elements after an idempotent `I(s)`, which is what the identity type `DD`
bimodule needs.

* **A chord after an idempotent.** `I(s) a(i ↦ j)` is the generator `a(i ↦ j, s \ {M i})` when
  the chord starts at a pair of `s` and ends at a pair which is not among the others, and zero
  otherwise (`TauCeti.StrandsAlgebra.matchedIdem_mul_chordElement_single`).
* **Abutting chords concatenate**: `I(s) a(i ↦ w) a(w ↦ j) = I(s) a(i ↦ j)` for `i < w < j`, unless
  a horizontal strand of `I(s)` sits over the pair of `w`
  (`TauCeti.StrandsAlgebra.matchedIdem_mul_chordElement_single_mul_chordElement_single`).
* **Two other chords.** For chords `i ↦ j` and `i' ↦ j'` with `j ≠ i'`, the second can follow the
  first only if a horizontal strand of the first sits at `i'` and one of the second at `j`; the
  product `I(s) a(i ↦ j) a(i' ↦ j')` is then the generator of the two chords, provided the two
  diagrams are composable
  (`TauCeti.StrandsAlgebra.matchedIdem_mul_chordElement_single_mul_chordElement_single_of_ne`).
  For four distinct points this fails only for overlapping chords `i < i' < j < j'`
  (`TauCeti.StrandDiagram.composable_addHorizontal_single_iff`), and the resulting diagram of two
  chords does not depend on their order (`TauCeti.StrandDiagram.addHorizontal_single_trans_comm`).
* **The differential.** The crossings of a chord `i ↦ j` with its horizontal strands are those at
  the points `w` between `i` and `j`, and resolving one splits the chord into the abutting chords
  `i ↦ w` and `w ↦ j` with exactly one crossing fewer, so
  `d a(i ↦ j, k) = ∑_w a(i ↦ w, w ↦ j, k \ {M w})` over those `w` whose pair lies in `k`
  (`TauCeti.StrandsAlgebra.differential_horizontalCompletion_single`). When the ends of the chord
  are not matched this gives `I(s) d a(i ↦ j) = ∑_w I(s) a(w ↦ j) a(i ↦ w)`
  (`TauCeti.StrandsAlgebra.matchedIdem_mul_differential_chordElement_single`). When they are
  matched the formula fails: for the genus-one circle, `d a(ρ₁₂)` is nonzero in the summand with
  two strands, while `a(ρ₂) a(ρ₁) = 0`.

The last section restates these facts in the algebra of the matching itself, with the idempotents
`TauCeti.StrandsAlgebra.matchedSubalgebraIdem` and the chords
`TauCeti.StrandsAlgebra.matchedChord`, extended by zero to all pairs of points.

## Main definitions

* `TauCeti.StrandsAlgebra.matchedChord`: the element `a(i ↦ j)` in the algebra of the matching, and
  zero unless `i < j`.

## Main results

* `TauCeti.StrandsAlgebra.differential_horizontalCompletion_single`: the differential of a chord
  with horizontal strands.
* `TauCeti.StrandsAlgebra.matchedIdem_mul_chordElement_single_mul_chordElement_single`,
  `TauCeti.StrandsAlgebra.matchedIdem_mul_chordElement_single_mul_chordElement_single_of_ne`:
  products of two chords after an idempotent.
* `TauCeti.StrandsAlgebra.matchedIdem_mul_differential_chordElement_single`: the differential of a
  chord after an idempotent.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bordered Heegaard Floer homology*, Mem. Amer.
  Math. Soc. **254** (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687), §3.1
  (the strands algebra and its differential) and §3.2 (the algebra of a pointed matched circle and
  its elements `a(ρ)`).
-/

public section

noncomputable section

open Finset OrderDual

namespace TauCeti

namespace StrandDiagram

variable {α : Type*} [LinearOrder α] [Fintype α]

/-! ### Resolving a crossing of a chord with a horizontal strand -/

section ChordHorizontal

variable {i j : α} (h : i < j) {U : Finset α}

variable {u : α} (hu : u ∈ U) (hiu : i < u) (huj : u < j)
include h hu hiu huj

/-- Resolving the crossing of the chord `i ↦ j` with the horizontal strand at `u` gives the strands
`i ↦ u` and `u ↦ j`, keeping the other horizontal strands. -/
private theorem mem_resolve_single_addHorizontal (hiU : i ∉ U) (hjU : j ∉ U) {k l : α} :
    l ∈ ((single i j h.le).addHorizontal U).resolve (i, u) k ↔
      k = i ∧ l = u ∨ k = u ∧ l = j ∨ k ∈ U.erase u ∧ l = k := by
  have hp : (i, u) ∈ ((single i j h.le).addHorizontal U).inversions := by
    rw [inversions_single_addHorizontal h.le hiU hjU]
    exact mem_image_of_mem _ (mem_filter.2 ⟨hu, hiu, huj⟩)
  rw [Option.mem_def, resolve_apply hp, ← Option.mem_def, mem_single_addHorizontal h.le hiU hjU,
    Equiv.swap_apply_def, mem_erase]
  split_ifs <;> grind

/-- The resolution of the crossing of the chord `i ↦ j` with the horizontal strand at `u` is the
pair of abutting chords `i ↦ u` and `u ↦ j`, completed by the other horizontal strands. -/
private theorem resolve_single_addHorizontal (hiU : i ∉ U) (hjU : j ∉ U) :
    ((single i j h.le).addHorizontal U).resolve (i, u) =
      (((single u j huj.le).addHorizontal {i}).trans
        ((single i u hiu.le).addHorizontal {j})).addHorizontal (U.erase u) := by
  refine ext fun k ↦ Option.ext fun l ↦ ?_
  rw [← Option.mem_def, ← Option.mem_def, mem_resolve_single_addHorizontal h hu hiu huj hiU hjU,
    mem_addHorizontal, mem_addHorizontal_single_trans hiu.ne' (hiu.trans huj).ne' huj.ne']
  grind

/-- **Each crossing of a chord with a horizontal strand is resolvable**: the resolution has exactly
one crossing fewer, since every other horizontal strand strictly between `i` and `j` crosses
exactly one of the strands `i ↦ u` and `u ↦ j`. -/
private theorem inversionCount_resolve_single_addHorizontal_add_one (hiU : i ∉ U) (hjU : j ∉ U) :
    (((single i j h.le).addHorizontal U).resolve (i, u)).inversionCount + 1 =
      ((single i j h.le).addHorizontal U).inversionCount := by
  set A : Finset α := {v ∈ U | i < v ∧ v < u}
  set B : Finset α := {v ∈ U | u < v ∧ v < j}
  have hinv : (((single i j h.le).addHorizontal U).resolve (i, u)).inversions =
      A.image (Prod.mk i) ∪ B.image (Prod.mk u) := by
    ext ⟨p, q⟩
    simp only [StrandDiagram.mem_inversions, mem_resolve_single_addHorizontal h hu hiu huj hiU hjU,
      mem_union, mem_image, mem_filter, A, B, mem_erase, Prod.mk.injEq]
    constructor
    · rintro ⟨hpq, a, ha, b, hb, hba⟩
      grind
    · rintro (⟨v, ⟨hv, h₁, h₂⟩, rfl, rfl⟩ | ⟨v, ⟨hv, h₁, h₂⟩, rfl, rfl⟩)
      · exact ⟨h₁, u, .inl ⟨rfl, rfl⟩, v, .inr (.inr ⟨⟨h₂.ne, hv⟩, rfl⟩), h₂⟩
      · exact ⟨h₁, j, .inr (.inl ⟨rfl, rfl⟩), v, .inr (.inr ⟨⟨h₁.ne', hv⟩, rfl⟩), h₂⟩
  have hdisj : Disjoint (A.image (Prod.mk i)) (B.image (Prod.mk u)) := by
    simp only [disjoint_left, mem_image]
    rintro _ ⟨v, -, rfl⟩ ⟨v', -, he⟩
    exact hiu.ne' (congrArg Prod.fst he)
  have hsplit : ({v ∈ U | i < v ∧ v < j} : Finset α) = insert u (A ∪ B) := by
    ext v
    simp only [mem_filter, mem_insert, mem_union, A, B]
    grind
  have huAB : u ∉ A ∪ B := by simp [A, B]
  have hAB : Disjoint A B := by
    simp only [disjoint_left, mem_filter, A, B]
    exact fun _ h₁ h₂ ↦ lt_asymm h₁.2.2 h₂.2.1
  rw [inversionCount_single_addHorizontal h.le hiU hjU, inversionCount_def, hinv,
    card_union_of_disjoint hdisj, card_image_of_injective _ (Prod.mk_right_injective i),
    card_image_of_injective _ (Prod.mk_right_injective u), hsplit, card_insert_of_notMem huAB,
    card_union_of_disjoint hAB]

end ChordHorizontal

end StrandDiagram

namespace StrandsAlgebra

open StrandDiagram

section Semiring

variable {R α β : Type*} [CommSemiring R] [LinearOrder α] [Fintype α] [DecidableEq β]
  [Fintype β] {M : α → β}

/-! ### The differential of a chord -/

omit [Fintype β] in
/-- Regrouping a sum over the choices `U` of points over the pairs `k` and over points `u ∈ U` by
the point `u`: the choices containing `u` are those of `k` with the pair of `u` removed, with `u`
added. -/
private theorem sum_matchedChoices_sum_filter {γ : Type*} [AddCommMonoid γ] (k : Finset β)
    (P : α → Prop) [DecidablePred P] (G : α → Finset α → γ) :
    ∑ U ∈ matchedChoices M k, ∑ u ∈ U with P u, G u (U.erase u) =
      ∑ u with P u, if M u ∈ k then ∑ V ∈ matchedChoices M (k.erase (M u)), G u V else 0 := by
  rw [sum_comm' (t' := {u | P u}) (s' := fun u ↦ {U ∈ matchedChoices M k | u ∈ U})
    (fun U u ↦ by simp only [mem_filter, mem_univ, true_and]; tauto)]
  refine sum_congr rfl fun u _ ↦ ?_
  split_ifs with hu
  · refine sum_nbij' (fun U ↦ U.erase u) (fun V ↦ insert u V) ?_ ?_ ?_ ?_ fun _ _ ↦ rfl
    · intro U hU
      obtain ⟨hU, huU⟩ := mem_filter.1 hU
      obtain ⟨hk, hinj⟩ := mem_matchedChoices.1 hU
      refine mem_matchedChoices.2 ⟨?_, hinj.mono (by simp)⟩
      ext b
      simp only [mem_image, mem_erase, ← hk]
      constructor
      · rintro ⟨v, ⟨hvu, hv⟩, rfl⟩
        exact ⟨fun he ↦ hvu (hinj hv huU he), v, hv, rfl⟩
      · rintro ⟨hb, v, hv, rfl⟩
        exact ⟨v, ⟨fun he ↦ hb (he ▸ rfl), hv⟩, rfl⟩
    · intro V hV
      obtain ⟨hk, hinj⟩ := mem_matchedChoices.1 hV
      have huV : M u ∉ V.image M := by simp [hk]
      refine mem_filter.2 ⟨mem_matchedChoices.2 ⟨?_, ?_⟩, mem_insert_self u V⟩
      · rw [image_insert, hk, insert_erase hu]
      · rw [coe_insert, Set.injOn_insert fun h ↦ huV (mem_image_of_mem M h)]
        exact ⟨hinj, by simpa using huV⟩
    · intro U hU
      exact insert_erase (mem_filter.1 hU).2
    · intro V hV
      obtain ⟨hk, -⟩ := mem_matchedChoices.1 hV
      exact erase_insert fun h ↦ (by simp [hk] : M u ∉ V.image M) (mem_image_of_mem M h)
  · refine sum_eq_zero fun U hU ↦ absurd ?_ hu
    obtain ⟨hU, huU⟩ := mem_filter.1 hU
    exact (mem_matchedChoices.1 hU).1 ▸ mem_image_of_mem M huU

omit [Fintype β] in
/-- **The differential of a chord with horizontal strands.** The generator `a(i ↦ j, k)` has
differential the sum, over the points `w` strictly between `i` and `j` whose pair lies in `k`, of
the generators of the abutting chords `i ↦ w` and `w ↦ j` with horizontal strands over the other
pairs of `k`: resolving the crossing of the chord with the horizontal strand at `w` splits it
there. The pair of abutting chords is written as the composite of `w ↦ j` with `i ↦ w`. -/
theorem differential_horizontalCompletion_single {i j : α} (h : i < j) {k : Finset β}
    (hi : M i ∉ k) (hj : M j ∉ k) :
    differential R α (horizontalCompletion M (single i j h.le) k) =
      ∑ w : {w // i < w ∧ w < j}, if M w.val ∈ k then
        horizontalCompletion M (((single w.val j w.prop.2.le).addHorizontal {i}).trans
          ((single i w.val w.prop.1.le).addHorizontal {j})) (k.erase (M w.val))
      else 0 := by
  classical
  set G : α → Finset α → StrandsAlgebra R α := fun u V ↦
    if hu : i < u ∧ u < j then
      of ((((single u j hu.2.le).addHorizontal {i}).trans
        ((single i u hu.1.le).addHorizontal {j})).addHorizontal V)
    else 0 with hG
  have hR : (∑ w : {w // i < w ∧ w < j}, if M w.val ∈ k then
        horizontalCompletion M (((single w.val j w.prop.2.le).addHorizontal {i}).trans
          ((single i w.val w.prop.1.le).addHorizontal {j})) (k.erase (M w.val))
      else 0 : StrandsAlgebra R α) =
      ∑ u with i < u ∧ u < j,
        if M u ∈ k then ∑ V ∈ matchedChoices M (k.erase (M u)), G u V else 0 := by
    rw [sum_subtype ({u | i < u ∧ u < j} : Finset α) (p := fun u ↦ i < u ∧ u < j)
      (fun _ ↦ by simp) fun u ↦
        if M u ∈ k then ∑ V ∈ matchedChoices M (k.erase (M u)), G u V else 0]
    refine Fintype.sum_congr _ _ fun w ↦ ?_
    simp only [hG, horizontalCompletion_def, w.prop, and_self, dite_true]
  have hL : differential R α (horizontalCompletion M (single i j h.le) k) =
      ∑ U ∈ matchedChoices M k, ∑ u ∈ U with i < u ∧ u < j, G u (U.erase u) := by
    rw [horizontalCompletion_def, map_sum]
    refine sum_congr rfl fun U hU ↦ ?_
    obtain ⟨hk, -⟩ := mem_matchedChoices.1 hU
    have hiU : i ∉ U := fun h' ↦ hi (hk ▸ mem_image_of_mem M h')
    have hjU : j ∉ U := fun h' ↦ hj (hk ▸ mem_image_of_mem M h')
    have hres : ((single i j h.le).addHorizontal U).resolvableInversions =
        ({u ∈ U | i < u ∧ u < j} : Finset α).image (Prod.mk i) := by
      ext p
      rw [mem_resolvableInversions, inversions_single_addHorizontal h.le hiU hjU,
        and_iff_left_iff_imp, mem_image]
      rintro ⟨u, hu, rfl⟩
      obtain ⟨hu, hiu, huj⟩ := mem_filter.1 hu
      exact inversionCount_resolve_single_addHorizontal_add_one h hu hiu huj hiU hjU
    rw [differential_of, hres, sum_image fun _ _ _ _ he ↦ Prod.mk_right_injective i he]
    refine sum_congr rfl fun u hu ↦ ?_
    obtain ⟨hu, hiu, huj⟩ := mem_filter.1 hu
    simp only [resolve_single_addHorizontal h hu hiu huj hiU hjU, hG, hiu, huj, and_self,
      dite_true]
  rw [hL, hR, sum_matchedChoices_sum_filter]

/-! ### A chord after an idempotent -/

omit [Fintype β] in
/-- A chord `i ↦ j` with horizontal strands over a set `k` of pairs indexes a generator when the
pairs of its ends are not in `k`. -/
theorem isMatchedGenerator_single {i j : α} (h : i < j) {k : Finset β} (hi : M i ∉ k)
    (hj : M j ∉ k) : IsMatchedGenerator M (single i j h.le) k :=
  (isMatchedGenerator_single_empty M h).of_disjoint <| by
    simpa [source_single, target_single, disjoint_insert_left] using ⟨hi, hj⟩

omit [Fintype β] in
/-- A chord `i ↦ j` with horizontal strands over the pairs of `s` other than that of `i` indexes a
generator when the pair of `j` is not among them. -/
theorem isMatchedGenerator_single_erase {i j : α} (h : i < j) {s : Finset β}
    (hj : M j ∉ s.erase (M i)) : IsMatchedGenerator M (single i j h.le) (s.erase (M i)) :=
  isMatchedGenerator_single h (notMem_erase _ _) hj

/-- **A chord after an idempotent.** The product `I(s) a(i ↦ j)` is the generator of the chord with
horizontal strands over the pairs of `s` other than that of `i`, when the chord starts at a pair of
`s` and ends at a pair which is not among them; otherwise it is zero. -/
theorem matchedIdem_mul_chordElement_single (s : Finset β) {i j : α} (h : i < j) :
    matchedIdem R M s * chordElement R M (single i j h.le) =
      if M i ∈ s ∧ M j ∉ s.erase (M i) then
        horizontalCompletion M (single i j h.le) (s.erase (M i))
      else 0 := by
  rw [matchedIdem_mul_chordElement (isMatchedGenerator_single_empty M h), source_single,
    target_single, image_singleton, image_singleton, sdiff_singleton_eq_erase]
  simp [singleton_subset_iff]

omit [Fintype β] in
/-- The generator `I(s) a(i ↦ j)` ends at the idempotent of the pairs of `s` with that of `i`
replaced by that of `j`. -/
private theorem horizontalCompletion_single_eq_mul_matchedIdem {i j : α} (h : i < j)
    {s : Finset β} (hj : M j ∉ s.erase (M i)) :
    (horizontalCompletion M (single i j h.le) (s.erase (M i)) : StrandsAlgebra R α) =
      horizontalCompletion M (single i j h.le) (s.erase (M i)) *
        matchedIdem R M (insert (M j) (s.erase (M i))) := by
  rw [horizontalCompletion_mul_matchedIdem (isMatchedGenerator_single_erase h hj), ite_eq_left]
  rw [target_single, image_singleton, insert_eq]

/-- **Two abutting chords concatenate.** For `i < w < j`, the chord `i ↦ w` followed by the chord
`w ↦ j` after the idempotent `I(s)` is the chord `i ↦ j`, unless a horizontal strand of `I(s)`
sits over the pair of `w`: then the second chord cannot start, and the product vanishes. -/
theorem matchedIdem_mul_chordElement_single_mul_chordElement_single (s : Finset β) {i w j : α}
    (hiw : i < w) (hwj : w < j) :
    matchedIdem R M s * chordElement R M (single i w hiw.le) *
        chordElement R M (single w j hwj.le) =
      if M w ∈ s.erase (M i) then 0
      else matchedIdem R M s * chordElement R M (single i j (hiw.trans hwj).le) := by
  rw [matchedIdem_mul_chordElement_single s hiw,
    matchedIdem_mul_chordElement_single s (hiw.trans hwj)]
  by_cases hv : M i ∈ s ∧ M w ∉ s.erase (M i)
  · rw [ite_eq_left hv, ite_eq_right hv.2, horizontalCompletion_single_eq_mul_matchedIdem hiw hv.2,
      mul_assoc, matchedIdem_mul_chordElement_single _ hwj, erase_insert hv.2]
    simp only [mem_insert_self, true_and, hv.1]
    by_cases hj : M j ∈ s.erase (M i)
    · simp [hj]
    have hw : M w ∉ s.erase (M i) := hv.2
    rw [ite_eq_left hj, ite_eq_left hj, horizontalCompletion_mul_horizontalCompletion
      (isMatchedGenerator_single_erase hiw hw) (isMatchedGenerator_single hwj hw hj)]
    have hf : ({y ∈ ({w} : Finset α) | M y ∈ s.erase (M i)} : Finset α) = ∅ := by
      rw [filter_singleton, ite_eq_right hw]
    simp only [source_single, target_single, hf, addHorizontal_empty, inter_self, true_and,
      composable_single_single, ite_true, single_trans_single]
  · rw [ite_eq_right hv, zero_mul]
    split_ifs with hw h'
    · rfl
    · exact absurd ⟨h'.1, hw⟩ hv
    · rfl

/-- **Two chords after an idempotent.** For chords `i ↦ j` and `i' ↦ j'` with `j ≠ i'`, the product
`I(s) a(i ↦ j) a(i' ↦ j')` is the generator of the two chords, completed by horizontal strands over
the pairs of `s` other than those of `i` and `i'`, when the first chord is a step from `s`, the
second starts at a pair of `s` other than that of `i` and is a step after the first, and the two
chords, each completed by a horizontal strand at the start or end of the other, are composable;
otherwise it is zero. -/
theorem matchedIdem_mul_chordElement_single_mul_chordElement_single_of_ne (s : Finset β)
    {i j i' j' : α} (h : i < j) (h' : i' < j') (hji : j ≠ i') :
    matchedIdem R M s * chordElement R M (single i j h.le) *
        chordElement R M (single i' j' h'.le) =
      if M i ∈ s ∧ M j ∉ s.erase (M i) ∧ M i' ∈ s.erase (M i) ∧
          M j' ∉ (insert (M j) (s.erase (M i))).erase (M i') ∧
          ((single i j h.le).addHorizontal {i'}).Composable
            ((single i' j' h'.le).addHorizontal {j}) then
        horizontalCompletion M (((single i j h.le).addHorizontal {i'}).trans
          ((single i' j' h'.le).addHorizontal {j})) ((s.erase (M i)).erase (M i'))
      else 0 := by
  rw [matchedIdem_mul_chordElement_single s h]
  by_cases hv : M i ∈ s ∧ M j ∉ s.erase (M i)
  swap
  · rw [ite_eq_right hv, zero_mul, ite_eq_right fun hc ↦ hv ⟨hc.1, hc.2.1⟩]
  rw [ite_eq_left hv, horizontalCompletion_single_eq_mul_matchedIdem h hv.2, mul_assoc,
    matchedIdem_mul_chordElement_single _ h']
  set t := insert (M j) (s.erase (M i)) with ht
  by_cases hv' : M i' ∈ t ∧ M j' ∉ t.erase (M i')
  swap
  · rw [ite_eq_right hv', mul_zero, ite_eq_right]
    rintro ⟨-, -, hi', hj', -⟩
    exact hv' ⟨mem_insert_of_mem hi', hj'⟩
  rw [ite_eq_left hv', horizontalCompletion_mul_horizontalCompletion
    (isMatchedGenerator_single_erase h hv.2) (isMatchedGenerator_single_erase h' hv'.2),
    source_single, target_single, image_singleton, image_singleton]
  by_cases hi' : M i' ∈ s.erase (M i)
  · have hjt : M j ∈ t.erase (M i') :=
      mem_erase.2 ⟨fun he ↦ hv.2 (he ▸ hi'), mem_insert_self _ _⟩
    have hf : ({y ∈ ({i'} : Finset α) | M y ∈ s.erase (M i)} : Finset α) = {i'} := by
      rw [filter_singleton, ite_eq_left hi']
    have hf' : ({y ∈ ({j} : Finset α) | M y ∈ t.erase (M i')} : Finset α) = {j} := by
      rw [filter_singleton, ite_eq_left hjt]
    have hU : {M j} ∪ s.erase (M i) = {M i'} ∪ t.erase (M i') := by
      rw [← insert_eq, ← insert_eq, insert_erase hv'.1]
    have hI : s.erase (M i) ∩ t.erase (M i') = (s.erase (M i)).erase (M i') := by
      ext b
      simp only [ht, mem_inter, mem_erase, mem_insert]
      have := hv.2
      grind
    simp only [hf, hf', hU, hI, true_and, hv.1, hv.2, hi', hv'.2, not_false_eq_true]
  · -- The pair of `i'` is then that of `j`, so the second chord cannot start after the first.
    have hMi' : M i' = M j := by
      rcases mem_insert.1 hv'.1 with he | he
      · exact he
      · exact absurd he hi'
    have hf : ({y ∈ ({i'} : Finset α) | M y ∈ s.erase (M i)} : Finset α) = ∅ := by
      rw [filter_singleton, ite_eq_right hi']
    have hf' : ({y ∈ ({j} : Finset α) | M y ∈ t.erase (M i')} : Finset α) = ∅ := by
      rw [filter_singleton, ite_eq_right (by simp [hMi'])]
    rw [hf, hf', addHorizontal_empty, addHorizontal_empty, ite_eq_right, ite_eq_right]
    · exact fun hc ↦ hi' hc.2.2.1
    · exact fun hc ↦ hji (composable_single_single_iff.1 hc.2)

/-- **The differential of a chord after an idempotent.** For a chord `i ↦ j` whose ends are not
matched, `I(s) d a(i ↦ j)` is the sum over the points `w` strictly between `i` and `j` of
`I(s) a(w ↦ j) a(i ↦ w)`. The term of `w` vanishes unless the chord starts at a pair of `s`, ends
at a pair outside `s`, and the pair of `w` lies in `s` other than that of `i`. -/
theorem matchedIdem_mul_differential_chordElement_single [CharP R 2] (s : Finset β) {i j : α}
    (h : i < j) (hij : M i ≠ M j) :
    matchedIdem R M s * differential R α (chordElement R M (single i j h.le)) =
      ∑ w : {w // i < w ∧ w < j}, matchedIdem R M s *
        chordElement R M (single w.val j w.prop.2.le) *
          chordElement R M (single i w.val w.prop.1.le) := by
  rw [← zero_add (matchedIdem R M s * _), ← zero_mul (chordElement R M (single i j h.le)),
    ← differential_matchedIdem M s, ← differential_mul, matchedIdem_mul_chordElement_single s h]
  by_cases hv : M i ∈ s ∧ M j ∉ s.erase (M i)
  · rw [ite_eq_left hv, differential_horizontalCompletion_single h (notMem_erase _ _) hv.2]
    refine Fintype.sum_congr _ _ fun w ↦ ?_
    rw [matchedIdem_mul_chordElement_single_mul_chordElement_single_of_ne s w.prop.2 w.prop.1 h.ne',
      erase_right_comm]
    have hc := composable_addHorizontal_single_of_lt w.prop.1 w.prop.2
    have hj : M j ∉ s := fun hj ↦ hv.2 (mem_erase.2 ⟨hij.symm, hj⟩)
    by_cases hw : M w.val ∈ s.erase (M i)
    · rw [ite_eq_left hw, ite_eq_left]
      simp only [mem_erase, mem_insert] at hw ⊢
      grind
    · rw [ite_eq_right hw, ite_eq_right]
      simp only [mem_erase, mem_insert, not_and] at hw ⊢
      grind
  · rw [ite_eq_right hv, map_zero]
    refine (sum_eq_zero fun w _ ↦ ?_).symm
    rw [matchedIdem_mul_chordElement_single_mul_chordElement_single_of_ne s w.prop.2 w.prop.1 h.ne',
      ite_eq_right]
    simp only [mem_erase, mem_insert, not_and] at hv ⊢
    grind

end Semiring

/-! ### Chords in the algebra of the matching -/

section Subalgebra

variable (R : Type*) {α β : Type*} [CommRing R] [LinearOrder α] [Fintype α] [DecidableEq β]
  [Fintype β] (M : α → β)

/-- The element `a(i ↦ j)` of a chord from `i` up to `j`, as an element of the algebra of the
matching, and zero unless `i < j`. -/
def matchedChord (i j : α) : matchedSubalgebra R M :=
  if h : i < j then
    ⟨chordElement R M (single i j h.le),
      matchedAlgebra_le_matchedSubalgebra (chordElement_mem_matchedAlgebra _)⟩
  else 0

variable {R M}

/-- For `i < j`, `matchedChord R M i j` is the element `a(i ↦ j)` of the single strand. -/
theorem coe_matchedChord_of_lt {i j : α} (h : i < j) :
    (matchedChord R M i j : StrandsAlgebra R α) = chordElement R M (single i j h.le) := by
  rw [matchedChord, dite_eq_left h]

/-- There is no chord from `i` up to `j` unless `i < j`. -/
theorem matchedChord_of_not_lt {i j : α} (h : ¬i < j) : matchedChord R M i j = 0 := by
  rw [matchedChord, dite_eq_right h]

/-- The chord from `j` up to `i` of the reversed order is the rotation `-ξ = ξ.reverse` of the
chord `ξ` from `i` up to `j`, as in `TauCeti.StrandsAlgebra.isBoundaryMonotoneStep_reverse_iff`. -/
theorem coe_matchedChord_toDual {i j : α} (h : i < j) :
    (matchedChord R (M ∘ ofDual) (toDual j) (toDual i) : StrandsAlgebra R αᵒᵈ) =
      chordElement R (M ∘ ofDual) (single i j h.le).reverse := by
  rw [coe_matchedChord_of_lt (α := αᵒᵈ) (toDual_lt_toDual.2 h), reverse_single]

/-- `I(s) a(i ↦ j)` for a chord `i < j`. -/
theorem coe_matchedSubalgebraIdem_mul_matchedChord {s : Finset β} {i j : α} (h : i < j) :
    ((matchedSubalgebraIdem R M s * matchedChord R M i j : matchedSubalgebra R M) :
        StrandsAlgebra R α) =
      if M i ∈ s ∧ M j ∉ s.erase (M i) then
        horizontalCompletion M (single i j h.le) (s.erase (M i))
      else 0 := by
  rw [MulMemClass.coe_mul, coe_matchedSubalgebraIdem, coe_matchedChord_of_lt h,
    matchedIdem_mul_chordElement_single s h]

/-- `I(s) a(i ↦ j)` vanishes unless `i < j`, the chord starts at a pair of `s` and ends at a pair
which is not among the others. -/
theorem matchedSubalgebraIdem_mul_matchedChord_eq_zero {s : Finset β} {i j : α}
    (h : ¬(i < j ∧ M i ∈ s ∧ M j ∉ s.erase (M i))) :
    matchedSubalgebraIdem R M s * matchedChord R M i j = 0 := by
  by_cases hij : i < j
  · refine Subtype.ext ?_
    rw [coe_matchedSubalgebraIdem_mul_matchedChord hij, ite_eq_right fun h' ↦ h ⟨hij, h'⟩,
      ZeroMemClass.coe_zero]
  · rw [matchedChord_of_not_lt hij, mul_zero]

/-- The right idempotent of `I(s) a(i ↦ j)` is that of `s` with the pair of `i` replaced by that of
`j`. -/
theorem matchedSubalgebraIdem_mul_matchedChord_mul_matchedSubalgebraIdem (s : Finset β)
    (i j : α) :
    matchedSubalgebraIdem R M s * matchedChord R M i j *
        matchedSubalgebraIdem R M (insert (M j) (s.erase (M i))) =
      matchedSubalgebraIdem R M s * matchedChord R M i j := by
  by_cases hij : i < j
  · refine Subtype.ext ?_
    have := matchedIdem_mul_chordElement_mul_matchedIdem_chordOccupancy (R := R) (M := M)
      (single i j hij.le) s
    rw [chordOccupancy_def, source_single, target_single, image_singleton, image_singleton,
      sdiff_singleton_eq_erase, union_comm, ← insert_eq] at this
    simpa [coe_matchedChord_of_lt hij] using this
  · rw [matchedChord_of_not_lt hij, mul_zero, zero_mul]

/-- **Abutting chords concatenate after an idempotent**, unless a horizontal strand of `I(s)` sits
over the pair of the common point. -/
theorem matchedSubalgebraIdem_mul_matchedChord_mul_matchedChord (s : Finset β) {i w j : α}
    (hiw : i < w) (hwj : w < j) :
    matchedSubalgebraIdem R M s * matchedChord R M i w * matchedChord R M w j =
      if M w ∈ s.erase (M i) then 0
      else matchedSubalgebraIdem R M s * matchedChord R M i j := by
  refine Subtype.ext ?_
  have := matchedIdem_mul_chordElement_single_mul_chordElement_single (R := R) (M := M) s hiw hwj
  split_ifs at this ⊢ <;>
    simpa [coe_matchedChord_of_lt hiw, coe_matchedChord_of_lt hwj,
      coe_matchedChord_of_lt (hiw.trans hwj)] using this

/-- Two chords `i ↦ j` and `i' ↦ j'` with `j ≠ i'` after an idempotent. -/
theorem coe_matchedSubalgebraIdem_mul_matchedChord_mul_matchedChord (s : Finset β)
    {i j i' j' : α} (h : i < j) (h' : i' < j') (hji : j ≠ i') :
    ((matchedSubalgebraIdem R M s * matchedChord R M i j * matchedChord R M i' j' :
        matchedSubalgebra R M) : StrandsAlgebra R α) =
      if M i ∈ s ∧ M j ∉ s.erase (M i) ∧ M i' ∈ s.erase (M i) ∧
          M j' ∉ (insert (M j) (s.erase (M i))).erase (M i') ∧
          ((single i j h.le).addHorizontal {i'}).Composable
            ((single i' j' h'.le).addHorizontal {j}) then
        horizontalCompletion M (((single i j h.le).addHorizontal {i'}).trans
          ((single i' j' h'.le).addHorizontal {j})) ((s.erase (M i)).erase (M i'))
      else 0 := by
  rw [MulMemClass.coe_mul, MulMemClass.coe_mul, coe_matchedSubalgebraIdem,
    coe_matchedChord_of_lt h, coe_matchedChord_of_lt h',
    matchedIdem_mul_chordElement_single_mul_chordElement_single_of_ne s h h' hji]

/-- **Two chords from the same point vanish after an idempotent**: after `I(s) a(i ↦ j)`, no
horizontal strand sits at `i`, so the chord `i ↦ j'` cannot follow. -/
theorem matchedSubalgebraIdem_mul_matchedChord_mul_matchedChord_eq_zero (s : Finset β)
    (i j j' : α) :
    matchedSubalgebraIdem R M s * matchedChord R M i j * matchedChord R M i j' = 0 := by
  by_cases h : i < j
  · by_cases h' : i < j'
    · refine Subtype.ext ?_
      rw [coe_matchedSubalgebraIdem_mul_matchedChord_mul_matchedChord s h h' h.ne',
        ite_eq_right (by simp), ZeroMemClass.coe_zero]
    · rw [matchedChord_of_not_lt h', mul_zero]
  · rw [matchedChord_of_not_lt h, mul_zero, zero_mul]

/-- **The differential of a chord after an idempotent**: `I(s) d a(i ↦ j)` is the sum of the
products `I(s) a(w ↦ j) a(i ↦ w)` over the points `w`, unless the ends of the chord are matched and
its pair lies in `s`. -/
theorem matchedSubalgebraIdem_mul_matchedDifferential_matchedChord [CharP R 2] {s : Finset β}
    {i j : α} (h : ¬(M i ∈ s ∧ M j = M i)) :
    matchedSubalgebraIdem R M s * matchedDifferential R M (matchedChord R M i j) =
      ∑ w, matchedSubalgebraIdem R M s * matchedChord R M w j * matchedChord R M i w := by
  by_cases hij : i < j
  swap
  · rw [matchedChord_of_not_lt hij, map_zero, mul_zero]
    refine (sum_eq_zero fun w _ ↦ ?_).symm
    by_cases hw : i < w ∧ w < j
    · exact absurd (hw.1.trans hw.2) hij
    · rcases not_and_or.1 hw with hw | hw
      · rw [matchedChord_of_not_lt hw, mul_zero]
      · rw [matchedChord_of_not_lt hw, mul_zero, zero_mul]
  -- The sum runs over the points strictly between `i` and `j`.
  have hsum : ∑ w, matchedSubalgebraIdem R M s * matchedChord R M w j * matchedChord R M i w =
      ∑ w : {w // i < w ∧ w < j},
        matchedSubalgebraIdem R M s * matchedChord R M w.val j * matchedChord R M i w.val := by
    rw [← sum_subtype ({w | i < w ∧ w < j} : Finset α) (p := fun w ↦ i < w ∧ w < j)
      (fun _ ↦ by simp) fun w ↦
        matchedSubalgebraIdem R M s * matchedChord R M w j * matchedChord R M i w, sum_filter]
    refine sum_congr rfl fun w _ ↦ ?_
    split_ifs with hw
    · rfl
    rcases not_and_or.1 hw with hw | hw
    · rw [matchedChord_of_not_lt hw, mul_zero]
    · rw [matchedChord_of_not_lt hw, mul_zero, zero_mul]
  rw [hsum]
  by_cases hM : M i = M j
  · -- The chord does not start at a pair of `s`, so both sides vanish.
    have hi : M i ∉ s := fun hi ↦ h ⟨hi, hM.symm⟩
    have h₀ : matchedSubalgebraIdem R M s * matchedChord R M i j = 0 :=
      matchedSubalgebraIdem_mul_matchedChord_eq_zero fun h' ↦ hi h'.2.1
    have hd := (isUngradedDGAlgebra_matchedDifferential (R := R) (M := M)).map_mul
      (matchedSubalgebraIdem R M s) (matchedChord R M i j)
    rw [h₀, map_zero, matchedDifferential_matchedSubalgebraIdem, zero_mul, zero_add] at hd
    rw [← hd]
    refine (sum_eq_zero fun w _ ↦ Subtype.ext ?_).symm
    rw [coe_matchedSubalgebraIdem_mul_matchedChord_mul_matchedChord s w.prop.2 w.prop.1 hij.ne',
      ite_eq_right fun hc ↦ hi (mem_of_mem_erase hc.2.2.1), ZeroMemClass.coe_zero]
  · refine Subtype.ext ?_
    rw [MulMemClass.coe_mul, coe_matchedSubalgebraIdem, coe_matchedDifferential,
      coe_matchedChord_of_lt hij, matchedIdem_mul_differential_chordElement_single s hij hM,
      AddSubmonoidClass.coe_finsetSum]
    refine Fintype.sum_congr _ _ fun w ↦ ?_
    rw [MulMemClass.coe_mul, MulMemClass.coe_mul, coe_matchedSubalgebraIdem,
      coe_matchedChord_of_lt w.prop.2, coe_matchedChord_of_lt w.prop.1]

end Subalgebra

end StrandsAlgebra

end TauCeti
