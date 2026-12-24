/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.PDCode.ResolvedCircle.Adjacent

/-!
# Fibres of the resolution saddle correspondence

When one target circle passes through a changed crossing, the saddle correspondence collapses
all source circles through that crossing and is a bijection elsewhere. This file characterizes
its fibres and extends it to all resolved circles, retaining every crossing-free circle label.
The only possible collision is between the source circles in slots `0` and `2`. When these
circles are distinct, the correspondence is exactly a merge of two circles, and the total
circle count decreases by one; along any saddle edge it changes by exactly one
(`TauCeti.PDCode.card_resolvedCircle_of_saddle`). These facts identify the factors multiplied by
a resolution saddle on indexed circle tensors.

More generally, if only one circle of `t` passes through each crossing at which `s` and `t`
differ, the circle of a half-edge in `s` determines its circle in `t`
(`TauCeti.PDCode.coarseningResolvedCircleMap`). This compares states two crossings apart around a
face of the cube of resolutions. For two merges on different pairs of source circles,
`TauCeti.PDCode.saddleResolvedCircleMap_comp_comm_of_circlesAt_ne` derives the merge
conditions on the second edges and shows that the two composites agree.

## References

* M. Khovanov, *A categorification of the Jones polynomial*, Duke Math. J. 101 (2000), §2.
* D. Bar-Natan, *Khovanov’s homology for tangles and cobordisms*, Geom. Topol. 9 (2005),
  §2.6 and proof of Proposition 3.4 (distant saddles).
-/

public section

namespace TauCeti.PDCode

open Finset

variable {n : ℕ} (D : PDCode n) {s t : Fin n → Bool} {c : Fin n}
  (hst : ∀ j, j ≠ c → s j = t j) (ht : #(D.circlesAt t c) = 1)

/-- A source circle meets the changed crossing exactly when its image does. -/
@[simp]
theorem saddleCircleMap_mem_circlesAt_iff (C : D.CrossingCircle s) :
    D.saddleCircleMap hst ht C ∈ D.circlesAt t c ↔ C ∈ D.circlesAt s c := by
  constructor
  · intro h
    by_contra hC
    rw [D.saddleCircleMap_of_notMem hst ht hC] at h
    exact (D.unchangedCircleEquiv hst ⟨C, hC⟩).property h
  · intro hC
    rw [← D.image_saddleCircleMap_circlesAt hst ht]
    exact mem_image_of_mem _ hC

/-- Two source circles have the same saddle image exactly when they coincide or both meet the
changed crossing. -/
theorem saddleCircleMap_eq_iff (C C' : D.CrossingCircle s) :
    D.saddleCircleMap hst ht C = D.saddleCircleMap hst ht C' ↔
      C = C' ∨ C ∈ D.circlesAt s c ∧ C' ∈ D.circlesAt s c := by
  constructor
  · intro h
    by_cases hC : C ∈ D.circlesAt s c
    · exact Or.inr ⟨hC, (D.saddleCircleMap_mem_circlesAt_iff hst ht C').mp
        (h ▸ (D.saddleCircleMap_mem_circlesAt_iff hst ht C).mpr hC)⟩
    · have hC' : C' ∉ D.circlesAt s c := by
        intro hC'
        exact hC ((D.saddleCircleMap_mem_circlesAt_iff hst ht C).mp
          (h ▸ (D.saddleCircleMap_mem_circlesAt_iff hst ht C').mpr hC'))
      rw [D.saddleCircleMap_of_notMem hst ht hC,
        D.saddleCircleMap_of_notMem hst ht hC'] at h
      exact Or.inl (congrArg Subtype.val ((D.unchangedCircleEquiv hst).injective
        (Subtype.ext h)))
  · rintro (rfl | ⟨hC, hC'⟩)
    · rfl
    · exact card_le_one.mp (by omega : #(D.circlesAt t c) ≤ 1) _
        ((D.saddleCircleMap_mem_circlesAt_iff hst ht C).mpr hC) _
        ((D.saddleCircleMap_mem_circlesAt_iff hst ht C').mpr hC')

/-- The saddle correspondence on all resolved circles. It preserves each crossing-free label. -/
def saddleResolvedCircleMap : D.ResolvedCircle s → D.ResolvedCircle t :=
  Sum.map (D.saddleCircleMap hst ht) id

/-- On a crossing-bearing circle, the full saddle map is the half-edge quotient map. -/
@[simp]
theorem saddleResolvedCircleMap_inl (C : D.CrossingCircle s) :
    D.saddleResolvedCircleMap hst ht (.inl C) = .inl (D.saddleCircleMap hst ht C) :=
  (rfl)

/-- Crossing-free circles retain their labels under the saddle. -/
@[simp]
theorem saddleResolvedCircleMap_inr (i : Fin D.crossinglessComponentCount) :
    D.saddleResolvedCircleMap hst ht (.inr i) = .inr i := (rfl)

/-- Every target resolved circle is hit by the saddle. -/
theorem saddleResolvedCircleMap_surjective :
    Function.Surjective (D.saddleResolvedCircleMap hst ht) :=
  Sum.map_surjective.mpr ⟨D.saddleCircleMap_surjective hst ht, Function.surjective_id⟩

/-- The only possible distinct circles identified by the full saddle map are the two circles
through the changed crossing, represented by slots `0` and `2`. -/
theorem saddleResolvedCircleMap_eq_iff (C C' : D.ResolvedCircle s) :
    D.saddleResolvedCircleMap hst ht C = D.saddleResolvedCircleMap hst ht C' ↔
      C = C' ∨
        (C = .inl ⟦D.crossing c 0⟧ ∨ C = .inl ⟦D.crossing c 2⟧) ∧
        (C' = .inl ⟦D.crossing c 0⟧ ∨ C' = .inl ⟦D.crossing c 2⟧) := by
  cases C <;> cases C' <;>
    simp [D.saddleCircleMap_eq_iff hst ht, D.circlesAt_eq_pair, eq_comm]

/-- The fibre over the target circle through the crossing consists of the source circles
through slots `0` and `2`. -/
theorem saddleResolvedCircleMap_eq_crossing_iff (C : D.ResolvedCircle s) :
    D.saddleResolvedCircleMap hst ht C = .inl ⟦D.crossing c 0⟧ ↔
      C = .inl ⟦D.crossing c 0⟧ ∨ C = .inl ⟦D.crossing c 2⟧ := by
  have hmap : D.saddleResolvedCircleMap hst ht (.inl ⟦D.crossing c 0⟧) =
      .inl ⟦D.crossing c 0⟧ := by simp
  rw [← hmap, D.saddleResolvedCircleMap_eq_iff hst ht]
  tauto

/-- As a finite set, the fibre through the crossing is the pair of source circles in opposite
slots; repeated entries are counted only once. -/
theorem filter_saddleResolvedCircleMap_eq_crossing :
    (univ.filter fun C ↦ D.saddleResolvedCircleMap hst ht C = .inl ⟦D.crossing c 0⟧) =
      ({.inl ⟦D.crossing c 0⟧, .inl ⟦D.crossing c 2⟧} : Finset (D.ResolvedCircle s)) := by
  apply Finset.ext
  intro C
  simpa only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton] using
    D.saddleResolvedCircleMap_eq_crossing_iff hst ht C

/-- The product over the changed fibre is the product of the two merged factors. -/
theorem prod_filter_saddleResolvedCircleMap_eq_crossing {M : Type*} [CommMonoid M]
    (hs : #(D.circlesAt s c) = 2) (x : D.ResolvedCircle s → M) :
    (∏ C' with D.saddleResolvedCircleMap hst ht C' = .inl ⟦D.crossing c 0⟧, x C') =
      x (.inl ⟦D.crossing c 0⟧) * x (.inl ⟦D.crossing c 2⟧) := by
  rw [D.filter_saddleResolvedCircleMap_eq_crossing]
  exact prod_pair (fun h ↦ (D.card_circlesAt_eq_two_iff s c).mp hs (Sum.inl.inj h))

/-- The product over an unchanged fibre is its sole source factor. This includes every
crossing-free circle. -/
theorem prod_filter_saddleResolvedCircleMap_eq_of_ne {M : Type*} [CommMonoid M]
    (C : D.ResolvedCircle s) (hC₀ : C ≠ .inl ⟦D.crossing c 0⟧)
    (hC₂ : C ≠ .inl ⟦D.crossing c 2⟧) (x : D.ResolvedCircle s → M) :
    (∏ C' with D.saddleResolvedCircleMap hst ht C' =
      D.saddleResolvedCircleMap hst ht C, x C') = x C := by
  have hf : (univ.filter fun C' ↦ D.saddleResolvedCircleMap hst ht C' =
      D.saddleResolvedCircleMap hst ht C) = {C} := by
    ext C'
    simp only [mem_filter, mem_univ, true_and, D.saddleResolvedCircleMap_eq_iff hst ht,
      hC₀, hC₂, or_self, and_false, or_false, mem_singleton]
  rw [hf, prod_singleton]

/-- The target label at the changed circle is the Boolean disjunction of the two source labels.
This describes label transport even when the two source circles coincide. -/
@[simp↓]
theorem decide_exists_saddleResolvedCircleMap_eq_crossing (l : D.ResolvedCircle s → Bool) :
    decide (∃ C', D.saddleResolvedCircleMap hst ht C' = .inl ⟦D.crossing c 0⟧ ∧
      l C' = true) = (l (.inl ⟦D.crossing c 0⟧) || l (.inl ⟦D.crossing c 2⟧)) := by
  simp only [D.saddleResolvedCircleMap_eq_crossing_iff hst ht, or_and_right, exists_or,
    exists_eq_left]
  simp

/-- A crossing-bearing circle avoiding the changed crossing retains its Boolean label. -/
@[simp↓]
theorem decide_exists_saddleResolvedCircleMap_eq_of_notMem (l : D.ResolvedCircle s → Bool)
    (C : D.CrossingCircle s) (hC : C ∉ D.circlesAt s c) :
    decide (∃ C', D.saddleResolvedCircleMap hst ht C' =
      D.saddleResolvedCircleMap hst ht (.inl C) ∧ l C' = true) = l (.inl C) := by
  have hC₀ : (Sum.inl C : D.ResolvedCircle s) ≠ .inl ⟦D.crossing c 0⟧ :=
    fun h ↦ hC (Sum.inl.inj h ▸ D.mk_crossing_mem_circlesAt s c 0)
  have hC₂ : (Sum.inl C : D.ResolvedCircle s) ≠ .inl ⟦D.crossing c 2⟧ :=
    fun h ↦ hC (Sum.inl.inj h ▸ D.mk_crossing_mem_circlesAt s c 2)
  simp only [D.saddleResolvedCircleMap_eq_iff hst ht, hC₀, hC₂, or_self, and_false, or_false]
  simp

/-- Away from the merged target circle every fibre is a singleton. -/
theorem existsUnique_saddleResolvedCircleMap_eq (C : D.ResolvedCircle t)
    (hC : C ≠ .inl ⟦D.crossing c 0⟧) :
    ∃! C', D.saddleResolvedCircleMap hst ht C' = C := by
  obtain ⟨C', rfl⟩ := D.saddleResolvedCircleMap_surjective hst ht C
  refine ⟨C', rfl, fun C'' h ↦ ?_⟩
  rcases (D.saddleResolvedCircleMap_eq_iff hst ht C'' C').mp h with h | ⟨_, h'⟩
  · exact h
  · exact False.elim (hC ((D.saddleResolvedCircleMap_eq_crossing_iff hst ht C').mpr h'))

include hst ht in
/-- A two-to-one saddle reduces the total number of circles by one, including isolated circles. -/
theorem card_resolvedCircle_source_eq_target_add_one (hs : #(D.circlesAt s c) = 2) :
    Fintype.card (D.ResolvedCircle s) = Fintype.card (D.ResolvedCircle t) + 1 := by
  have h := D.stateLoopCount_add_card_circlesAt hst
  rw [card_resolvedCircle, card_resolvedCircle]
  omega

include hst in
/-- Along a saddle edge the circle count drops by one if two circles merge, and rises by one if a
circle splits. -/
theorem card_resolvedCircle_of_saddle (hc : s c ≠ t c)
    (h : #(D.circlesAt s c) = 2 ∨ #(D.circlesAt t c) = 2) :
    #(D.circlesAt s c) = 2 ∧
        Fintype.card (D.ResolvedCircle s) = Fintype.card (D.ResolvedCircle t) + 1 ∨
      #(D.circlesAt t c) = 2 ∧
        Fintype.card (D.ResolvedCircle t) = Fintype.card (D.ResolvedCircle s) + 1 := by
  refine h.imp (fun hs ↦ ⟨hs, ?_⟩) (fun ht ↦ ⟨ht, ?_⟩)
  · exact D.card_resolvedCircle_source_eq_target_add_one hst
      (D.card_circlesAt_eq_one_of_card_circlesAt_eq_two hst hc hs) hs
  · have hts : ∀ j, j ≠ c → t j = s j := fun j hj ↦ (hst j hj).symm
    exact D.card_resolvedCircle_source_eq_target_add_one hts
      (D.card_circlesAt_eq_one_of_card_circlesAt_eq_two hts hc.symm ht) ht

section Coarsening

variable (h : ∀ j, s j ≠ t j → #(D.circlesAt t j) = 1)

/-- **The circles of a coarser smoothing.** If only one circle of `t` passes through each
crossing at which `s` and `t` differ, the circle of a half-edge in the smoothing `s` determines
its circle in the smoothing `t`. Crossing-free circles retain their labels. For one changed
crossing this is the saddle correspondence `TauCeti.PDCode.saddleResolvedCircleMap`. -/
def coarseningResolvedCircleMap : D.ResolvedCircle s → D.ResolvedCircle t :=
  Sum.map (Quotient.map' id fun _ _ ↦ D.eqvGen_circleStep_of_forall_card_circlesAt_eq_one h) id

/-- The coarsening correspondence sends the circle of a half-edge to its circle in the target. -/
@[simp]
theorem coarseningResolvedCircleMap_inl_mk (x : Fin (4 * n)) :
    D.coarseningResolvedCircleMap h (.inl ⟦x⟧) = .inl ⟦x⟧ := (rfl)

/-- Crossing-free circles retain their labels under the coarsening correspondence. -/
@[simp]
theorem coarseningResolvedCircleMap_inr (i : Fin D.crossinglessComponentCount) :
    D.coarseningResolvedCircleMap h (.inr i) = .inr i := (rfl)

/-- For states differing at one crossing, the coarsening correspondence is the saddle
correspondence. -/
theorem saddleResolvedCircleMap_eq_coarseningResolvedCircleMap :
    D.saddleResolvedCircleMap hst ht = D.coarseningResolvedCircleMap h := by
  funext C
  rcases C with C | i
  · induction C using Quotient.ind
    simp
  · simp

end Coarsening

section Distant

variable {c' : Fin n}

include hst ht in
/-- A saddle with one target circle at `c` preserves two distinct circles at `c'`
if at least one of them avoids `c` in the source state. -/
theorem card_circlesAt_eq_two_of_not_subset
    (hs : #(D.circlesAt s c') = 2)
    (h : ¬D.circlesAt s c' ⊆ D.circlesAt s c) :
    #(D.circlesAt t c') = 2 := by
  refine (D.card_circlesAt_eq_two_iff t c').2 fun he ↦ h ?_
  have he' : D.saddleCircleMap hst ht ⟦D.crossing c' 0⟧ =
      D.saddleCircleMap hst ht ⟦D.crossing c' 2⟧ := by
    simpa only [saddleCircleMap_mk] using he
  rcases (D.saddleCircleMap_eq_iff hst ht _ _).1 he' with he' | ⟨h₀, h₂⟩
  · exact ((D.card_circlesAt_eq_two_iff s c').1 hs he').elim
  · rw [D.circlesAt_eq_pair]
    exact Finset.insert_subset_iff.mpr ⟨h₀, Finset.singleton_subset_iff.mpr h₂⟩

/-- Two merges involving different pairs of source circles remain merges in either order.
Their composites agree on all resolved circles, including crossing-free labels.
In particular this applies to merges on disjoint pairs of source circles. -/
theorem saddleResolvedCircleMap_comp_comm_of_circlesAt_ne
    {v u : Fin n → Bool} (hsv : ∀ j, j ≠ c' → s j = v j)
    (htu : ∀ j, j ≠ c' → t j = u j) (hvu : ∀ j, j ≠ c → v j = u j)
    (hc : s c ≠ t c) (hc' : s c' ≠ v c')
    (hs : #(D.circlesAt s c) = 2) (hs' : #(D.circlesAt s c') = 2)
    (hd : D.circlesAt s c ≠ D.circlesAt s c') :
    ∃ (htc : #(D.circlesAt t c) = 1) (hvc' : #(D.circlesAt v c') = 1)
      (huc' : #(D.circlesAt u c') = 1) (huc : #(D.circlesAt u c) = 1),
      D.saddleResolvedCircleMap htu huc' ∘ D.saddleResolvedCircleMap hst htc =
        D.saddleResolvedCircleMap hvu huc ∘ D.saddleResolvedCircleMap hsv hvc' := by
  have hne : c ≠ c' := by
    rintro rfl
    exact hd rfl
  have htc := D.card_circlesAt_eq_one_of_card_circlesAt_eq_two hst hc hs
  have hvc' := D.card_circlesAt_eq_one_of_card_circlesAt_eq_two hsv hc' hs'
  have htc' := D.card_circlesAt_eq_two_of_not_subset hst htc hs' fun h ↦
    hd (Finset.eq_of_subset_of_card_le h (hs.trans hs'.symm).le).symm
  have hvc := D.card_circlesAt_eq_two_of_not_subset hsv hvc' hs fun h ↦
    hd (Finset.eq_of_subset_of_card_le h (hs'.trans hs.symm).le)
  have htu' : t c' ≠ u c' := by rwa [← hst c' hne.symm, ← hvu c' hne.symm]
  have hvu' : v c ≠ u c := by rwa [← hsv c hne, ← htu c hne]
  refine ⟨htc, hvc', D.card_circlesAt_eq_one_of_card_circlesAt_eq_two htu htu' htc',
    D.card_circlesAt_eq_one_of_card_circlesAt_eq_two hvu hvu' hvc, ?_⟩
  exact D.resolvedCircle_funext (by simp) (by simp) (by simp) (by simp)

end Distant

end TauCeti.PDCode
