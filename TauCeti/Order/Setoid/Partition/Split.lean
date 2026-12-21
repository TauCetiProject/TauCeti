/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Setoid.Partition

/-!
# Splitting finite partitions one part at a time

A finite family of sets `P' : Finset (Set α)` is a *single split* of `P` along `S ∈ P`
(`TauCeti.IsSplit`) when it has one more member, refines `P`, and keeps every member of `P` other
than `S`. For partitions in the sense of `Setoid.IsPartition`, cutting a part `S` into a nonempty
`B ⊆ S` and a nonempty `S \ B` is a single split (`Setoid.IsPartition.split`).

The main result, `Setoid.IsPartition.exists_isSplit_chain`, joins a finite partition `P` to any
finite partition `Q` refining it by a chain of single splits. Every partition of the chain lies
between `P` and `Q` in the refinement order.
-/

public section

open Set

variable {α : Type*}

namespace TauCeti

/-- `P'` is a single split of `P` along `S`: `S` is a member of `P`, `P'` has one more member
than `P`, each member of `P'` is contained in a member of `P`, and `P'` keeps every member of `P`
other than `S`. The fields do not tie the new members of `P'` to `S`; when `P` and `P'` are
partitions of the same set (for instance in the sense of `Setoid.IsPartition`), they say that
`S` is cut into two parts and nothing else changes. -/
structure IsSplit (P P' : Finset (Set α)) (S : Set α) : Prop where
  card_eq : P'.card = P.card + 1
  exists_superset : ∀ A ∈ P', ∃ B ∈ P, A ⊆ B
  mem : S ∈ P
  mem_of_ne : ∀ A ∈ P, A ≠ S → A ∈ P'

end TauCeti

open TauCeti

namespace Setoid.IsPartition

/-- A partition contained in another partition equals it. -/
theorem eq_of_subset {c d : Set (Set α)} (hc : IsPartition c) (hd : IsPartition d) (h : d ⊆ c) :
    c = d := by
  refine Subset.antisymm (fun A hA => ?_) h
  obtain ⟨ω, hω⟩ := nonempty_of_mem_partition hc hA
  obtain ⟨B, ⟨hB, hωB⟩, -⟩ := hd.2 ω
  rwa [eq_of_mem_eqv_class hc.2 hA hω (h hB) hωB]

variable {P Q : Finset (Set α)}

/-- The members of the family obtained by replacing `S` with `B` and `S \ B`. -/
private theorem mem_insert_insert_erase [DecidableEq (Set α)] {A B S : Set α} :
    A ∈ insert B (insert (S \ B) (P.erase S)) ↔ A = B ∨ A = S \ B ∨ (A ≠ S ∧ A ∈ P) := by
  simp only [Finset.mem_insert, Finset.mem_erase]

/-- Cutting a part `S` of a finite partition into a nonempty `B ⊆ S` and a nonempty `S \ B` gives
a partition that is a single split of the original one along `S`. -/
theorem split [DecidableEq (Set α)] (hP : IsPartition (P : Set (Set α))) {S B : Set α}
    (hSP : S ∈ P) (hBS : B ⊆ S) (hB : B.Nonempty) (hSB : (S \ B).Nonempty) :
    IsPartition (↑(insert B (insert (S \ B) (P.erase S))) : Set (Set α)) ∧
      IsSplit P (insert B (insert (S \ B) (P.erase S))) S := by
  obtain ⟨ω, hωB⟩ := hB
  obtain ⟨x, hxS, hxB⟩ := hSB
  have hmem {A : Set α} := mem_insert_insert_erase (P := P) (A := A) (B := B) (S := S)
  have heq {A A' : Set α} {y : α} (hA : A ∈ P) (hA' : A' ∈ P) (hyA : y ∈ A) (hyA' : y ∈ A') :
      A = A' :=
    eq_of_mem_eqv_class hP.2 hA hyA hA' hyA'
  -- a point of a part of `P` other than `S` is not in `S`
  have hout {A : Set α} {y : α} (hA : A ∈ P) (hAS : A ≠ S) (hyA : y ∈ A) : y ∉ S :=
    fun hyS => hAS (heq hA hSP hyA hyS)
  refine ⟨⟨fun h => ?_, fun y => ?_⟩, ⟨?_, fun A hA => ?_, hSP,
    fun A hA hAS => hmem.2 (Or.inr (Or.inr ⟨hAS, hA⟩))⟩⟩
  · rcases hmem.1 (Finset.mem_coe.1 h) with h | h | ⟨-, h⟩
    · exact (h ▸ hωB : ω ∈ (∅ : Set α))
    · exact (h ▸ ⟨hxS, hxB⟩ : x ∈ (∅ : Set α))
    · exact hP.1 h
  · obtain ⟨T, ⟨hTP, hyT⟩, -⟩ := hP.2 y
    simp only [Finset.mem_coe]
    by_cases hyS : y ∈ S
    · by_cases hyB : y ∈ B
      · refine ⟨B, ⟨hmem.2 (Or.inl rfl), hyB⟩, fun A ⟨hA, hyA⟩ => ?_⟩
        rcases hmem.1 hA with rfl | rfl | ⟨hAS, hA⟩
        · rfl
        · exact absurd hyB hyA.2
        · exact absurd hyS (hout hA hAS hyA)
      · refine ⟨S \ B, ⟨hmem.2 (Or.inr (Or.inl rfl)), hyS, hyB⟩, fun A ⟨hA, hyA⟩ => ?_⟩
        rcases hmem.1 hA with rfl | rfl | ⟨hAS, hA⟩
        · exact absurd hyA hyB
        · rfl
        · exact absurd hyS (hout hA hAS hyA)
    · have hTS : T ≠ S := fun h => hyS (h ▸ hyT)
      refine ⟨T, ⟨hmem.2 (Or.inr (Or.inr ⟨hTS, hTP⟩)), hyT⟩, fun A ⟨hA, hyA⟩ => ?_⟩
      rcases hmem.1 hA with rfl | rfl | ⟨-, hA⟩
      · exact absurd (hBS hyA) hyS
      · exact absurd hyA.1 hyS
      · exact heq hA hTP hyA hyT
  · -- neither piece is a part of `P` other than `S`, and the two pieces differ
    have hSB : S \ B ∉ P.erase S := fun h =>
      (Finset.mem_erase.1 h).1 (heq (Finset.mem_erase.1 h).2 hSP ⟨hxS, hxB⟩ hxS)
    have hB : B ∉ insert (S \ B) (P.erase S) := by
      simp only [Finset.mem_insert, Finset.mem_erase, not_or]
      exact ⟨fun h => (h ▸ hωB).2 hωB, fun ⟨hne, hBP⟩ => hout hBP hne hωB (hBS hωB)⟩
    rw [Finset.card_insert_of_notMem hB, Finset.card_insert_of_notMem hSB,
      Finset.card_erase_add_one hSP]
  · rcases hmem.1 hA with rfl | rfl | ⟨-, hA⟩
    · exact ⟨S, hSP, hBS⟩
    · exact ⟨S, hSP, sdiff_subset⟩
    · exact ⟨A, hA, subset_rfl⟩

/-- If a finite partition `Q` refines a different finite partition `P`, splitting one part of `P`
along a part of `Q` gives a partition between the two that has more parts in common with `Q`. -/
theorem exists_isSplit (hP : IsPartition (P : Set (Set α))) (hQ : IsPartition (Q : Set (Set α)))
    (hQP : ∀ A ∈ Q, ∃ B ∈ P, A ⊆ B) (hne : ¬Q ⊆ P) :
    ∃ (P' : Finset (Set α)) (S : Set α), IsPartition (P' : Set (Set α)) ∧ IsSplit P P' S ∧
      (∀ A ∈ Q, ∃ B ∈ P', A ⊆ B) ∧ (Q \ P').card < (Q \ P).card := by
  classical
  obtain ⟨B, hBQ, hBP⟩ := Finset.not_subset.1 hne
  obtain ⟨ω, hωB⟩ := nonempty_of_mem_partition hQ hBQ
  obtain ⟨S, hSP, hBS⟩ := hQP B hBQ
  have hBS' : B ≠ S := fun h => hBP (h ▸ hSP)
  -- `B` is a proper subset of the part `S`, so `S \ B` is a nonempty second piece
  have hSB : (S \ B).Nonempty := by
    rw [← ne_empty_iff_nonempty, Ne, sdiff_eq_empty]
    exact fun hSB => hBS' (hBS.antisymm hSB)
  have hmem {A : Set α} := mem_insert_insert_erase (P := P) (A := A) (B := B) (S := S)
  obtain ⟨hP', hsplit⟩ := hP.split hSP hBS ⟨ω, hωB⟩ hSB
  refine ⟨_, S, hP', hsplit, fun A hA => ?_, Finset.card_lt_card ?_⟩
  · obtain ⟨T, hTP, hAT⟩ := hQP A hA
    by_cases hTS : T = S
    · subst hTS
      by_cases hAB : A = B
      · exact ⟨B, hmem.2 (Or.inl rfl), hAB.le⟩
      · refine ⟨T \ B, hmem.2 (Or.inr (Or.inl rfl)), fun z hz => ⟨hAT hz, fun hzB => hAB ?_⟩⟩
        exact eq_of_mem_eqv_class hQ.2 hA hz hBQ hzB
    · exact ⟨T, hmem.2 (Or.inr (Or.inr ⟨hTS, hTP⟩)), hAT⟩
  · -- `B` lies in `Q \ P` but not in `Q \ P'`, and a part of `Q` outside `P'` is outside `P`
    refine (Finset.ssubset_iff_of_subset fun A hA => ?_).2
      ⟨B, Finset.mem_sdiff.2 ⟨hBQ, hBP⟩, fun h => (Finset.mem_sdiff.1 h).2 (hmem.2 (Or.inl rfl))⟩
    obtain ⟨hAQ, hAP'⟩ := Finset.mem_sdiff.1 hA
    refine Finset.mem_sdiff.2 ⟨hAQ, fun hAP => hAP' (hmem.2 (Or.inr (Or.inr ⟨fun hAS => ?_, hAP⟩)))⟩
    exact hBS' (eq_of_mem_eqv_class hQ.2 hBQ hωB (hAS ▸ hAQ) (hBS hωB))

/-- A finite partition `P` is joined to any finite partition `Q` refining it by a chain
`R 0 = P, …, R L = Q` of single splits. Every `R i` refines `P` and is refined by `Q`. -/
theorem exists_isSplit_chain (hP : IsPartition (P : Set (Set α)))
    (hQ : IsPartition (Q : Set (Set α))) (hQP : ∀ A ∈ Q, ∃ B ∈ P, A ⊆ B) :
    ∃ (L : ℕ) (R : ℕ → Finset (Set α)) (S : ℕ → Set α), R 0 = P ∧ R L = Q ∧
      (∀ i ≤ L, IsPartition (R i : Set (Set α))) ∧ (∀ i < L, IsSplit (R i) (R (i + 1)) (S i)) ∧
      (∀ i ≤ L, ∀ A ∈ R i, ∃ B ∈ P, A ⊆ B) ∧ ∀ i ≤ L, ∀ A ∈ Q, ∃ B ∈ R i, A ⊆ B := by
  classical
  obtain ⟨d, hd⟩ : ∃ d, (Q \ P).card = d := ⟨_, rfl⟩
  induction d using Nat.strong_induction_on generalizing P with
  | _ d ih =>
  by_cases hsub : Q ⊆ P
  · have hPQ : P = Q := Finset.coe_injective (hP.eq_of_subset hQ (Finset.coe_subset.2 hsub))
    exact ⟨0, fun _ => P, fun _ => ∅, rfl, hPQ, fun _ _ => hP,
      fun i hi => absurd hi (Nat.not_lt_zero i), fun _ _ A hA => ⟨A, hA, subset_rfl⟩,
      fun _ _ => hQP⟩
  obtain ⟨P', S₀, hP', hsplit, hQP', hlt⟩ := hP.exists_isSplit hQ hQP hsub
  obtain ⟨L, R, S, hR0, hRL, hRpart, hRstep, hRP', hQR⟩ := ih _ (hd ▸ hlt) hP' hQP' rfl
  refine ⟨L + 1, fun i => if i = 0 then P else R (i - 1), fun i => if i = 0 then S₀ else S (i - 1),
    by simp, by simpa using hRL, fun i hi => ?_, fun i hi => ?_, fun i hi A hA => ?_,
    fun i hi => ?_⟩
  · rcases i with _ | i
    · simpa using hP
    · simpa using hRpart i (by omega)
  · rcases i with _ | i
    · simpa [hR0] using hsplit
    · simpa using hRstep i (by omega)
  · rcases i with _ | i
    · exact ⟨A, by simpa using hA, subset_rfl⟩
    · obtain ⟨B, hB, hAB⟩ := hRP' i (by omega) A (by simpa using hA)
      obtain ⟨C, hC, hBC⟩ := hsplit.exists_superset B hB
      exact ⟨C, hC, hAB.trans hBC⟩
  · rcases i with _ | i
    · simpa using hQP
    · simpa using hQR i (by omega)

end Setoid.IsPartition
