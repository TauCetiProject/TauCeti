/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.RLabeling.Refine
public import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.RLabeling.Basic

/-!
# The Möbius function as an alternating sum over chains

For a finite bounded poset, `μ(⊥, x)` equals the alternating sum `∑ (-1)^(#C - 1)` over the
chains `C` with least element `⊥` and greatest element `x` (`altChains_eq_mu`). This is Philip
Hall's theorem, proved here from the recurrence `μ(⊥, x) = -∑_{y < x} μ(⊥, y)` by removing the
greatest element `x` from each chain.

## Main results

* `TauCeti.altChains_eq_mu`: `altChains x = μ(⊥, x)`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, Proposition 3.8.5 (Philip
  Hall's theorem), §3.13 (3.54), and §3.14, Theorem 3.14.2.
-/

public section

namespace TauCeti

open Finset IncidenceAlgebra

section MobiusChains

variable {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P]
  [BoundedOrder P]

open scoped Classical in
/-- The chains of `P` with least element `⊥` and greatest element `x`. -/
noncomputable def chainsBotTo (x : P) : Finset (Finset P) :=
  univ.powerset.filter fun C => IsChain (· ≤ ·) (C : Set P) ∧ ⊥ ∈ C ∧ x ∈ C ∧ ∀ y ∈ C, y ≤ x

open scoped Classical in
/-- The alternating sum `∑ (-1)^(#C - 1)` over the chains from `⊥` to `x`. -/
noncomputable def altChains (x : P) : ℤ :=
  ∑ C ∈ chainsBotTo x, (-1 : ℤ) ^ (C.card - 1)

@[simp]
theorem mem_chainsBotTo {x : P} {C : Finset P} :
    C ∈ chainsBotTo x ↔ IsChain (· ≤ ·) (C : Set P) ∧ ⊥ ∈ C ∧ x ∈ C ∧ ∀ y ∈ C, y ≤ x := by
  classical
  simp [chainsBotTo]

@[simp]
theorem chainsBotTo_bot : chainsBotTo (⊥ : P) = {{⊥}} := by
  classical
  ext C
  rw [mem_chainsBotTo, mem_singleton]
  constructor
  · rintro ⟨-, hb, -, hle⟩
    ext y
    simp only [mem_singleton]
    exact ⟨fun hy => le_bot_iff.1 (hle y hy), fun hy => hy ▸ hb⟩
  · rintro rfl
    refine ⟨?_, mem_singleton_self _, mem_singleton_self _, ?_⟩
    · intro a ha b hb _
      simp only [coe_singleton, Set.mem_singleton_iff] at ha hb
      exact Or.inl (ha ▸ hb ▸ le_rfl)
    · intro y hy
      simp only [mem_singleton] at hy
      exact hy ▸ le_rfl

@[simp]
theorem altChains_bot : altChains (⊥ : P) = 1 := by
  rw [altChains, chainsBotTo_bot, sum_singleton, card_singleton]
  simp

omit [Fintype P] [DecidableEq P] [BoundedOrder P] in
theorem exists_greatest_of_isChain {C : Finset P} (hC : IsChain (· ≤ ·) (C : Set P))
    (hne : C.Nonempty) : ∃ m ∈ C, ∀ y ∈ C, y ≤ m := by
  classical
  obtain ⟨m, hm, hmax⟩ := C.exists_maximal hne
  refine ⟨m, hm, fun y hy => ?_⟩
  rcases eq_or_ne y m with rfl | hne'
  · exact le_rfl
  rcases hC hy hm hne' with h | h
  · exact h
  · exact hmax hy h

open scoped Classical in
/-- The predecessor of `x` in a chain `C` ending at `x`: the greatest element of `C \ {x}`. -/
noncomputable def chainPred (x : P) (C : Finset P) : P :=
  if h : ∃ m ∈ C.erase x, ∀ y ∈ C.erase x, y ≤ m then h.choose else ⊥

theorem erase_nonempty_of_mem_chainsBotTo {x : P} (hx : x ≠ ⊥) {C : Finset P}
    (hC : C ∈ chainsBotTo x) : (C.erase x).Nonempty := by
  obtain ⟨-, hb, -, -⟩ := mem_chainsBotTo.1 hC
  exact ⟨⊥, mem_erase.2 ⟨fun h => hx h.symm, hb⟩⟩

theorem exists_chainPred_spec {x : P} (hx : x ≠ ⊥) {C : Finset P} (hC : C ∈ chainsBotTo x) :
    ∃ m ∈ C.erase x, ∀ y ∈ C.erase x, y ≤ m := by
  obtain ⟨hch, -, -, -⟩ := mem_chainsBotTo.1 hC
  exact exists_greatest_of_isChain (hch.mono (by simp)) (erase_nonempty_of_mem_chainsBotTo hx hC)

theorem chainPred_spec {x : P} (hx : x ≠ ⊥) {C : Finset P} (hC : C ∈ chainsBotTo x) :
    chainPred x C ∈ C.erase x ∧ ∀ y ∈ C.erase x, y ≤ chainPred x C := by
  have hs := exists_chainPred_spec hx hC
  rw [chainPred, dite_eq_left hs]
  exact hs.choose_spec

theorem chainPred_mem {x : P} (hx : x ≠ ⊥) {C : Finset P} (hC : C ∈ chainsBotTo x) :
    chainPred x C ∈ C.erase x := (chainPred_spec hx hC).1

theorem le_chainPred {x : P} (hx : x ≠ ⊥) {C : Finset P} (hC : C ∈ chainsBotTo x) {y : P}
    (hy : y ∈ C.erase x) : y ≤ chainPred x C := (chainPred_spec hx hC).2 y hy

theorem chainPred_lt {x : P} (hx : x ≠ ⊥) {C : Finset P} (hC : C ∈ chainsBotTo x) :
    chainPred x C < x := by
  obtain ⟨-, -, -, hle⟩ := mem_chainsBotTo.1 hC
  have hm := chainPred_mem hx hC
  exact lt_of_le_of_ne (hle _ (mem_of_mem_erase hm)) (ne_of_mem_erase hm)

theorem erase_mem_chainsBotTo {x : P} (hx : x ≠ ⊥) {C : Finset P} (hC : C ∈ chainsBotTo x) :
    C.erase x ∈ chainsBotTo (chainPred x C) := by
  obtain ⟨hch, hb, -, -⟩ := mem_chainsBotTo.1 hC
  exact mem_chainsBotTo.2 ⟨hch.mono (by simp), mem_erase.2 ⟨fun h => hx h.symm, hb⟩,
    chainPred_mem hx hC, fun y hy => le_chainPred hx hC hy⟩

theorem insert_mem_chainsBotTo {x y : P} (hy : y < x) {D : Finset P} (hD : D ∈ chainsBotTo y) :
    insert x D ∈ chainsBotTo x := by
  obtain ⟨hch, hb, -, hle⟩ := mem_chainsBotTo.1 hD
  refine mem_chainsBotTo.2 ⟨?_, mem_insert_of_mem hb, mem_insert_self _ _, ?_⟩
  · intro a ha b hb' hab
    simp only [coe_insert, Set.mem_insert_iff, mem_coe] at ha hb'
    rcases ha with rfl | ha <;> rcases hb' with rfl | hb'
    · exact absurd rfl hab
    · exact Or.inr ((hle b hb').trans hy.le)
    · exact Or.inl ((hle a ha).trans hy.le)
    · exact hch ha hb' hab
  · intro z hz
    rcases mem_insert.1 hz with rfl | hz
    · exact le_rfl
    · exact (hle z hz).trans hy.le

theorem erase_insert_of_lt {x y : P} (hy : y < x) {D : Finset P} (hD : D ∈ chainsBotTo y) :
    (insert x D).erase x = D := by
  obtain ⟨-, -, -, hle⟩ := mem_chainsBotTo.1 hD
  rw [erase_insert]
  intro h
  exact hy.not_ge (hle x h)

theorem chainPred_insert {x y : P} (hy : y < x) {D : Finset P} (hD : D ∈ chainsBotTo y) :
    chainPred x (insert x D) = y := by
  obtain ⟨-, -, hyd, hyle⟩ := mem_chainsBotTo.1 hD
  have hx : x ≠ ⊥ := (bot_le.trans_lt hy).ne'
  have hmem := erase_mem_chainsBotTo hx (insert_mem_chainsBotTo hy hD)
  rw [erase_insert_of_lt hy hD] at hmem
  obtain ⟨-, -, hp, hple⟩ := mem_chainsBotTo.1 hmem
  exact le_antisymm (hyle _ hp) (hple y hyd)

variable [LocallyFiniteOrder P]

theorem altChains_eq_neg_sum {x : P} (hx : x ≠ ⊥) :
    altChains x = -∑ y ∈ Ico ⊥ x, altChains y := by
  classical
  rw [altChains, ← sum_neg_distrib]
  have hfib : ∑ C ∈ chainsBotTo x, (-1 : ℤ) ^ (C.card - 1) =
      ∑ y ∈ Ico ⊥ x, ∑ C ∈ (chainsBotTo x).filter (fun C => chainPred x C = y),
        (-1 : ℤ) ^ (C.card - 1) := by
    refine (sum_fiberwise_of_maps_to ?_ _).symm
    intro C hC
    exact mem_Ico.2 ⟨bot_le, chainPred_lt hx hC⟩
  rw [hfib]
  refine sum_congr rfl fun y hy => ?_
  rw [altChains]
  have hyx : y < x := (mem_Ico.1 hy).2
  rw [← sum_neg_distrib]
  refine sum_nbij' (fun C => C.erase x) (fun D => insert x D) ?_ ?_ ?_ ?_ ?_
  · intro C hC
    simp only [mem_filter] at hC
    have := erase_mem_chainsBotTo hx hC.1
    rwa [hC.2] at this
  · intro D hD
    simp only [mem_filter]
    exact ⟨insert_mem_chainsBotTo hyx hD, chainPred_insert hyx hD⟩
  · intro C hC
    simp only [mem_filter] at hC
    exact insert_erase (mem_chainsBotTo.1 hC.1).2.2.1
  · intro D hD
    exact erase_insert_of_lt hyx hD
  · intro C hC
    simp only [mem_filter] at hC
    have hxc : x ∈ C := (mem_chainsBotTo.1 hC.1).2.2.1
    have hcard : (C.erase x).card + 1 = C.card := card_erase_add_one hxc
    have hpos : 1 ≤ (C.erase x).card := card_pos.2 (erase_nonempty_of_mem_chainsBotTo hx hC.1)
    obtain ⟨k, hk⟩ : ∃ k, (C.erase x).card = k + 1 := ⟨(C.erase x).card - 1, by omega⟩
    rw [← hcard, hk]
    simp [pow_succ]

theorem altChains_eq_mu (x : P) : altChains x = mu ℤ ⊥ x := by
  classical
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    rcases eq_or_ne x ⊥ with rfl | hx
    · rw [altChains_bot, mu_self]
    · rw [altChains_eq_neg_sum hx, mu_eq_neg_sum_Ico_of_ne (Ne.symm hx)]
      congr 1
      exact sum_congr rfl fun y hy => ih y (mem_Ico.1 hy).2

end MobiusChains

section DescentChains

variable {P : Type*} [PartialOrder P] [BoundedOrder P]

theorem grade_pos_of_ne_bot [GradeMinOrder ℕ P] {x : P} (hx : x ≠ ⊥) : 0 < grade ℕ x := by
  have h : (⊥ : P) < x := bot_le.lt_of_ne (Ne.symm hx)
  simpa using grade_strictMono (𝕆 := ℕ) h

theorem grade_lt_grade_top_of_ne_top [GradeMinOrder ℕ P] {x : P} (hx : x ≠ ⊤) :
    grade ℕ x < grade ℕ (⊤ : P) :=
  grade_strictMono (𝕆 := ℕ) (lt_top_iff_ne_top.2 hx)

theorem ne_bot_of_grade_pos [GradeMinOrder ℕ P] {x : P} (hx : 0 < grade ℕ x) : x ≠ ⊥ := by
  rintro rfl
  simp at hx

theorem ne_top_of_grade_lt [GradeMinOrder ℕ P] {x : P}
    (hx : grade ℕ x < grade ℕ (⊤ : P)) : x ≠ ⊤ := by
  rintro rfl
  exact lt_irrefl _ hx

omit [BoundedOrder P] in
theorem injOn_grade_of_isChain [GradeMinOrder ℕ P] {C : Finset P}
    (hC : IsChain (· ≤ ·) (C : Set P)) :
    Set.InjOn (grade ℕ) (C : Set P) := by
  intro x hx y hy h
  rcases eq_or_ne x y with rfl | hne
  · rfl
  rcases hC hx hy hne with hle | hle
  · exact eq_of_grade_eq_of_le hle h
  · exact (eq_of_grade_eq_of_le hle h.symm).symm

variable [Fintype P] [DecidableEq P]

open scoped Classical in
/-- The chains of `P` contained in the open interval `(⊥, ⊤)`. -/
noncomputable def openChains (P : Type*) [PartialOrder P] [Fintype P] [BoundedOrder P] :
    Finset (Finset P) :=
  univ.powerset.filter fun C => IsChain (· ≤ ·) (C : Set P) ∧ ∀ y ∈ C, y ≠ ⊥ ∧ y ≠ ⊤

omit [DecidableEq P] in
theorem mem_openChains {C : Finset P} :
    C ∈ openChains P ↔ IsChain (· ≤ ·) (C : Set P) ∧ ∀ y ∈ C, y ≠ ⊥ ∧ y ≠ ⊤ := by
  classical
  simp [openChains]

theorem erase_erase_mem_openChains {C : Finset P} (hC : C ∈ chainsBotTo (⊤ : P)) :
    (C.erase ⊥).erase ⊤ ∈ openChains P := by
  obtain ⟨hch, -, -, -⟩ := mem_chainsBotTo.1 hC
  refine mem_openChains.2 ⟨hch.mono (coe_subset.2 fun y hy => ?_), fun y hy => ?_⟩
  · exact mem_of_mem_erase (mem_of_mem_erase hy)
  · obtain ⟨hyt, hy'⟩ := mem_erase.1 hy
    exact ⟨(mem_erase.1 hy').1, hyt⟩

theorem insert_insert_mem_chainsBotTo {D : Finset P}
    (hD : D ∈ openChains P) : insert ⊥ (insert ⊤ D) ∈ chainsBotTo (⊤ : P) := by
  obtain ⟨hch, _hop⟩ := mem_openChains.1 hD
  refine mem_chainsBotTo.2 ⟨?_, mem_insert_self _ _, mem_insert_of_mem (mem_insert_self _ _),
    fun y _ => le_top⟩
  intro a ha b hb hab
  simp only [coe_insert, Set.mem_insert_iff, mem_coe] at ha hb
  rcases ha with rfl | rfl | ha <;> rcases hb with rfl | rfl | hb
  · exact absurd rfl hab
  · exact Or.inl bot_le
  · exact Or.inl bot_le
  · exact Or.inr bot_le
  · exact absurd rfl hab
  · exact Or.inr le_top
  · exact Or.inr bot_le
  · exact Or.inl le_top
  · exact hch ha hb hab

theorem insert_insert_erase_erase (hbt : (⊥ : P) ≠ ⊤) {C : Finset P}
    (hC : C ∈ chainsBotTo (⊤ : P)) : insert ⊥ (insert ⊤ ((C.erase ⊥).erase ⊤)) = C := by
  obtain ⟨-, hb, ht, -⟩ := mem_chainsBotTo.1 hC
  have h1 : (⊤ : P) ∈ C.erase ⊥ := mem_erase.2 ⟨Ne.symm hbt, ht⟩
  rw [insert_erase h1, insert_erase hb]

theorem erase_erase_insert_insert (hbt : (⊥ : P) ≠ ⊤) {D : Finset P}
    (hD : D ∈ openChains P) : ((insert ⊥ (insert ⊤ D)).erase ⊥).erase ⊤ = D := by
  have hb : (⊥ : P) ∉ insert ⊤ D := by
    simp only [mem_insert, not_or]
    exact ⟨hbt, fun h => ((mem_openChains.1 hD).2 _ h).1 rfl⟩
  have ht : (⊤ : P) ∉ D := fun h => ((mem_openChains.1 hD).2 _ h).2 rfl
  rw [erase_insert hb, erase_insert ht]

theorem card_insert_insert (hbt : (⊥ : P) ≠ ⊤) {D : Finset P} (hD : D ∈ openChains P) :
    (insert ⊥ (insert ⊤ D)).card = D.card + 2 := by
  have hb : (⊥ : P) ∉ insert ⊤ D := by
    simp only [mem_insert, not_or]
    exact ⟨hbt, fun h => ((mem_openChains.1 hD).2 _ h).1 rfl⟩
  have ht : (⊤ : P) ∉ D := fun h => ((mem_openChains.1 hD).2 _ h).2 rfl
  rw [card_insert_of_notMem hb, card_insert_of_notMem ht]

variable [GradeMinOrder ℕ P]

omit [DecidableEq P] in
theorem image_grade_subset_of_mem_openChains {D : Finset P} (hD : D ∈ openChains P) :
    D.image (grade ℕ) ⊆ Ioo 0 (grade ℕ (⊤ : P)) := by
  intro k hk
  obtain ⟨y, hy, rfl⟩ := mem_image.1 hk
  obtain ⟨-, hop⟩ := mem_openChains.1 hD
  exact mem_Ioo.2 ⟨grade_pos_of_ne_bot (hop y hy).1, grade_lt_grade_top_of_ne_top (hop y hy).2⟩

omit [DecidableEq P] in
theorem mem_openChains_of_image_grade {D : Finset P} (hch : IsChain (· ≤ ·) (D : Set P))
    {T : Finset ℕ} (hT : T ⊆ Ioo 0 (grade ℕ (⊤ : P))) (hDT : D.image (grade ℕ) = T) :
    D ∈ openChains P := by
  refine mem_openChains.2 ⟨hch, fun y hy => ?_⟩
  have : grade ℕ y ∈ T := hDT ▸ mem_image_of_mem _ hy
  obtain ⟨h1, h2⟩ := mem_Ioo.1 (hT this)
  exact ⟨ne_bot_of_grade_pos h1, ne_top_of_grade_lt h2⟩

/-- For `⊥ ≠ ⊤`, `altChains ⊤` equals `-∑_{T ⊆ (0, n)} (-1)^#T * flagF P T`. -/
theorem altChains_top_eq_neg_sum_flagF (hbt : (⊥ : P) ≠ ⊤) :
    altChains (⊤ : P) =
      -∑ T ∈ (Ioo 0 (grade ℕ (⊤ : P))).powerset, (-1 : ℤ) ^ T.card * (flagF P T : ℤ) := by
  classical
  rw [altChains]
  have h1 : ∑ C ∈ chainsBotTo (⊤ : P), (-1 : ℤ) ^ (C.card - 1) =
      ∑ D ∈ openChains P, (-1 : ℤ) ^ (D.card + 1) := by
    refine sum_nbij' (fun C => (C.erase ⊥).erase ⊤) (fun D => insert ⊥ (insert ⊤ D)) ?_ ?_ ?_ ?_ ?_
    · intro C hC
      exact erase_erase_mem_openChains hC
    · intro D hD
      exact insert_insert_mem_chainsBotTo hD
    · intro C hC
      exact insert_insert_erase_erase hbt hC
    · intro D hD
      exact erase_erase_insert_insert hbt hD
    · intro C hC
      have hD := erase_erase_mem_openChains hC
      have hc := card_insert_insert hbt hD
      rw [insert_insert_erase_erase hbt hC] at hc
      rw [hc]
      simp
  rw [h1]
  have h2 : ∑ D ∈ openChains P, (-1 : ℤ) ^ (D.card + 1) =
      -∑ D ∈ openChains P, (-1 : ℤ) ^ (D.image (grade ℕ)).card := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun D hD => ?_
    rw [card_image_of_injOn (injOn_grade_of_isChain (mem_openChains.1 hD).1), pow_succ]
    ring
  rw [h2]
  congr 1
  rw [← sum_fiberwise_of_maps_to (g := fun D => D.image (grade ℕ))
    (t := (Ioo 0 (grade ℕ (⊤ : P))).powerset) ?_]
  · refine sum_congr rfl fun T hT => ?_
    have hcard : ∀ D ∈ (openChains P).filter (fun D => D.image (grade ℕ) = T),
        (-1 : ℤ) ^ (D.image (grade ℕ)).card = (-1 : ℤ) ^ T.card := by
      intro D hD
      rw [(mem_filter.1 hD).2]
    rw [sum_congr rfl hcard, sum_const, nsmul_eq_mul]
    rw [mul_comm]
    congr 1
    norm_cast
    rw [flagF_eq_natCard]
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext D
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨hDo, hDT⟩
      exact ⟨(mem_openChains.1 hDo).1, hDT⟩
    · rintro ⟨hch, hDT⟩
      exact ⟨mem_openChains_of_image_grade hch (mem_powerset.1 hT) hDT, hDT⟩
  · intro D hD
    exact mem_powerset.2 (image_grade_subset_of_mem_openChains hD)

omit [Fintype P] [DecidableEq P] in
theorem bot_eq_top_iff_grade_top_eq_zero : (⊥ : P) = ⊤ ↔ grade ℕ (⊤ : P) = 0 := by
  constructor
  · rintro h
    rw [← h]
    simp
  · intro h
    by_contra hne
    have := grade_pos_of_ne_bot (Ne.symm hne)
    omega

variable [LocallyFiniteOrder P]

omit [Fintype P] in
/-- In a finite graded bounded poset of rank `n`, `(-1)^n μ(⊥, ⊤)` equals the flag h-vector
`flagH P (Ioo 0 n)`. -/
theorem neg_one_pow_mul_mu_eq_flagH_Ioo [Finite P] :
    (-1 : ℤ) ^ grade ℕ (⊤ : P) * mu ℤ (⊥ : P) ⊤ = flagH P (Ioo 0 (grade ℕ (⊤ : P))) := by
  classical
  have : Fintype P := Fintype.ofFinite P
  rw [← altChains_eq_mu]
  by_cases hbt : (⊥ : P) = ⊤
  · have hn : grade ℕ (⊤ : P) = 0 := bot_eq_top_iff_grade_top_eq_zero.1 hbt
    have hI : Ioo 0 (grade ℕ (⊤ : P)) = ∅ := by rw [hn]; simp
    rw [hn] at hI
    rw [hn, ← hbt, altChains_bot, hI, flagH_def]
    simp only [powerset_empty, sum_singleton, empty_sdiff, card_empty, pow_zero, one_mul,
      flagF_eq_natCard]
    rw [eq_comm, ← Nat.cast_one, Nat.cast_inj, Nat.card_eq_one_iff_unique]
    constructor
    · refine ⟨fun A B => ?_⟩
      have hA : A.val = ∅ := by
        rw [← card_eq_zero,
          ← card_image_of_injOn (injOn_grade_of_isChain A.property.1), A.property.2]
        simp
      have hB : B.val = ∅ := by
        rw [← card_eq_zero,
          ← card_image_of_injOn (injOn_grade_of_isChain B.property.1), B.property.2]
        simp
      exact Subtype.ext (hA.trans hB.symm)
    · exact ⟨⟨∅, by simp, by simp⟩⟩
  · rw [altChains_top_eq_neg_sum_flagF hbt, flagH_def]
    rw [mul_neg]
    rw [← neg_mul]
    rw [mul_sum]
    refine sum_congr rfl fun T hT => ?_
    have hTS : T ⊆ Ioo 0 (grade ℕ (⊤ : P)) := mem_powerset.1 hT
    have hn : 1 ≤ grade ℕ (⊤ : P) := by
      have := mt bot_eq_top_iff_grade_top_eq_zero.2 hbt
      omega
    have hcardS : (Ioo 0 (grade ℕ (⊤ : P))).card = grade ℕ (⊤ : P) - 1 := by
      rw [Nat.card_Ioo]
      omega
    have hsd : (Ioo 0 (grade ℕ (⊤ : P)) \ T).card = grade ℕ (⊤ : P) - 1 - T.card := by
      rw [card_sdiff_of_subset hTS, hcardS]
    rw [hsd]
    have hle : T.card ≤ grade ℕ (⊤ : P) - 1 := hcardS ▸ card_le_card hTS
    have hsign : (-1 : ℤ) ^ (grade ℕ (⊤ : P) - 1 - T.card) =
        (-1) ^ grade ℕ (⊤ : P) * (-(-1) ^ T.card) := by
      obtain ⟨m, hm⟩ : ∃ m, grade ℕ (⊤ : P) = m + 1 := ⟨grade ℕ (⊤ : P) - 1, by omega⟩
      rw [hm]
      simp only [Nat.add_sub_cancel]
      have h1 : (-1 : ℤ) ^ T.card * (-1) ^ T.card = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]
        norm_num
      calc (-1 : ℤ) ^ (m - T.card) =
            (-1) ^ (m - T.card) * ((-1) ^ T.card * (-1) ^ T.card) := by rw [h1, mul_one]
        _ = (-1) ^ m * (-1) ^ T.card := by
          rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (by
            rw [hm, Nat.add_sub_cancel] at hle; exact hle)]
        _ = (-1) ^ (m + 1) * -(-1) ^ T.card := by rw [pow_succ]; ring
    rw [hsign]
    ring

omit [Fintype P] in
/-- For an R-labeling of a poset of rank `n`, `(-1)^n μ(⊥, ⊤)` is the number of maximal
chains with (shifted) descent set `{1, …, n - 1}`. -/
theorem neg_one_pow_mul_mu_eq_numChainsWithDescents [Finite P] {lab : P → P → ℤ}
    (hlab : IsRLabeling P lab) :
    (-1) ^ grade ℕ (⊤ : P) * mu ℤ (⊥ : P) ⊤ =
      numChainsWithDescents P lab (Ioo 0 (grade ℕ (⊤ : P))) := by
  rw [neg_one_pow_mul_mu_eq_flagH_Ioo, flagH_eq_numChainsWithDescents P hlab (Subset.refl _)]

end DescentChains

end TauCeti
