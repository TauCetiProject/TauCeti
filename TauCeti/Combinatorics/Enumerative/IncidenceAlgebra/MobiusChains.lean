/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.WithBotTop
public import TauCeti.Order.Grade.FlagVector
import Mathlib.Tactic.Ring
import TauCeti.Order.Chain
import TauCeti.Order.Interval.Finset.Basic
import TauCeti.Order.WithBotTop

/-!
# Philip Hall's theorem: the Möbius function as an alternating sum over chains

For any elements `a` and `b` of a locally finite poset, `μ(a, b)` equals the alternating sum
`∑ (-1)^(#C - 1)` over all chains `C ⊆ [a, b]` containing `a` and `b` (`TauCeti.altChains_eq_mu`).
This is Philip Hall's theorem, proved from the recurrence `μ(a, b) = -∑_{y ∈ [a, b)} μ(a, y)` by
removing the greatest element `b` from each chain. For a finite graded bounded poset of rank
`n = grade ℕ (⊤ : P)`, specializing to `[⊥, ⊤]` expresses `(-1)^n μ(⊥, ⊤)` as the flag h-vector
entry `flagH P (Ioo 0 n)` (`TauCeti.neg_one_pow_mul_mu_eq_flagH_Ioo`).

## Main definitions

* `TauCeti.chainsBetween a b`: the finite chains contained in `[a, b]` that contain `a` and `b`.
* `TauCeti.altChains a b`: the alternating sum `∑ C ∈ chainsBetween a b, (-1) ^ (#C - 1)`.

## Main results

* `TauCeti.sum_chainsBetween_eq_sum_Ico`: a sum over the chains from `a` to `b ≠ a` splits
  according to the predecessor `y ∈ [a, b)` of `b`, as sums over the chains from `a` to `y`.
* `TauCeti.sum_chainsBetween_eq_sum_Ioo`: for `a ≤ b`, a sum over the chains from `a` to `b` is a
  sum over the chains in the open interval `(a, b)`, with `a` and `b` added to each.
* `TauCeti.altChains_eq_sum_Ioo`: for `a < b`, `altChains a b` is the alternating sum over the
  chains in the open interval `(a, b)`, including the empty chain.
* `TauCeti.altChains_eq_mu`: Philip Hall's theorem, `altChains a b = mu ℤ a b`.
* `TauCeti.mu_withBotTop_eq_sum_chains`: in `WithBotTop Q`, `μ(⊥, ⊤)` is the alternating sum
  `∑ (-1)^(#C + 1)` over all finite chains `C` of `Q`.
* `TauCeti.neg_one_pow_mul_mu_eq_flagH_Ioo`: `(-1)^n μ(⊥, ⊤) = flagH P (Ioo 0 n)`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, Proposition 3.8.5 (Philip
  Hall's theorem) and §3.13 (3.54).
-/

public section

namespace TauCeti

open Finset IncidenceAlgebra

section MobiusChains

variable {P : Type*} [PartialOrder P] [LocallyFiniteOrder P] [DecidableEq P]

open scoped Classical in
/-- The finite chains contained in `[a, b]` with least element `a` and greatest element `b`. -/
noncomputable def chainsBetween (a b : P) : Finset (Finset P) :=
  (Icc a b).powerset.filter fun C => IsChain (· ≤ ·) (C : Set P) ∧ a ∈ C ∧ b ∈ C

open scoped Classical in
/-- The alternating sum `∑ (-1)^(#C - 1)` over the chains from `a` to `b`. -/
noncomputable def altChains (a b : P) : ℤ :=
  ∑ C ∈ chainsBetween a b, (-1 : ℤ) ^ (C.card - 1)

/-- Definition of `altChains a b` as the alternating sum over `chainsBetween a b`. -/
theorem altChains_def (a b : P) :
    altChains a b = ∑ C ∈ chainsBetween a b, (-1 : ℤ) ^ (C.card - 1) := by
  rfl

/-- Membership in `chainsBetween a b`: a chain inside `[a, b]` containing `a` and `b`. -/
@[simp]
theorem mem_chainsBetween {a b : P} {C : Finset P} :
    C ∈ chainsBetween a b ↔
      C ⊆ Icc a b ∧ IsChain (· ≤ ·) (C : Set P) ∧ a ∈ C ∧ b ∈ C := by
  classical
  simp [chainsBetween]

/-- When `¬a ≤ b`, there are no chains from `a` to `b`. -/
theorem chainsBetween_eq_empty_of_not_le {a b : P} (h : ¬a ≤ b) : chainsBetween a b = ∅ := by
  ext C
  simp only [mem_chainsBetween, notMem_empty, iff_false, not_and]
  intro hsub _ ha _
  exact h (mem_Icc.1 (hsub ha)).2

/-- When `¬a ≤ b`, the alternating chain sum vanishes. -/
theorem altChains_eq_zero_of_not_le {a b : P} (h : ¬a ≤ b) : altChains a b = 0 := by
  rw [altChains, chainsBetween_eq_empty_of_not_le h, sum_empty]

/-- The only chain from `a` to `a` is `{a}`. -/
@[simp]
theorem chainsBetween_self (a : P) : chainsBetween a a = {{a}} := by
  ext C
  rw [mem_chainsBetween, mem_singleton]
  constructor
  · rintro ⟨hsub, -, ha, -⟩
    ext y
    simp only [mem_singleton]
    exact ⟨fun hy => by
      obtain ⟨h1, h2⟩ := mem_Icc.1 (hsub hy)
      exact le_antisymm h2 h1, fun hy => hy ▸ ha⟩
  · rintro rfl
    refine ⟨singleton_subset_iff.2 (left_mem_Icc.2 le_rfl), ?_, mem_singleton_self _,
      mem_singleton_self _⟩
    simp

/-- The alternating chain sum from `a` to `a` is `1`. -/
@[simp]
theorem altChains_self (a : P) : altChains a a = 1 := by
  rw [altChains, chainsBetween_self, sum_singleton, card_singleton]
  simp

open scoped Classical in
/-- The predecessor of `b` in a chain `C` from `a` to `b`: the greatest element of `C \ {b}`. -/
private noncomputable def chainPred (a b : P) (C : Finset P) : P :=
  if h : ∃ m, IsGreatest ((C.erase b : Finset P) : Set P) m then h.choose else a

private theorem erase_nonempty_of_mem_chainsBetween {a b : P} (hab : a ≠ b) {C : Finset P}
    (hC : C ∈ chainsBetween a b) : (C.erase b).Nonempty := by
  obtain ⟨-, -, ha, -⟩ := mem_chainsBetween.1 hC
  exact ⟨a, mem_erase.2 ⟨hab, ha⟩⟩

private theorem exists_chainPred_spec {a b : P} (hab : a ≠ b) {C : Finset P}
    (hC : C ∈ chainsBetween a b) :
    ∃ m, IsGreatest ((C.erase b : Finset P) : Set P) m := by
  obtain ⟨-, hch, -, -⟩ := mem_chainsBetween.1 hC
  exact (hch.mono (by simp)).exists_isGreatest (C.erase b).finite_toSet
    (coe_nonempty.2 (erase_nonempty_of_mem_chainsBetween hab hC))

private theorem chainPred_spec {a b : P} (hab : a ≠ b) {C : Finset P}
    (hC : C ∈ chainsBetween a b) :
    IsGreatest ((C.erase b : Finset P) : Set P) (chainPred a b C) := by
  have hs := exists_chainPred_spec hab hC
  rw [chainPred, dite_eq_left hs]
  exact hs.choose_spec

private theorem chainPred_mem {a b : P} (hab : a ≠ b) {C : Finset P}
    (hC : C ∈ chainsBetween a b) : chainPred a b C ∈ C.erase b :=
  (chainPred_spec hab hC).1

private theorem le_chainPred {a b : P} (hab : a ≠ b) {C : Finset P}
    (hC : C ∈ chainsBetween a b) {y : P} (hy : y ∈ C.erase b) : y ≤ chainPred a b C :=
  (chainPred_spec hab hC).2 hy

private theorem chainPred_mem_Ico {a b : P} (hab : a ≠ b) {C : Finset P}
    (hC : C ∈ chainsBetween a b) : chainPred a b C ∈ Ico a b := by
  obtain ⟨hsub, -, -, -⟩ := mem_chainsBetween.1 hC
  have hm := chainPred_mem hab hC
  obtain ⟨h1, h2⟩ := mem_Icc.1 (hsub (mem_of_mem_erase hm))
  exact mem_Ico.2 ⟨h1, lt_of_le_of_ne h2 (ne_of_mem_erase hm)⟩

private theorem erase_mem_chainsBetween {a b : P} (hab : a ≠ b) {C : Finset P}
    (hC : C ∈ chainsBetween a b) : C.erase b ∈ chainsBetween a (chainPred a b C) := by
  obtain ⟨hsub, hch, ha, -⟩ := mem_chainsBetween.1 hC
  refine mem_chainsBetween.2 ⟨fun y hy => mem_Icc.2
    ⟨(mem_Icc.1 (hsub (mem_of_mem_erase hy))).1, le_chainPred hab hC hy⟩,
    hch.mono (by simp), mem_erase.2 ⟨hab, ha⟩, chainPred_mem hab hC⟩

private theorem insert_mem_chainsBetween {a b y : P} (hy : y < b) {D : Finset P}
    (hD : D ∈ chainsBetween a y) : insert b D ∈ chainsBetween a b := by
  obtain ⟨hsub, hch, ha, -⟩ := mem_chainsBetween.1 hD
  have hay : a ≤ y := (mem_Icc.1 (hsub ha)).2
  refine mem_chainsBetween.2 ⟨fun z hz => ?_, ?_, mem_insert_of_mem ha, mem_insert_self _ _⟩
  · rcases mem_insert.1 hz with rfl | hz
    · exact mem_Icc.2 ⟨hay.trans hy.le, le_rfl⟩
    · obtain ⟨h1, h2⟩ := mem_Icc.1 (hsub hz)
      exact mem_Icc.2 ⟨h1, h2.trans hy.le⟩
  · rw [coe_insert]
    exact hch.insert fun z hz _ => Or.inr ((mem_Icc.1 (hsub hz)).2.trans hy.le)

/-- A chain from `a` to `y` does not contain any element above `y`. -/
theorem notMem_of_mem_chainsBetween {a b y : P} (hy : y < b) {D : Finset P}
    (hD : D ∈ chainsBetween a y) : b ∉ D := fun h =>
  hy.not_ge (mem_Icc.1 ((mem_chainsBetween.1 hD).1 h)).2

private theorem erase_insert_of_mem_chainsBetween {a b y : P} (hy : y < b) {D : Finset P}
    (hD : D ∈ chainsBetween a y) : (insert b D).erase b = D :=
  erase_insert (notMem_of_mem_chainsBetween hy hD)

private theorem chainPred_insert {a b y : P} (hy : y < b) {D : Finset P}
    (hD : D ∈ chainsBetween a y) : chainPred a b (insert b D) = y := by
  obtain ⟨hsub, -, ha, hyd⟩ := mem_chainsBetween.1 hD
  have hab : a ≠ b := ((mem_Icc.1 (hsub ha)).2.trans_lt hy).ne
  have hmem := erase_mem_chainsBetween hab (insert_mem_chainsBetween hy hD)
  rw [erase_insert_of_mem_chainsBetween hy hD] at hmem
  obtain ⟨hsub', -, -, hp⟩ := mem_chainsBetween.1 hmem
  exact le_antisymm (mem_Icc.1 (hsub hp)).2 (mem_Icc.1 (hsub' hyd)).2

/-- *Decomposition of chains by the predecessor of the top*: for `a ≠ b`, a chain from `a` to
`b` is a chain from `a` to some `y ∈ [a, b)` with `b` added on top, in exactly one way. So a sum
over the chains from `a` to `b` splits as a sum over `y ∈ [a, b)` of sums over the chains from
`a` to `y`. -/
theorem sum_chainsBetween_eq_sum_Ico {M : Type*} [AddCommMonoid M] {a b : P} (hab : a ≠ b)
    (f : Finset P → M) :
    ∑ C ∈ chainsBetween a b, f C = ∑ y ∈ Ico a b, ∑ D ∈ chainsBetween a y, f (insert b D) := by
  classical
  rw [← sum_fiberwise_of_maps_to (g := chainPred a b) (t := Ico a b)
    fun C hC => chainPred_mem_Ico hab hC]
  refine sum_congr rfl fun y hy => ?_
  have hyb : y < b := (mem_Ico.1 hy).2
  refine sum_nbij' (fun C => C.erase b) (fun D => insert b D) (fun C hC => ?_) (fun D hD => ?_)
    (fun C hC => ?_) (fun D hD => erase_insert_of_mem_chainsBetween hyb hD) (fun C hC => ?_)
  · rw [mem_filter] at hC
    simpa [hC.2] using erase_mem_chainsBetween hab hC.1
  · exact mem_filter.2 ⟨insert_mem_chainsBetween hyb hD, chainPred_insert hyb hD⟩
  · exact insert_erase (mem_chainsBetween.1 (mem_filter.1 hC).1).2.2.2
  · rw [insert_erase (mem_chainsBetween.1 (mem_filter.1 hC).1).2.2.2]

/-- *Decomposition of chains by their interior*: for `a ≤ b`, a chain from `a` to `b` is a chain
in the open interval `(a, b)` with `a` and `b` added, in exactly one way. So a sum over the chains
from `a` to `b` is the sum, over the chains `D` in `(a, b)`, of the values at `D` with `a` and `b`
added. -/
theorem sum_chainsBetween_eq_sum_Ioo {M : Type*} [AddCommMonoid M] {a b : P} (hab : a ≤ b)
    [DecidablePred fun D : Finset P => IsChain (· ≤ ·) (D : Set P)] (f : Finset P → M) :
    ∑ C ∈ chainsBetween a b, f C =
      ∑ D ∈ (Ioo a b).powerset.filter fun D : Finset P => IsChain (· ≤ ·) (D : Set P),
        f (insert a (insert b D)) := by
  have key {C : Finset P} (hC : C ∈ chainsBetween a b) :
      insert a (insert b ((C.erase a).erase b)) = C := by
    obtain ⟨-, -, ha, hb⟩ := mem_chainsBetween.1 hC
    grind
  refine sum_nbij' (fun C => (C.erase a).erase b) (fun D => insert a (insert b D))
    (fun C hC => ?_) (fun D hD => ?_) (fun C hC => key hC) (fun D hD => ?_)
    (fun C hC => by rw [key hC])
  · obtain ⟨hsub, hch, -, -⟩ := mem_chainsBetween.1 hC
    refine mem_filter.2 ⟨mem_powerset.2 ?_,
      hch.mono (coe_subset.2 ((erase_subset _ _).trans (erase_subset _ _)))⟩
    simpa only [Icc_erase_left, Ioc_erase_right] using
      erase_subset_erase b (erase_subset_erase a hsub)
  · obtain ⟨hD, hch⟩ := mem_filter.1 hD
    have hbD : insert b D ⊆ Icc a b :=
      insert_subset (right_mem_Icc.2 hab) ((mem_powerset.1 hD).trans Ioo_subset_Icc_self)
    refine mem_chainsBetween.2
      ⟨insert_subset (left_mem_Icc.2 hab) hbD, ?_, by simp, by simp⟩
    rw [coe_insert, coe_insert]
    refine (hch.insert fun x hx _ => Or.inr ?_).insert fun x hx _ => Or.inl ?_
    · exact (mem_Icc.1 (hbD (mem_insert_of_mem hx))).2
    · exact (mem_Icc.1 (hbD (by simpa using hx))).1
  · have hD' := (mem_filter.1 hD).1
    have : a ∉ D := notMem_of_mem_powerset_of_notMem hD' left_notMem_Ioo
    have : b ∉ D := notMem_of_mem_powerset_of_notMem hD' right_notMem_Ioo
    grind

/-- For `a < b`, the alternating sum over the chains from `a` to `b` is the alternating sum over
the chains in the open interval `(a, b)`, the empty chain included with sign `-1`. -/
theorem altChains_eq_sum_Ioo {a b : P} (hab : a < b)
    [DecidablePred fun D : Finset P => IsChain (· ≤ ·) (D : Set P)] :
    altChains a b =
      ∑ D ∈ (Ioo a b).powerset.filter fun D : Finset P => IsChain (· ≤ ·) (D : Set P),
        (-1 : ℤ) ^ (#D + 1) := by
  rw [altChains_def, sum_chainsBetween_eq_sum_Ioo hab.le]
  refine sum_congr rfl fun D hD => ?_
  have hD' := (mem_filter.1 hD).1
  have hb := notMem_of_mem_powerset_of_notMem hD' right_notMem_Ioo
  have ha : a ∉ insert b D := by
    simpa [hab.ne] using notMem_of_mem_powerset_of_notMem hD' left_notMem_Ioo
  rw [card_insert_of_notMem ha, card_insert_of_notMem hb, Nat.add_sub_cancel]

private theorem altChains_eq_neg_sum {a b : P} (hab : a ≠ b) :
    altChains a b = -∑ y ∈ Ico a b, altChains a y := by
  rw [altChains, sum_chainsBetween_eq_sum_Ico hab, ← sum_neg_distrib]
  refine sum_congr rfl fun y hy => ?_
  rw [altChains, ← sum_neg_distrib]
  refine sum_congr rfl fun D hD => ?_
  have hpos : 0 < D.card := card_pos.2 ⟨a, (mem_chainsBetween.1 hD).2.2.1⟩
  obtain ⟨k, hk⟩ : ∃ k, D.card = k + 1 := ⟨D.card - 1, by omega⟩
  rw [card_insert_of_notMem (notMem_of_mem_chainsBetween (mem_Ico.1 hy).2 hD), hk]
  simp [pow_succ]

/-- *Philip Hall's theorem*: in a locally finite poset, `μ(a, b)` is the alternating sum
`∑ (-1)^(#C - 1)` over all chains `C ⊆ [a, b]` with endpoints `a` and `b`. -/
theorem altChains_eq_mu (a b : P) : altChains a b = mu ℤ a b := by
  induction hn : #(Icc a b) using Nat.strong_induction_on generalizing b with
  | _ n ih =>
    by_cases hab : a = b
    · subst b
      rw [altChains_self, mu_self]
    · rw [altChains_eq_neg_sum hab, mu_eq_neg_sum_Ico_of_ne hab]
      congr 1
      refine sum_congr rfl fun y hy => ?_
      obtain ⟨hay, hyb⟩ := mem_Ico.1 hy
      exact ih _ (hn ▸ card_Icc_lt_card_Icc_right (hay.trans hyb.le) le_rfl hyb) y rfl

/-- *Philip Hall's theorem with adjoined bounds*: for a finite partial order `Q`, the Möbius value
`μ(⊥, ⊤)` in `WithBotTop Q` is the alternating sum `∑ (-1)^(#C + 1)` over all chains `C` of `Q`,
including the empty chain. -/
theorem mu_withBotTop_eq_sum_chains {Q : Type*} [PartialOrder Q] [Fintype Q]
    [LocallyFiniteOrder (WithBotTop Q)] [DecidableEq (WithBotTop Q)]
    [DecidablePred fun C : Finset Q => IsChain (· ≤ ·) (C : Set Q)] :
    mu ℤ (⊥ : WithBotTop Q) ⊤ =
      ∑ C ∈ (univ : Finset Q).powerset.filter (fun C : Finset Q => IsChain (· ≤ ·) (C : Set Q)),
        (-1 : ℤ) ^ (#C + 1) := by
  classical
  let f : Q ↪o WithBotTop Q :=
    OrderEmbedding.ofMapLEIff WithBotTop.coe fun _ _ => WithBotTop.coe_le_coe
  have hIoo : Ioo (⊥ : WithBotTop Q) ⊤ = univ.map f.toEmbedding := by
    apply coe_injective
    simp [f, WithBotTop.range_coe]
  rw [← altChains_eq_mu, altChains_eq_sum_Ioo bot_lt_top, hIoo]
  refine (sum_nbij' (fun C => C.map f.toEmbedding)
    (fun D => D.preimage f f.injective.injOn) (fun C hC => ?_) (fun D hD => ?_)
    (fun C _ => by ext x; simp) (fun D hD => ?_) (fun C _ => by simp)).symm
  · rw [mem_filter] at hC ⊢
    refine ⟨mem_powerset.2 (map_subset_map.2 (subset_univ C)), ?_⟩
    rw [coe_map]
    exact (IsChain.image_embedding_iff (φ := f)).2 hC.2
  · rw [mem_filter] at hD ⊢
    refine ⟨mem_powerset.2 (subset_univ _), ?_⟩
    have hsub : D ⊆ univ.map f.toEmbedding := mem_powerset.1 hD.1
    have himg : f '' ((D.preimage f f.injective.injOn : Finset Q) : Set Q) = (D : Set _) := by
      ext y
      simp only [Set.mem_image, mem_coe, mem_preimage]
      refine ⟨fun ⟨_, hx, hxy⟩ => hxy ▸ hx, fun hy => ?_⟩
      obtain ⟨x, -, rfl⟩ := mem_map.1 (hsub hy)
      exact ⟨x, hy, rfl⟩
    exact (IsChain.image_embedding_iff (φ := f)).1 (himg.symm ▸ hD.2)
  · ext y
    simp only [mem_map, mem_preimage, RelEmbedding.coe_toEmbedding]
    refine ⟨fun ⟨_, hx, hxy⟩ => hxy ▸ hx, fun hy => ?_⟩
    obtain ⟨x, -, rfl⟩ := mem_map.1 (mem_powerset.1 (mem_filter.1 hD).1 hy)
    exact ⟨x, hy, rfl⟩

end MobiusChains

section FlagH

variable {P : Type*} [PartialOrder P] [BoundedOrder P]

variable [Fintype P] [DecidableEq P]

open scoped Classical in
/-- The chains of `P` contained in the open interval `(⊥, ⊤)`. -/
private noncomputable def openChains (P : Type*) [PartialOrder P] [Fintype P] [BoundedOrder P] :
    Finset (Finset P) :=
  univ.powerset.filter fun C => IsChain (· ≤ ·) (C : Set P) ∧ ∀ y ∈ C, y ≠ ⊥ ∧ y ≠ ⊤

omit [DecidableEq P] in
private theorem mem_openChains {C : Finset P} :
    C ∈ openChains P ↔ IsChain (· ≤ ·) (C : Set P) ∧ ∀ y ∈ C, y ≠ ⊥ ∧ y ≠ ⊤ := by
  classical
  simp [openChains]

variable [GradeMinOrder ℕ P]

omit [DecidableEq P] in
private theorem image_grade_subset_of_mem_openChains {D : Finset P} (hD : D ∈ openChains P) :
    D.image (grade ℕ) ⊆ Ioo 0 (grade ℕ (⊤ : P)) := by
  intro k hk
  obtain ⟨y, hy, rfl⟩ := mem_image.1 hk
  obtain ⟨-, hop⟩ := mem_openChains.1 hD
  exact mem_Ioo.2 ⟨bot_lt_iff_ne_bot.2 (mt grade_eq_bot_iff.1 (hop y hy).1),
    grade_strictMono (lt_top_iff_ne_top.2 (hop y hy).2)⟩

omit [DecidableEq P] in
private theorem mem_openChains_of_image_grade {D : Finset P} (hch : IsChain (· ≤ ·) (D : Set P))
    {T : Finset ℕ} (hT : T ⊆ Ioo 0 (grade ℕ (⊤ : P))) (hDT : D.image (grade ℕ) = T) :
    D ∈ openChains P := by
  refine mem_openChains.2 ⟨hch, fun y hy => ?_⟩
  have : grade ℕ y ∈ T := hDT ▸ mem_image_of_mem _ hy
  obtain ⟨h1, h2⟩ := mem_Ioo.1 (hT this)
  exact ⟨fun h => by simp [h] at h1, fun h => by subst h; exact lt_irrefl _ h2⟩

variable [LocallyFiniteOrder P]

omit [Fintype P] in
/-- For `⊥ ≠ ⊤`, `altChains ⊥ ⊤` equals `-∑_{T ⊆ (0, n)} (-1)^#T * flagF P T`. -/
private theorem altChains_bot_top_eq_neg_sum_flagF [Finite P] (hbt : (⊥ : P) ≠ ⊤) :
    altChains (⊥ : P) ⊤ =
      -∑ T ∈ (Ioo 0 (grade ℕ (⊤ : P))).powerset, (-1 : ℤ) ^ T.card * (flagF P T : ℤ) := by
  classical
  have : Fintype P := Fintype.ofFinite P
  have h1 : altChains (⊥ : P) ⊤ = ∑ D ∈ openChains P, (-1 : ℤ) ^ (D.card + 1) := by
    rw [altChains_eq_sum_Ioo (bot_lt_iff_ne_bot.2 hbt.symm)]
    refine sum_congr (Finset.ext fun D => ?_) fun _ _ => rfl
    simp [mem_openChains, subset_iff, bot_lt_iff_ne_bot, lt_top_iff_ne_top, and_comm]
  rw [h1]
  have h2 : ∑ D ∈ openChains P, (-1 : ℤ) ^ (D.card + 1) =
      -∑ D ∈ openChains P, (-1 : ℤ) ^ (D.image (grade ℕ)).card := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun D hD => ?_
    have hinj := (mem_openChains.1 hD).1.injOn_of_strictMonoOn
      ((grade_strictMono : StrictMono (grade ℕ : P → ℕ)).strictMonoOn _)
    rw [card_image_of_injOn hinj, pow_succ]
    ring
  rw [h2]
  congr 1
  rw [← sum_fiberwise_of_maps_to (g := fun D => D.image (grade ℕ))
    (t := (Ioo 0 (grade ℕ (⊤ : P))).powerset)
    (fun _ hD => mem_powerset.2 (image_grade_subset_of_mem_openChains hD))]
  refine sum_congr rfl fun T hT => ?_
  have hcard : ∀ D ∈ (openChains P).filter (fun D => D.image (grade ℕ) = T),
      (-1 : ℤ) ^ (D.image (grade ℕ)).card = (-1 : ℤ) ^ T.card := fun _ hD => by
    rw [(mem_filter.1 hD).2]
  rw [sum_congr rfl hcard, sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  norm_cast
  rw [flagF_eq_natCard, Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext D
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun ⟨hDo, hDT⟩ => ⟨(mem_openChains.1 hDo).1, hDT⟩,
    fun ⟨hch, hDT⟩ => ⟨mem_openChains_of_image_grade hch (mem_powerset.1 hT) hDT, hDT⟩⟩

private theorem neg_one_pow_sub_one_sub {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n - 1) :
    (-1 : ℤ) ^ (n - 1 - k) = (-1) ^ n * (-(-1) ^ k) := by
  have h1 : (-1 : ℤ) ^ k * (-1) ^ k = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have h2 : (n - 1 - k) + k + 1 = n := by omega
  calc (-1 : ℤ) ^ (n - 1 - k) = (-1) ^ (n - 1 - k) * ((-1) ^ k * (-1) ^ k) := by rw [h1, mul_one]
    _ = (-1) ^ (n - 1 - k + k) * (-1) ^ k := by rw [← mul_assoc, ← pow_add]
    _ = (-1) ^ (n - 1 - k + k + 1) * (-(-1) ^ k) := by rw [pow_succ]; ring
    _ = (-1) ^ n * (-(-1) ^ k) := by rw [h2]

omit [Fintype P] in
/-- In a finite graded bounded poset of rank `n`, `(-1)^n μ(⊥, ⊤)` equals the flag h-vector
`flagH P (Ioo 0 n)`. -/
theorem neg_one_pow_mul_mu_eq_flagH_Ioo [Finite P] :
    (-1 : ℤ) ^ grade ℕ (⊤ : P) * mu ℤ (⊥ : P) ⊤ = flagH P (Ioo 0 (grade ℕ (⊤ : P))) := by
  classical
  have : Fintype P := Fintype.ofFinite P
  rw [← altChains_eq_mu]
  by_cases hbt : (⊥ : P) = ⊤
  · have hn : grade ℕ (⊤ : P) = 0 := grade_eq_bot_iff.2 hbt.symm
    have hI : Ioo 0 (grade ℕ (⊤ : P)) = ∅ := by rw [hn]; simp
    rw [hI, hn, ← hbt, altChains_self, flagH_empty]
    simp
  · rw [altChains_bot_top_eq_neg_sum_flagF hbt, flagH_def, mul_neg, ← neg_mul, mul_sum]
    refine sum_congr rfl fun T hT => ?_
    have hTS : T ⊆ Ioo 0 (grade ℕ (⊤ : P)) := mem_powerset.1 hT
    have hn : 1 ≤ grade ℕ (⊤ : P) := by
      have : grade ℕ (⊤ : P) ≠ 0 := mt grade_eq_bot_iff.1 (Ne.symm hbt)
      omega
    have hcardS : (Ioo 0 (grade ℕ (⊤ : P))).card = grade ℕ (⊤ : P) - 1 := by
      rw [Nat.card_Ioo]; omega
    rw [card_sdiff_of_subset hTS, hcardS,
      neg_one_pow_sub_one_sub hn (hcardS ▸ card_le_card hTS)]
    ring

end FlagH

end TauCeti
