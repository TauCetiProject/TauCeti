/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Order.DifferentialPoset.Operator

import Mathlib.Data.Set.Finite.Lattice
import TauCeti.Data.Fin.Tuple.RelWalk

/-!
# Rank levels and saturated chains from the bottom

Let `P` be a poset with a least element. The *rank level* `Pₙ` is the set of the elements reached
from `⊥` by a saturated chain `⊥ = t₀ ⋖ t₁ ⋖ ⋯ ⋖ tₙ`, and the *chain count* `e(t)` of an element
`t` of rank `n` is the number of these chains ending at `t`. In Young's lattice, `Pₙ` consists of
the diagrams with `n` cells, and `e(μ)` is the number of standard Young tableaux of shape `μ`.

The chain counts of rank `n + 1` are obtained from those of rank `n` by the up operator
(`TauCeti.chainCount_succ`), which is how they enter the enumerative theory of differential posets.

## Main definitions

* `TauCeti.IsBotChain c`: the sequence `c` is a saturated chain starting at `⊥`.
* `TauCeti.rankLevel P n`: the elements of `P` at the end of a saturated chain of length `n`
  from `⊥`.
* `TauCeti.chainCount n t`: the number of saturated chains of length `n` from `⊥` to `t`.

## Main results

* `TauCeti.mem_rankLevel_iff`: `rankLevel P n` is the set of elements of rank `n`, for any rank
  function on a poset with finite principal down-sets.
* `TauCeti.IsDifferential.finite_rankLevel`,
  `TauCeti.IsDifferential.existsUnique_mem_rankLevel`: in a differential poset the rank levels are
  finite, and every element lies in exactly one of them.
* `TauCeti.chainCount_succ`: `chainCount (n + 1) = upOp (chainCount n)`.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Section 3.21.
-/

public section

open Function Set

namespace TauCeti

variable {P : Type*}

section Preorder

variable [Preorder P] [OrderBot P] {n : ℕ} {t : P}

/-- A sequence `c 0, …, c n` is a **saturated chain from the bottom** if `c 0 = ⊥` and every entry
is covered by the next one. -/
def IsBotChain (c : Fin (n + 1) → P) : Prop :=
  c 0 = ⊥ ∧ ∀ i : Fin n, c i.castSucc ⋖ c i.succ

/-- A saturated chain from the bottom starts at `⊥`, and each entry is covered by the next one. -/
theorem isBotChain_iff {c : Fin (n + 1) → P} :
    IsBotChain c ↔ c 0 = ⊥ ∧ ∀ i : Fin n, c i.castSucc ⋖ c i.succ := Iff.rfl

variable (P n) in
/-- The **rank level** `Pₙ`: the elements reached from `⊥` by a saturated chain of length `n`. -/
def rankLevel : Set P :=
  {t | ∃ c : Fin (n + 1) → P, IsBotChain c ∧ c (Fin.last n) = t}

/-- An element lies in the rank level `n` exactly when a saturated chain of length `n` from `⊥` ends
there. -/
theorem mem_rankLevel :
    t ∈ rankLevel P n ↔ ∃ c : Fin (n + 1) → P, IsBotChain c ∧ c (Fin.last n) = t := Iff.rfl

variable (n t) in
/-- The number of saturated chains of length `n` from `⊥` to `t`. It is `0` unless `t` lies in the
rank level `n`. -/
noncomputable def chainCount : ℕ :=
  {c : Fin (n + 1) → P | IsBotChain c ∧ c (Fin.last n) = t}.ncard

variable (n t) in
/-- `chainCount n t` is the cardinality of the set of saturated chains of length `n` from `⊥`
to `t`. -/
theorem chainCount_def :
    chainCount n t = {c : Fin (n + 1) → P | IsBotChain c ∧ c (Fin.last n) = t}.ncard := (rfl)

/-- The rank level `0` consists of the least element. -/
@[simp]
theorem mem_rankLevel_zero : t ∈ rankLevel P 0 ↔ t = ⊥ := by
  refine ⟨fun ⟨c, hc, h⟩ ↦ h ▸ hc.1, fun h ↦ ⟨fun _ ↦ ⊥, ⟨rfl, fun i ↦ i.elim0⟩, h.symm⟩⟩

/-- The rank level `n + 1` consists of the elements covering an element of the rank level `n`. -/
theorem mem_rankLevel_succ : t ∈ rankLevel P (n + 1) ↔ ∃ s ∈ rankLevel P n, s ⋖ t := by
  constructor
  · rintro ⟨c, ⟨h0, hc⟩, rfl⟩
    exact ⟨_, ⟨Fin.init c, ⟨h0, fun i ↦ hc i.castSucc⟩, rfl⟩, hc (Fin.last n)⟩
  · rintro ⟨_, ⟨c, ⟨h0, hc⟩, rfl⟩, hs⟩
    refine ⟨Fin.snoc c t, ⟨?_, Fin.lastCases ?_ fun i ↦ ?_⟩, Fin.snoc_last _ _⟩
    · rwa [← Fin.castSucc_zero, Fin.snoc_castSucc]
    · simpa using hs
    · rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact hc i

/-- If every element has finitely many upper covers, then the rank levels are finite. -/
theorem finite_rankLevel (h : ∀ t : P, {u | t ⋖ u}.Finite) (n : ℕ) : (rankLevel P n).Finite := by
  induction n with
  | zero => exact (finite_singleton ⊥).subset fun t ht ↦ mem_rankLevel_zero.1 ht
  | succ n ih =>
    refine (ih.biUnion fun s _ ↦ h s).subset fun t ht ↦ ?_
    obtain ⟨s, hs, hst⟩ := mem_rankLevel_succ.1 ht
    exact mem_biUnion hs hst

/-- There are no saturated chains of length `n` from `⊥` to an element outside the rank level
`n`. -/
theorem chainCount_eq_zero (ht : t ∉ rankLevel P n) : chainCount n t = 0 :=
  (congrArg ncard (eq_empty_of_forall_notMem fun c hc ↦ ht ⟨c, hc⟩)).trans (ncard_empty _)

/-- If every element has finitely many lower covers, then `t` lies in the rank level `n` exactly
when there is a positive number of saturated chains of length `n` from `⊥` to `t`. -/
theorem chainCount_pos_iff (h : ∀ t : P, {s | s ⋖ t}.Finite) :
    0 < chainCount n t ↔ t ∈ rankLevel P n := by
  refine ⟨fun hpos ↦ by_contra fun ht ↦ hpos.ne' (chainCount_eq_zero ht), fun ht ↦ ?_⟩
  have hfin : {c : Fin (n + 1) → P | IsBotChain c ∧ c (Fin.last n) = t}.Finite :=
    (finite_setOf_forall_rel h n t).subset fun _ ⟨hc, hct⟩ ↦ ⟨hct, hc.2⟩
  exact (ncard_pos hfin).2 ht

/-- The chain counts of length `0` form the basis vector at the least element. -/
theorem chainCount_zero [DecidableEq P] : chainCount 0 = (Pi.single ⊥ 1 : P → ℕ) := by
  funext t
  obtain rfl | ht := eq_or_ne t ⊥
  · rw [chainCount_def, Pi.single_eq_same, ncard_eq_one]
    refine ⟨fun _ ↦ ⊥, eq_singleton_iff_unique_mem.2 ⟨⟨⟨rfl, fun i ↦ i.elim0⟩, rfl⟩,
      fun c hc ↦ funext fun i ↦ ?_⟩⟩
    rw [Subsingleton.elim (α := Fin 1) i 0, hc.1.1]
  · rw [chainCount_eq_zero (by simpa using ht), Pi.single_eq_of_ne ht]

/-- The only saturated chain of length `0` from `⊥` to `⊥` is the constant one. -/
@[simp]
theorem chainCount_zero_bot : chainCount 0 (⊥ : P) = 1 := by
  classical
  rw [chainCount_zero, Pi.single_eq_same]

/-- The up operator extends saturated chains by one step: the number of saturated chains of length
`n + 1` from `⊥` to `t` is the sum of the numbers of saturated chains of length `n` from `⊥` to the
elements covered by `t`. -/
theorem chainCount_succ (h : ∀ t : P, {s | s ⋖ t}.Finite) (n : ℕ) :
    chainCount (n + 1) = upOp (chainCount n : P → ℕ) := by
  have key (m : ℕ) (s : P) : chainCount m s = {c : Fin (m + 1) → P | c 0 = ⊥ ∧
      c (Fin.last m) = s ∧ ∀ i : Fin m, c i.castSucc ⋖ c i.succ}.ncard :=
    congrArg ncard (ext fun _ ↦ and_right_comm.trans and_assoc)
  funext t
  simp only [upOp_apply, key]
  exact ncard_setOf_forall_rel_succ h n ⊥ t

end Preorder

section PartialOrder

variable [PartialOrder P] [OrderBot P] {n r : ℕ} {t : P}

/-- In a poset with finite principal down-sets and a rank function `ρ`, the rank level `n` consists
of the elements `t` with `ρ t = n`. -/
theorem mem_rankLevel_iff (hfin : ∀ t : P, (Iic t).Finite) {ρ : P → ℕ} (h_bot : ρ ⊥ = 0)
    (hρ : ∀ a b : P, a ⋖ b → ρ b = ρ a + 1) : t ∈ rankLevel P n ↔ ρ t = n := by
  -- a nonzero element covers another one, namely a maximal element below it
  have key {t : P} (ht : t ≠ ⊥) : ∃ s, s ⋖ t := by
    obtain ⟨s, hs⟩ := ((hfin t).subset Iio_subset_Iic_self).exists_maximal
      ⟨⊥, bot_lt_iff_ne_bot.2 ht⟩
    exact ⟨s, hs.prop, fun u hsu hut ↦ hs.not_gt hut hsu⟩
  induction n generalizing t with
  | zero =>
    rw [mem_rankLevel_zero]
    refine ⟨fun h ↦ h ▸ h_bot, fun h ↦ by_contra fun ht ↦ ?_⟩
    obtain ⟨s, hs⟩ := key ht
    have := hρ s t hs
    omega
  | succ n ih =>
    rw [mem_rankLevel_succ]
    refine ⟨fun ⟨s, hs, hst⟩ ↦ by rw [hρ s t hst, ih.1 hs], fun h ↦ ?_⟩
    obtain ⟨s, hs⟩ := key (t := t) fun ht ↦ by rw [ht, h_bot] at h; omega
    exact ⟨s, ih.2 (by have := hρ s t hs; omega), hs⟩

namespace IsDifferential

/-- The rank levels of a differential poset are finite. -/
theorem finite_rankLevel (hP : IsDifferential P r) (n : ℕ) : (rankLevel P n).Finite :=
  TauCeti.finite_rankLevel hP.finite_upperCovers n

/-- Every element of a differential poset lies in exactly one rank level. -/
theorem existsUnique_mem_rankLevel (hP : IsDifferential P r) (t : P) :
    ∃! n, t ∈ rankLevel P n := by
  obtain ⟨ρ, h_bot, hρ⟩ := hP.graded
  simp [mem_rankLevel_iff hP.finite_Iic h_bot hρ]

/-- In a differential poset, finitely many elements have a nonzero chain count of length `n`. -/
theorem hasFiniteSupport_chainCount (hP : IsDifferential P r) (n : ℕ) :
    HasFiniteSupport (chainCount n : P → ℕ) :=
  (hP.finite_rankLevel n).subset fun _ ht ↦ by_contra fun h ↦ ht (chainCount_eq_zero h)

end IsDifferential

end PartialOrder

end TauCeti
