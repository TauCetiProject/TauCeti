/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.SetTheory.Choice
public import TauCeti.ModelTheory.SetTheory.Finite

/-!
# Countable sets in a transitive model of ZFC

Let `M` be a transitive set satisfying ZF, with the inherited membership. A set `X` is
*countable in `M`* when `M` contains the graph of an injection of `X` into `ω`; this is how `M`
itself sees countability, and it is stronger than countability in the universe of sets. This file
proves the closure properties of countability in `M` that the cardinal arithmetic of a ground
model needs, and uses them to show that the `ℵ₁` of `M` has uncountable cofinality in `M`.

* **Pairs of natural numbers.** `M` contains an injection of `ω × ω` into `ω`
  (`ZFSet.IsTransitive.exists_mem_isInjFunc_prod_omega0`). It enumerates the pairs ordered first
  by their maximum, then lexicographically, by sending a pair to the number of pairs preceding it;
  the order is definable over `M` by a formula in the union and pairing operations, so the graph
  of the enumeration is separated from `(ω × ω) × ω` inside `M`.
* **Countable unions.** If `M` satisfies Choice, then a union of a family in `M` of sets
  countable in `M`, indexed by a set countable in `M`, is countable in `M`
  (`ZFSet.IsTransitive.exists_mem_isInjFunc_omega0_of_forall_mem`). Choice in `M` selects an
  injection into `ω` for each member of the family and an index for each element of the union; the
  two choices send the union injectively into `ω × ω`. The Axiom of Choice cannot be dropped: in
  the Feferman–Lévy model of ZF the set of real numbers is a countable union of countable sets,
  and `ℵ₁` has countable cofinality.
* **Adding an element.** A set obtained from a set countable in `M` by adding an element of `M`
  is countable in `M` (`ZFSet.IsTransitive.exists_mem_isInjFunc_omega0_insert`).
* **Cantor's theorem.** `M` contains no injection into a set `x` of the subsets of `x` lying in
  `M` (`ZFSet.IsTransitive.not_isInjFunc_inter_powerset`).
* **The `ℵ₁` of `M`.** If `M` satisfies Choice, then `M` contains an ordinal that is uncountable
  in `M` while all its elements are countable in `M`
  (`ZFSet.IsTransitive.exists_mem_isOrdinal_forall_not_isInjFunc_omega0`): `M` well-orders the
  subsets of `ω` lying in `M`, the ordinal of the well-order is uncountable in `M` by Cantor's
  theorem, and the least ordinal uncountable in `M` lies below it.
* **Uncountable cofinality.** For such an ordinal `κ`, every function in `M` from a set countable
  in `M` to `κ` is bounded below `κ` (`ZFSet.IsTransitive.exists_mem_forall_pair_mem_mem`): the
  supremum of its values is a countable union of countable ordinals, hence countable in `M` and
  below `κ`, and so is its successor.

The last statement is the ground-model hypothesis on cofinality used to show that the Cohen
forcing `Fn(I, 2)` satisfies the countable chain condition in `M`: a Δ-system argument in `M`
needs that each countable family of countable ordinals of `M` is bounded below `ℵ₁` of `M`.

## Main declarations

* `ZFSet.IsTransitive.exists_mem_isInjFunc_prod_omega0`: a transitive model of ZF contains an
  injection of `ω × ω` into `ω`.
* `ZFSet.IsTransitive.exists_mem_isInjFunc_omega0_of_forall_mem`: in a transitive model of ZFC, a
  countable union of countable sets is countable.
* `ZFSet.IsTransitive.exists_mem_isInjFunc_omega0_insert`: adding an element to a countable set.
* `ZFSet.IsTransitive.not_isInjFunc_inter_powerset`: Cantor's theorem in a transitive model of ZF.
* `ZFSet.IsTransitive.exists_mem_isOrdinal_forall_not_isInjFunc_omega0`: the `ℵ₁` of a
  transitive model of ZFC.
* `ZFSet.IsTransitive.exists_mem_forall_pair_mem_mem`: a function in a transitive model of ZFC
  from a countable set to its `ℵ₁` is bounded.

## References

* Kenneth Kunen, *Set Theory*, Studies in Logic 34, College Publications (2011), Chapter I
  (countable unions and `ℵ₁`) and Chapter II (absoluteness for transitive models).
* Thomas Jech, *Set Theory*, The Third Millennium Edition, Springer (2003), Chapter 5 (countable
  unions and the regularity of successor cardinals under the Axiom of Choice).
-/

public section

universe u

open Cardinal FirstOrder Language

open scoped Ordinal

namespace ZFSet

/-! ### Pairs of natural numbers ordered by their maximum -/

/-- The key ordering pairs of natural numbers first by their maximum, then lexicographically. -/
private def natPairKey (a b : ℕ) : Lex (ℕ × Lex (ℕ × ℕ)) :=
  toLex (max a b, toLex (a, b))

private theorem natPairKey_lt_iff {a b c d : ℕ} : natPairKey a b < natPairKey c d ↔
    max a b < max c d ∨ max a b = max c d ∧ (a < c ∨ a = c ∧ b < d) := by
  simp only [natPairKey, Prod.Lex.toLex_lt_toLex]

private theorem natPairKey_inj {a b c d : ℕ} : natPairKey a b = natPairKey c d ↔ a = c ∧ b = d := by
  simp only [natPairKey, toLex_inj, Prod.mk.injEq]
  constructor
  · exact fun h ↦ h.2
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, rfl, rfl⟩

/-- The von Neumann ordinals of two natural numbers have as union the ordinal of their maximum. -/
private theorem toZFSet_natCast_union (a b : ℕ) :
    (a : Ordinal.{u}).toZFSet ∪ (b : Ordinal.{u}).toZFSet =
      ((max a b : ℕ) : Ordinal.{u}).toZFSet := by
  ext z
  rw [mem_union]
  rcases le_total a b with h | h
  · rw [max_eq_right h]
    exact ⟨fun h' ↦ h'.elim (fun hz ↦ Ordinal.toZFSet_subset_toZFSet_iff.2
      (Nat.cast_le.2 h) hz) id, Or.inr⟩
  · rw [max_eq_left h]
    exact ⟨fun h' ↦ h'.elim id (fun hz ↦ Ordinal.toZFSet_subset_toZFSet_iff.2
      (Nat.cast_le.2 h) hz), Or.inl⟩

/-- The elements of the von Neumann ordinal `ω` are the natural numbers. -/
private theorem mem_toZFSet_omega0_iff {x : ZFSet.{u}} :
    x ∈ (ω : Ordinal.{u}).toZFSet ↔ ∃ n : ℕ, (n : Ordinal.{u}).toZFSet = x := by
  rw [Ordinal.mem_toZFSet_iff]
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 ha
    exact ⟨n, rfl⟩
  · rintro ⟨n, rfl⟩
    exact ⟨n, Ordinal.natCast_lt_omega0 n, rfl⟩

/-- The relation `⟨a, b⟩ ≺ ⟨c, d⟩` saying that `a ∪ b ∈ c ∪ d`, or that `a ∪ b = c ∪ d` and
`⟨a, b⟩` precedes `⟨c, d⟩` lexicographically. On pairs of natural numbers it orders the pairs by
their maximum, then lexicographically. -/
private def PairLT (q p : ZFSet.{u}) : Prop :=
  ∃ a b c d : ZFSet.{u}, q = pair a b ∧ p = pair c d ∧
    (a ∪ b ∈ c ∪ d ∨ a ∪ b = c ∪ d ∧ (a ∈ c ∨ a = c ∧ b ∈ d))

private theorem pairLT_iff {a b c d : ℕ} :
    PairLT (pair (a : Ordinal.{u}).toZFSet (b : Ordinal.{u}).toZFSet)
      (pair (c : Ordinal.{u}).toZFSet (d : Ordinal.{u}).toZFSet) ↔
      natPairKey a b < natPairKey c d := by
  simp only [natPairKey_lt_iff, PairLT]
  constructor
  · rintro ⟨a', b', c', d', hq, hp, h⟩
    obtain ⟨rfl, rfl⟩ := pair_inj.1 hq.symm
    obtain ⟨rfl, rfl⟩ := pair_inj.1 hp.symm
    simpa only [toZFSet_natCast_union, Ordinal.toZFSet_mem_toZFSet_iff, Nat.cast_lt,
      Ordinal.toZFSet_injective.eq_iff, Nat.cast_inj] using h
  · intro h
    exact ⟨_, _, _, _, rfl, rfl, by simpa only [toZFSet_natCast_union,
      Ordinal.toZFSet_mem_toZFSet_iff, Nat.cast_lt, Ordinal.toZFSet_injective.eq_iff,
      Nat.cast_inj] using h⟩

/-- The pairs of natural numbers preceding `p` for `≺`. -/
private noncomputable def pairSeg (p : ZFSet.{u}) : ZFSet.{u} :=
  (prod (ω : Ordinal.{u}).toZFSet (ω : Ordinal.{u}).toZFSet).sep fun q ↦ PairLT q p

private theorem pair_mem_pairSeg_iff {a b c d : ℕ} :
    pair (a : Ordinal.{u}).toZFSet (b : Ordinal.{u}).toZFSet ∈
      pairSeg (pair (c : Ordinal.{u}).toZFSet (d : Ordinal.{u}).toZFSet) ↔
      natPairKey a b < natPairKey c d := by
  rw [pairSeg, mem_sep, pair_mem_prod, pairLT_iff]
  exact and_iff_right ⟨Ordinal.toZFSet_mem_toZFSet_iff.2 (Ordinal.natCast_lt_omega0 a),
    Ordinal.toZFSet_mem_toZFSet_iff.2 (Ordinal.natCast_lt_omega0 b)⟩

/-- A natural number, as a von Neumann ordinal, is a finite set. -/
private theorem finite_toZFSet_natCast (n : ℕ) :
    ((n : Ordinal.{u}).toZFSet : Set ZFSet.{u}).Finite :=
  finite_coe_iff_exists_isInjFunc.2 ⟨n, exists_isInjFunc_iff_card_le.2 le_rfl⟩

/-- The pairs of natural numbers preceding a pair of natural numbers form a finite set. -/
private theorem finite_pairSeg (c d : ℕ) : (pairSeg (pair (c : Ordinal.{u}).toZFSet
    (d : Ordinal.{u}).toZFSet) : Set ZFSet.{u}).Finite := by
  refine (finite_coe_prod (finite_toZFSet_natCast (max c d + 1))
    (finite_toZFSet_natCast (max c d + 1))).subset fun q hq ↦ ?_
  have hq' : q ∈ pairSeg (pair (c : Ordinal.{u}).toZFSet (d : Ordinal.{u}).toZFSet) := hq
  obtain ⟨-, hlt⟩ := mem_sep.1 hq'
  obtain ⟨a', b', c', d', rfl, -, -⟩ := hlt
  obtain ⟨ha, hb⟩ := pair_mem_prod.1 (sep_subset hq')
  obtain ⟨a, rfl⟩ := mem_toZFSet_omega0_iff.1 ha
  obtain ⟨b, rfl⟩ := mem_toZFSet_omega0_iff.1 hb
  have hk := pair_mem_pairSeg_iff.1 hq'
  have hmax : max a b ≤ max c d := by
    rcases natPairKey_lt_iff.1 hk with h | ⟨h, -⟩ <;> omega
  rw [SetLike.mem_coe, pair_mem_prod]
  constructor <;> exact Ordinal.toZFSet_mem_toZFSet_iff.2 (by norm_cast; omega)

/-- The set of pairs preceding a pair of natural numbers has finite cardinality. -/
private theorem card_pairSeg_lt_aleph0 (c d : ℕ) :
    card (pairSeg (pair (c : Ordinal.{u}).toZFSet (d : Ordinal.{u}).toZFSet)) < ℵ₀ := by
  have h := finite_pairSeg.{u} c d
  rwa [← Set.finite_coe_iff, ← mk_lt_aleph0_iff, SetLike.coe_sort_coe, cardinalMk_coe_sort,
    lift_lt_aleph0] at h

/-- A later pair of natural numbers is preceded by more pairs. -/
private theorem card_pairSeg_lt {a b c d : ℕ} (h : natPairKey a b < natPairKey c d) :
    card (pairSeg (pair (a : Ordinal.{u}).toZFSet (b : Ordinal.{u}).toZFSet)) <
      card (pairSeg (pair (c : Ordinal.{u}).toZFSet (d : Ordinal.{u}).toZFSet)) := by
  set p := pair (a : Ordinal.{u}).toZFSet (b : Ordinal.{u}).toZFSet
  -- The segment of `p`, with `p` added, lies in the segment of the later pair.
  have hsub : insert p (pairSeg p) ⊆
      pairSeg (pair (c : Ordinal.{u}).toZFSet (d : Ordinal.{u}).toZFSet) := by
    intro q hq
    rcases mem_insert_iff.1 hq with rfl | hq
    · exact pair_mem_pairSeg_iff.2 h
    · obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.1 (sep_subset hq)
      obtain ⟨a', rfl⟩ := mem_toZFSet_omega0_iff.1 hx
      obtain ⟨b', rfl⟩ := mem_toZFSet_omega0_iff.1 hy
      exact pair_mem_pairSeg_iff.2 ((pair_mem_pairSeg_iff.1 hq).trans h)
  have hle := card_mono hsub
  rw [card_insert fun hp ↦ lt_irrefl _ (pair_mem_pairSeg_iff.1 hp)] at hle
  obtain ⟨n, hn⟩ := lt_aleph0.1 (card_pairSeg_lt_aleph0.{u} a b)
  rw [hn] at hle ⊢
  exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self n) hle

/-- The graph of the enumeration of the pairs of natural numbers in the order `≺`: it sends each
pair to the number of pairs preceding it. -/
private noncomputable def natPairGraph : ZFSet.{u} :=
  (prod (prod (ω : Ordinal.{u}).toZFSet (ω : Ordinal.{u}).toZFSet) (ω : Ordinal.{u}).toZFSet).sep
    fun w ↦ ∃ p ∈ prod (ω : Ordinal.{u}).toZFSet (ω : Ordinal.{u}).toZFSet,
      ∃ k ∈ (ω : Ordinal.{u}).toZFSet, w = pair p k ∧ card (pairSeg p) = card k

private theorem pair_mem_natPairGraph_iff {p k : ZFSet.{u}} : pair p k ∈ natPairGraph ↔
    p ∈ prod (ω : Ordinal.{u}).toZFSet (ω : Ordinal.{u}).toZFSet ∧
      k ∈ (ω : Ordinal.{u}).toZFSet ∧ card (pairSeg p) = card k := by
  rw [natPairGraph, mem_sep, pair_mem_prod]
  constructor
  · rintro ⟨-, p', hp', k', hk', he, hc⟩
    obtain ⟨rfl, rfl⟩ := pair_inj.1 he
    exact ⟨hp', hk', hc⟩
  · rintro ⟨hp, hk, hc⟩
    exact ⟨⟨hp, hk⟩, p, hp, k, hk, rfl, hc⟩

/-- The enumeration of the pairs of natural numbers in the order `≺` is injective. -/
private theorem isInjFunc_natPairGraph :
    IsInjFunc (prod (ω : Ordinal.{u}).toZFSet (ω : Ordinal.{u}).toZFSet) (ω : Ordinal.{u}).toZFSet
      natPairGraph := by
  refine isInjFunc_iff.2 ⟨isFunc_iff_forall_mem.2 ⟨sep_subset, fun p hp ↦ ?_,
    fun p _ k hk k' hk' h h' ↦ ?_⟩,
    fun p p' k h h' ↦ ?_⟩
  · obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.1 hp
    obtain ⟨c, rfl⟩ := mem_toZFSet_omega0_iff.1 hx
    obtain ⟨d, rfl⟩ := mem_toZFSet_omega0_iff.1 hy
    obtain ⟨n, hn⟩ := lt_aleph0.1 (card_pairSeg_lt_aleph0.{u} c d)
    refine ⟨(n : Ordinal.{u}).toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.2
      (Ordinal.natCast_lt_omega0 n), pair_mem_natPairGraph_iff.2 ⟨hp,
        Ordinal.toZFSet_mem_toZFSet_iff.2 (Ordinal.natCast_lt_omega0 n), ?_⟩⟩
    rw [hn, Ordinal.card_toZFSet, Ordinal.card_nat]
  · obtain ⟨-, -, hc⟩ := pair_mem_natPairGraph_iff.1 h
    obtain ⟨-, -, hc'⟩ := pair_mem_natPairGraph_iff.1 h'
    obtain ⟨m, rfl⟩ := mem_toZFSet_omega0_iff.1 hk
    obtain ⟨m', rfl⟩ := mem_toZFSet_omega0_iff.1 hk'
    rw [Ordinal.card_toZFSet, Ordinal.card_nat] at hc hc'
    rw [Nat.cast_injective (hc.symm.trans hc')]
  · obtain ⟨hp, -, hc⟩ := pair_mem_natPairGraph_iff.1 h
    obtain ⟨hp', -, hc'⟩ := pair_mem_natPairGraph_iff.1 h'
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.1 hp
    obtain ⟨x', hx', y', hy', rfl⟩ := mem_prod.1 hp'
    obtain ⟨c, rfl⟩ := mem_toZFSet_omega0_iff.1 hx
    obtain ⟨d, rfl⟩ := mem_toZFSet_omega0_iff.1 hy
    obtain ⟨c', rfl⟩ := mem_toZFSet_omega0_iff.1 hx'
    obtain ⟨d', rfl⟩ := mem_toZFSet_omega0_iff.1 hy'
    rcases lt_trichotomy (natPairKey c d) (natPairKey c' d') with hlt | heq | hlt
    · exact ((card_pairSeg_lt hlt).ne (hc.trans hc'.symm)).elim
    · obtain ⟨rfl, rfl⟩ := natPairKey_inj.1 heq
      rfl
    · exact ((card_pairSeg_lt hlt).ne (hc'.trans hc.symm)).elim

/-- The successor `insert n n` of a natural number is a natural number. -/
private theorem insert_mem_toZFSet_omega0 {n : ZFSet.{u}} (hn : n ∈ (ω : Ordinal.{u}).toZFSet) :
    insert n n ∈ (ω : Ordinal.{u}).toZFSet := by
  obtain ⟨k, rfl⟩ := mem_toZFSet_omega0_iff.1 hn
  rw [← Ordinal.toZFSet_add_one, ← Nat.cast_succ]
  exact Ordinal.toZFSet_mem_toZFSet_iff.2 (Ordinal.natCast_lt_omega0 _)

/-- The successor operation `n ↦ insert n n` is injective. -/
private theorem insert_self_injective {n m : ZFSet.{u}} (h : insert n n = insert m m) : n = m := by
  have hn : n ∈ insert m m := h ▸ mem_insert n n
  have hm : m ∈ insert n n := h ▸ mem_insert m m
  rcases mem_insert_iff.1 hn with hn | hn
  · exact hn
  rcases mem_insert_iff.1 hm with hm | hm
  · exact hm.symm
  exact (mem_asymm hn hm).elim

/-- Adding a new element `a` to a set `X` with an injection `g` into `ω`, an injection of
`insert a X` into `ω` sends `a` to `∅` and each `x ∈ X` to the successor of its value. -/
private theorem isInjFunc_insert_pair_empty {a X g g₁ : ZFSet.{u}} (haX : a ∉ X)
    (hXg : IsInjFunc X (ω : Ordinal.{u}).toZFSet g)
    (hg₁ : g₁ ⊆ prod X (ω : Ordinal.{u}).toZFSet)
    (hmem : ∀ x b, pair x b ∈ g₁ ↔ x ∈ X ∧ ∃ n, b = insert n n ∧ pair x n ∈ g) :
    IsInjFunc (insert a X) (ω : Ordinal.{u}).toZFSet (insert (pair a ∅) g₁) := by
  have hempty : (∅ : ZFSet.{u}) ∈ (ω : Ordinal.{u}).toZFSet :=
    Ordinal.toZFSet_zero ▸ Ordinal.toZFSet_mem_toZFSet_iff.2 Ordinal.omega0_pos
  refine isInjFunc_iff.2 ⟨isFunc_iff_forall_mem.2 ⟨fun w hw ↦ ?_, fun z hz ↦ ?_,
    fun z _ b _ b' _ hb hb' ↦ ?_⟩, fun z z' b hb hb' ↦ ?_⟩
  · rcases mem_insert_iff.1 hw with rfl | hw
    · exact pair_mem_prod.2 ⟨mem_insert a X, hempty⟩
    · obtain ⟨x, hx, n, hn, rfl⟩ := mem_prod.1 (hg₁ hw)
      exact pair_mem_prod.2 ⟨mem_insert_of_mem a hx, hn⟩
  · rcases mem_insert_iff.1 hz with rfl | hz
    · exact ⟨∅, hempty, mem_insert _ _⟩
    · obtain ⟨n, hn, hzn⟩ := hXg.isFunc.exists_mem hz
      exact ⟨_, insert_mem_toZFSet_omega0 hn,
        mem_insert_of_mem _ ((hmem _ _).2 ⟨hz, n, rfl, hzn⟩)⟩
  · rcases mem_insert_iff.1 hb with hb | hb <;> rcases mem_insert_iff.1 hb' with hb' | hb'
    · exact (pair_inj.1 hb).2.trans (pair_inj.1 hb').2.symm
    · exact (haX ((pair_inj.1 hb).1 ▸ ((hmem _ _).1 hb').1)).elim
    · exact (haX ((pair_inj.1 hb').1 ▸ ((hmem _ _).1 hb).1)).elim
    · obtain ⟨-, n, rfl, hzn⟩ := (hmem _ _).1 hb
      obtain ⟨-, n', rfl, hzn'⟩ := (hmem _ _).1 hb'
      rw [hXg.isFunc.eq_of_pair_mem hzn hzn']
  · rcases mem_insert_iff.1 hb with hb | hb <;> rcases mem_insert_iff.1 hb' with hb' | hb'
    · exact (pair_inj.1 hb).1.trans (pair_inj.1 hb').1.symm
    · obtain ⟨-, n, hn, -⟩ := (hmem _ _).1 hb'
      exact (notMem_empty n ((pair_inj.1 hb).2 ▸ hn ▸ mem_insert n n)).elim
    · obtain ⟨-, n, hn, -⟩ := (hmem _ _).1 hb
      exact (notMem_empty n ((pair_inj.1 hb').2 ▸ hn ▸ mem_insert n n)).elim
    · obtain ⟨-, n, hn, hzn⟩ := (hmem _ _).1 hb
      obtain ⟨-, n', hn', hzn'⟩ := (hmem _ _).1 hb'
      rw [insert_self_injective (hn.symm.trans hn')] at hzn
      exact hXg.eq_of_pair_mem hzn hzn'

/-! ### The pairs of natural numbers in a transitive model of ZF -/

section Model

variable {M : ZFSet.{u}} (hM : M.IsTransitive)
include hM

/-- In a transitive model `M` of ZF, the relation `≺` between entries of a tuple of elements of
`M` is definable over `M`. -/
private theorem IsTransitive.definable_pairLT [M ⊨ Theory.zf] {α : Type*} (i j : α) :
    (Set.univ : Set M).Definable Language.set {v : α → M | PairLT (v i : ZFSet.{u}) (v j)} := by
  have hdef : (Set.univ : Set M).Definable Language.set {v : α → M | ∃ a b c d m m' : M,
      (v i : ZFSet.{u}) = pair (a : ZFSet.{u}) b ∧ (v j : ZFSet.{u}) = pair (c : ZFSet.{u}) d ∧
      (m : ZFSet.{u}) = (a : ZFSet.{u}) ∪ b ∧ (m' : ZFSet.{u}) = (c : ZFSet.{u}) ∪ d ∧
      ((m : ZFSet.{u}) ∈ (m' : ZFSet.{u}) ∨ m = m' ∧
        ((a : ZFSet.{u}) ∈ (c : ZFSet.{u}) ∨ a = c ∧ (b : ZFSet.{u}) ∈ (d : ZFSet.{u})))} :=
    Set.Definable.ofPred_exists <| Set.Definable.ofPred_exists <| Set.Definable.ofPred_exists <|
      Set.Definable.ofPred_exists <| Set.Definable.ofPred_exists <| Set.Definable.ofPred_exists <|
      (hM.definable_eq_pair _ _ _ _).inter <| (hM.definable_eq_pair _ _ _ _).inter <|
      (hM.definable_eq_union _ _ _ _).inter <| (hM.definable_eq_union _ _ _ _).inter <|
      (definable_mem _ _ _).union <|
      ((Set.DefinableFun.proj Language.set).ofPred_eq (Set.DefinableFun.proj Language.set)).inter <|
      (definable_mem _ _ _).union <|
      ((Set.DefinableFun.proj Language.set).ofPred_eq (Set.DefinableFun.proj Language.set)).inter
        (definable_mem _ _ _)
  convert hdef using 1
  ext v
  simp only [Set.mem_ofPred_eq, PairLT, ← Subtype.coe_inj]
  constructor
  · rintro ⟨a, b, c, d, hab, hcd, h⟩
    have hp := hab ▸ (v i).prop
    have hq := hcd ▸ (v j).prop
    have haM := hM.mem_of_pair_mem_left hp
    have hbM := hM.mem_of_pair_mem_right hp
    have hcM := hM.mem_of_pair_mem_left hq
    have hdM := hM.mem_of_pair_mem_right hq
    exact ⟨⟨a, haM⟩, ⟨b, hbM⟩, ⟨c, hcM⟩, ⟨d, hdM⟩, ⟨_, hM.union_mem haM hbM⟩,
      ⟨_, hM.union_mem hcM hdM⟩, hab, hcd, rfl, rfl, h⟩
  · rintro ⟨a, b, c, d, m, m', hab, hcd, hm, hm', h⟩
    rw [hm, hm'] at h
    exact ⟨a, b, c, d, hab, hcd, h⟩

/-- A transitive model `M` of ZF contains the segment `pairSeg p` of each `p ∈ M`. -/
private theorem IsTransitive.pairSeg_mem [M ⊨ Theory.zf] {p : ZFSet.{u}} (hp : p ∈ M) :
    pairSeg p ∈ M :=
  hM.sep_mem_of_definable (Set.Definable.ofPred_const (L := Language.set)
    (p := fun (v : Fin 1 → M) (p : M) ↦ PairLT (v 0 : ZFSet.{u}) p) (hM.definable_pairLT _ _)
    (Set.mem_univ ⟨p, hp⟩))
    (hM.prod_mem hM.toZFSet_omega0_mem hM.toZFSet_omega0_mem)

/-- In a transitive model `M` of ZF, the graph of `p ↦ pairSeg p` is definable over `M`. -/
private theorem IsTransitive.definable_eq_pairSeg [M ⊨ Theory.zf] {α : Type*} (i j : α) :
    (Set.univ : Set M).Definable Language.set
      {v : α → M | (v j : ZFSet.{u}) = pairSeg (v i : ZFSet.{u})} := by
  have hωω := hM.prod_mem hM.toZFSet_omega0_mem hM.toZFSet_omega0_mem
  have hdef : (Set.univ : Set M).Definable Language.set {v : α → M | ∀ t : M,
      (t : ZFSet.{u}) ∈ (v j : ZFSet.{u}) ↔
        (t : ZFSet.{u}) ∈ prod (ω : Ordinal.{u}).toZFSet (ω : Ordinal.{u}).toZFSet ∧
          PairLT (t : ZFSet.{u}) (v i)} :=
    Set.Definable.ofPred_forall ((definable_mem _ _ _).ofPred_iff
      ((definable_mem_const hωω _).inter (hM.definable_pairLT _ _)))
  convert hdef using 1
  ext v
  simp only [Set.mem_ofPred_eq, pairSeg]
  rw [hM.coe_eq_iff_forall_mem (v j) fun t ht ↦ hM.mem_trans (sep_subset ht) hωω]
  simp only [mem_sep]

/-- A transitive model of ZF contains the enumeration of the pairs of natural numbers in the
order `≺`. -/
private theorem IsTransitive.natPairGraph_mem [M ⊨ Theory.zf] : natPairGraph.{u} ∈ M := by
  have hω := hM.toZFSet_omega0_mem
  have hωω := hM.prod_mem hω hω
  refine hM.sep_mem_of_definable ?_ (hM.prod_mem hωω hω)
  have hdef : (Set.univ : Set M).Definable Language.set {v : Fin 1 → M | ∃ p k s : M,
      (v 0 : ZFSet.{u}) = pair (p : ZFSet.{u}) k ∧
      (p : ZFSet.{u}) ∈ prod (ω : Ordinal.{u}).toZFSet (ω : Ordinal.{u}).toZFSet ∧
      (k : ZFSet.{u}) ∈ (ω : Ordinal.{u}).toZFSet ∧ (s : ZFSet.{u}) = pairSeg p ∧
      (∃ g : M, IsInjFunc (s : ZFSet.{u}) k g) ∧ ∃ g : M, IsInjFunc (k : ZFSet.{u}) s g} :=
    Set.Definable.ofPred_exists <| Set.Definable.ofPred_exists <| Set.Definable.ofPred_exists <|
      (hM.definable_eq_pair _ _ _ _).inter <| (definable_mem_const hωω _).inter <|
      (definable_mem_const hω _).inter <| (hM.definable_eq_pairSeg _ _).inter <|
      (Set.Definable.ofPred_exists (hM.definable_isInjFunc _ _ _ _)).inter
      (Set.Definable.ofPred_exists (hM.definable_isInjFunc _ _ _ _))
  convert hdef using 1
  ext v
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨p, hp, k, hk, he, hc⟩
    have hpM := hM.mem_trans hp hωω
    have hkM := hM.mem_trans hk hω
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.1 hp
    obtain ⟨c, rfl⟩ := mem_toZFSet_omega0_iff.1 hx
    obtain ⟨d, rfl⟩ := mem_toZFSet_omega0_iff.1 hy
    obtain ⟨n, rfl⟩ := mem_toZFSet_omega0_iff.1 hk
    have hsM := hM.pairSeg_mem hpM
    obtain ⟨g, hg⟩ := exists_isInjFunc_iff_card_le.2 hc.le
    obtain ⟨g', hg'⟩ := exists_isInjFunc_iff_card_le.2 hc.ge
    exact ⟨⟨_, hpM⟩, ⟨_, hkM⟩, ⟨_, hsM⟩, he, hp, hk, rfl,
      ⟨⟨g, hM.mem_of_isFunc_of_finite hsM hkM (finite_pairSeg c d) hg.isFunc⟩, hg⟩,
      ⟨g', hM.mem_of_isFunc_of_finite hkM hsM (finite_toZFSet_natCast n) hg'.isFunc⟩, hg'⟩
  · rintro ⟨p, k, s, he, hp, hk, hs, ⟨g, hg⟩, g', hg'⟩
    rw [hs] at hg hg'
    exact ⟨p, hp, k, hk, he, le_antisymm hg.card_le hg'.card_le⟩

/-- **The pairs of natural numbers are countable in a transitive model of ZF.** A transitive model
`M` of ZF contains the graph of an injection of `ω × ω` into `ω`. -/
theorem IsTransitive.exists_mem_isInjFunc_prod_omega0 [M ⊨ Theory.zf] :
    ∃ g ∈ M, IsInjFunc (prod (ω : Ordinal.{u}).toZFSet (ω : Ordinal.{u}).toZFSet)
      (ω : Ordinal.{u}).toZFSet g :=
  ⟨natPairGraph, hM.natPairGraph_mem, isInjFunc_natPairGraph⟩

/-! ### Countable unions in a transitive model of ZFC -/

/-- In a transitive model `M` of ZF, injecting an entry of a tuple of elements of `M` into `ω`
by another entry is definable over `M`. -/
private theorem IsTransitive.definable_isInjFunc_omega0 [M ⊨ Theory.zf] {α : Type*} (i j : α) :
    (Set.univ : Set M).Definable Language.set
      {v : α → M | IsInjFunc (v i : ZFSet.{u}) (ω : Ordinal.{u}).toZFSet (v j)} :=
  Set.Definable.ofPred_const (L := Language.set) (p := fun (v : α → M) (o : M) ↦
    IsInjFunc (v i : ZFSet.{u}) o (v j)) (hM.definable_isInjFunc _ _ _ _)
    (Set.mem_univ ⟨_, hM.toZFSet_omega0_mem⟩)

/-- In a transitive model `M` of ZFC, for a function `f ∈ M` on `I` whose values are countable
in `M`, the model `M` contains a function choosing an injection into `ω` of each value. -/
private theorem IsTransitive.exists_mem_isFunc_forall_isInjFunc [M ⊨ Theory.zf]
    (hC : M ⊨ set.choice) {I Y f : ZFSet.{u}} (hf : f ∈ M) (hfI : IsFunc I Y f)
    (hval : ∀ i y, pair i y ∈ f → ∃ h ∈ M, IsInjFunc y (ω : Ordinal.{u}).toZFSet h) :
    ∃ c ∈ M, ∃ W, IsFunc I W c ∧
      ∀ i h, pair i h ∈ c → ∃ y, pair i y ∈ f ∧ IsInjFunc y (ω : Ordinal.{u}).toZFSet h := by
  have hω := hM.toZFSet_omega0_mem
  have hIM := hM.mem_of_isFunc hf hfI
  -- The injections are among the subsets in `M` of `(⋃₀ ⋃₀ ⋃₀ f) × ω`.
  have hWM := hM.inter_powerset_mem
    (hM.prod_mem (hM.sUnion_mem (hM.sUnion_mem (hM.sUnion_mem hf))) hω)
  have hRM : ((prod I (M ∩ powerset (prod (⋃₀ ⋃₀ ⋃₀ f) (ω : Ordinal.{u}).toZFSet))).sep
      fun w ↦ ∃ i h : M, w = pair (i : ZFSet.{u}) h ∧
        ∃ y : M, pair (i : ZFSet.{u}) y ∈ f ∧ IsInjFunc (y : ZFSet.{u}) (ω : Ordinal).toZFSet h) ∈
      M :=
    hM.sep_mem_of_definable (Set.Definable.ofPred_exists <| Set.Definable.ofPred_exists <|
      (hM.definable_eq_pair _ _ _ _).inter <| Set.Definable.ofPred_exists <|
        (hM.definable_pair_mem_const hf _ _).inter (hM.definable_isInjFunc_omega0 _ _))
      (hM.prod_mem hIM hWM)
  obtain ⟨c, hcM, hc, hcR⟩ := hM.exists_mem_isFunc_subset hC hIM hWM hRM fun i hi ↦ by
    obtain ⟨y, -, hiy⟩ := hfI.exists_mem hi
    obtain ⟨h, hhM, hh⟩ := hval i y hiy
    refine ⟨h, mem_inter.2 ⟨hhM, mem_powerset.2 fun z hz ↦ ?_⟩, mem_sep.2 ⟨pair_mem_prod.2
      ⟨hi, mem_inter.2 ⟨hhM, mem_powerset.2 fun z hz ↦ ?_⟩⟩, ⟨i, hM.mem_trans hi hIM⟩, ⟨h, hhM⟩,
        rfl, ⟨y, hM.mem_of_pair_mem_right (hM.mem_trans hiy hf)⟩, hiy, hh⟩⟩ <;>
    · obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod.1 (hh.isFunc.1 hz)
      exact pair_mem_prod.2 ⟨mem_sUnion_of_mem ha (mem_sUnion_sUnion_of_pair_mem_right hiy), hb⟩
  refine ⟨c, hcM, _, hc, fun i h hih ↦ ?_⟩
  obtain ⟨-, i', h', he, y, hy, hyh⟩ := mem_sep.1 (hcR hih)
  obtain ⟨rfl, rfl⟩ := pair_inj.1 he
  exact ⟨y, hy, hyh⟩

/-- In a transitive model `M` of ZFC, for a function `f ∈ M` on `I` and an element `X` of `M`
included in the union of its values, the model `M` contains a function choosing for each element
of `X` an index of a value containing it. -/
private theorem IsTransitive.exists_mem_isFunc_forall_mem [M ⊨ Theory.zf] (hC : M ⊨ set.choice)
    {I Y f X : ZFSet.{u}} (hf : f ∈ M) (hfI : IsFunc I Y f) (hX : X ∈ M)
    (hXf : ∀ x ∈ X, ∃ i y, pair i y ∈ f ∧ x ∈ y) :
    ∃ d ∈ M, IsFunc X I d ∧ ∀ x i, pair x i ∈ d → ∃ y, pair i y ∈ f ∧ x ∈ y := by
  have hIM := hM.mem_of_isFunc hf hfI
  have hRM : ((prod X I).sep fun w ↦ ∃ x i : M, w = pair (x : ZFSet.{u}) i ∧
      ∃ y : M, pair (i : ZFSet.{u}) y ∈ f ∧ (x : ZFSet.{u}) ∈ (y : ZFSet.{u})) ∈ M :=
    hM.sep_mem_of_definable (Set.Definable.ofPred_exists <| Set.Definable.ofPred_exists <|
      (hM.definable_eq_pair _ _ _ _).inter <| Set.Definable.ofPred_exists <|
        (hM.definable_pair_mem_const hf _ _).inter (definable_mem _ _ _))
      (hM.prod_mem hX hIM)
  obtain ⟨d, hdM, hd, hdR⟩ := hM.exists_mem_isFunc_subset hC hX hIM hRM fun x hx ↦ by
    obtain ⟨i, y, hiy, hxy⟩ := hXf x hx
    have hi : i ∈ I := (pair_mem_prod.1 (hfI.1 hiy)).1
    exact ⟨i, hi, mem_sep.2 ⟨pair_mem_prod.2 ⟨hx, hi⟩, ⟨x, hM.mem_trans hx hX⟩,
      ⟨i, hM.mem_trans hi hIM⟩, rfl, ⟨y, hM.mem_of_pair_mem_right (hM.mem_trans hiy hf)⟩, hiy,
      hxy⟩⟩
  refine ⟨d, hdM, hd, fun x i hxi ↦ ?_⟩
  obtain ⟨-, x', i', he, y, hy, hxy⟩ := mem_sep.1 (hdR hxi)
  obtain ⟨rfl, rfl⟩ := pair_inj.1 he
  exact ⟨y, hy, hxy⟩

/-- The injection of a union into `ω × ω` built from a choice `d` of an index for each element, an
injection `ι` of the indices into `ω`, and a choice `c` of an injection into `ω` of each value:
it sends `x` to `⟨ι i, h x⟩`, where `i = d x` and `h = c i`. -/
private theorem IsTransitive.isInjFunc_sep_exists {I Y W X f c d ι : ZFSet.{u}}
    (hX : X ∈ M) (hfI : IsFunc I Y f) (hcM : c ∈ M) (hc : IsFunc I W c)
    (hcf : ∀ i h, pair i h ∈ c → ∃ y, pair i y ∈ f ∧ IsInjFunc y (ω : Ordinal.{u}).toZFSet h)
    (hdM : d ∈ M) (hd : IsFunc X I d) (hdf : ∀ x i, pair x i ∈ d → ∃ y, pair i y ∈ f ∧ x ∈ y)
    (hιM : ι ∈ M) (hι : IsInjFunc I (ω : Ordinal.{u}).toZFSet ι) :
    IsInjFunc X (prod (ω : Ordinal.{u}).toZFSet (ω : Ordinal.{u}).toZFSet)
      ((prod X (prod (ω : Ordinal.{u}).toZFSet (ω : Ordinal.{u}).toZFSet)).sep fun w ↦
        ∃ x i h n m : M, w = pair (x : ZFSet.{u}) (pair n m) ∧ pair (x : ZFSet.{u}) i ∈ d ∧
          pair (i : ZFSet.{u}) h ∈ c ∧ pair (x : ZFSet.{u}) m ∈ (h : ZFSet.{u}) ∧
          pair (i : ZFSet.{u}) n ∈ ι) := by
  -- The value `c i` is an injection of the value of `f` at `i` into `ω`.
  have hinj {i h} (hih : pair i h ∈ c) {x} (hx : ∃ y, pair i y ∈ f ∧ x ∈ y) :
      ∃ m ∈ (ω : Ordinal.{u}).toZFSet, pair x m ∈ h := by
    obtain ⟨y, hiy, hxy⟩ := hx
    obtain ⟨y', hiy', hh⟩ := hcf i h hih
    exact hh.isFunc.exists_mem (hfI.eq_of_pair_mem hiy hiy' ▸ hxy)
  refine isInjFunc_iff.2 ⟨isFunc_iff_forall_mem.2 ⟨sep_subset, fun x hx ↦ ?_,
    fun x _ q _ q' _ hq hq' ↦ ?_⟩, fun x x' q hq hq' ↦ ?_⟩
  · obtain ⟨i, hi, hxi⟩ := hd.exists_mem hx
    obtain ⟨h, -, hih⟩ := hc.exists_mem hi
    obtain ⟨m, hm, hxm⟩ := hinj hih (hdf x i hxi)
    obtain ⟨n, hn, hin⟩ := hι.isFunc.exists_mem hi
    have hhM := hM.mem_of_pair_mem_right (hM.mem_trans hih hcM)
    exact ⟨_, pair_mem_prod.2 ⟨hn, hm⟩, mem_sep.2 ⟨pair_mem_prod.2 ⟨hx, pair_mem_prod.2 ⟨hn, hm⟩⟩,
      ⟨x, hM.mem_trans hx hX⟩, ⟨i, hM.mem_of_pair_mem_right (hM.mem_trans hxi hdM)⟩, ⟨h, hhM⟩,
      ⟨n, hM.mem_of_pair_mem_right (hM.mem_trans hin hιM)⟩,
      ⟨m, hM.mem_of_pair_mem_right (hM.mem_trans hxm hhM)⟩, rfl, hxi, hih, hxm, hin⟩⟩
  · obtain ⟨-, x₁, i, h, n, m, he, hxi, hih, hxm, hin⟩ := mem_sep.1 hq
    obtain ⟨-, x₂, i', h', n', m', he', hxi', hih', hxm', hin'⟩ := mem_sep.1 hq'
    obtain ⟨rfl, rfl⟩ := pair_inj.1 he
    obtain ⟨hx, rfl⟩ := pair_inj.1 he'
    rw [Subtype.coe_inj.1 hx] at hxi hxm
    obtain rfl := Subtype.coe_inj.1 (hd.eq_of_pair_mem hxi hxi')
    obtain rfl := Subtype.coe_inj.1 (hc.eq_of_pair_mem hih hih')
    obtain ⟨y, -, hh⟩ := hcf _ _ hih
    rw [hh.isFunc.eq_of_pair_mem hxm hxm', hι.isFunc.eq_of_pair_mem hin hin']
  · obtain ⟨-, x₁, i, h, n, m, he, -, hih, hxm, hin⟩ := mem_sep.1 hq
    obtain ⟨-, x₂, i', h', n', m', he', -, hih', hxm', hin'⟩ := mem_sep.1 hq'
    obtain ⟨rfl, rfl⟩ := pair_inj.1 he
    obtain ⟨rfl, hnm⟩ := pair_inj.1 he'
    obtain ⟨hn, hm⟩ := pair_inj.1 hnm
    rw [hn] at hin
    rw [hm] at hxm
    obtain rfl := Subtype.coe_inj.1 (hι.eq_of_pair_mem hin hin')
    obtain rfl := Subtype.coe_inj.1 (hc.eq_of_pair_mem hih hih')
    obtain ⟨y, -, hh⟩ := hcf _ _ hih
    exact hh.eq_of_pair_mem hxm hxm'

/-- **A countable union of countable sets is countable in a transitive model of ZFC.** Let `M` be
a transitive model of ZF satisfying the Axiom of Choice and `f ∈ M` a function on a set `I`, such
that `I` and each value of `f` are countable in `M`: they inject into `ω` by injections lying in
`M`. Then every element `X` of `M` included in the union of the values of `f` is countable in
`M`. -/
theorem IsTransitive.exists_mem_isInjFunc_omega0_of_forall_mem [M ⊨ Theory.zf]
    (hC : M ⊨ set.choice) {I Y f X : ZFSet.{u}}
    (hI : ∃ ι ∈ M, IsInjFunc I (ω : Ordinal.{u}).toZFSet ι) (hf : f ∈ M) (hfI : IsFunc I Y f)
    (hval : ∀ i y, pair i y ∈ f → ∃ h ∈ M, IsInjFunc y (ω : Ordinal.{u}).toZFSet h) (hX : X ∈ M)
    (hXf : ∀ x ∈ X, ∃ i y, pair i y ∈ f ∧ x ∈ y) :
    ∃ g ∈ M, IsInjFunc X (ω : Ordinal.{u}).toZFSet g := by
  obtain ⟨ι, hιM, hι⟩ := hI
  obtain ⟨c, hcM, W, hc, hcf⟩ := hM.exists_mem_isFunc_forall_isInjFunc hC hf hfI hval
  obtain ⟨d, hdM, hd, hdf⟩ := hM.exists_mem_isFunc_forall_mem hC hf hfI hX hXf
  obtain ⟨P, hPM, hP⟩ := hM.exists_mem_isInjFunc_prod_omega0
  have hω := hM.toZFSet_omega0_mem
  -- `M` contains the injection `x ↦ ⟨ι (d x), c (d x) x⟩` of `X` into `ω × ω`.
  have hHM : ((prod X (prod (ω : Ordinal.{u}).toZFSet (ω : Ordinal.{u}).toZFSet)).sep fun w ↦
      ∃ x i h n m : M, w = pair (x : ZFSet.{u}) (pair n m) ∧ pair (x : ZFSet.{u}) i ∈ d ∧
        pair (i : ZFSet.{u}) h ∈ c ∧ pair (x : ZFSet.{u}) m ∈ (h : ZFSet.{u}) ∧
        pair (i : ZFSet.{u}) n ∈ ι) ∈ M :=
    hM.sep_mem_of_definable (Set.Definable.ofPred_exists <| Set.Definable.ofPred_exists <|
      Set.Definable.ofPred_exists <| Set.Definable.ofPred_exists <| Set.Definable.ofPred_exists <|
      (hM.definable_eq_pair_pair _ _ _ _ _).inter <| (hM.definable_pair_mem_const hdM _ _).inter <|
      (hM.definable_pair_mem_const hcM _ _).inter <| (hM.definable_pair_mem _ _ _ _).inter <|
      hM.definable_pair_mem_const hιM _ _) (hM.prod_mem hX (hM.prod_mem hω hω))
  exact hM.exists_mem_isInjFunc_of_isInjFunc hHM hPM
    (hM.isInjFunc_sep_exists hX hfI hcM hc hcf hdM hd hdf hιM hι) hP

/-- **Adding an element to a countable set in a transitive model of ZF.** If a set `X` is
countable in a transitive model `M` of ZF, as witnessed by an injection `g ∈ M` of `X` into `ω`,
then so is `insert a X` for each `a ∈ M`. -/
theorem IsTransitive.exists_mem_isInjFunc_omega0_insert [M ⊨ Theory.zf] {a X g : ZFSet.{u}}
    (ha : a ∈ M) (hg : g ∈ M) (hXg : IsInjFunc X (ω : Ordinal.{u}).toZFSet g) :
    ∃ g' ∈ M, IsInjFunc (insert a X) (ω : Ordinal.{u}).toZFSet g' := by
  by_cases haX : a ∈ X
  · have hins : insert a X = X :=
      ext fun z ↦ ⟨fun hz ↦ (mem_insert_iff.1 hz).elim (· ▸ haX) id, mem_insert_of_mem a⟩
    rw [hins]
    exact ⟨g, hg, hXg⟩
  have hω := hM.toZFSet_omega0_mem
  have hXM := hM.mem_of_isFunc hg hXg.isFunc
  -- The elements of `X` are sent to the successors of their values under `g`.
  have hg₁M : ((prod X (ω : Ordinal.{u}).toZFSet).sep fun w ↦ ∃ x n s : M,
      w = pair (x : ZFSet.{u}) s ∧ (s : ZFSet.{u}) = insert (n : ZFSet.{u}) (n : ZFSet.{u}) ∧
        pair (x : ZFSet.{u}) n ∈ g) ∈ M :=
    hM.sep_mem_of_definable (Set.Definable.ofPred_exists <| Set.Definable.ofPred_exists <|
      Set.Definable.ofPred_exists <| (hM.definable_eq_pair _ _ _ _).inter <|
        (hM.definable_eq_insert _ _ _ _).inter (hM.definable_pair_mem_const hg _ _))
      (hM.prod_mem hXM hω)
  refine ⟨_, hM.insert_mem (hM.pair_mem ha hM.empty_mem) hg₁M,
    isInjFunc_insert_pair_empty haX hXg sep_subset fun x b ↦ ⟨fun h ↦ ?_, ?_⟩⟩
  · obtain ⟨hxb, x', n, s, he, hs, hxn⟩ := mem_sep.1 h
    obtain ⟨rfl, rfl⟩ := pair_inj.1 he
    exact ⟨(pair_mem_prod.1 hxb).1, n, hs, hxn⟩
  · rintro ⟨hx, n, rfl, hxn⟩
    have hn := (pair_mem_prod.1 (hXg.isFunc.1 hxn)).2
    have hnM := hM.mem_trans hn hω
    exact mem_sep.2 ⟨pair_mem_prod.2 ⟨hx, insert_mem_toZFSet_omega0 hn⟩,
      ⟨x, hM.mem_trans hx hXM⟩, ⟨n, hnM⟩, ⟨_, hM.insert_mem hnM hnM⟩, rfl, rfl, hxn⟩

/-! ### The first uncountable ordinal of a transitive model of ZFC -/

/-- **Cantor's theorem in a transitive model of ZF.** A transitive model `M` of ZF contains no
injection into a set `x` of the set of the subsets of `x` that lie in `M`. -/
theorem IsTransitive.not_isInjFunc_inter_powerset [M ⊨ Theory.zf] {x g : ZFSet.{u}}
    (hg : g ∈ M) : ¬IsInjFunc (M ∩ powerset x) x g := by
  intro hgx
  have hPM := hM.mem_of_isFunc hg hgx.isFunc
  -- The diagonal set of the `n` not belonging to the subset of `x` sent to `n`.
  have hDM : ((⋃₀ (M ∩ powerset x)).sep fun n ↦
      ∃ y : M, pair (y : ZFSet.{u}) n ∈ g ∧ n ∉ (y : ZFSet.{u})) ∈ M :=
    hM.sep_mem_of_definable (Set.Definable.ofPred_exists <|
      (hM.definable_pair_mem_const hg _ _).inter (definable_mem _ _ _).compl) (hM.sUnion_mem hPM)
  set D := (⋃₀ (M ∩ powerset x)).sep fun n ↦
    ∃ y : M, pair (y : ZFSet.{u}) n ∈ g ∧ n ∉ (y : ZFSet.{u})
  have hD : D ∈ M ∩ powerset x := mem_inter.2 ⟨hDM, mem_powerset.2 fun n hn ↦ by
    obtain ⟨y, hy, hny⟩ := mem_sUnion.1 (mem_sep.1 hn).1
    exact mem_powerset.1 (mem_inter.1 hy).2 hny⟩
  obtain ⟨n, hnx, hDn⟩ := hgx.isFunc.exists_mem hD
  have hnM := hM.mem_of_pair_mem_right (hM.mem_trans hDn hg)
  by_cases hnD : n ∈ D
  · obtain ⟨-, y, hy, hny⟩ := mem_sep.1 hnD
    exact hny (hgx.eq_of_pair_mem hy hDn ▸ hnD)
  · refine hnD (mem_sep.2 ⟨mem_sUnion_of_mem (mem_singleton.2 rfl) (mem_inter.2
      ⟨hM.singleton_mem hnM, mem_powerset.2 fun z hz ↦ mem_singleton.1 hz ▸ hnx⟩),
        ⟨D, hDM⟩, hDn, hnD⟩)

/-- **The first uncountable ordinal of a transitive model of ZFC.** A transitive model `M` of ZF
satisfying the Axiom of Choice contains an ordinal `κ`, its `ℵ₁`, that is uncountable in `M`
while each smaller ordinal is countable in `M`: `M` contains no injection of `κ` into `ω`, and
an injection into `ω` of each element of `κ`. -/
theorem IsTransitive.exists_mem_isOrdinal_forall_not_isInjFunc_omega0 [M ⊨ Theory.zf]
    (hC : M ⊨ set.choice) : ∃ κ ∈ M, κ.IsOrdinal ∧
      (∀ g ∈ M, ¬IsInjFunc κ (ω : Ordinal.{u}).toZFSet g) ∧
      ∀ α ∈ κ, ∃ g ∈ M, IsInjFunc α (ω : Ordinal.{u}).toZFSet g := by
  obtain ⟨o, ho, f, hfM, hf⟩ :=
    hM.exists_mem_isInjFunc_toZFSet hC (hM.inter_powerset_mem hM.toZFSet_omega0_mem)
  -- The ordinal `o` is uncountable in `M`, by Cantor's theorem in `M`; take the least such.
  have hunc : ∀ g ∈ M, ¬IsInjFunc o.toZFSet (ω : Ordinal.{u}).toZFSet g := fun g hgM hg ↦
    let ⟨k, hkM, hk⟩ := hM.exists_mem_isInjFunc_of_isInjFunc hfM hgM hf hg
    hM.not_isInjFunc_inter_powerset hkM hk
  obtain ⟨o', ho', hmin⟩ := wellFounded_lt.has_min
    {a : Ordinal.{u} | ∀ g ∈ M, ¬IsInjFunc a.toZFSet (ω : Ordinal.{u}).toZFSet g} ⟨o, hunc⟩
  refine ⟨o'.toZFSet, (hM.toZFSet_mem_iff o').2 ((not_lt.1 fun h ↦ hmin o hunc h).trans_lt ho),
    isOrdinal_toZFSet o', ho', fun α hα ↦ ?_⟩
  obtain ⟨a, ha, rfl⟩ := Ordinal.mem_toZFSet_iff.1 hα
  by_contra h
  exact hmin a (fun g hgM hg ↦ h ⟨g, hgM, hg⟩) ha

/-- **The `ℵ₁` of a transitive model of ZFC has uncountable cofinality there.** Let `M` be a
transitive model of ZF satisfying the Axiom of Choice and `κ` an ordinal that is uncountable in
`M` while each of its elements is countable in `M`. Then every function in `M` from a set `A`
countable in `M` to `κ` is bounded below `κ`: some `γ ∈ κ` contains all its values. -/
theorem IsTransitive.exists_mem_forall_pair_mem_mem [M ⊨ Theory.zf] (hC : M ⊨ set.choice)
    {κ A g : ZFSet.{u}} (hκ : κ.IsOrdinal)
    (hunc : ∀ h ∈ M, ¬IsInjFunc κ (ω : Ordinal.{u}).toZFSet h)
    (hcount : ∀ α ∈ κ, ∃ h ∈ M, IsInjFunc α (ω : Ordinal.{u}).toZFSet h)
    (hA : ∃ h ∈ M, IsInjFunc A (ω : Ordinal.{u}).toZFSet h) (hg : g ∈ M) (hgA : IsFunc A κ g) :
    ∃ γ ∈ κ, ∀ ξ η, pair ξ η ∈ g → η ∈ γ := by
  -- The set `V` of the values of `g`, and their supremum `⋃₀ V`.
  have hVM : ((⋃₀ ⋃₀ g).sep fun η ↦ ∃ ξ : M, pair (ξ : ZFSet.{u}) η ∈ g) ∈ M :=
    hM.sep_mem_of_definable (Set.Definable.ofPred_exists (hM.definable_pair_mem_const hg _ _))
      (hM.sUnion_mem (hM.sUnion_mem hg))
  set V := (⋃₀ ⋃₀ g).sep fun η ↦ ∃ ξ : M, pair (ξ : ZFSet.{u}) η ∈ g
  have hmemV {ξ η : ZFSet.{u}} (h : pair ξ η ∈ g) : η ∈ V :=
    mem_sep.2 ⟨mem_sUnion_sUnion_of_pair_mem_right h,
      ⟨ξ, hM.mem_of_pair_mem_left (hM.mem_trans h hg)⟩, h⟩
  have hVκ {η : ZFSet.{u}} (hη : η ∈ V) : η ∈ κ := by
    obtain ⟨-, ξ, hξ⟩ := mem_sep.1 hη
    exact (pair_mem_prod.1 (hgA.1 hξ)).2
  have hSκ : ⋃₀ V ⊆ κ := fun z hz ↦ by
    obtain ⟨η, hη, hzη⟩ := mem_sUnion.1 hz
    exact hκ.mem_trans hzη (hVκ hη)
  have hS : (⋃₀ V).IsOrdinal := isOrdinal_iff_forall_mem_isOrdinal.2
    ⟨IsTransitive.sUnion' fun η hη ↦ (hκ.mem (hVκ hη)).isTransitive, fun z hz ↦ hκ.mem (hSκ hz)⟩
  rcases (hS.subset_iff_eq_or_mem hκ).1 hSκ with hSeq | hSκ'
  · -- If the values were unbounded, `κ = ⋃₀ V` would be a countable union of countable sets.
    obtain ⟨h, hhM, hh⟩ := hM.exists_mem_isInjFunc_omega0_of_forall_mem hC hA hg hgA
      (fun _ η hξη ↦ hcount η (hVκ (hmemV hξη))) (hM.sUnion_mem hVM) fun z hz ↦ by
        obtain ⟨η, hη, hzη⟩ := mem_sUnion.1 hz
        obtain ⟨-, ξ, hξ⟩ := mem_sep.1 hη
        exact ⟨ξ, η, hξ, hzη⟩
    exact (hunc h hhM (hSeq ▸ hh)).elim
  -- Otherwise the successor of `⋃₀ V` is a bound, unless it is `κ`, which is uncountable.
  have hTκ : insert (⋃₀ V) (⋃₀ V) ⊆ κ := fun z hz ↦
    (mem_insert_iff.1 hz).elim (· ▸ hSκ') fun h ↦ hSκ h
  rcases ((isOrdinal_succ hS).subset_iff_eq_or_mem hκ).1 hTκ with hTeq | hTκ'
  · obtain ⟨h, hhM, hh⟩ := hcount _ hSκ'
    obtain ⟨h', hh'M, hh'⟩ := hM.exists_mem_isInjFunc_omega0_insert (hM.sUnion_mem hVM) hhM hh
    exact (hunc h' hh'M (hTeq ▸ hh')).elim
  refine ⟨_, hTκ', fun ξ η hξη ↦ ?_⟩
  rcases ((hκ.mem (hVκ (hmemV hξη))).subset_iff_eq_or_mem hS).1
    fun z hz ↦ mem_sUnion_of_mem hz (hmemV hξη) with rfl | h
  · exact mem_insert _ _
  · exact mem_insert_of_mem _ h

end Model

end ZFSet
