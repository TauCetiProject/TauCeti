/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Order.Hom.Basic
public import Mathlib.Order.Interval.Finset.Basic
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Order.Sum.Order
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.Combinatorics.Enumerative.Descent
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.SuccPred.Nat
import TauCeti.Data.Fintype.Sort
import TauCeti.Order.Preorder.Finite

/-!
# P-partitions

Let `P` be a partially ordered set with a labelling `γ : P → L` in a linear order. A
*`(P, γ)`-partition* with values in a preorder `σ` is a function `f : P → σ` with `f s ≤ f t`
whenever `s < t` in `P`, and `f s < f t` whenever moreover `γ t < γ s`
(`TauCeti.IsPPartition`). Stanley's labelled posets have an injective labelling `γ : P → ℕ`;
the definition only compares labels, so here `γ` takes values in any linear order.

For a finite `P`, a *linear extension* is a bijection `w : Fin (Fintype.card P) ≃ P` such that
`w i < w j` in `P` only if `i < j`, that is, such that `w.symm` is strictly monotone. Composing
with `w` turns a function `f : P → σ` into a word `f ∘ w`, and `f` is a partition of the chain
`w 0 < w 1 < ⋯` labelled by `γ` exactly when `f ∘ w` is a `(Fin n, γ ∘ w)`-partition.

The **fundamental theorem of P-partitions** (`TauCeti.existsUnique_isPPartition_comp`) says that,
for an injective labelling and values in a linear order, every `(P, γ)`-partition `f` is a
partition of the chain of exactly one linear extension `w`: the one listing `P` in increasing
order of the pairs `(f s, γ s)`, compared lexicographically. Conversely every partition of the
chain of a linear extension is a `(P, γ)`-partition. So the `(P, γ)`-partitions are the disjoint
union, over the linear extensions `w`, of the partitions of the chain of `w`
(`TauCeti.setOf_isPPartition_eq_iUnion` and `TauCeti.pairwise_disjoint_setOf_isPPartition_comp`).
This is the combinatorial core of the expansion of the P-partition enumerator in fundamental
quasisymmetric functions.

Further facts:

* the `(P, γ)`-partitions depend on `γ` only through the comparable pairs `s < t` it labels
  decreasingly (`TauCeti.isPPartition_congr_label_of_lt`). For a *natural* labelling (strictly
  monotone, or just monotone) there are no such pairs and the `(P, γ)`-partitions are the monotone
  maps (`TauCeti.isPPartition_iff_monotone`); for a *dual natural* labelling (strictly antitone)
  every pair is one, and they are the strictly monotone maps
  (`TauCeti.isPPartition_iff_strictMono`);
* on a locally finite poset, the strictness conditions need only be imposed on covering pairs
  `s ⋖ t`, so the `(P, γ)`-partitions depend on `γ` only through the covering pairs it labels
  decreasingly (`TauCeti.isPPartition_iff_covBy`, `TauCeti.isPPartition_congr_label`). On a finite
  poset this is exact: two labellings have the same partitions `f : P → ℕ` if and only if they
  label the same covering pairs decreasingly (`TauCeti.isPPartition_congr_label_iff`); for a
  chain `Fin (n + 1)` these are the adjacent pairs (`TauCeti.isPPartition_fin_iff`), so the
  partitions of the chain `Fin n` labelled by a word `u` are the monotone maps that increase
  strictly from `i` to `i + 1` at each descent `i` of `u`, a position with `u (i + 1) < u i`
  (`TauCeti.descentSet`, `TauCeti.isPPartition_fin_iff_monotone_descentSet`);
* on a disjoint union of posets, with no relations between the two parts, a function is a
  partition exactly when its two restrictions are (`TauCeti.isPPartition_sumElim_iff`).

## Main definitions

* `TauCeti.IsPPartition γ f`: `f` is a `(P, γ)`-partition.

## Main results

* `TauCeti.isPPartition_iff_monotone_toLex`: `f` is a `(P, γ)`-partition exactly when
  `s ↦ (f s, γ s)` is monotone for the lexicographic order; for an injective labelling, strictly
  monotone (`TauCeti.isPPartition_iff_strictMono_toLex`).
* `TauCeti.existsUnique_isPPartition_comp`: the fundamental theorem of P-partitions.
* `TauCeti.existsUnique_monotone_comp`: a finite poset with an injective monotone labelling has
  exactly one linear extension along which the labels increase.
* `TauCeti.setOf_isPPartition_eq_iUnion`, `TauCeti.pairwise_disjoint_setOf_isPPartition_comp`:
  the decomposition of the set of `(P, γ)`-partitions over the linear extensions, and
  `TauCeti.sum_filter_isPPartition_eq_sum_comp`, the resulting splitting of finite sums.
* `TauCeti.isPPartition_const_iff`: the constant P-partitions, which exist when `γ` is monotone.
* `TauCeti.isPPartition_orderDual_iff`: the P-partitions of the dual poset.
* `TauCeti.isPPartition_toDual_comp_iff_strictMono`: the P-partitions for a natural labelling and
  the reversed order of the labels.
* `TauCeti.isPPartition_iff_monotone`, `TauCeti.isPPartition_iff_strictMono`: the P-partitions for
  natural and for dual natural labellings.
* `Monotone.natCard_isPPartition`: for a monotone labelling, the `(P, γ)`-partitions are as many as
  the monotone maps.
* `TauCeti.isPPartition_iff_covBy`, `TauCeti.isPPartition_congr_label`: only covering pairs
  matter; `TauCeti.isPPartition_congr_label_iff`: on a finite poset, two labellings have the same
  P-partitions exactly when they label the same covering pairs decreasingly.
* `TauCeti.isPPartition_fin_iff`: the P-partitions of a labelled chain `Fin (n + 1)`.
* `TauCeti.isPPartition_fin_iff_monotone_descentSet`: the P-partitions of the chain `Fin n`
  labelled by a word, through the descent set of the word.

## References

* R. P. Stanley, *Ordered structures and partitions*, Memoirs of the AMS 119 (1972).
* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, §3.15, and Volume 2, §7.19.
* I. M. Gessel, *Multipartite P-partitions and inner products of skew Schur functions*,
  Contemporary Mathematics 34 (1984), Theorem 1.
* I. M. Gessel, *A historical survey of P-partitions*, in *The Mathematical Legacy of Richard P.
  Stanley*, American Mathematical Society, 2016, p. 12 (equivalent labellings); arXiv:1506.03508.
* D. Grinberg and V. Reiner, *Hopf algebras in combinatorics*, §5.2.
-/

public section

namespace TauCeti

open Function

variable {P L σ : Type*} [PartialOrder P]

/-- A **`(P, γ)`-partition** for a labelling `γ : P → L` is a function `f : P → σ` with
`f s ≤ f t` whenever `s < t`, and `f s < f t` whenever moreover `γ t < γ s`. -/
structure IsPPartition [LT L] [Preorder σ] (γ : P → L) (f : P → σ) : Prop where
  /-- A P-partition is monotone. -/
  monotone : Monotone f
  /-- A P-partition increases strictly along each pair `s < t` that `γ` labels decreasingly. -/
  lt : ∀ ⦃s t⦄, s < t → γ t < γ s → f s < f t

section Basic

variable [LT L] [Preorder σ] {γ : P → L} {f : P → σ}

/-- **Pulling back P-partitions along a strictly monotone map**: if `f` is a
`(P, γ)`-partition and `g : Q → P` is strictly monotone, then `f ∘ g` is a
`(Q, γ ∘ g)`-partition. -/
theorem IsPPartition.comp {Q : Type*} [PartialOrder Q] {g : Q → P} (h : IsPPartition γ f)
    (hg : StrictMono g) : IsPPartition (γ ∘ g) (f ∘ g) :=
  ⟨h.monotone.comp hg.monotone, fun _ _ hst hγ => h.lt (hg hst) hγ⟩

/-- **Partitions of a chain give P-partitions**: if `w : Q ≃ P` is a bijection with `w.symm`
strictly monotone (for `Q = Fin n`, a linear extension of `P`) and `f ∘ w` is a
`(Q, γ ∘ w)`-partition, then `f` is a `(P, γ)`-partition. -/
theorem IsPPartition.of_comp {Q : Type*} [PartialOrder Q] {w : Q ≃ P} (hw : StrictMono w.symm)
    (h : IsPPartition (γ ∘ w) (f ∘ w)) : IsPPartition γ f := by
  simpa only [comp_assoc, Equiv.self_comp_symm, comp_id] using h.comp hw

/-- **Changing the alphabet along an order embedding**: for an order embedding `e : τ ↪o σ`,
`e ∘ g` is a `(P, γ)`-partition exactly when `g` is. -/
theorem isPPartition_comp_iff {τ : Type*} [Preorder τ] (e : τ ↪o σ) {g : P → τ} :
    IsPPartition γ (e ∘ g) ↔ IsPPartition γ g :=
  ⟨fun h => ⟨fun _ _ hst => e.le_iff_le.mp (h.monotone hst),
      fun _ _ hst hγ => e.lt_iff_lt.mp (h.lt hst hγ)⟩,
    fun h => ⟨e.monotone.comp h.monotone, fun _ _ hst hγ => e.strictMono (h.lt hst hγ)⟩⟩

/-- **P-partitions of the dual poset**: reversing the orders of the poset, of the labels and of the
values preserves the P-partitions. So the partitions of the dual poset `Pᵒᵈ`, with the labels
compared in the reversed order, are the order-reversing functions on `P` that strictly decrease
along the pairs `s < t` with `γ t < γ s`. -/
@[simp]
theorem isPPartition_orderDual_iff :
    IsPPartition (OrderDual.toDual ∘ γ ∘ OrderDual.ofDual : Pᵒᵈ → Lᵒᵈ)
        (OrderDual.toDual ∘ f ∘ OrderDual.ofDual : Pᵒᵈ → σᵒᵈ) ↔
      IsPPartition γ f := by
  have hmono : Monotone (OrderDual.toDual ∘ f ∘ OrderDual.ofDual : Pᵒᵈ → σᵒᵈ) ↔ Monotone f := by
    rw [monotone_toDual_comp_iff, antitone_comp_ofDual_iff]
  refine ⟨fun h => ⟨hmono.mp h.monotone, fun s t hst hγ => ?_⟩,
    fun h => ⟨hmono.mpr h.monotone, fun s t hst hγ => ?_⟩⟩
  · exact OrderDual.toDual_lt_toDual.mp
      (h.lt (OrderDual.toDual_lt_toDual.mpr hst) (OrderDual.toDual_lt_toDual.mpr hγ))
  · exact OrderDual.toDual_lt_toDual.mpr
      (h.lt (OrderDual.ofDual_lt_ofDual.mpr hst) (OrderDual.toDual_lt_toDual.mp hγ))

/-- **P-partitions of a disjoint union**: on the disjoint union `P ⊕ Q` of two posets, with no
relations between the two parts, `f` is a partition for the labelling `Sum.elim γ δ` exactly
when its restrictions `f ∘ Sum.inl` and `f ∘ Sum.inr` are partitions for `γ` and `δ`. -/
@[simp]
theorem isPPartition_sumElim_iff {Q : Type*} [PartialOrder Q] {δ : Q → L} {f : P ⊕ Q → σ} :
    IsPPartition (Sum.elim γ δ) f ↔
      IsPPartition γ (f ∘ Sum.inl) ∧ IsPPartition δ (f ∘ Sum.inr) := by
  refine ⟨fun h => ⟨h.comp Sum.inl_strictMono, h.comp Sum.inr_strictMono⟩,
    fun ⟨hl, hr⟩ => ⟨?_, ?_⟩⟩
  · rintro (s | s) (t | t) hst
    · exact hl.monotone (Sum.inl_le_inl_iff.mp hst)
    · exact absurd hst Sum.not_inl_le_inr
    · exact absurd hst Sum.not_inr_le_inl
    · exact hr.monotone (Sum.inr_le_inr_iff.mp hst)
  · rintro (s | s) (t | t) hst hγ
    · exact hl.lt (Sum.inl_lt_inl_iff.mp hst) hγ
    · exact absurd hst Sum.not_inl_lt_inr
    · exact absurd hst Sum.not_inr_lt_inl
    · exact hr.lt (Sum.inr_lt_inr_iff.mp hst) hγ

/-- **The P-partitions depend on the labelling only through its relative order on comparable
pairs**: if two labellings `γ` and `γ'` label the same pairs `s < t` decreasingly, then they have
the same P-partitions. On a locally finite poset only the covering pairs matter
(`TauCeti.isPPartition_congr_label`). -/
theorem isPPartition_congr_label_of_lt {L' : Type*} [LT L'] {γ' : P → L'}
    (h : ∀ ⦃s t⦄, s < t → (γ t < γ s ↔ γ' t < γ' s)) :
    IsPPartition γ f ↔ IsPPartition γ' f :=
  ⟨fun hf => ⟨hf.monotone, fun _ _ hst hγ => hf.lt hst ((h hst).mpr hγ)⟩,
    fun hf => ⟨hf.monotone, fun _ _ hst hγ => hf.lt hst ((h hst).mp hγ)⟩⟩

end Basic

section Natural

variable [Preorder L] [Preorder σ] {γ : P → L} {f : P → σ}

/-- **P-partitions for a natural labelling**: for a monotone labelling `γ`, in particular for a
natural (strictly monotone) one, the `(P, γ)`-partitions are the monotone functions. -/
theorem isPPartition_iff_monotone (hγ : Monotone γ) : IsPPartition γ f ↔ Monotone f :=
  ⟨IsPPartition.monotone, fun hf => ⟨hf, fun _ _ hst hγ' => absurd hγ' (hγ hst.le).not_gt⟩⟩

/-- For a monotone labelling, there are as many `(P, γ)`-partitions as monotone maps. -/
theorem _root_.Monotone.natCard_isPPartition (hγ : Monotone γ) (σ : Type*) [Preorder σ] :
    Nat.card {f : P → σ // IsPPartition γ f} = Nat.card (P →o σ) :=
  Nat.card_congr
    { toFun f := ⟨f.val, f.prop.monotone⟩
      invFun f := ⟨f, (isPPartition_iff_monotone hγ).mpr f.monotone⟩
      left_inv _ := rfl
      right_inv _ := rfl }

/-- **P-partitions for a dual natural labelling**: for a strictly antitone labelling `γ`, the
`(P, γ)`-partitions are the strictly monotone functions. -/
theorem isPPartition_iff_strictMono (hγ : StrictAnti γ) : IsPPartition γ f ↔ StrictMono f :=
  ⟨fun hf _ _ hst => hf.lt hst (hγ hst), fun hf => ⟨hf.monotone, fun _ _ hst _ => hf hst⟩⟩

/-- **P-partitions for the reversed labels**: for a natural (strictly monotone) labelling `γ` and
the reversed order of the labels, the P-partitions are the strictly monotone functions. -/
theorem isPPartition_toDual_comp_iff_strictMono (hγ : StrictMono γ) :
    IsPPartition (OrderDual.toDual ∘ γ) f ↔ StrictMono f :=
  isPPartition_iff_strictMono hγ.dual_right

end Natural

section Covering

variable [LinearOrder L] [Preorder σ] {γ : P → L} {f : P → σ}

/-- For a monotone `f`, the strictness condition of a P-partition propagates along chains of
covering pairs. -/
private theorem lt_of_reflTransGen [LocallyFiniteOrder P] (hf : Monotone f)
    (h : ∀ ⦃s t⦄, s ⋖ t → γ t < γ s → f s < f t) {s t : P}
    (hst : Relation.ReflTransGen (· ⋖ ·) s t) (hγ : γ t < γ s) : f s < f t := by
  induction hst with
  | refl => exact absurd hγ (lt_irrefl _)
  | @tail u t hsu hut ih =>
    rcases lt_or_ge (γ t) (γ u) with htu | hut'
    · exact (hf (le_iff_reflTransGen_covBy.mpr hsu)).trans_lt (h hut htu)
    · exact (ih (hut'.trans_lt hγ)).trans_le (hf hut.le)

/-- **Only covering pairs matter**: on a locally finite poset, `f` is a `(P, γ)`-partition
exactly when `f s ≤ f t` for every covering pair `s ⋖ t`, with `f s < f t` when moreover
`γ t < γ s`. -/
theorem isPPartition_iff_covBy [LocallyFiniteOrder P] :
    IsPPartition γ f ↔ ∀ ⦃s t⦄, s ⋖ t → f s ≤ f t ∧ (γ t < γ s → f s < f t) :=
  ⟨fun hf _ _ hst => ⟨hf.monotone hst.le, hf.lt hst.lt⟩, fun h =>
    have hmono : Monotone f := (monotone_iff_forall_covBy f).mpr fun _ _ hst => (h hst).1
    ⟨hmono, fun _ _ hst => lt_of_reflTransGen hmono (fun _ _ h' => (h h').2)
      (le_iff_reflTransGen_covBy.mp hst.le)⟩⟩

/-- **The P-partitions depend on the labelling only through its descents along covering
pairs**: on a locally finite poset, if two labellings `γ` and `γ'` label the same covering pairs
`s ⋖ t` decreasingly, then they have the same P-partitions. -/
theorem isPPartition_congr_label [LocallyFiniteOrder P] {L' : Type*} [LinearOrder L']
    {γ' : P → L'} (h : ∀ ⦃s t⦄, s ⋖ t → (γ t < γ s ↔ γ' t < γ' s)) :
    IsPPartition γ f ↔ IsPPartition γ' f := by
  simp only [isPPartition_iff_covBy]
  exact forall₂_congr fun s t => forall_congr' fun hst => and_congr_right' (imp_congr_left (h hst))

/-- For a monotone `f` with `f s = f t` for a pair `s < t`, increasing strictly along every other
pair, `f` is a `(P, δ)`-partition exactly when `δ` does not label `s < t` decreasingly. -/
private theorem isPPartition_iff_not_lt_of_eq {L' : Type*} [LT L'] {δ : P → L'} {f : P → ℕ}
    {s t : P} (hf : Monotone f) (heq : f s = f t)
    (hlt : ∀ ⦃u v⦄, u < v → (u ≠ s ∨ v ≠ t) → f u < f v) (hst : s < t) :
    IsPPartition δ f ↔ ¬ δ t < δ s :=
  ⟨fun h hδ => (h.lt hst hδ).ne heq, fun h => ⟨hf, fun u v huv hδ => hlt huv <| by
    by_contra! hne
    obtain ⟨rfl, rfl⟩ := hne
    exact h hδ⟩⟩

/-- **When two labellings have the same P-partitions**: on a finite poset, two labellings `γ` and
`γ'` have the same partitions `f : P → ℕ` exactly when they label the same covering pairs `s ⋖ t`
decreasingly. Such labellings are called *equivalent* in Gessel's survey of P-partitions (2016,
p. 12). -/
theorem isPPartition_congr_label_iff [Finite P] {L' : Type*} [LinearOrder L'] {γ' : P → L'} :
    (∀ f : P → ℕ, IsPPartition γ f ↔ IsPPartition γ' f) ↔
      ∀ ⦃s t⦄, s ⋖ t → (γ t < γ s ↔ γ' t < γ' s) := by
  refine ⟨fun h s t hst => ?_, fun h f => ?_⟩
  · obtain ⟨f, hf, heq, hlt⟩ := exists_monotone_eq_of_covBy hst
    rw [← not_iff_not, ← isPPartition_iff_not_lt_of_eq hf heq hlt hst.lt,
      ← isPPartition_iff_not_lt_of_eq hf heq hlt hst.lt]
    exact h f
  · classical
    have := Fintype.ofFinite P
    let := Fintype.toLocallyFiniteOrder (α := P)
    exact isPPartition_congr_label h

/-- **P-partitions of a labelled chain through its descent set**: on the chain `Fin n`, `f` is a
`(Fin n, u)`-partition exactly when it is monotone and increases strictly from `i` to `i + 1` at
every descent `i` of the word `u`. -/
theorem isPPartition_fin_iff_monotone_descentSet {n : ℕ} {u : Fin n → L} {f : Fin n → σ} :
    IsPPartition u f ↔
      Monotone f ∧ ∀ i j : Fin n, (i : ℕ) ∈ descentSet u → (j : ℕ) = i + 1 → f i < f j := by
  refine ⟨fun h => ⟨h.monotone, fun i j hi hij =>
    h.lt (Fin.lt_def.mpr (by omega)) ((mem_descentSet_iff_lt hij).mp hi)⟩, fun ⟨hm, hs⟩ =>
    isPPartition_iff_covBy.mpr fun s t hst => ⟨hm hst.le, fun hγ => ?_⟩⟩
  -- a covering pair of `Fin n` is an adjacent pair `s, s + 1`
  have hst' : (t : ℕ) = s + 1 := (Nat.covBy_iff_add_one_eq.mp (Fin.covBy_iff.mp hst)).symm
  exact hs s t ((mem_descentSet_iff_lt hst').mpr hγ) hst'

/-- **P-partitions of a labelled chain**: on the chain `Fin (n + 1)`, `f` is a
`(Fin (n + 1), γ)`-partition exactly when `f i.castSucc ≤ f i.succ` for every `i : Fin n`, with
`f i.castSucc < f i.succ` when moreover `γ i.succ < γ i.castSucc`. -/
theorem isPPartition_fin_iff {n : ℕ} {γ : Fin (n + 1) → L} {f : Fin (n + 1) → σ} :
    IsPPartition γ f ↔
      ∀ i : Fin n,
        f i.castSucc ≤ f i.succ ∧ (γ i.succ < γ i.castSucc → f i.castSucc < f i.succ) := by
  rw [isPPartition_fin_iff_monotone_descentSet, Fin.monotone_iff_le_succ]
  have hsucc (k : Fin n) : (k.succ : ℕ) = k.castSucc + 1 := by simp
  refine ⟨fun ⟨hm, hs⟩ k => ⟨hm k, fun hγ => hs _ _ ((mem_descentSet_iff_lt (hsucc k)).mpr hγ)
    (hsucc k)⟩, fun h => ⟨fun k => (h k).1, fun i j hi hij => ?_⟩⟩
  -- an adjacent pair of `Fin (n + 1)` is a pair `k.castSucc, k.succ`
  obtain ⟨k, rfl⟩ : ∃ k : Fin n, k.castSucc = i := ⟨⟨i, by have := j.isLt; omega⟩, rfl⟩
  obtain rfl : k.succ = j := Fin.ext (by rw [hij, hsucc])
  exact (h k).2 ((mem_descentSet_iff_lt (hsucc k)).mp hi)

end Covering

section Fundamental

variable [LinearOrder L] {γ : P → L}

/-- **P-partitions as lexicographically monotone maps**: for values in a partial order, `f` is a
`(P, γ)`-partition exactly when `s ↦ (f s, γ s)` is monotone for the lexicographic order. -/
theorem isPPartition_iff_monotone_toLex [PartialOrder σ] {f : P → σ} :
    IsPPartition γ f ↔ Monotone fun s => toLex (f s, γ s) := by
  simp only [monotone_iff_forall_lt (α := P), Prod.Lex.toLex_le_toLex']
  refine ⟨fun hf s t hst => ⟨hf.monotone hst.le, fun heq => not_lt.mp fun hγ =>
      (hf.lt hst hγ).ne heq⟩,
    fun h => ⟨monotone_iff_forall_lt.mpr fun s t hst => (h hst).1, fun s t hst hγ =>
      (h hst).1.lt_of_ne fun heq => ((h hst).2 heq).not_gt hγ⟩⟩

/-- **P-partitions as lexicographically increasing maps**: for an injective labelling `γ` and
values in a partial order, `f` is a `(P, γ)`-partition exactly when `s ↦ (f s, γ s)` is strictly
monotone for the lexicographic order. -/
theorem isPPartition_iff_strictMono_toLex [PartialOrder σ] (hγ : Injective γ) {f : P → σ} :
    IsPPartition γ f ↔ StrictMono fun s => toLex (f s, γ s) :=
  isPPartition_iff_monotone_toLex.trans ⟨fun h => h.strictMono_of_injective fun _ _ hst =>
    hγ (congrArg (fun x => (ofLex x).2) hst), StrictMono.monotone⟩

/-- A constant function is a `(P, γ)`-partition exactly when the labelling `γ` is monotone. -/
@[simp]
theorem isPPartition_const_iff [Preorder σ] (c : σ) :
    IsPPartition γ (fun _ => c) ↔ Monotone γ := by
  rw [monotone_iff_forall_lt]
  exact ⟨fun h _ _ hst => not_lt.1 fun hγ => lt_irrefl _ (h.lt hst hγ),
    fun h => ⟨monotone_const, fun _ _ hst hγ => absurd hγ (h hst).not_gt⟩⟩

variable [Fintype P] [LinearOrder σ]

/-- **The fundamental theorem of P-partitions**: for an injective labelling `γ` and values in a
linear order, a `(P, γ)`-partition `f` is a partition of the chain of exactly one linear extension
`w` of `P`, that is, `f ∘ w` is a `(Fin n, γ ∘ w)`-partition for exactly one bijection
`w : Fin n ≃ P` with `w.symm` strictly monotone, where `n = Fintype.card P`. -/
theorem existsUnique_isPPartition_comp (hγ : Injective γ) {f : P → σ} (hf : IsPPartition γ f) :
    ∃! w : {w : Fin (Fintype.card P) ≃ P // StrictMono w.symm},
      IsPPartition (γ ∘ w.val) (f ∘ w.val) := by
  classical
  -- `f ∘ w` is a partition of the chain of `w` exactly when `w` lists `P` in increasing order
  -- of the injective key `s ↦ (f s, γ s)`; there is exactly one such listing, obtained by
  -- sorting the key along a fixed bijection `b : Fin n ≃ P`.
  let key : P → σ ×ₗ L := fun s => toLex (f s, γ s)
  have hkey : Injective key := fun s t h => hγ (congrArg (fun x => (ofLex x).2) h)
  -- `StrictMono (key ∘ w)` unfolds to the right side of `isPPartition_iff_strictMono_toLex` for
  -- the chain `Fin n` labelled by `γ ∘ w`.
  have hcomp (w : Fin (Fintype.card P) ≃ P) :
      IsPPartition (γ ∘ w) (f ∘ w) ↔ StrictMono (key ∘ w) :=
    isPPartition_iff_strictMono_toLex (hγ.comp w.injective)
  let b := (Fintype.equivFin P).symm
  obtain ⟨p, hp, hpu⟩ := Equiv.Perm.existsUnique_strictMono_comp (hkey.comp b.injective)
  have hw₀ : StrictMono (key ∘ p.trans b) := by
    simpa only [Equiv.coe_trans, comp_assoc] using hp
  refine ⟨⟨p.trans b, fun s t hst => hw₀.lt_iff_lt.mp ?_⟩, (hcomp _).mpr hw₀, fun w hw => ?_⟩
  · simpa only [comp_apply, Equiv.apply_symm_apply] using
      (isPPartition_iff_strictMono_toLex hγ).mp hf |>.imp hst
  · have hq : w.val.trans b.symm = p := hpu _ <| by
      simpa only [Equiv.coe_trans, comp_assoc, ← comp_assoc b, Equiv.self_comp_symm, id_comp]
        using (hcomp w.val).mp hw
    exact Subtype.ext <| by
      simp only [← hq, Equiv.trans_assoc, Equiv.symm_trans_self, Equiv.trans_refl]

omit [Fintype P] in
/-- **The increasing linear extension of a naturally labelled poset**: a finite poset `P` with an
injective monotone labelling `γ` has exactly one linear extension along which `γ` increases, the
listing of `P` sorted by `γ`. This is the fundamental theorem of P-partitions for a constant
partition. -/
theorem existsUnique_monotone_comp [Finite P] {n : ℕ} (hn : Nat.card P = n) (hγi : Injective γ)
    (hγ : Monotone γ) :
    ∃! w : {w : Fin n ≃ P // StrictMono w.symm}, Monotone (γ ∘ w.val) := by
  have := Fintype.ofFinite P
  rw [Nat.card_eq_fintype_card] at hn
  subst hn
  -- `γ ∘ w` is monotone exactly when a constant function is a partition of the chain of `w`
  refine (existsUnique_congr fun w => ?_).1
    (existsUnique_isPPartition_comp hγi ((isPPartition_const_iff ()).2 hγ))
  exact isPPartition_const_iff (γ := γ ∘ w.val) ()

/-- **The `(P, γ)`-partitions are the union of the partitions of the chains of the linear
extensions**: for an injective labelling and values in a linear order, `f` is a
`(P, γ)`-partition exactly when `f ∘ w` is a `(Fin n, γ ∘ w)`-partition for some linear
extension `w`. The union is disjoint, by `TauCeti.pairwise_disjoint_setOf_isPPartition_comp`. -/
theorem setOf_isPPartition_eq_iUnion (hγ : Injective γ) :
    {f : P → σ | IsPPartition γ f} =
      ⋃ w : {w : Fin (Fintype.card P) ≃ P // StrictMono w.symm},
        {f : P → σ | IsPPartition (γ ∘ w.val) (f ∘ w.val)} := by
  ext f
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
  exact ⟨fun hf => (existsUnique_isPPartition_comp hγ hf).exists,
    fun ⟨w, hw⟩ => hw.of_comp w.property⟩

/-- **The partitions of the chains of distinct linear extensions are disjoint**: for an injective
labelling and values in a linear order, no function is a partition of the chains of two distinct
linear extensions. -/
theorem pairwise_disjoint_setOf_isPPartition_comp (hγ : Injective γ) :
    Pairwise (Disjoint on fun w : {w : Fin (Fintype.card P) ≃ P // StrictMono w.symm} =>
      {f : P → σ | IsPPartition (γ ∘ w.val) (f ∘ w.val)}) :=
  fun w _ hne => Set.disjoint_left.mpr fun _ hw hw' =>
    hne ((existsUnique_isPPartition_comp hγ (IsPPartition.of_comp w.property hw)).unique hw hw')

open Classical in
/-- **Splitting a sum over P-partitions by linear extension**: for an injective labelling and
values in a linear order, a sum over the `(P, γ)`-partitions in a finite set `s` of functions is
the sum, over the linear extensions `w` of `P`, of the sums over the functions `f ∈ s` with
`f ∘ w` a `(Fin n, γ ∘ w)`-partition. -/
theorem sum_filter_isPPartition_eq_sum_comp {M : Type*} [AddCommMonoid M] (hγ : Injective γ)
    (s : Finset (P → σ)) (g : (P → σ) → M) :
    ∑ f ∈ s with IsPPartition γ f, g f =
      ∑ w : {w : Fin (Fintype.card P) ≃ P // StrictMono w.symm},
        ∑ f ∈ s with IsPPartition (γ ∘ w.val) (f ∘ w.val), g f := by
  have hdisj : ((Finset.univ : Finset {w : Fin (Fintype.card P) ≃ P // StrictMono w.symm}) :
      Set _).PairwiseDisjoint fun w : {w : Fin (Fintype.card P) ≃ P // StrictMono w.symm} =>
        {f ∈ s | IsPPartition (γ ∘ w.val) (f ∘ w.val)} :=
    fun w _ w' _ hne => Finset.disjoint_left.mpr fun f hf hf' =>
      Set.disjoint_left.mp (pairwise_disjoint_setOf_isPPartition_comp (σ := σ) hγ hne)
        (Set.mem_ofPred.mpr (Finset.mem_filter.mp hf).2)
        (Set.mem_ofPred.mpr (Finset.mem_filter.mp hf').2)
  rw [← Finset.sum_biUnion hdisj]
  refine Finset.sum_congr (Finset.ext fun f => ?_) fun _ _ => rfl
  have := Set.ext_iff.mp (setOf_isPPartition_eq_iUnion (σ := σ) hγ) f
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion] at this
  simp [this]

end Fundamental

end TauCeti
