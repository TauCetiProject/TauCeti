/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Interval.Finset.Basic
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Order.Sum.Order
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.SuccPred.Nat
import TauCeti.Data.Fintype.Sort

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

Two further facts:

* on a locally finite poset, the strictness conditions need only be imposed on covering pairs
  `s ⋖ t`, so the `(P, γ)`-partitions depend on `γ` only through the covering pairs it labels
  decreasingly (`TauCeti.isPPartition_iff_covBy`, `TauCeti.isPPartition_congr_label`); for a
  chain `Fin n` these are the adjacent pairs (`TauCeti.isPPartition_fin_iff`,
  `TauCeti.isPPartition_fin_iff_monotone`);
* on a disjoint union of posets, with no relations between the two parts, a function is a
  partition exactly when its two restrictions are (`TauCeti.isPPartition_sumElim_iff`).

## Main definitions

* `TauCeti.IsPPartition γ f`: `f` is a `(P, γ)`-partition.

## Main results

* `TauCeti.isPPartition_iff_monotone_toLex`: `f` is a `(P, γ)`-partition exactly when
  `s ↦ (f s, γ s)` is monotone for the lexicographic order; for an injective labelling, strictly
  monotone (`TauCeti.isPPartition_iff_strictMono_toLex`).
* `TauCeti.existsUnique_isPPartition_comp`: the fundamental theorem of P-partitions.
* `TauCeti.setOf_isPPartition_eq_iUnion`, `TauCeti.pairwise_disjoint_setOf_isPPartition_comp`:
  the decomposition of the set of `(P, γ)`-partitions over the linear extensions.
* `TauCeti.isPPartition_iff_covBy`, `TauCeti.isPPartition_congr_label`: only covering pairs
  matter.
* `TauCeti.isPPartition_fin_iff`, `TauCeti.isPPartition_fin_iff_monotone`: the P-partitions of a
  labelled chain.

## References

* R. P. Stanley, *Ordered structures and partitions*, Memoirs of the AMS 119 (1972).
* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, §3.15, and Volume 2, §7.19.
* I. M. Gessel, *Multipartite P-partitions and inner products of skew Schur functions*,
  Contemporary Mathematics 34 (1984), Theorem 1.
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

end Basic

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

/-- **P-partitions of a labelled chain**: on the chain `Fin (n + 1)`, `f` is a
`(Fin (n + 1), γ)`-partition exactly when `f i.castSucc ≤ f i.succ` for every `i : Fin n`, with
`f i.castSucc < f i.succ` when moreover `γ i.succ < γ i.castSucc`. -/
theorem isPPartition_fin_iff {n : ℕ} {γ : Fin (n + 1) → L} {f : Fin (n + 1) → σ} :
    IsPPartition γ f ↔
      ∀ i : Fin n,
        f i.castSucc ≤ f i.succ ∧ (γ i.succ < γ i.castSucc → f i.castSucc < f i.succ) := by
  rw [isPPartition_iff_covBy]
  refine ⟨fun h i => h (by simp [Fin.covBy_iff]), fun h s t hst => ?_⟩
  -- A covering pair of `Fin (n + 1)` is an adjacent pair `i.castSucc ⋖ i.succ`.
  have hst' : (s : ℕ) + 1 = t := by simpa [Fin.covBy_iff] using hst
  obtain ⟨i, rfl⟩ : ∃ i : Fin n, i.castSucc = s := ⟨⟨s, by have := t.isLt; omega⟩, rfl⟩
  obtain rfl : i.succ = t := Fin.ext (by simpa using hst')
  exact h i

/-- **P-partitions of a labelled chain, as monotone maps**: on the chain `Fin n`, `f` is a
`(Fin n, γ)`-partition exactly when it is monotone and `f i < f j` for every adjacent pair
`j = i + 1` that `γ` labels decreasingly. Unlike `TauCeti.isPPartition_fin_iff`, this form
covers the empty chain `Fin 0` as well. -/
theorem isPPartition_fin_iff_monotone {n : ℕ} {γ : Fin n → L} {f : Fin n → σ} :
    IsPPartition γ f ↔ Monotone f ∧ ∀ i j : Fin n, (j : ℕ) = i + 1 → γ j < γ i → f i < f j := by
  rw [isPPartition_iff_covBy, monotone_iff_forall_covBy]
  simp only [Fin.covBy_iff, Nat.covBy_iff_add_one_eq, eq_comm (a := (_ : ℕ) + 1)]
  exact ⟨fun h => ⟨fun _ _ hij => (h hij).1, fun _ _ hij => (h hij).2⟩,
    fun h _ _ hij => ⟨h.1 _ _ hij, h.2 _ _ hij⟩⟩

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

end Fundamental

end TauCeti
