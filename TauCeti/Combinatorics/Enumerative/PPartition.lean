/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Interval.Finset.Basic
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Order.Sum.Order
import Mathlib.Data.Set.Finite.Range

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
  decreasingly (`TauCeti.isPPartition_iff_covBy`, `TauCeti.isPPartition_congr_label`);
* on a disjoint union of posets, with no relations between the two parts, a function is a
  partition exactly when its two restrictions are (`TauCeti.isPPartition_sumElim_iff`).

## Main definitions

* `TauCeti.IsPPartition γ f`: `f` is a `(P, γ)`-partition.

## Main results

* `TauCeti.isPPartition_iff_toLex_lt`: for an injective labelling, `f` is a `(P, γ)`-partition
  exactly when `s ↦ (f s, γ s)` is strictly monotone for the lexicographic order.
* `TauCeti.existsUnique_isPPartition_comp`: the fundamental theorem of P-partitions.
* `TauCeti.setOf_isPPartition_eq_iUnion`, `TauCeti.pairwise_disjoint_setOf_isPPartition_comp`:
  the decomposition of the set of `(P, γ)`-partitions over the linear extensions.
* `TauCeti.isPPartition_iff_covBy`, `TauCeti.isPPartition_congr_label`: only covering pairs
  matter.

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

/-- **Partitions of a chain give P-partitions**: if `w : Q ≃ P` is a bijection with `w.symm`
strictly monotone (for `Q = Fin n`, a linear extension of `P`) and `f ∘ w` is a
`(Q, γ ∘ w)`-partition, then `f` is a `(P, γ)`-partition. -/
theorem IsPPartition.of_comp {Q : Type*} [PartialOrder Q] {w : Q ≃ P} (hw : StrictMono w.symm)
    (h : IsPPartition (γ ∘ w) (f ∘ w)) : IsPPartition γ f := by
  have hlt {s t : P} (hst : s < t) : w.symm s < w.symm t := hw hst
  refine ⟨monotone_iff_forall_lt.mpr fun s t hst => ?_, fun s t hst hγ => ?_⟩
  · simpa only [comp_apply, Equiv.apply_symm_apply] using h.monotone (hlt hst).le
  · simpa only [comp_apply, Equiv.apply_symm_apply] using
      h.lt (hlt hst) (by simpa only [comp_apply, Equiv.apply_symm_apply] using hγ)

/-- **Changing the alphabet along a strictly monotone map**: for a strictly monotone
`e : τ → σ` out of a linear order, `e ∘ g` is a `(P, γ)`-partition exactly when `g` is. -/
theorem isPPartition_comp_iff {τ : Type*} [LinearOrder τ] {e : τ → σ} (he : StrictMono e)
    {g : P → τ} : IsPPartition γ (e ∘ g) ↔ IsPPartition γ g :=
  ⟨fun h => ⟨fun _ _ hst => he.le_iff_le.mp (h.monotone hst),
      fun _ _ hst hγ => he.lt_iff_lt.mp (h.lt hst hγ)⟩,
    fun h => ⟨he.monotone.comp h.monotone, fun _ _ hst hγ => he (h.lt hst hγ)⟩⟩

/-- **P-partitions of a disjoint union**: on the disjoint union `P ⊕ Q` of two posets, with no
relations between the two parts, `f` is a partition for the labelling `Sum.elim γ δ` exactly
when its restrictions `f ∘ Sum.inl` and `f ∘ Sum.inr` are partitions for `γ` and `δ`. -/
theorem isPPartition_sumElim_iff {Q : Type*} [PartialOrder Q] {δ : Q → L} {f : P ⊕ Q → σ} :
    IsPPartition (Sum.elim γ δ) f ↔
      IsPPartition γ (f ∘ Sum.inl) ∧ IsPPartition δ (f ∘ Sum.inr) := by
  refine ⟨fun h => ⟨⟨h.monotone.comp Sum.inl_mono,
      fun _ _ hst hγ => h.lt (Sum.inl_lt_inl_iff.mpr hst) hγ⟩,
    ⟨h.monotone.comp Sum.inr_mono, fun _ _ hst hδ => h.lt (Sum.inr_lt_inr_iff.mpr hst) hδ⟩⟩,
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

/-- The conditions of a P-partition propagate along chains of covering pairs. -/
private theorem le_and_lt_of_reflTransGen
    (h : ∀ ⦃s t⦄, s ⋖ t → f s ≤ f t ∧ (γ t < γ s → f s < f t)) {s t : P}
    (hst : Relation.ReflTransGen (· ⋖ ·) s t) : f s ≤ f t ∧ (γ t < γ s → f s < f t) := by
  induction hst with
  | refl => exact ⟨le_rfl, fun hγ => absurd hγ (lt_irrefl _)⟩
  | @tail u t _ hut ih =>
    obtain ⟨hle, hlt⟩ := h hut
    refine ⟨ih.1.trans hle, fun hγ => ?_⟩
    rcases lt_or_ge (γ t) (γ u) with htu | hut'
    · exact ih.1.trans_lt (hlt htu)
    · exact (ih.2 (hut'.trans_lt hγ)).trans_le hle

/-- **Only covering pairs matter**: on a locally finite poset, `f` is a `(P, γ)`-partition
exactly when `f s ≤ f t` for every covering pair `s ⋖ t`, with `f s < f t` when moreover
`γ t < γ s`. -/
theorem isPPartition_iff_covBy [LocallyFiniteOrder P] :
    IsPPartition γ f ↔ ∀ ⦃s t⦄, s ⋖ t → f s ≤ f t ∧ (γ t < γ s → f s < f t) :=
  ⟨fun hf _ _ hst => ⟨hf.monotone hst.le, hf.lt hst.lt⟩, fun h =>
    ⟨fun _ _ hst => (le_and_lt_of_reflTransGen h (le_iff_reflTransGen_covBy.mp hst)).1,
      fun _ _ hst => (le_and_lt_of_reflTransGen h (le_iff_reflTransGen_covBy.mp hst.le)).2⟩⟩

/-- **The P-partitions depend on the labelling only through its descents along covering
pairs**: on a locally finite poset, if two labellings `γ` and `γ'` label the same covering pairs
`s ⋖ t` decreasingly, then they have the same P-partitions. -/
theorem isPPartition_congr_label [LocallyFiniteOrder P] {L' : Type*} [LinearOrder L']
    {γ' : P → L'} (h : ∀ ⦃s t⦄, s ⋖ t → (γ t < γ s ↔ γ' t < γ' s)) :
    IsPPartition γ f ↔ IsPPartition γ' f := by
  simp only [isPPartition_iff_covBy]
  exact forall₂_congr fun s t => forall_congr' fun hst => and_congr_right' (imp_congr_left (h hst))

end Covering

section Fundamental

variable [LinearOrder L] {γ : P → L}

/-- **P-partitions as lexicographically increasing maps**: for an injective labelling `γ` and
values in a partial order, `f` is a `(P, γ)`-partition exactly when `s ↦ (f s, γ s)` is strictly
monotone for the lexicographic order. -/
theorem isPPartition_iff_toLex_lt [PartialOrder σ] (hγ : Injective γ) {f : P → σ} :
    IsPPartition γ f ↔ ∀ ⦃s t⦄, s < t → toLex (f s, γ s) < toLex (f t, γ t) := by
  simp only [Prod.Lex.toLex_lt_toLex']
  refine ⟨fun hf s t hst => ⟨hf.monotone hst.le, fun heq => ?_⟩,
    fun h => ⟨monotone_iff_forall_lt.mpr fun s t hst => (h hst).1, fun s t hst hγ => ?_⟩⟩
  · exact (not_lt.mp fun hγ => (hf.lt hst hγ).ne heq).lt_of_ne (hγ.ne hst.ne)
  · exact (h hst).1.lt_of_ne fun heq => lt_asymm hγ ((h hst).2 heq)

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
  -- of the injective key `s ↦ (f s, γ s)`; there is exactly one such listing.
  let key : P → σ ×ₗ L := fun s => toLex (f s, γ s)
  have hkey : Injective key := fun s t h => hγ (congrArg (fun x => (ofLex x).2) h)
  -- `StrictMono (key ∘ w)` unfolds to the right side of `isPPartition_iff_toLex_lt` for the
  -- chain `Fin n` labelled by `γ ∘ w`.
  have hcomp (w : Fin (Fintype.card P) ≃ P) :
      IsPPartition (γ ∘ w) (f ∘ w) ↔ StrictMono (key ∘ w) :=
    isPPartition_iff_toLex_lt (hγ.comp w.injective)
  let e := Fintype.orderIsoFinOfCardEq (Set.range key) (Set.card_range_of_injective hkey)
  let w₀ : Fin (Fintype.card P) ≃ P := e.toEquiv.trans (Equiv.ofInjective key hkey).symm
  have hw₀ : StrictMono (key ∘ w₀) := fun i j hij => by
    simpa only [comp_apply, w₀, Equiv.trans_apply, Equiv.apply_ofInjective_symm,
      OrderIso.coe_toEquiv] using
      Subtype.coe_lt_coe.mpr (e.strictMono hij)
  refine ⟨⟨w₀, fun s t hst => hw₀.lt_iff_lt.mp ?_⟩, (hcomp w₀).mpr hw₀, fun w hw => ?_⟩
  · simpa only [comp_apply, Equiv.apply_symm_apply] using (isPPartition_iff_toLex_lt hγ).mp hf hst
  · refine Subtype.ext (Equiv.ext fun i => hkey (congrFun (?_ : key ∘ w.val = key ∘ w₀) i))
    refine Set.range_injOn_strictMono_of_wellFoundedLT ((hcomp w.val).mp hw) hw₀ ?_
    rw [w.val.surjective.range_comp, w₀.surjective.range_comp]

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
