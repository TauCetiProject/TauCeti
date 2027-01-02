/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.Data.Fintype.Sort
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Order.Fin.Basic
public import Mathlib.Order.Hom.PowersetCard
public import TauCeti.Data.Finset.Sort
public import TauCeti.Data.Set.PowersetCard

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FinCases
import TauCeti.Algebra.BigOperators.Finset.Pairs
import TauCeti.Data.Fin.Sum
import TauCeti.GroupTheory.Perm.Inversion
import TauCeti.Order.Hom.Basic

/-!
# Fixed-cardinality subsets of linear orders

This file collects enumerations of fixed-cardinality subsets through Mathlib's
`Set.powersetCard.ofFinEmbEquiv`, together with the sum and product formulas for its increasing
enumeration. An embedding of `Fin n` into a linear order is, in exactly one way, a permutation of
`Fin n` followed by the increasing enumeration of its image
(`Set.powersetCard.sigmaPermEquivEmbedding`), so a sum over the embeddings is a sum over the
`n`-element subsets and the permutations of `Fin n`.

In a linear order, a two-element finite set is listed once as an increasing pair `a < b`
(`Set.powersetCard.ofLtPair`), and a three-element finite set is listed once as an increasing
triple `a < b < c` (`Set.powersetCard.ofLtTriple`), the cases `n = 2` and `n = 3` of Mathlib's
`Set.powersetCard.ofFinEmbEquiv`. They identify `{p : I × I // p.1 < p.2}` with
`Set.powersetCard I 2` and `{t : I × I × I // t.1 < t.2.1 ∧ t.2.1 < t.2.2}` with
`Set.powersetCard I 3`, so sums and products over increasing pairs or triples can be compared with
sums over two- or three-element sets. For instance, a finite linear order with `n` elements has
`n.choose 3` increasing triples.

For `k + p = N`, the indices `k, …, N - 1` of `Fin N` form the `p`-subset `TauCeti.topBlock h`,
built through `Set.powersetCard.ofFinEmbEquiv` from the order embedding `a ↦ k + a`. Its increasing
enumeration is `a ↦ k + a`, an index lies in it exactly when it is at least `k`, and every other
`p`-subset meets the first `k` indices; its complement is the initial `k`-subset
`0, …, k - 1` (`TauCeti.ofFinEmbEquiv_castLE_eq_compl_topBlock`). Transported along a bijection
`σ : Fin N ≃ ι`, it is the only `p`-subset of `ι` whose elements `t` all satisfy `k ≤ σ⁻¹ t`.

The shuffle of two disjoint fixed-cardinality subsets lists the increasing enumeration of the first
followed by that of the second. It sends the position of an element in either subset to its
position in their union, given by `Finset.orderEmbOfFinSubset`
(`Set.powersetCard.permOfDisjoint_castAdd` and `Set.powersetCard.permOfDisjoint_natAdd`).
Mapping along an order embedding (or order isomorphism) commutes with increasing enumerations
and preserves shuffle permutations, while an order isomorphism also preserves shuffle signs.
The shuffle of a singleton `{i}` with `s.erase i` lists `i` first and then
`s.erase i`, and in the presentation `Fin (n + 1)` it is the inverse cycle moving the position of
`i` in `s` to the front. For an `r`-subset `T` of `Fin m`, the shuffle sorting `T` followed by its
complement `Tᶜ` has sign `(-1) ^ (∑ i ∈ T, i - r * (r - 1) / 2)`, so the product of the shuffle
signs of two `r`-subsets `S` and `T` is `(-1) ^ (∑ i ∈ S, i + ∑ j ∈ T, j)`.
-/

public section

open Finset

namespace Set.powersetCard

variable {I : Type*} [LinearOrder I]

/-- A product over the increasing enumeration of a fixed-cardinality subset is the product
over that subset. -/
@[to_additive (attr := simp) /-- Summing over the increasing enumeration of a fixed-cardinality
subset is the same as summing over that subset. -/]
theorem prod_comp_ofFinEmbEquiv_symm {n : ℕ} (s : powersetCard I n)
    {M : Type*} [CommMonoid M] (f : I → M) :
    ∏ a, f (ofFinEmbEquiv.symm s a) = ∏ i ∈ (s : Finset I), f i := by
  -- Both sides enumerate the subset using its order isomorphism with `Fin n`.
  exact (Fintype.prod_equiv (orderIsoOfFin s).toEquiv
    (fun a ↦ f (ofFinEmbEquiv.symm s a)) (fun i ↦ f i.val) (fun a ↦ by
      rw [ofFinEmbEquiv_symm_apply]
      exact congrArg f (Finset.coe_orderIsoOfFin_apply s.val s.property a).symm)).trans
    (Finset.prod_coe_sort s.val f)

/-- The image of the increasing enumeration of a fixed-cardinality subset is that subset. -/
@[simp]
theorem image_ofFinEmbEquiv_symm_univ [DecidableEq I] {n : ℕ} (s : powersetCard I n) :
    Finset.univ.image (ofFinEmbEquiv.symm s) = (s : Finset I) := by
  rw [ofFinEmbEquiv_symm_apply]
  convert image_orderEmbOfFin_univ s.val (mem_iff.1 s.prop)

/-- Each embedding `Fin n ↪ I` is, in exactly one way, a permutation of `Fin n` followed by the
increasing enumeration of an `n`-element subset of `I`, namely its image. -/
noncomputable def sigmaPermEquivEmbedding {n : ℕ} :
    (Σ _ : powersetCard I n, Equiv.Perm (Fin n)) ≃ (Fin n ↪ I) :=
  -- The `show` records the proof at type `Function.Bijective`, which
  -- `sigmaPermEquivEmbedding_apply` needs to rewrite with `Equiv.ofBijective_apply`.
  Equiv.ofBijective (fun x ↦ x.2.toEmbedding.trans (ofFinEmbEquiv.symm x.1).toEmbedding) <|
    show Function.Bijective _ by
    have himage (x : Σ _ : powersetCard I n, Equiv.Perm (Fin n)) :
        ofFinEmb n I (x.2.toEmbedding.trans (ofFinEmbEquiv.symm x.1).toEmbedding) = x.1 := by
      rw [ofFinEmb_trans_perm, ← ofFinEmbEquiv_apply, Equiv.apply_symm_apply]
    refine ⟨fun x x' h ↦ ?_, fun m ↦ ?_⟩
    · obtain ⟨s, τ⟩ := x
      obtain ⟨s', τ'⟩ := x'
      obtain rfl : s = s' := (himage _).symm.trans ((congrArg _ h).trans (himage _))
      refine congrArg (Sigma.mk s) (Equiv.ext fun i ↦ ?_)
      exact (ofFinEmbEquiv.symm s).injective (DFunLike.congr_fun h i)
    · -- The subset is the image of `m`, and the permutation compares `m` with its enumeration.
      set s := ofFinEmb n I m
      obtain ⟨τ, hτ⟩ := (ofFinEmb_eq_iff_exists_perm m (ofFinEmbEquiv.symm s).toEmbedding).1 <| by
        rw [← ofFinEmbEquiv_apply, Equiv.apply_symm_apply]
      exact ⟨⟨s, τ⟩, Function.Embedding.ext fun i ↦ (congrFun hτ i).symm⟩

/-- The embedding attached to a subset `s` and a permutation `τ` enumerates `s` in the order `τ`.
-/
@[simp]
theorem sigmaPermEquivEmbedding_apply {n : ℕ} (x : Σ _ : powersetCard I n, Equiv.Perm (Fin n)) :
    sigmaPermEquivEmbedding x = x.2.toEmbedding.trans (ofFinEmbEquiv.symm x.1).toEmbedding := by
  rw [sigmaPermEquivEmbedding, Equiv.ofBijective_apply]

/-- The subset attached to an embedding `m : Fin n ↪ I` is its image. -/
@[simp]
theorem sigmaPermEquivEmbedding_symm_apply_fst {n : ℕ} (m : Fin n ↪ I) :
    (sigmaPermEquivEmbedding.symm m).1 = ofFinEmb n I m := by
  conv_rhs => rw [← sigmaPermEquivEmbedding.apply_symm_apply m]
  rw [sigmaPermEquivEmbedding_apply, ofFinEmb_trans_perm, ← ofFinEmbEquiv_apply,
    Equiv.apply_symm_apply]

/-- The permutation attached to an embedding `m : Fin n ↪ I` records the order in which `m` lists
its image: following it by the increasing enumeration of the image gives back `m`. -/
@[simp]
theorem ofFinEmbEquiv_symm_ofFinEmb_sigmaPermEquivEmbedding_symm_apply_snd {n : ℕ}
    (m : Fin n ↪ I) (i : Fin n) :
    ofFinEmbEquiv.symm (ofFinEmb n I m) ((sigmaPermEquivEmbedding.symm m).2 i) = m i := by
  rw [← sigmaPermEquivEmbedding_symm_apply_fst]
  simpa only [sigmaPermEquivEmbedding_apply, Function.Embedding.trans_apply,
    Equiv.coe_toEmbedding, RelEmbedding.coe_toEmbedding] using
    DFunLike.congr_fun (sigmaPermEquivEmbedding.apply_symm_apply m) i

/-- A product over the embeddings `Fin n ↪ I` is a product over the `n`-element subsets `s` of `I`
and the permutations `τ` of `Fin n`, of the factor at the enumeration of `s` in the order `τ`. -/
@[to_additive /-- A sum over the embeddings `Fin n ↪ I` is a sum over the `n`-element subsets `s`
of `I` and the permutations `τ` of `Fin n`, of the term at the enumeration of `s` in the order
`τ`. -/]
theorem prod_embedding_eq_prod_prod_perm [Fintype I] {n : ℕ} {M : Type*} [CommMonoid M]
    (f : (Fin n ↪ I) → M) :
    ∏ m, f m = ∏ s : powersetCard I n, ∏ τ : Equiv.Perm (Fin n),
      f (τ.toEmbedding.trans (ofFinEmbEquiv.symm s).toEmbedding) :=
  (Fintype.prod_equiv sigmaPermEquivEmbedding _ f fun x ↦ by
    rw [sigmaPermEquivEmbedding_apply]).symm.trans <|
    Fintype.prod_sigma fun x : Σ _ : powersetCard I n, Equiv.Perm (Fin n) ↦
      f (x.2.toEmbedding.trans (ofFinEmbEquiv.symm x.1).toEmbedding)

/-- The increasing pairs `a < b` of a linear order enumerate its two-element sets, by
`(a, b) ↦ {a, b}`. -/
noncomputable def ofLtPair : {p : I × I // p.1 < p.2} ≃ powersetCard I 2 :=
  ((OrderEmbedding.equivSubtypeStrictMono (α := Fin 2) (β := I)).trans
    ((finTwoArrowEquiv I).subtypeEquiv fun f ↦ by
      simp [Fin.strictMono_iff_lt_succ, Fin.forall_fin_one, finTwoArrowEquiv_apply])).symm.trans
    ofFinEmbEquiv

/-- The inverse of `ofLtPair` reads the two coordinates of the increasing enumeration. -/
@[simp]
theorem val_ofLtPair_symm_apply (s : powersetCard I 2) :
    (ofLtPair.symm s).val = (ofFinEmbEquiv.symm s 0, ofFinEmbEquiv.symm s 1) := by
  simp [ofLtPair, OrderEmbedding.equivSubtypeStrictMono]

/-- The increasing enumeration of `ofLtPair p` is `![p.val.1, p.val.2]`. -/
@[simp]
theorem coe_ofFinEmbEquiv_symm_ofLtPair (p : {p : I × I // p.1 < p.2}) :
    ⇑(ofFinEmbEquiv.symm (ofLtPair p)) = ![p.val.1, p.val.2] := by
  simp [ofLtPair, OrderEmbedding.equivSubtypeStrictMono]

/-- The two-element set enumerated by an increasing pair consists of its two entries. -/
@[simp]
theorem val_ofLtPair (p : {p : I × I // p.1 < p.2}) :
    (ofLtPair p).val = {p.val.1, p.val.2} := by
  ext a
  have h := (mem_range_ofFinEmbEquiv_symm_iff_mem (ofLtPair p) a).symm
  rw [← mem_coe_iff] at h
  rw [h]
  simp [coe_ofFinEmbEquiv_symm_ofLtPair, or_comm]

/-- A symmetric double sum of a function vanishing on the diagonal is twice its sum over
two-element subsets via their increasing enumerations. -/
theorem sum_sum_eq_two_nsmul_sum_of_symm_of_diag_eq_zero {G : Type*} [Fintype I] [AddCommMonoid G]
    (F : I → I → G) (hsymm : ∀ i j, F i j = F j i) (hdiag : ∀ i, F i i = 0) :
    (∑ i, ∑ j, F i j) = 2 • ∑ s : powersetCard I 2,
      F (ofFinEmbEquiv.symm s 0) (ofFinEmbEquiv.symm s 1) := by
  rw [TauCeti.sum_symmetric_pairs F hsymm]
  simp only [hdiag, Finset.sum_const_zero, zero_add]
  congr 1
  exact (Fintype.sum_equiv (ofLtPair (I := I)).symm _ _ fun s ↦ by
    simp [val_ofLtPair_symm_apply]).symm

/-- An increasing triple, as an order embedding of `Fin 3`. -/
private def ltTripleEmb (t : {t : I × I × I // t.1 < t.2.1 ∧ t.2.1 < t.2.2}) : Fin 3 ↪o I :=
  OrderEmbedding.ofStrictMono ![t.val.1, t.val.2.1, t.val.2.2]
    (Fin.strictMono_iff_lt_succ.2 fun m ↦ by fin_cases m; exacts [t.property.1, t.property.2])

private theorem ltTripleEmb_apply (t : {t : I × I × I // t.1 < t.2.1 ∧ t.2.1 < t.2.2})
    (m : Fin 3) : ltTripleEmb t m = ![t.val.1, t.val.2.1, t.val.2.2] m :=
  rfl

/-- The increasing triples `a < b < c` of a linear order enumerate its three-element sets, by
`(a, b, c) ↦ {a, b, c}`. -/
noncomputable def ofLtTriple : {t : I × I × I // t.1 < t.2.1 ∧ t.2.1 < t.2.2} ≃ powersetCard I 3 :=
  { toFun := ltTripleEmb
    invFun e := ⟨(e 0, e 1, e 2), e.strictMono (by decide), e.strictMono (by decide)⟩
    left_inv _ := rfl
    right_inv e := by ext m; fin_cases m <;> rfl : _ ≃ (Fin 3 ↪o I)}.trans ofFinEmbEquiv

private theorem ofLtTriple_apply (t : {t : I × I × I // t.1 < t.2.1 ∧ t.2.1 < t.2.2}) :
    ofLtTriple t = ofFinEmb 3 I (ltTripleEmb t).toEmbedding :=
  rfl

/-- The three-element set enumerated by an increasing triple consists of its three entries. -/
@[simp]
theorem val_ofLtTriple (t : {t : I × I × I // t.1 < t.2.1 ∧ t.2.1 < t.2.2}) :
    (ofLtTriple t).val = {t.val.1, t.val.2.1, t.val.2.2} := by
  ext a
  simp [ofLtTriple_apply, val_ofFinEmb, ltTripleEmb_apply, Fin.exists_fin_succ, eq_comm]

/-- Every three-element set of a linear order is `{a, b, c}` for some `a < b < c`. -/
theorem exists_lt_lt_val_eq (s : powersetCard I 3) :
    ∃ a b c, a < b ∧ b < c ∧ s.val = {a, b, c} := by
  obtain ⟨t, rfl⟩ := ofLtTriple.surjective s
  exact ⟨_, _, _, t.property.1, t.property.2, val_ofLtTriple t⟩

/-- A finite linear order with `n` elements has `n.choose 3` increasing triples. -/
theorem card_lt_triple [Fintype I] :
    Fintype.card {t : I × I × I // t.1 < t.2.1 ∧ t.2.1 < t.2.2} = (Fintype.card I).choose 3 := by
  rw [← Nat.card_eq_fintype_card, Nat.card_congr ofLtTriple, Set.powersetCard.card,
    Nat.card_eq_fintype_card]

/-- The shuffle of two disjoint fixed-cardinality subsets `u` and `t` lists the increasing
enumeration of `u`, followed by the increasing enumeration of `t`, inside the increasing
enumeration of their union. -/
theorem orderEmbOfFin_permOfDisjoint {m n : ℕ} (u : powersetCard I m) (t : powersetCard I n)
    (hdisj : Disjoint u.val t.val) (j : Fin (m + n)) :
    (Set.powersetCard.disjUnion hdisj).val.orderEmbOfFin (Set.powersetCard.disjUnion hdisj).prop
      (Set.powersetCard.permOfDisjoint hdisj j) =
    Sum.elim (u.val.orderEmbOfFin u.prop) (t.val.orderEmbOfFin t.prop) (finSumFinEquiv.symm j) := by
  have hx : (Set.powersetCard.disjUnion hdisj).val.orderEmbOfFin
      (Set.powersetCard.disjUnion hdisj).prop (Set.powersetCard.permOfDisjoint hdisj j) =
      Equiv.Finset.disjUnionEquiv u.val t.val hdisj
        (((Set.powersetCard.orderIsoOfFin u).sumCongr
          (Set.powersetCard.orderIsoOfFin t)) (finSumFinEquiv.symm j)) :=
    congrArg Subtype.val ((Set.powersetCard.orderIsoOfFin
      (Set.powersetCard.disjUnion hdisj)).apply_symm_apply _)
  rw [hx]
  generalize finSumFinEquiv.symm j = z
  rcases z with a | b
  · rw [Sum.elim_inl]
    exact (congrArg Subtype.val (Equiv.Finset.disjUnionEquiv_inl _ _)).trans rfl
  · rw [Sum.elim_inr]
    exact (congrArg Subtype.val (Equiv.Finset.disjUnionEquiv_inr _ _)).trans rfl

/-- On the first `m` positions, the shuffle of disjoint subsets `u` and `t` sends the position of
an element of `u` to its position in the union. -/
@[simp]
theorem permOfDisjoint_castAdd {m n : ℕ} (u : powersetCard I m) (t : powersetCard I n)
    (hdisj : Disjoint u.val t.val) (i : Fin m) :
    Set.powersetCard.permOfDisjoint hdisj (Fin.castAdd n i) =
      Finset.orderEmbOfFinSubset (fun _ hx ↦ Set.powersetCard.mem_disjUnion.mpr (.inl hx))
        (card_eq u) (card_eq (Set.powersetCard.disjUnion hdisj)) i :=
  ((Finset.orderEmbOfFinSubset_eq_iff _ _ _ _ _).mpr <| by
    rw [orderEmbOfFin_permOfDisjoint, finSumFinEquiv_symm_apply_castAdd, Sum.elim_inl]).symm

/-- On the last `n` positions, the shuffle of disjoint subsets `u` and `t` sends the position of
an element of `t` to its position in the union. -/
@[simp]
theorem permOfDisjoint_natAdd {m n : ℕ} (u : powersetCard I m) (t : powersetCard I n)
    (hdisj : Disjoint u.val t.val) (j : Fin n) :
    Set.powersetCard.permOfDisjoint hdisj (Fin.natAdd m j) =
      Finset.orderEmbOfFinSubset (fun _ hx ↦ Set.powersetCard.mem_disjUnion.mpr (.inr hx))
        (card_eq t) (card_eq (Set.powersetCard.disjUnion hdisj)) j :=
  ((Finset.orderEmbOfFinSubset_eq_iff _ _ _ _ _).mpr <| by
    rw [orderEmbOfFin_permOfDisjoint, finSumFinEquiv_symm_apply_natAdd, Sum.elim_inr]).symm

/-- The shuffle of the singleton `{i}` and `s.erase i` places `i` first, followed by the
increasing enumeration of `s.erase i`. -/
theorem orderEmbOfFin_permOfDisjoint_singleton_erase (i : I) (s : Finset I) {n : ℕ}
    (hn : (s.erase i).card = n)
    (hdisj : Disjoint (⟨{i}, Finset.card_singleton i⟩ : Set.powersetCard I 1).val
      (⟨s.erase i, hn⟩ : Set.powersetCard I n).val) (j : Fin (n + 1)) :
    (Set.powersetCard.disjUnion hdisj).val.orderEmbOfFin (Set.powersetCard.disjUnion hdisj).prop
      (Set.powersetCard.permOfDisjoint hdisj ((finCongr (Nat.add_comm 1 n)).symm j)) =
    (Fin.cons i ((s.erase i).orderEmbOfFin hn) : Fin (n + 1) → I) j := by
  rw [orderEmbOfFin_permOfDisjoint]
  cases j using Fin.cases with
  | zero =>
      have hzero : finSumFinEquiv.symm ((finCongr (Nat.add_comm 1 n)).symm 0) =
          Sum.inl (0 : Fin 1) := by
        simpa only [TauCeti.finOneSumEquivFinSucc_eq, Equiv.symm_trans_apply] using
          TauCeti.finOneSumEquivFinSucc_symm_zero (n := n)
      rw [hzero, Fin.cons_zero, Sum.elim_inl]
      -- The unique increasing enumeration of a singleton is constant at its element.
      exact Finset.orderEmbOfFin_singleton i 0
  | succ q =>
      have hsucc : finSumFinEquiv.symm ((finCongr (Nat.add_comm 1 n)).symm q.succ) =
          Sum.inr q := by
        simpa only [TauCeti.finOneSumEquivFinSucc_eq, Equiv.symm_trans_apply] using
          TauCeti.finOneSumEquivFinSucc_symm_succ q
      rw [hsucc, Fin.cons_succ, Sum.elim_inr]

/-- The shuffle of the singleton `{i}` and `s.erase i`, in the presentation `Fin (n + 1)`, is the
inverse cycle moving the position of `i` in the increasing enumeration of `s` to the front. -/
theorem conj_permOfDisjoint_singleton_erase (i : I) (s : Finset I) (hi : i ∈ s) {n : ℕ}
    (hn : (s.erase i).card = n) (hsCard : s.card = n + 1)
    (hdisj : Disjoint (⟨{i}, Finset.card_singleton i⟩ : Set.powersetCard I 1).val
      (⟨s.erase i, hn⟩ : Set.powersetCard I n).val) :
    (finCongr (Nat.add_comm 1 n)).symm.trans
      ((Set.powersetCard.permOfDisjoint hdisj).trans (finCongr (Nat.add_comm 1 n))) =
    ((s.orderIsoOfFin hsCard).symm ⟨i, hi⟩).cycleRange.symm := by
  classical
  let e : Fin (n + 1) ↪o I := s.orderEmbOfFin hsCard
  let k : Fin (n + 1) := (s.orderIsoOfFin hsCard).symm ⟨i, hi⟩
  have hek : e k = i :=
    congrArg Subtype.val ((s.orderIsoOfFin hsCard).apply_symm_apply ⟨i, hi⟩)
  have hremove : k.removeNth (fun j ↦ e j) = (s.erase i).orderEmbOfFin hn := by
    simpa only [e, hek] using Finset.removeNth_orderEmbOfFin s hsCard k (hek.symm ▸ hn)
  have hdval : (Set.powersetCard.disjUnion hdisj).val = s := by
    simp [hi]
  let p : Equiv.Perm (Fin (1 + n)) := Set.powersetCard.permOfDisjoint hdisj
  let c : Fin (1 + n) ≃ Fin (n + 1) := finCongr (Nat.add_comm 1 n)
  have hec : ∀ q : Fin (1 + n), e (c q) =
      (Set.powersetCard.disjUnion hdisj).val.orderEmbOfFin
        (Set.powersetCard.disjUnion hdisj).prop q := by
    intro q
    have key : ∀ (V : Finset I) (_ : V = s) (pf : V.card = 1 + n),
        s.orderEmbOfFin hsCard (c q) = V.orderEmbOfFin pf q := by
      rintro V rfl pf
      exact Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr (by simp [c])
    exact key _ hdval _
  apply Equiv.ext
  intro j
  apply e.injective
  -- Unfold the conjugated shuffle so both sides are compared in the increasing enumeration.
  change e (c (p (c.symm j))) = e (k.cycleRange.symm j)
  have hrhs : e (k.cycleRange.symm j) =
      (Fin.cons (e k) (k.removeNth (fun q ↦ e q)) : Fin (n + 1) → I) j := by
    simpa only [Function.comp_apply] using
      congrFun (Fin.cons_removeNth_eq_comp_cycleRange_symm e k) j |>.symm
  rw [hrhs, hek]
  -- The disjoint-union permutation enumerates the singleton first and the erased set second.
  change e (c (p (c.symm j))) =
    (Fin.cons i (k.removeNth (fun q ↦ e q)) : Fin (n + 1) → I) j
  rw [hremove]
  rw [hec]
  exact orderEmbOfFin_permOfDisjoint_singleton_erase i s hn hdisj j

/-- The unique increasing enumeration of `Set.powersetCard.ofSingleton a` is constant at `a`. -/
@[simp]
theorem ofFinEmbEquiv_symm_ofSingleton (a : I) (i : Fin 1) :
    ofFinEmbEquiv.symm (ofSingleton a) i = a :=
  mem_ofSingleton.mp ((mem_range_ofFinEmbEquiv_symm_iff_mem (ofSingleton a) _).mp ⟨i, rfl⟩)

/-- The increasing enumeration of a two-element subset `{a, b}` with `a < b` is `![a, b]`. -/
theorem coe_ofFinEmbEquiv_symm_pair {s : powersetCard I 2} {a b : I} (hab : a < b)
    (hs : s.val = {a, b}) : ⇑(ofFinEmbEquiv.symm s) = ![a, b] := by
  rw [ofFinEmbEquiv_symm_apply]
  exact (_root_.Finset.orderEmbOfFin_unique s.prop
    (fun x ↦ by fin_cases x <;> simp [hs])
    (Fin.strictMono_iff_lt_succ.mpr fun x ↦ by fin_cases x; exact hab)).symm

/-- Mapping a fixed-cardinality subset along an order embedding composes its increasing
enumeration with that order embedding. -/
@[simp]
theorem ofFinEmbEquiv_symm_map_orderEmbedding {J : Type*} [LinearOrder J] {n : ℕ}
    (e : I ↪o J) (s : powersetCard I n) :
    ofFinEmbEquiv.symm (map n e.toEmbedding s) = (ofFinEmbEquiv.symm s).trans e := by
  apply ofFinEmbEquiv.injective
  rw [Equiv.apply_symm_apply]
  apply Subtype.ext
  have hs : Subtype.val (ofFinEmbEquiv (ofFinEmbEquiv.symm s)) = s.val :=
    congrArg Subtype.val (ofFinEmbEquiv.apply_symm_apply s)
  rw [ofFinEmbEquiv_apply, val_ofFinEmb, val_map, ← hs, ofFinEmbEquiv_apply, val_ofFinEmb,
    _root_.Finset.map_map]
  rfl

/-- Mapping a fixed-cardinality subset along an order isomorphism composes its increasing
enumeration with that order isomorphism. -/
@[simp]
theorem ofFinEmbEquiv_symm_map_orderIso {J : Type*} [LinearOrder J] {n : ℕ}
    (e : I ≃o J) (s : powersetCard I n) :
    ofFinEmbEquiv.symm (map n e.toEmbedding s) =
      (ofFinEmbEquiv.symm s).trans e.toOrderEmbedding := by
  rw [← e.toOrderEmbedding_toEmbedding, ofFinEmbEquiv_symm_map_orderEmbedding]

/-- Mapping two disjoint fixed-cardinality subsets along an order embedding preserves their
shuffle permutation. -/
@[simp]
theorem permOfDisjoint_map_orderEmbedding {J : Type*} [LinearOrder J] {m n : ℕ}
    (e : I ↪o J) {s : powersetCard I m} {t : powersetCard I n}
    (hst' : Disjoint (map m e.toEmbedding s).val (map n e.toEmbedding t).val) :
    permOfDisjoint hst' =
      permOfDisjoint (s := s) (t := t) ((disjoint_map e.toEmbedding).mp hst') := by
  have hst : Disjoint s.val t.val := (disjoint_map e.toEmbedding).mp hst'
  apply Equiv.ext
  intro j
  apply (ofFinEmbEquiv.symm (disjUnion hst')).injective
  have hlhs := orderEmbOfFin_permOfDisjoint (map m e.toEmbedding s)
    (map n e.toEmbedding t) hst' j
  have hrhs := congrArg e (orderEmbOfFin_permOfDisjoint s t hst j)
  simp only [← ofFinEmbEquiv_symm_apply] at hlhs hrhs
  refine hlhs.trans ?_
  rw [← map_disjUnion e.toEmbedding hst]
  simp only [ofFinEmbEquiv_symm_map_orderEmbedding, RelEmbedding.trans_apply, hrhs]
  rcases finSumFinEquiv.symm j with a | b <;> simp

/-- Mapping two disjoint fixed-cardinality subsets along an order isomorphism preserves their
shuffle permutation. -/
@[simp]
theorem permOfDisjoint_map_orderIso {J : Type*} [LinearOrder J] {m n : ℕ}
    (e : I ≃o J) {s : powersetCard I m} {t : powersetCard I n}
    (hst' : Disjoint (map m e.toEmbedding s).val (map n e.toEmbedding t).val) :
    permOfDisjoint hst' =
      permOfDisjoint (s := s) (t := t) ((disjoint_map e.toEmbedding).mp hst') := by
  simpa only [OrderIso.toOrderEmbedding_toEmbedding] using
    permOfDisjoint_map_orderEmbedding e.toOrderEmbedding
      (by simpa only [OrderIso.toOrderEmbedding_toEmbedding] using hst')

/-- An order isomorphism preserves the shuffle sign of a fixed-cardinality subset. -/
@[simp]
theorem sign_map_orderIso {J : Type*} [LinearOrder J] [Fintype I] [Fintype J] {n : ℕ}
    (e : I ≃o J) (s : powersetCard I n) :
    powersetCard.sign (map n e.toEmbedding s) = powersetCard.sign s := by
  have hm := sub_add_eq_card s
  have hmn : n + (Fintype.card I - n) = Fintype.card I := Nat.add_comm _ n ▸ hm
  have hmn' : n + (Fintype.card I - n) = Fintype.card J :=
    hmn.trans (Fintype.card_congr e.toEquiv)
  let t := compl hm s
  have hst : Disjoint s.val t.val := disjoint_compl_right
  have hst' : Disjoint (map n e.toEmbedding s).val
      (map (Fintype.card I - n) e.toEmbedding t).val :=
    (disjoint_map e.toEmbedding).mpr hst
  rw [sign_eq_permOfDisjoint_sign hmn s t hst, sign_eq_permOfDisjoint_sign hmn' _ _ hst',
    permOfDisjoint_map_orderIso]

section Fin

variable {m r : ℕ}

/-- The increasing enumeration of `{i}ᶜ` inside `Fin (n + 1)` is `i.succAboveOrderEmb`. -/
@[simp]
theorem ofFinEmbEquiv_symm_compl_ofSingleton {n : ℕ}
    (hk : n + 1 = Fintype.card (Fin (n + 1))) (i : Fin (n + 1)) :
    ofFinEmbEquiv.symm (compl hk (ofSingleton i)) = i.succAboveOrderEmb := by
  simp [ofFinEmbEquiv_symm_apply]

/-- The sum of the elements of an `r`-subset of `Fin m`, as natural numbers, is at least
`r * (r - 1) / 2`. -/
theorem mul_pred_div_two_le_sum_fin (T : powersetCard (Fin m) r) :
    r * (r - 1) / 2 ≤ ∑ i ∈ (T : _root_.Finset (Fin m)), (i : ℕ) := by
  rw [← sum_comp_ofFinEmbEquiv_symm T (fun i : Fin m ↦ (i : ℕ)), ← _root_.Finset.sum_range_id,
    ← Fin.sum_univ_eq_sum_range]
  exact _root_.Finset.sum_le_sum fun a _ ↦ T.val.val_le_val_orderEmbOfFin T.prop a

/-- The shuffle sign of an `r`-subset `T` of `Fin m`, written without natural-number subtraction as
`(-1) ^ (∑ i ∈ T, i + r * (r - 1) / 2)`. -/
theorem sign_fin_eq_neg_one_pow_add (T : powersetCard (Fin m) r) :
    powersetCard.sign T =
      (-1 : ℤˣ) ^ (∑ i ∈ (T : _root_.Finset (Fin m)), (i : ℕ) + r * (r - 1) / 2) := by
  have hr : r + (m - r) = m := Nat.add_sub_of_le (le_of_fin T)
  let T' := compl (sub_add_eq_card_fin T) T
  have hdisj : Disjoint T.val T'.val := disjoint_compl_right
  have huniv : (disjUnion hdisj).val = _root_.Finset.univ := by
    simp [T']
  let p : Equiv.Perm (Fin (r + (m - r))) := permOfDisjoint hdisj
  let c : Fin (r + (m - r)) ≃ Fin m := finCongr hr
  -- The increasing enumeration of `univ` is `finCongr hr`.
  have hcMono : StrictMono c := fun _ _ hxy ↦ hxy
  have hunivEmb : ⇑((disjUnion hdisj).val.orderEmbOfFin (disjUnion hdisj).prop) = c :=
    (_root_.Finset.orderEmbOfFin_unique (disjUnion hdisj).prop
      (fun q ↦ huniv.symm ▸ _root_.Finset.mem_univ (c q)) hcMono).symm
  -- Read through `finSumFinEquiv` and `finCongr hr`, `p` lists `T` followed by `T'`.
  let e : Fin r ⊕ Fin (m - r) ≃ Fin m := finSumFinEquiv.trans (p.trans c)
  have he (z : Fin r ⊕ Fin (m - r)) :
      e z = Sum.elim (ofFinEmbEquiv.symm T) (ofFinEmbEquiv.symm T') z := by
    have hperm := orderEmbOfFin_permOfDisjoint T T' hdisj (finSumFinEquiv z)
    have hfun := congrFun hunivEmb (p (finSumFinEquiv z))
    rw [hfun, Equiv.symm_apply_apply] at hperm
    simpa [e, p, ofFinEmbEquiv_symm_apply] using hperm
  have hconj : (finSumFinEquiv.trans c).symm.trans e = c.permCongr p := by
    ext x
    simp [e]
  have hsign := TauCeti.sign_shuffle hr e
    (by simpa [Function.comp_def, he] using (ofFinEmbEquiv.symm T).strictMono)
    (by simpa [Function.comp_def, he] using (ofFinEmbEquiv.symm T').strictMono)
  rw [hconj, Equiv.Perm.sign_permCongr] at hsign
  rw [sign_eq_permOfDisjoint_sign (by simp [hr]) T T' hdisj, hsign]
  congr 1
  simp only [he, Sum.elim_inl, sum_comp_ofFinEmbEquiv_symm T (fun i : Fin m ↦ (i : ℕ)),
    Fin.sum_univ_eq_sum_range (fun a : ℕ ↦ a), _root_.Finset.sum_range_id]

/-- For an `r`-subset `T` of `Fin m`, the shuffle sign `Set.powersetCard.sign T` is
`(-1) ^ (∑ i ∈ T, i - r * (r - 1) / 2)`. -/
theorem sign_fin (T : powersetCard (Fin m) r) :
    powersetCard.sign T =
      (-1 : ℤˣ) ^ (∑ i ∈ (T : _root_.Finset (Fin m)), (i : ℕ) - r * (r - 1) / 2) := by
  have hle := mul_pred_div_two_le_sum_fin T
  have hadd : ∑ i ∈ (T : _root_.Finset (Fin m)), (i : ℕ) + r * (r - 1) / 2 =
      (∑ i ∈ (T : _root_.Finset (Fin m)), (i : ℕ) - r * (r - 1) / 2) + 2 * (r * (r - 1) / 2) := by
    omega
  rw [sign_fin_eq_neg_one_pow_add T, hadd, pow_add, pow_mul]
  simp

/-- The shuffle signs of two `r`-subsets `S` and `T` of `Fin m` multiply to
`(-1) ^ (∑ i ∈ S, i + ∑ j ∈ T, j)`. -/
theorem sign_mul_sign_fin (S T : powersetCard (Fin m) r) :
    powersetCard.sign S * powersetCard.sign T =
      (-1 : ℤˣ) ^ (∑ i ∈ (S : _root_.Finset (Fin m)), (i : ℕ) +
        ∑ j ∈ (T : _root_.Finset (Fin m)), (j : ℕ)) := by
  have hsum : (∑ i ∈ (S : _root_.Finset (Fin m)), (i : ℕ) + r * (r - 1) / 2) +
      (∑ j ∈ (T : _root_.Finset (Fin m)), (j : ℕ) + r * (r - 1) / 2) =
      (∑ i ∈ (S : _root_.Finset (Fin m)), (i : ℕ) + ∑ j ∈ (T : _root_.Finset (Fin m)), (j : ℕ)) +
        2 * (r * (r - 1) / 2) := by
    ring
  rw [sign_fin_eq_neg_one_pow_add S, sign_fin_eq_neg_one_pow_add T, ← pow_add, hsum,
    pow_add, pow_mul]
  simp

/-- **The relative sign of two shuffles.** For `r`-subsets `S` and `T` of `Fin m`, the permutation
of `Fin m` that compares the listing of `T` followed by `Tᶜ` with the listing of `S` followed by
`Sᶜ` has sign `(-1) ^ (∑ S + ∑ T)`, the product of the shuffle signs of `S` and `T`. -/
theorem _root_.TauCeti.sign_symm_trans_finSumEquivOfFinset {S T : _root_.Finset (Fin m)}
    (hS : #S = r) (hT : #T = r) :
    Equiv.Perm.sign ((finSumEquivOfFinset (n := m - r) hT
        (by rw [card_compl, Fintype.card_fin, hT])).symm.trans
        (finSumEquivOfFinset (n := m - r) hS (by rw [card_compl, Fintype.card_fin, hS]))) =
      (-1) ^ (∑ i ∈ S, (i : ℕ) + ∑ j ∈ T, (j : ℕ)) := by
  have hr : r + (m - r) = m := by
    have := S.card_le_univ
    rw [Fintype.card_fin, hS] at this
    omega
  have hS' : #Sᶜ = m - r := by rw [card_compl, Fintype.card_fin, hS]
  have hT' : #Tᶜ = m - r := by rw [card_compl, Fintype.card_fin, hT]
  set E := finSumFinEquiv.trans (finCongr hr)
  -- Read through `E`, the shuffle listing an `r`-subset `U` followed by `Uᶜ` is a permutation of
  -- `Fin m` whose sign is the shuffle sign `powersetCard.sign U`.
  have hshuffle (U : _root_.Finset (Fin m)) (hU : #U = r) (hU' : #Uᶜ = m - r) :
      Equiv.Perm.sign (E.symm.trans (finSumEquivOfFinset hU hU')) = powersetCard.sign ⟨U, hU⟩ := by
    rw [TauCeti.sign_shuffle hr (finSumEquivOfFinset hU hU')
      (by simpa only [Function.comp_def, finSumEquivOfFinset_inl] using
        (U.orderEmbOfFin hU).strictMono)
      (by simpa only [Function.comp_def, finSumEquivOfFinset_inr] using
        (Uᶜ.orderEmbOfFin hU').strictMono),
      sign_fin_eq_neg_one_pow_add]
    simp only [finSumEquivOfFinset_inl, Fin.sum_univ_eq_sum_range (fun a : ℕ ↦ a),
      _root_.Finset.sum_range_id]
    -- Rewrite only the sum on the right; on the left, `U` occurs under `orderEmbOfFin`.
    conv_rhs => rw [← U.map_orderEmbOfFin_univ hU, sum_map, RelEmbedding.coe_toEmbedding]
  -- Precomposing both shuffles with `E.symm` makes them permutations of `Fin m`, and the common
  -- indexing cancels in their relative permutation.
  have hcomp : (finSumEquivOfFinset hT hT').symm.trans (finSumEquivOfFinset hS hS') =
      (E.symm.trans (finSumEquivOfFinset hT hT')).symm.trans
        (E.symm.trans (finSumEquivOfFinset hS hS')) := by
    ext; simp
  rw [hcomp, Equiv.Perm.sign_trans, Equiv.Perm.sign_symm, hshuffle S hS hS', hshuffle T hT hT']
  exact sign_mul_sign_fin ⟨S, hS⟩ ⟨T, hT⟩

end Fin

end Set.powersetCard

open Set.powersetCard

namespace TauCeti

variable {p N : ℕ}

/-- **The top block** `{k, …, N - 1}` of the indices of `Fin N`, for `k + p = N`, as a
`p`-subset. -/
def topBlock {k : ℕ} (h : k + p = N) : Set.powersetCard (Fin N) p :=
  ofFinEmbEquiv ((Fin.natAddOrderEmb k).trans (Fin.castOrderIso h).toOrderEmbedding)

/-- The `a`-th index of the top block, in increasing order, is `k + a`. -/
@[simp]
theorem val_ofFinEmbEquiv_symm_topBlock {k : ℕ} (h : k + p = N) (a : Fin p) :
    (ofFinEmbEquiv.symm (topBlock h) a : ℕ) = k + a := by
  simp [topBlock]

/-- An index lies in the top block exactly when it is at least `k`. -/
@[simp]
theorem mem_topBlock {k : ℕ} (h : k + p = N) {j : Fin N} : j ∈ topBlock h ↔ k ≤ (j : ℕ) := by
  rw [← mem_range_ofFinEmbEquiv_symm_iff_mem]
  refine ⟨?_, fun hj ↦ ⟨⟨j - k, by omega⟩, Fin.ext ?_⟩⟩
  · rintro ⟨a, rfl⟩
    simp
  · simp only [val_ofFinEmbEquiv_symm_topBlock]
    omega

/-- A `p`-subset meets the first `k` indices exactly when it differs from the top block. -/
theorem exists_lt_iff_ne_topBlock {k : ℕ} (h : k + p = N) {J : Set.powersetCard (Fin N) p} :
    (∃ j ∈ J, (j : ℕ) < k) ↔ J ≠ topBlock h := by
  refine ⟨fun ⟨j, hj, hjk⟩ heq ↦ hjk.not_ge ((mem_topBlock h).1 (heq ▸ hj)), fun hJ ↦ ?_⟩
  by_contra! hc
  exact hJ (eq_iff_subset.2 fun j hj ↦ (mem_topBlock h).2 (hc j hj))

/-- **The image of the top block under a bijection** `σ : Fin N ≃ ι` is the only `p`-subset of `ι`
all of whose elements `t` satisfy `k ≤ σ⁻¹ t`. -/
theorem forall_le_symm_iff_eq_map_topBlock {ι : Type*} (σ : Fin N ≃ ι) {k : ℕ} (h : k + p = N)
    (T : Set.powersetCard ι p) :
    (∀ t ∈ (T : Finset ι), k ≤ (σ.symm t : ℕ)) ↔
      T = Set.powersetCard.map p σ.toEmbedding (topBlock h) := by
  constructor
  · intro hT
    rw [eq_iff_subset]
    intro t ht
    rw [Set.powersetCard.val_map]
    exact Finset.mem_map.2 ⟨σ.symm t, (mem_topBlock h).2 (hT t ht), by simp⟩
  · rintro rfl t ht
    rw [Set.powersetCard.val_map] at ht
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 ht
    simpa using (mem_topBlock h).1 hj

/-- The bottom `k`-block `{0, …, k - 1}` is the complement of the top `p`-block `{k, …, N - 1}`. -/
theorem ofFinEmbEquiv_castLE_eq_compl_topBlock {k : ℕ} (h : k + p = N) :
    Set.powersetCard.ofFinEmbEquiv (Fin.castLEOrderEmb (by omega : k ≤ N)) =
      Set.powersetCard.compl (by rw [Fintype.card_fin]; exact h) (topBlock h) := by
  refine SetLike.ext fun x ↦ ?_
  simp only [Set.powersetCard.mem_compl, Set.powersetCard.mem_ofFinEmbEquiv_iff_mem_range,
    mem_topBlock]
  simp [Fin.castLEOrderEmb, Fin.range_castLE]

end TauCeti
