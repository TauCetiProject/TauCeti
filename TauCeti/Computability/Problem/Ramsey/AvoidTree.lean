/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.SingleOracle.BitString
public import TauCeti.SecondOrderArithmetic.OmegaModels.ScottSet
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Nth
import TauCeti.Computability.Hierarchy.Closure
import TauCeti.Computability.Primrec.List
import TauCeti.Data.Set.Infinite

/-!
# Block-avoidance binary trees for singleton Ramsey separations

This file develops the `X`-computable binary tree `avoidBlockTree` used to prove the strong
computable color-count separation `RT¹_k ≰_sc RT¹_j` (`1 ≤ j < k`).

A coloring `D : X → S` (with `S ⊆ Fin j`) of an infinite set `X : Set ℕ` is encoded as a binary
stream of length-`j` one-hot blocks, placing `oneHot j (D (Nat.nth (· ∈ X) i)).val` in the `i`-th
block. Given a finite partial set `τ d : List Bool` and a program `Ψ d : Code` for each `d ∈ S`,
together with a threshold `M : ℕ`, the tree `avoidBlockTree j X S τ Ψ M` consists of all finite
binary prefixes of such block streams for which no valid one-bit-monotonic extension `τ'` of `τ d`
of length `≤ L = w.length / j` makes `Ψ d` accept any `x ∈ [M, L)` within fuel `L`.

The key dichotomy is:

* If `avoidBlockTree j X S τ Ψ M` is finite, there is a block count `L` (depending only on the
  tree, not on `D`) such that every `D : ℕ → Fin j` mapping `X` into `S` admits a valid extension
  `τ'` making some `Ψ d` accept some `x ∈ [M, L)` within fuel `L`
  (`exists_no_len_of_finite_avoidBlockTree`, `witness_of_no_len_avoidBlockTree`).
* If `avoidBlockTree j X S τ Ψ M` is infinite and `X` is an infinite member of a Scott set `𝒮`,
  then an infinite path through the tree coded in `𝒮` yields a color `r ∈ S` and an infinite subset
  `X' ⊆ X` in `𝒮` on which no valid extension of `τ r` makes `Ψ r` accept any `x ≥ M`
  (`exists_infinite_subset_mem_scottSet_of_infinite_avoidBlockTree`).

## Main definitions

* `TauCeti.ReverseMathematics.avoidBlockTree`: the binary tree of one-hot block encodings of
  colorings `X → S` forbidding acceptance of `x ∈ [M, L)` within fuel `L = w.length / j` along
  valid one-bit-monotonic extensions `τ'` of `τ d` of length `≤ L`.

## Main results

* `TauCeti.ReverseMathematics.mem_avoidBlockTree_iff`: membership characterization of
  `avoidBlockTree` using standard list operations.
* `TauCeti.ReverseMathematics.isTree_avoidBlockTree`: `avoidBlockTree` is downward closed under
  prefixes.
* `TauCeti.ReverseMathematics.turingReducible_encodeTree_avoidBlockTree`: `avoidBlockTree` is
  Turing reducible to its reservoir `X`.
* `TauCeti.ReverseMathematics.exists_no_len_of_finite_avoidBlockTree`,
  `TauCeti.ReverseMathematics.witness_of_no_len_avoidBlockTree`: finite-tree forcing witnesses.
* `TauCeti.ReverseMathematics.exists_infinite_subset_mem_scottSet_of_infinite_avoidBlockTree`:
  infinite-tree refinement inside a Scott set.

## References

* D. D. Dzhafarov and C. Mummert, *Reverse Mathematics: Problems, Reductions, and Proofs*,
  Theory and Applications of Computability, Springer, 2022, Proposition 4.4.6.
* D. D. Dzhafarov, L. Patey, R. Solomon, and L. B. Westrick, *Ramsey's theorem for singletons
  and strong computable reducibility*, Proc. Amer. Math. Soc. 145 (2017), no. 3, 1343–1355.
-/

public section

namespace TauCeti.ReverseMathematics

open TauCeti.ArithmeticalHierarchy TauCeti.Oracle.Single TauCeti.SecondOrderArithmetic

/-! ### One-hot block encodings -/

private def oneHot (j d : ℕ) : List Bool :=
  (List.range j).map fun t => decide (t = d)

@[simp]
private theorem length_oneHot (j d : ℕ) : (oneHot j d).length = j := by
  simp [oneHot]

private theorem getElem_oneHot {j d t : ℕ} (ht : t < j) :
    (oneHot j d)[t]'(by simpa using ht) = decide (t = d) := by
  simp [oneHot]

private theorem idxOf_true_oneHot {j d : ℕ} (hd : d < j) :
    (oneHot j d).idxOf true = d := by
  have hlen : (oneHot j d).length = j := length_oneHot j d
  have hmem : true ∈ oneHot j d := List.mem_of_getElem (i := d) (h := by omega)
    (by rw [getElem_oneHot hd]; simp)
  have hlt : (oneHot j d).idxOf true < j := by
    have := List.idxOf_lt_length_of_mem hmem
    rwa [hlen] at this
  have hget : (oneHot j d)[(oneHot j d).idxOf true]'(by omega) = true :=
    List.getElem_idxOf (by rw [hlen]; exact hlt)
  rw [getElem_oneHot hlt, decide_eq_true_eq] at hget
  exact hget

private def blockAt (j : ℕ) (w : List Bool) (i : ℕ) : List Bool :=
  (w.drop (i * j)).take j

private theorem blockAt_eq_of_prefix {j : ℕ} {u v : List Bool} (huv : u <+: v)
    {i : ℕ} (hi : i < u.length / j) :
    blockAt j u i = blockAt j v i := by
  obtain ⟨t, rfl⟩ := huv
  have hle : i * j + j ≤ u.length := by
    have : (i + 1) * j ≤ u.length :=
      (Nat.mul_le_mul_right j (Nat.succ_le_of_lt hi)).trans (Nat.div_mul_le_self _ _)
    linarith
  simp only [blockAt, List.drop_append_of_le_length (by omega : i * j ≤ u.length)]
  rw [List.take_append_of_le_length (by rw [List.length_drop]; omega)]

private theorem length_flatMap_oneHot (j : ℕ) (g : ℕ → ℕ) (L : ℕ) :
    ((List.range L).flatMap fun i => oneHot j (g i)).length = L * j := by
  simp [List.length_flatMap, List.map_const']

private theorem blockAt_flatMap_oneHot {j : ℕ} {g : ℕ → ℕ} {L i : ℕ} (hi : i < L) :
    blockAt j ((List.range L).flatMap fun r => oneHot j (g r)) i = oneHot j (g i) := by
  let M := (List.range L).map fun r => oneHot j (g r)
  have hMlen : M.map List.length = List.replicate L j := by
    simp [M, Function.comp_def]
  have h := List.drop_take_succ_flatten_eq_getElem M i (by simpa [M] using hi)
  simp only [hMlen, List.take_replicate, List.sum_replicate, smul_eq_mul,
    Nat.min_eq_left hi.le, Nat.min_eq_left (Nat.succ_le_of_lt hi), List.drop_take] at h
  have hsub : (i + 1) * j - i * j = j := by rw [Nat.succ_mul, Nat.add_sub_cancel_left]
  rw [hsub] at h
  simpa [blockAt, List.flatMap_def, M, hi] using h

private theorem blockAt_initialSegment {j L i : ℕ} {f : ℕ → Bool} (hi : i < L) :
    blockAt j (Descriptive.Tree.initialSegment f (L * j)) i =
      List.ofFn fun t : Fin j => f (i * j + t.val) := by
  have hmul : i * j + j ≤ L * j := by
    have := Nat.mul_le_mul_right j (Nat.succ_le_of_lt hi)
    linarith
  apply List.ext_getElem
  · simp [blockAt, Descriptive.Tree.length_initialSegment]
    omega
  · intro t ht1 ht2
    simp [blockAt, Descriptive.Tree.initialSegment_def]

/-! ### The block-avoidance binary tree -/

open scoped Classical in
/-- The binary tree of one-hot `j`-bit block encodings of colorings `X → S` that forbid every
program `Ψ d` (`d ∈ S`) from outputting `1` at any `x ∈ [M, L)` within fuel `L = w.length / j`
from a valid one-bit-monotonic extension `τ'` of `τ d` of length `≤ L`. -/
def avoidBlockTree (j : ℕ) (X : Set ℕ) (S : Finset (Fin j))
    (τ : Fin j → List Bool) (Ψ : Fin j → Code) (M : ℕ) : Set (List Bool) :=
  {w | (∀ i < w.length / j, ∃ d ∈ S,
          (w.drop (i * j)).take j = (List.range j).map fun t => decide (t = d.val)) ∧
       (∃ d ∈ S, w.drop ((w.length / j) * j) <+: (List.range j).map fun t => decide (t = d.val)) ∧
       ∀ d ∈ S, ∀ τ' : List Bool, τ'.length ≤ w.length / j →
         (τ d <+: τ' ∧ ∀ y < τ'.length, (τ d).length ≤ y → τ'.getD y false = true →
           y ∈ X ∧ ((w.drop (Nat.count (· ∈ X) y * j)).take j).idxOf true = d.val) →
         ∀ x < w.length / j, M ≤ x →
           ¬ Code.AgreesAt (Code.bitAnswers τ') (w.length / j) (Ψ d) (fun _ => 1) x}

open scoped Classical in
/-- Membership characterization of `avoidBlockTree` in terms of standard list operations. -/
theorem mem_avoidBlockTree_iff {j : ℕ} {X : Set ℕ} {S : Finset (Fin j)}
    {τ : Fin j → List Bool} {Ψ : Fin j → Code} {M : ℕ} {w : List Bool} :
    w ∈ avoidBlockTree j X S τ Ψ M ↔
      (∀ i < w.length / j, ∃ d ∈ S,
        (w.drop (i * j)).take j = (List.range j).map fun t => decide (t = d.val)) ∧
      (∃ d ∈ S, w.drop ((w.length / j) * j) <+: (List.range j).map fun t => decide (t = d.val)) ∧
      ∀ d ∈ S, ∀ τ' : List Bool, τ'.length ≤ w.length / j →
        (τ d <+: τ' ∧ ∀ y < τ'.length, (τ d).length ≤ y → τ'.getD y false = true →
          y ∈ X ∧ ((w.drop (Nat.count (· ∈ X) y * j)).take j).idxOf true = d.val) →
        ∀ x < w.length / j, M ≤ x →
          ¬ Code.AgreesAt (Code.bitAnswers τ') (w.length / j) (Ψ d) (fun _ => 1) x :=
  Iff.rfl

open scoped Classical in
private theorem mem_avoidBlockTree_iff_blockAt {j : ℕ} {X : Set ℕ} {S : Finset (Fin j)}
    {τ : Fin j → List Bool} {Ψ : Fin j → Code} {M : ℕ} {w : List Bool} :
    w ∈ avoidBlockTree j X S τ Ψ M ↔
      (∀ i < w.length / j, ∃ d ∈ S, blockAt j w i = oneHot j d.val) ∧
      (∃ d ∈ S, w.drop ((w.length / j) * j) <+: oneHot j d.val) ∧
      ∀ d ∈ S, ∀ τ' : List Bool, τ'.length ≤ w.length / j →
        (τ d <+: τ' ∧ ∀ y < τ'.length, (τ d).length ≤ y → τ'.getD y false = true →
          y ∈ X ∧ (blockAt j w (Nat.count (· ∈ X) y)).idxOf true = d.val) →
        ∀ x < w.length / j, M ≤ x →
          ¬ Code.AgreesAt (Code.bitAnswers τ') (w.length / j) (Ψ d) (fun _ => 1) x :=
  Iff.rfl

open scoped Classical in
/-- `avoidBlockTree` is downward closed under prefixes whenever `1 ≤ j`. -/
theorem isTree_avoidBlockTree {j : ℕ} (hj : 1 ≤ j) (X : Set ℕ) (S : Finset (Fin j))
    (τ : Fin j → List Bool) (Ψ : Fin j → Code) (M : ℕ) :
    IsTree (avoidBlockTree j X S τ Ψ M) := by
  refine isTree_iff.2 fun w b hwb => ?_
  rw [mem_avoidBlockTree_iff_blockAt] at hwb ⊢
  obtain ⟨hblocks, htrail, havoid⟩ := hwb
  have hleL : w.length / j ≤ (w ++ [b]).length / j := Nat.div_le_div_right (by simp)
  refine ⟨fun i hi => ?_, ?_, fun d hd τ' hlen ⟨hp, hnew⟩ x hx hMx hag => ?_⟩
  · rw [blockAt_eq_of_prefix (List.prefix_append w [b]) hi]
    exact hblocks i (hi.trans_le hleL)
  · by_cases heq : w.length / j = (w ++ [b]).length / j
    · obtain ⟨d, hd, hp⟩ := htrail
      rw [← heq, List.drop_append_of_le_length (Nat.div_mul_le_self _ _)] at hp
      exact ⟨d, hd, (List.prefix_append _ _).trans hp⟩
    · have hlt : w.length / j < (w ++ [b]).length / j := Nat.lt_of_le_of_ne hleL heq
      obtain ⟨d, hd, hb⟩ := hblocks (w.length / j) hlt
      have hmul : (w.length / j) * j ≤ w.length := Nat.div_mul_le_self _ _
      have hlt_rem : w.length < w.length / j * j + j :=
        Nat.lt_div_mul_add (Nat.lt_of_lt_of_le Nat.zero_lt_one hj)
      have hlen_app : (w.drop ((w.length / j) * j) ++ [b]).length ≤ j := by
        rw [List.length_append, List.length_singleton, List.length_drop]
        have hadd : (w.length - w.length / j * j + 1) + w.length / j * j ≤ j + w.length / j * j :=
          by rw [Nat.add_right_comm, Nat.sub_add_cancel hmul]; linarith [hlt_rem]
        exact Nat.le_of_add_le_add_right hadd
      refine ⟨d, hd, ?_⟩
      rw [← hb, blockAt, List.drop_append_of_le_length hmul, List.take_of_length_le hlen_app]
      exact List.prefix_append _ _
  · refine havoid d hd τ' (hlen.trans hleL) ⟨hp, fun y hy1 hy2 hy3 => ?_⟩ x
      (hx.trans_le hleL) hMx (Code.agreesAt_bitAnswers_of_prefix_of_le List.prefix_rfl hleL hag)
    obtain ⟨hyX, hblk⟩ := hnew y hy1 hy2 hy3
    have hr : Nat.count (· ∈ X) y < w.length / j := (Nat.count_le _).trans_lt (hy1.trans_le hlen)
    exact ⟨hyX, by rw [← blockAt_eq_of_prefix (List.prefix_append w [b]) hr]; exact hblk⟩

/-! ### Relative computability of `avoidBlockTree` -/

private theorem primrec_idxOf_blockAt (j : ℕ) :
    Primrec fun q : List Bool × ℕ => (blockAt j q.1 q.2).idxOf true :=
  Primrec.list_idxOf.comp (Primrec.const true)
    (Primrec.list_take.comp (Primrec.const j)
      (Primrec.list_drop.comp (Primrec.nat_mul.comp Primrec.snd (Primrec.const j)) Primrec.fst))

private theorem isSigma_zero_blockValid {j : ℕ} (X : Set ℕ) (S : Finset (Fin j)) :
    IsSigma X 0 fun w : List Bool =>
      ∀ i < w.length / j, ∃ d ∈ S, blockAt j w i = oneHot j d.val := by
  have hblk : Primrec fun p : List Bool × ℕ => blockAt j p.1 p.2 :=
    Primrec.list_take.comp (Primrec.const j)
      (Primrec.list_drop.comp (Primrec.nat_mul.comp Primrec.snd (Primrec.const j)) Primrec.fst)
  have hsig : IsSigma X 0 fun p : List Bool × ℕ =>
      ∃ d ∈ S, blockAt j p.1 p.2 = oneHot j d.val :=
    IsSigma.exists_mem_finset fun d _ =>
      isSigma_zero_iff.2 ⟨_, (Primrec.eq.comp hblk
        (Primrec.const (oneHot j d.val))).decide.computableIn, fun _ => decide_eq_true_iff⟩
  exact hsig.forall_lt
    ((Primrec.nat_div.comp Primrec.list_length (Primrec.const j)).computableIn)

private theorem isSigma_zero_trailValid {j : ℕ} (X : Set ℕ) (S : Finset (Fin j)) :
    IsSigma X 0 fun w : List Bool => ∃ d ∈ S, w.drop ((w.length / j) * j) <+: oneHot j d.val := by
  have htr : Primrec fun w : List Bool => w.drop ((w.length / j) * j) :=
    Primrec.list_drop.comp
      (Primrec.nat_mul.comp (Primrec.nat_div.comp Primrec.list_length (Primrec.const j))
        (Primrec.const j)) Primrec.id
  exact IsSigma.exists_mem_finset fun d _ =>
    isSigma_zero_iff.2 ⟨_, (List.primrecRel_isPrefix.comp htr
      (Primrec.const (oneHot j d.val))).decide.computableIn, fun _ => decide_eq_true_iff⟩

open scoped Classical in
private theorem isSigma_zero_blockIdxEq {j : ℕ} (X : Set ℕ) (d : ℕ) :
    IsSigma X 0 fun q : List Bool × ℕ =>
      (blockAt j q.1 (Nat.count (· ∈ X) q.2)).idxOf true = d := by
  have hbase : IsSigma X 0 fun r : List Bool × ℕ => (blockAt j r.1 r.2).idxOf true = d :=
    isSigma_zero_iff.2 ⟨fun r => (blockAt j r.1 r.2).idxOf true == d,
      (Primrec.beq.comp (primrec_idxOf_blockAt j) (Primrec.const d)).computableIn,
      fun _ => beq_iff_eq⟩
  have hfst : ComputableIn {X.oracle} (Prod.fst : List Bool × ℕ → List Bool) := ComputableIn.fst
  have hrank : ComputableIn {X.oracle} fun q : List Bool × ℕ => Nat.count (· ∈ X) q.2 :=
    (TuringReducible.refl X.oracle).computableIn_count.comp ComputableIn.snd
  exact hbase.preimage (hfst.pair hrank)

open scoped Classical in
private theorem isSigma_zero_isValidExt {j : ℕ} (X : Set ℕ) (τ₀ : List Bool) (d : ℕ) :
    IsSigma X 0 fun p : List Bool × List Bool =>
      τ₀ <+: p.2 ∧ ∀ y < p.2.length, τ₀.length ≤ y → p.2.getD y false = true →
        y ∈ X ∧ (blockAt j p.1 (Nat.count (· ∈ X) y)).idxOf true = d := by
  have hge : IsSigma X 0 fun p : (List Bool × List Bool) × ℕ => τ₀.length ≤ p.2 :=
    (isSigma_zero_iff.2 ⟨fun n : ℕ => decide (τ₀.length ≤ n),
      (Primrec.nat_le.comp (Primrec.const τ₀.length) Primrec.id).decide.computableIn,
      fun _ => decide_eq_true_iff⟩).preimage Primrec.snd.computableIn
  have hget : IsSigma X 0 fun p : (List Bool × List Bool) × ℕ => p.1.2.getD p.2 false = true :=
    (isSigma_zero_iff.2 ⟨fun q : List Bool × ℕ => q.1.getD q.2 false,
      (Primrec.list_getD false).computableIn, fun _ => Iff.rfl⟩).preimage
      ((Primrec.snd.comp Primrec.fst).pair Primrec.snd).computableIn
  have hmemX : IsSigma X 0 fun p : (List Bool × List Bool) × ℕ => p.2 ∈ X :=
    (isSigma_zero_mem_iff_turingReducible.2 (TuringReducible.refl X.oracle)).preimage
      Primrec.snd.computableIn
  have hdeq : IsSigma X 0 fun p : (List Bool × List Bool) × ℕ =>
      (blockAt j p.1.1 (Nat.count (· ∈ X) p.2)).idxOf true = d :=
    (isSigma_zero_blockIdxEq (j := j) X d).preimage
      ((Primrec.fst.comp Primrec.fst).pair Primrec.snd).computableIn
  have hbit : IsSigma X 0 fun p : (List Bool × List Bool) × ℕ =>
      τ₀.length ≤ p.2 → p.1.2.getD p.2 false = true →
        p.2 ∈ X ∧ (blockAt j p.1.1 (Nat.count (· ∈ X) p.2)).idxOf true = d :=
    IsSigma.imp (isPi_zero_iff.2 hge) (IsSigma.imp (isPi_zero_iff.2 hget) (hmemX.and hdeq))
  have hpref : IsSigma X 0 fun p : List Bool × List Bool => τ₀ <+: p.2 :=
    isSigma_zero_iff.2 ⟨fun p => decide (τ₀ <+: p.2),
      (List.primrecRel_isPrefix.comp (Primrec.const τ₀) Primrec.snd).decide.computableIn,
      fun _ => decide_eq_true_iff⟩
  exact hpref.and (hbit.forall_lt (Primrec.list_length.comp Primrec.snd).computableIn)

private theorem isSigma_zero_noAgrees {j : ℕ} (X : Set ℕ) (ψ : Code) (M : ℕ) :
    IsSigma X 0 fun p : List Bool × List Bool =>
      ∀ x < p.1.length / j, M ≤ x →
        ¬ Code.AgreesAt (Code.bitAnswers p.2) (p.1.length / j) ψ (fun _ => 1) x := by
  have hL : ComputableIn {X.oracle} fun w : List Bool => w.length / j :=
    (Primrec.nat_div.comp Primrec.list_length (Primrec.const j)).computableIn
  have hag : PrimrecPred fun q : (List Bool × List Bool) × ℕ =>
      M ≤ q.2 ∧ Code.AgreesAt (Code.bitAnswers q.1.2) (q.1.1.length / j) ψ (fun _ => 1) q.2 :=
    (Primrec.nat_le.comp (Primrec.const M) Primrec.snd).and
      ((Code.primrecPred_agreesAt Code.primrec₂_bitAnswers (Primrec.const 1).to₂).comp
        (((Primrec.snd.comp Primrec.fst).pair
          ((Primrec.nat_div.comp (Primrec.list_length.comp (Primrec.fst.comp Primrec.fst))
            (Primrec.const j)).pair (Primrec.const ψ))).pair Primrec.snd))
  exact ((isSigma_zero_iff.2 ⟨fun q => decide (¬ (M ≤ q.2 ∧
      Code.AgreesAt (Code.bitAnswers q.1.2) (q.1.1.length / j) ψ (fun _ => 1) q.2)),
    hag.not.decide.computableIn, fun _ => decide_eq_true_iff⟩).forall_lt
    (hL.comp ComputableIn.fst)).of_eq fun _ => by simp only [not_and]

open scoped Classical in
private theorem isSigma_zero_avoidOne {j : ℕ} (X : Set ℕ) (τ₀ : List Bool) (ψ : Code)
    (d M : ℕ) :
    IsSigma X 0 fun w : List Bool =>
      ∀ τ' : List Bool, τ'.length ≤ w.length / j →
        (τ₀ <+: τ' ∧ ∀ y < τ'.length, τ₀.length ≤ y → τ'.getD y false = true →
          y ∈ X ∧ (blockAt j w (Nat.count (· ∈ X) y)).idxOf true = d) →
        ∀ x < w.length / j, M ≤ x →
          ¬ Code.AgreesAt (Code.bitAnswers τ') (w.length / j) ψ (fun _ => 1) x := by
  have hL : ComputableIn {X.oracle} fun w : List Bool => w.length / j :=
    (Primrec.nat_div.comp Primrec.list_length (Primrec.const j)).computableIn
  have hbody : IsSigma X 0 fun p : List Bool × List Bool =>
      (τ₀ <+: p.2 ∧ ∀ y < p.2.length, τ₀.length ≤ y → p.2.getD y false = true →
        y ∈ X ∧ (blockAt j p.1 (Nat.count (· ∈ X) y)).idxOf true = d) →
      ∀ x < p.1.length / j, M ≤ x →
        ¬ Code.AgreesAt (Code.bitAnswers p.2) (p.1.length / j) ψ (fun _ => 1) x :=
    IsSigma.imp (isPi_zero_iff.2 (isSigma_zero_isValidExt (j := j) X τ₀ d))
      (isSigma_zero_noAgrees (j := j) X ψ M)
  have hlen_lists : Primrec fun p : List Bool × ℕ => List.allBoolLists p.2 :=
    Primrec.list_allBoolLists.comp Primrec.snd
  have hstep := (hbody.preimage ((ComputableIn.fst.comp ComputableIn.fst).pair
    ((Primrec.list_getD []).computableIn.comp
      ((hlen_lists.computableIn.comp ComputableIn.fst).pair ComputableIn.snd)))).forall_lt
    (Primrec.list_length.computableIn.comp hlen_lists.computableIn)
  have hstep' : IsSigma X 0 fun p : List Bool × ℕ =>
      ∀ τ' : List Bool, τ'.length = p.2 →
        (τ₀ <+: τ' ∧ ∀ y < τ'.length, τ₀.length ≤ y → τ'.getD y false = true →
          y ∈ X ∧ (blockAt j p.1 (Nat.count (· ∈ X) y)).idxOf true = d) →
        ∀ x < p.1.length / j, M ≤ x →
          ¬ Code.AgreesAt (Code.bitAnswers τ') (p.1.length / j) ψ (fun _ => 1) x :=
    hstep.of_eq fun p => by
      simp only [← List.mem_allBoolLists, List.forall_mem_iff_getElem]
      exact forall_congr' fun i => forall_congr' fun hi => by rw [List.getD_eq_getElem _ _ hi]
  exact (hstep'.forall_le hL).of_eq fun w =>
    ⟨fun hw τ' hlen => hw τ'.length hlen τ' rfl,
     fun hw l hl τ' hlen => hw τ' (hlen ▸ hl)⟩

/-- `avoidBlockTree` is Turing reducible to its reservoir `X`. -/
theorem turingReducible_encodeTree_avoidBlockTree {j : ℕ} (X : Set ℕ)
    (S : Finset (Fin j)) (τ : Fin j → List Bool) (Ψ : Fin j → Code) (M : ℕ) :
    TuringReducible (encodeTree (avoidBlockTree j X S τ Ψ M)).oracle X.oracle :=
  turingReducible_encodeTree_iff.2
    ((isSigma_zero_blockValid X S).and
      ((isSigma_zero_trailValid X S).and
        (IsSigma.forall_mem_finset fun d _ =>
          isSigma_zero_avoidOne (j := j) X (τ d) (Ψ d) d.val M)))

/-! ### Finite-tree witnesses and infinite-tree refinement -/

/-- A finite `avoidBlockTree` contains no word of length `L * j` for some `L : ℕ`. -/
theorem exists_no_len_of_finite_avoidBlockTree {j : ℕ} (hj : 1 ≤ j)
    {X : Set ℕ} {S : Finset (Fin j)} {τ : Fin j → List Bool} {Ψ : Fin j → Code} {M : ℕ}
    (hfin : (avoidBlockTree j X S τ Ψ M).Finite) :
    ∃ L : ℕ, ∀ w : List Bool, w.length = L * j → w ∉ avoidBlockTree j X S τ Ψ M := by
  obtain ⟨B, hB⟩ := (hfin.image List.length).bddAbove
  refine ⟨B + 1, fun w hw hmem => ?_⟩
  have hle : w.length ≤ B := hB ⟨w, hmem, rfl⟩
  have : B + 1 ≤ (B + 1) * j := Nat.le_mul_of_pos_right _ (by omega)
  omega

open scoped Classical in
/-- If `X` is infinite (`X.Infinite`) and no word of length `L * j` lies in `avoidBlockTree`,
then every coloring `D : ℕ → Fin j` mapping `X` into `S` admits a valid extension `τ'` forcing
some `Ψ d` to accept some `x ∈ [M, L)` within fuel `L`. -/
theorem witness_of_no_len_avoidBlockTree {j L : ℕ} (hj : 1 ≤ j)
    {X : Set ℕ} (hX : X.Infinite) {S : Finset (Fin j)} {τ : Fin j → List Bool}
    {Ψ : Fin j → Code} {M : ℕ} {D : ℕ → Fin j} (hDS : ∀ y ∈ X, D y ∈ S)
    (hno : ∀ w : List Bool, w.length = L * j → w ∉ avoidBlockTree j X S τ Ψ M) :
    ∃ d ∈ S, ∃ τ' : List Bool, τ d <+: τ' ∧
      (∀ y < τ'.length, (τ d).length ≤ y → τ'.getD y false = true → y ∈ X ∧ D y = d) ∧
      ∃ x < L, M ≤ x ∧ Code.AgreesAt (Code.bitAnswers τ') L (Ψ d) (fun _ => 1) x := by
  let g : ℕ → ℕ := fun i => (D (Nat.nth (· ∈ X) i)).val
  let w : List Bool := (List.range L).flatMap fun i => oneHot j (g i)
  have hwlen : w.length = L * j := length_flatMap_oneHot j g L
  have hdiv : w.length / j = L := by rw [hwlen, Nat.mul_div_cancel _ (by omega)]
  have hblk : ∀ i < w.length / j, ∃ d ∈ S, blockAt j w i = oneHot j d.val := fun i hi =>
    ⟨D (Nat.nth (· ∈ X) i), hDS _ (Nat.nth_mem_of_infinite hX i),
      blockAt_flatMap_oneHot (hdiv ▸ hi)⟩
  have htrail : ∃ d ∈ S, w.drop ((w.length / j) * j) <+: oneHot j d.val :=
    ⟨D (Nat.nth (· ∈ X) 0), hDS _ (Nat.nth_mem_of_infinite hX 0), by
      rw [hdiv, ← hwlen, List.drop_length]; exact List.nil_prefix⟩
  have hfail : ¬ ∀ d ∈ S, ∀ τ' : List Bool, τ'.length ≤ L →
      (τ d <+: τ' ∧ ∀ y < τ'.length, (τ d).length ≤ y → τ'.getD y false = true →
        y ∈ X ∧ (blockAt j w (Nat.count (· ∈ X) y)).idxOf true = d.val) →
      ∀ x < L, M ≤ x → ¬ Code.AgreesAt (Code.bitAnswers τ') L (Ψ d) (fun _ => 1) x :=
    fun hall => hno w hwlen
      (mem_avoidBlockTree_iff_blockAt.2 ⟨hblk, htrail, by simpa [hdiv] using hall⟩)
  push Not at hfail
  obtain ⟨d, hdS, τ', hlen, ⟨hpref, hnew⟩, x, hxL, hMx, hag⟩ := hfail
  refine ⟨d, hdS, τ', hpref, fun y hy1 hy2 hy3 => ?_, x, hxL, hMx, hag⟩
  obtain ⟨hyX, hidx⟩ := hnew y hy1 hy2 hy3
  have hrL : Nat.count (· ∈ X) y < L := (Nat.count_le _).trans_lt (hy1.trans_le hlen)
  rw [blockAt_flatMap_oneHot hrL] at hidx
  have hgy : g (Nat.count (· ∈ X) y) = (D y).val := by simp [g, Nat.nth_count hyX]
  rw [hgy, idxOf_true_oneHot (D y).isLt] at hidx
  exact ⟨hyX, Fin.ext hidx⟩

open scoped Classical in
private theorem mem_scottSet_blockFiber {j : ℕ} {𝒮 : Set (Set ℕ)} (h𝒮 : IsScottSet 𝒮)
    {X : Set ℕ} (hX𝒮 : X ∈ 𝒮) {f : ℕ → Bool} (hf𝒮 : pathSet f ∈ 𝒮) (r : Fin j) :
    {y ∈ X | (List.ofFn fun t : Fin j => f (Nat.count (· ∈ X) y * j + t.val)).idxOf true = r.val}
      ∈ 𝒮 := by
  let Z := (pathSet f).join X
  let δ : ℕ → ℕ := fun i => (List.ofFn fun t : Fin j => f (i * j + t.val)).idxOf true
  have hmap_f : ComputableIn {Z.oracle} f :=
    (turingReducible_pathSet_iff_computableIn f Z).1 Set.turingReducible_join_left
  have hlist : ComputableIn {Z.oracle} fun i : ℕ => (List.range j).map fun t => f (i * j + t) :=
    (ComputableIn₂.list_range_map (f := fun i t => f (i * j + t))
      (hmap_f.comp (Primrec.nat_add.computableIn.comp
        ((Primrec.nat_mul.computableIn.comp
          (ComputableIn.fst.pair (ComputableIn.const j))).pair ComputableIn.snd)))).comp
      (ComputableIn.id.pair (ComputableIn.const j))
  have hδ_comp : ComputableIn {Z.oracle} δ := by
    have hidx := (Primrec.list_idxOf.comp (Primrec.const true) Primrec.id).computableIn.comp hlist
    exact hidx.of_eq fun i => congrArg Part.some <| congrArg (List.idxOf true) <|
      List.ext_getElem (by simp) (fun _ _ _ => by simp)
  have hsig : IsSigma Z 0 fun y => y ∈ X ∧ δ (Nat.count (· ∈ X) y) = r.val :=
    (isSigma_zero_mem_iff_turingReducible.2 Set.turingReducible_join_right).and
      (isSigma_zero_iff.2 ⟨_, Primrec.beq.computableIn.comp
        ((hδ_comp.comp Set.turingReducible_join_right.computableIn_count).pair
          (ComputableIn.const r.val)), fun _ => by simp⟩)
  exact h𝒮.mem_of_turingReducible (h𝒮.join_mem hf𝒮 hX𝒮)
    (isSigma_zero_mem_iff_turingReducible.1 hsig)

open scoped Classical in
/-- An infinite `avoidBlockTree` over an infinite set `X ∈ 𝒮` (`X.Infinite`, for a Scott set `𝒮`)
yields a color `r ∈ S` and an infinite subset `X' ⊆ X` in `𝒮` on which no valid extension of `τ r`
makes `Ψ r` accept any `x ≥ M`. -/
theorem exists_infinite_subset_mem_scottSet_of_infinite_avoidBlockTree {j : ℕ} (hj : 1 ≤ j)
    {𝒮 : Set (Set ℕ)} (h𝒮 : IsScottSet 𝒮) {X : Set ℕ} (hX𝒮 : X ∈ 𝒮) (hX : X.Infinite)
    {S : Finset (Fin j)} {τ : Fin j → List Bool} {Ψ : Fin j → Code} {M : ℕ}
    (hinf : IsInfiniteBinaryTree (avoidBlockTree j X S τ Ψ M)) :
    ∃ r ∈ S, ∃ X' ⊆ X, X' ∈ 𝒮 ∧ X'.Infinite ∧
      ∀ τ' : List Bool, τ r <+: τ' →
        (∀ y < τ'.length, (τ r).length ≤ y → τ'.getD y false = true → y ∈ X') →
        ∀ fuel x : ℕ, M ≤ x → ¬ Code.AgreesAt (Code.bitAnswers τ') fuel (Ψ r) (fun _ => 1) x := by
  obtain ⟨f, hf, hf𝒮⟩ := h𝒮.has_path_of_turingReducible hX𝒮 hinf
    (turingReducible_encodeTree_avoidBlockTree X S τ Ψ M)
  let δ : ℕ → ℕ := fun i => (List.ofFn fun t : Fin j => f (i * j + t.val)).idxOf true
  have hδ_mem : ∀ i : ℕ, ∃ d ∈ S, δ i = d.val := fun i => by
    have hw := mem_avoidBlockTree_iff_blockAt.1 (isPath_iff.1 hf ((i + 1) * j))
    have hwdiv : (Descriptive.Tree.initialSegment f ((i + 1) * j)).length / j = i + 1 := by
      simp [Descriptive.Tree.length_initialSegment, Nat.mul_div_cancel _ (by omega : 0 < j)]
    obtain ⟨d, hdS, hblk⟩ := hw.1 i (by omega)
    exact ⟨d, hdS, by simp only [δ, ← blockAt_initialSegment (Nat.lt_succ_self i), hblk,
      idxOf_true_oneHot d.isLt]⟩
  obtain ⟨_, ⟨r, hrS, rfl⟩, hrinf⟩ := hX.exists_infinite_fiber_of_mapsTo
    (f := fun y => δ (Nat.count (· ∈ X) y)) (T := Fin.val '' (S : Set (Fin j)))
    (fun y _ => by
      obtain ⟨d, hdS, hdeq⟩ := hδ_mem (Nat.count (· ∈ X) y)
      exact ⟨d, hdS, hdeq.symm⟩)
    (S.finite_toSet.image Fin.val)
  let part := {y ∈ X | δ (Nat.count (· ∈ X) y) = r.val}
  refine ⟨r, hrS, part, fun _ h => h.1, mem_scottSet_blockFiber h𝒮 hX𝒮 hf𝒮 r, hrinf,
    fun τ' hpref hnew fuel x hMx hag => ?_⟩
  let L := max (max τ'.length fuel) (x + 1)
  have hw := mem_avoidBlockTree_iff_blockAt.1 (isPath_iff.1 hf (L * j))
  have hwdiv : (Descriptive.Tree.initialSegment f (L * j)).length / j = L := by
    simp [Descriptive.Tree.length_initialSegment, Nat.mul_div_cancel _ (by omega : 0 < j)]
  refine hw.2.2 r hrS τ' (by rw [hwdiv]; omega) ⟨hpref, fun y hy1 hy2 hy3 => ?_⟩
    x (by rw [hwdiv]; omega) hMx
    (Code.agreesAt_bitAnswers_of_prefix_of_le List.prefix_rfl (by rw [hwdiv]; omega) hag)
  obtain ⟨hyX, hδy⟩ := hnew y hy1 hy2 hy3
  have hrL : Nat.count (· ∈ X) y < L := (Nat.count_le _).trans_lt (by omega)
  exact ⟨hyX, by rw [blockAt_initialSegment hrL]; exact hδy⟩

end TauCeti.ReverseMathematics
