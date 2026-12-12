/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.Combinatorics.Enumerative.PermutationPattern
import Mathlib.Combinatorics.Enumerative.Catalan.Tree
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Tactic.FinCases

/-!
# `231`-avoiding permutations

The permutations of `Fin n` avoiding the pattern `231` (`Equiv.Perm.ContainsPattern`, with
`231 = finRotate 3`) are counted by the Catalan number `Cₙ`. A
`231`-avoider is `α m β` with its maximum `m` in the middle, every entry of `α` below every entry
of `β`, and `α`, `β` themselves `231`-avoiding; recursively this is a binary tree with `n` nodes,
and Mathlib counts those by `Cₙ` (`treesOfNumNodesEq_card_eq_catalan`). Reversal `σ ↦ σ ∘ rev`,
complement `σ ↦ rev ∘ σ` and inversion `σ ↦ σ⁻¹` carry `231` to `132`, `213` and `312`, which
are therefore avoided by `Cₙ` permutations too.

## Main results

* `TauCeti.card_avoids_231`: exactly `Cₙ` permutations of `Fin n` avoid `231`.
* `TauCeti.card_avoids_132`, `TauCeti.card_avoids_213`, `TauCeti.card_avoids_312`: the same for
  the patterns `132`, `213` and `312`.

The count is adapted from B. Braams, `lean-COMB`, `COMB/Catalan/Families.lean`
(<https://github.com/bjbraams/lean-COMB>), where avoidance of `231` is defined by positions.

## References

* R. P. Stanley, *Catalan Numbers*, Cambridge University Press, 2015, Chapter 2, item 116,
  p. 37, which counts the `312`-avoiders, with the bijection to the `231`-avoiders in the solution
  on p. 79.
-/

public section

open Finset

namespace TauCeti

section Avoids231

open scoped List

/-- A list `l` of natural numbers avoids `231` if it has no subsequence `[a, b, c]` with
`c < a < b`. -/
private def ListAvoids231 (l : List ℕ) : Prop :=
  ∀ a b c, [a, b, c] <+ l → ¬(c < a ∧ a < b)

/-- Avoidance passes to sublists. -/
private theorem ListAvoids231.sublist {l l' : List ℕ} (h : ListAvoids231 l') (hl : l <+ l') :
    ListAvoids231 l := fun a b c habc ↦ h a b c (habc.trans hl)

/-- Avoidance is invariant under adding a constant to all entries. -/
private theorem listAvoids231_map_add {l : List ℕ} (p : ℕ) :
    ListAvoids231 (l.map (· + p)) ↔ ListAvoids231 l := by
  constructor
  · intro h a b c habc hlt
    exact h (a + p) (b + p) (c + p) (by simpa using habc.map (· + p)) (by omega)
  · intro h a b c habc hlt
    obtain ⟨l', hl', heq⟩ := List.sublist_map_iff.mp habc
    rcases l' with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, l'⟩⟩⟩⟩ <;>
      simp only [List.map_nil, List.map_cons, List.cons.injEq, List.nil_eq, List.cons_ne_self,
        reduceCtorEq, and_false, and_true] at heq
    obtain ⟨rfl, rfl, rfl⟩ := heq
    exact h x y z hl' (by omega)

/-- `L ++ m :: R` avoids `231` when `L` and `R` do, `m` exceeds all entries, and every entry
of `L` is smaller than every entry of `R`. -/
private theorem listAvoids231_append {L R : List ℕ} {m : ℕ} (hL : ListAvoids231 L)
    (hR : ListAvoids231 R) (hLm : ∀ x ∈ L, x < m) (hRm : ∀ z ∈ R, z < m)
    (hLR : ∀ x ∈ L, ∀ z ∈ R, x < z) : ListAvoids231 (L ++ m :: R) := by
  intro a b c h ⟨hca, hab⟩
  obtain ⟨l1, l2, heq, h1, h2⟩ := List.sublist_append_iff.mp h
  have hmem : ∀ {x : ℕ} {l : List ℕ}, l <+ m :: R → x ∈ l → x = m ∨ x ∈ R := fun hl hx ↦
    List.mem_cons.mp (hl.subset hx)
  rcases l1 with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, l1⟩⟩⟩⟩
  · simp only [List.nil_append] at heq
    subst heq
    rcases List.sublist_cons_iff.mp h2 with h2 | ⟨r, hr, hr2⟩
    · exact hR a b c h2 ⟨hca, hab⟩
    · simp only [List.cons.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      have := hRm b (hr2.subset (by simp))
      omega
  · simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    have hx := hLm a (h1.subset (by simp))
    rcases hmem h2 (by simp : c ∈ [b, c]) with rfl | hc
    · omega
    · have := hLR a (h1.subset (by simp)) c hc
      omega
  · simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
    obtain ⟨rfl, rfl, rfl⟩ := heq
    have hx := hLm a (h1.subset (by simp))
    rcases hmem h2 (by simp : c ∈ [c]) with rfl | hc
    · omega
    · have := hLR a (h1.subset (by simp)) c hc
      omega
  · simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
    obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
    exact hL a b c h1 ⟨hca, hab⟩
  · simp at heq

/-- The `231`-avoiding permutation of `0, …, n - 1` encoded by a binary tree with `n` nodes:
the left subtree's permutation, then the maximum, then the right subtree's permutation shifted
above the left one. -/
private def treeList : BinaryTree Unit → List ℕ
  | .nil => []
  | .node _ l r => treeList l ++ (l.numNodes + r.numNodes) :: (treeList r).map (· + l.numNodes)

/-- `treeList b` is a permutation of `0, …, numNodes b - 1`. -/
private theorem treeList_perm : ∀ b : BinaryTree Unit, treeList b ~ List.range b.numNodes
  | .nil => by simp [treeList]
  | .node _ l r => by
    rw [treeList, BinaryTree.numNodes, List.range_succ, List.range_add, List.append_assoc]
    refine (treeList_perm l).append ?_
    refine List.Perm.trans ?_ (List.perm_append_singleton _ _).symm
    refine List.Perm.cons _ ?_
    rw [show (fun x ↦ l.numNodes + x) = (· + l.numNodes) from funext fun x ↦ add_comm _ _]
    exact (treeList_perm r).map _

/-- The entries of `treeList b` are the numbers below `numNodes b`. -/
private theorem mem_treeList {b : BinaryTree Unit} {x : ℕ} : x ∈ treeList b ↔ x < b.numNodes := by
  rw [(treeList_perm b).mem_iff, List.mem_range]

/-- `treeList b` avoids `231`. -/
private theorem listAvoids231_treeList : ∀ b : BinaryTree Unit, ListAvoids231 (treeList b)
  | .nil => by simp [treeList, ListAvoids231]
  | .node _ l r => by
    rw [treeList]
    refine listAvoids231_append (listAvoids231_treeList l)
      ((listAvoids231_map_add _).mpr (listAvoids231_treeList r)) ?_ ?_ ?_
    · intro x hx
      have := mem_treeList.mp hx
      omega
    · intro z hz
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
      have := mem_treeList.mp hy
      omega
    · intro x hx z hz
      obtain ⟨y, -, rfl⟩ := List.mem_map.mp hz
      have := mem_treeList.mp hx
      omega

/-- Distinct binary trees give distinct permutations. -/
private theorem treeList_injective : Function.Injective treeList := by
  intro b b' h
  induction b generalizing b' with
  | nil => cases b' <;> simp_all [treeList]
  | node _ l r ihl ihr =>
    cases b' with
    | nil => simp [treeList] at h
    | node _ l' r' =>
      have hn := congrArg List.length h
      simp only [(treeList_perm _).length_eq, List.length_range] at hn
      simp only [treeList] at h
      simp only [BinaryTree.numNodes] at hn
      rw [List.append_cons_inj_of_notMem (fun hm ↦ by have := mem_treeList.mp hm; omega)
        (fun hm ↦ by
          obtain ⟨y, hy, hy'⟩ := List.mem_map.mp hm
          have := mem_treeList.mp hy
          omega)] at h
      obtain ⟨h1, -, h3⟩ := h
      obtain rfl := ihl h1
      rw [ihr (List.map_injective_iff.mpr (add_left_injective _) h3)]

/-- If `L ++ m :: R` is a `231`-avoiding permutation of `0, …, m`, then `L` is a permutation of
`0, …, |L| - 1` and the entries of `R` lie in `[|L|, m)`. -/
private theorem perm_range_of_append_avoids {L R : List ℕ} {m : ℕ}
    (hl : L ++ m :: R ~ List.range (m + 1)) (hav : ListAvoids231 (L ++ m :: R)) :
    L ~ List.range L.length ∧ ∀ z ∈ R, L.length ≤ z ∧ z < m := by
  have hnd : (L ++ m :: R).Nodup := hl.nodup_iff.mpr List.nodup_range
  have hmem : ∀ x, x ∈ L ++ m :: R ↔ x < m + 1 := fun x ↦ by rw [hl.mem_iff, List.mem_range]
  rw [List.nodup_append, List.nodup_cons] at hnd
  obtain ⟨hLnd, ⟨hmR, -⟩, hdisj⟩ := hnd
  have hLm : ∀ x ∈ L, x < m := fun x hx ↦ by
    have h1 := (hmem x).mp (List.mem_append_left _ hx)
    have h2 : x ≠ m := fun h ↦ hdisj x hx m List.mem_cons_self h
    omega
  have hRm : ∀ z ∈ R, z < m := fun z hz ↦ by
    have h1 := (hmem z).mp (List.mem_append_right _ (List.mem_cons_of_mem _ hz))
    have h2 : z ≠ m := fun h ↦ hmR (h ▸ hz)
    omega
  have hLR : ∀ x ∈ L, ∀ z ∈ R, x < z := fun x hx z hz ↦ by
    by_contra hxz
    have hne : x ≠ z := fun h ↦ hdisj x hx z (List.mem_cons_of_mem _ hz) h
    have hsub : [x, m, z] <+ L ++ m :: R :=
      (List.singleton_sublist.mpr hx).append
        (List.cons_sublist_cons.mpr (List.singleton_sublist.mpr hz))
    exact hav x m z hsub ⟨by omega, hLm x hx⟩
  have hLp : L ~ List.range L.length := by
    refine (hLnd.subperm fun x hx ↦ ?_).perm_of_length_le (by simp)
    rw [List.mem_range]
    have hsub : List.range (x + 1) ⊆ L := fun y hy ↦ by
      rw [List.mem_range] at hy
      have := hLm x hx
      rcases List.mem_append.mp ((hmem y).mpr (by omega)) with h | h
      · exact h
      · rcases List.mem_cons.mp h with h | h
        · omega
        · have := hLR x hx y h
          omega
    have := (List.nodup_range.subperm hsub).length_le
    simp only [List.length_range] at this
    omega
  refine ⟨hLp, fun z hz ↦ ⟨?_, hRm z hz⟩⟩
  by_contra hzp
  exact hdisj z (hLp.mem_iff.mpr (List.mem_range.mpr (by omega))) z
    (List.mem_cons_of_mem _ hz) rfl

/-- Every `231`-avoiding permutation of `0, …, n - 1` is `treeList b` for a binary tree `b`
with `n` nodes. -/
private theorem exists_treeList (n : ℕ) : ∀ l : List ℕ, l ~ List.range n → ListAvoids231 l →
    ∃ b : BinaryTree Unit, b.numNodes = n ∧ treeList b = l := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro l hl hav
  rcases n with _ | m
  · exact ⟨.nil, rfl, by simpa [treeList] using hl.symm⟩
  obtain ⟨L, R, rfl⟩ := List.append_of_mem (hl.mem_iff.mpr (List.mem_range.mpr m.lt_add_one))
  obtain ⟨hLp, hR⟩ := perm_range_of_append_avoids hl hav
  have hRnd : R.Nodup :=
    ((hl.nodup_iff.mpr List.nodup_range).sublist (List.sublist_append_right _ _)).of_cons
  have hlen : L.length + R.length = m := by
    have := hl.length_eq
    simp only [List.length_append, List.length_cons, List.length_range] at this
    omega
  set p := L.length
  set R0 := R.map (· - p) with hR0
  have hRR0 : R = R0.map (· + p) := by
    rw [hR0, List.map_map]
    conv_lhs => rw [← List.map_id R]
    exact List.map_congr_left fun z hz ↦ by simp [Nat.sub_add_cancel (hR z hz).1]
  have hR0p : R0 ~ List.range (m - p) := by
    have hnd0 : R0.Nodup := hRnd.map_on fun x hx y hy hxy ↦ by
      have := (hR x hx).1
      have := (hR y hy).1
      omega
    refine (hnd0.subperm fun z hz ↦ ?_).perm_of_length_le
      (by rw [hR0, List.length_map, List.length_range]; omega)
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
    have := hR y hy
    rw [List.mem_range]
    omega
  have havL : ListAvoids231 L := hav.sublist (List.sublist_append_left _ _)
  have havR : ListAvoids231 R0 := by
    rw [← listAvoids231_map_add p, ← hRR0]
    exact hav.sublist ((List.sublist_cons_self _ _).trans (List.sublist_append_right _ _))
  obtain ⟨bl, hbl, hbl'⟩ := ih p (by omega) L hLp havL
  obtain ⟨br, hbr, hbr'⟩ := ih (m - p) (by omega) R0 hR0p havR
  refine ⟨.node () bl br, by simp only [BinaryTree.numNodes, hbl, hbr]; omega, ?_⟩
  rw [treeList, hbl', hbr', hbl, hbr, hRR0, show p + (m - p) = m by omega]

/-- The one-line notation of a permutation of `Fin n`, as a list of natural numbers. -/
private def permList {n : ℕ} (σ : Equiv.Perm (Fin n)) : List ℕ := List.ofFn fun i ↦ (σ i : ℕ)

/-- The one-line notation of a permutation of `Fin n` is a permutation of `0, …, n - 1`. -/
private theorem permList_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) : permList σ ~ List.range n := by
  have hnd : (permList σ).Nodup := List.nodup_ofFn.mpr (Fin.val_injective.comp σ.injective)
  refine (hnd.subperm fun x hx ↦ ?_).perm_of_length_le (by simp [permList])
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
  exact List.mem_range.mpr (σ i).isLt

/-- Entries at increasing positions `i < j < k` of a list form a sublist. -/
private theorem _root_.List.triple_getElem_sublist {α : Type*} (l : List α) {i j k : ℕ}
    (hij : i < j) (hjk : j < k) (hk : k < l.length) : [l[i], l[j], l[k]] <+ l := by
  rw [List.sublist_iff_exists_fin_orderEmbedding_get_eq]
  refine ⟨OrderEmbedding.ofStrictMono ![⟨i, by omega⟩, ⟨j, by omega⟩, ⟨k, hk⟩] ?_, ?_⟩
  · rw [Fin.strictMono_iff_lt_succ]
    intro a
    fin_cases a <;> simpa [Fin.lt_def]
  · intro a
    fin_cases a <;> simp

/-- A permutation avoids `231` exactly when its one-line notation does. -/
private theorem not_containsPattern_iff_listAvoids231 {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ¬σ.ContainsPattern (finRotate 3) ↔ ListAvoids231 (permList σ) := by
  have hlen : (permList σ).length = n := by simp [permList]
  rw [Equiv.Perm.containsPattern_finRotate_three_iff]
  constructor
  · intro h a b c habc hlt
    obtain ⟨f, hf⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp habc
    have h0 := hf 0
    have h1 := hf 1
    have h2 := hf 2
    simp only [List.get_eq_getElem, permList, List.getElem_ofFn] at h0 h1 h2
    refine h ⟨⟨f 0, (f 0).isLt.trans_eq hlen⟩, ⟨f 1, (f 1).isLt.trans_eq hlen⟩,
      ⟨f 2, (f 2).isLt.trans_eq hlen⟩, ?_⟩
    have h01 : f 0 < f 1 := f.strictMono (by simp)
    have h12 : f 1 < f 2 := f.strictMono (show (1 : Fin 3) < 2 by decide)
    simp only [Fin.lt_def] at h01 h12 ⊢
    simp at h0 h1 h2
    refine ⟨h01, h12, ?_, ?_⟩ <;> omega
  · rintro h ⟨i, j, k, hij, hjk, h1, h2⟩
    have hsub := List.triple_getElem_sublist (permList σ) hij hjk (by omega)
    simp only [permList, List.getElem_ofFn] at hsub
    exact h _ _ _ hsub ⟨h1, h2⟩

/-- **`231`-avoiding permutations are counted by the Catalan numbers.** Exactly `Cₙ`
permutations of `Fin n` avoid the pattern `231` (Stanley, *Catalan Numbers*, item 116, p. 37,
with the solution on p. 79). -/
theorem card_avoids_231 (n : ℕ) :
    Nat.card {σ : Equiv.Perm (Fin n) // ¬σ.ContainsPattern (finRotate 3)} = catalan n := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype,
    ← BinaryTree.treesOfNumNodesEq_card_eq_catalan]
  have hex : ∀ σ ∈ univ.filter fun σ : Equiv.Perm (Fin n) => ¬σ.ContainsPattern (finRotate 3),
      ∃ b : BinaryTree Unit, b.numNodes = n ∧ treeList b = permList σ := fun σ hσ ↦
    exists_treeList n _ (permList_perm σ)
      ((not_containsPattern_iff_listAvoids231 σ).mp (mem_filter.mp hσ).2)
  refine card_bij (fun σ hσ ↦ Classical.choose (hex σ hσ)) (fun σ hσ ↦ ?_) ?_ ?_
  · exact BinaryTree.mem_treesOfNumNodesEq.mpr (Classical.choose_spec (hex σ hσ)).1
  · intro σ hσ τ hτ h
    have h' := (Classical.choose_spec (hex σ hσ)).2.symm.trans
      ((congrArg treeList h).trans (Classical.choose_spec (hex τ hτ)).2)
    have := List.ofFn_injective h'
    exact Equiv.ext fun i ↦ Fin.ext (congrFun this i)
  · intro b hb
    rw [BinaryTree.mem_treesOfNumNodesEq] at hb
    have hlen : (treeList b).length = n := by rw [(treeList_perm b).length_eq,
      List.length_range, hb]
    have hnd : (treeList b).Nodup := (treeList_perm b).nodup_iff.mpr List.nodup_range
    let f : Fin n → Fin n := fun i ↦ ⟨(treeList b)[i.val]'(by omega),
      hb ▸ mem_treeList.mp (List.getElem_mem _)⟩
    have hf : Function.Injective f := fun i j hij ↦ by
      have := (hnd.getElem_inj_iff).mp (congrArg Fin.val hij)
      exact Fin.ext this
    set σ := Equiv.ofBijective f hf.bijective_of_finite
    have hσ : permList σ = treeList b := List.ext_getElem (by simp [permList, hlen])
      fun i _ _ ↦ by simp [permList, σ, f]
    have hmem : σ ∈ univ.filter fun σ : Equiv.Perm (Fin n) => ¬σ.ContainsPattern (finRotate 3) := by
      rw [mem_filter, not_containsPattern_iff_listAvoids231, hσ]
      exact ⟨mem_univ _, listAvoids231_treeList b⟩
    refine ⟨σ, hmem, treeList_injective ?_⟩
    rw [(Classical.choose_spec (hex σ hmem)).2, hσ]

end Avoids231

/-- Exactly `Cₙ` permutations of `Fin n` avoid the pattern `132`, the reversal
`finRotate 3 * Fin.revPerm` of `231`. -/
theorem card_avoids_132 (n : ℕ) :
    Nat.card {σ : Equiv.Perm (Fin n) // ¬σ.ContainsPattern (finRotate 3 * Fin.revPerm)} =
      catalan n := by
  rw [← card_avoids_231, Nat.card_congr ((Equiv.mulRight Fin.revPerm).subtypeEquiv fun σ =>
    not_congr Equiv.Perm.containsPattern_mul_revPerm_iff.symm).symm]

/-- Exactly `Cₙ` permutations of `Fin n` avoid the pattern `213`, the complement
`Fin.revPerm * finRotate 3` of `231`. -/
theorem card_avoids_213 (n : ℕ) :
    Nat.card {σ : Equiv.Perm (Fin n) // ¬σ.ContainsPattern (Fin.revPerm * finRotate 3)} =
      catalan n := by
  rw [← card_avoids_231, Nat.card_congr ((Equiv.mulLeft Fin.revPerm).subtypeEquiv fun σ =>
    not_congr Equiv.Perm.containsPattern_revPerm_mul_iff.symm).symm]

/-- Exactly `Cₙ` permutations of `Fin n` avoid the pattern `312`, the inverse `(finRotate 3)⁻¹`
of `231` (Stanley, *Catalan Numbers*, item 116, p. 37). -/
theorem card_avoids_312 (n : ℕ) :
    Nat.card {σ : Equiv.Perm (Fin n) // ¬σ.ContainsPattern (finRotate 3)⁻¹} = catalan n := by
  rw [← card_avoids_231, Nat.card_congr ((Equiv.inv (Equiv.Perm (Fin n))).subtypeEquiv fun σ =>
    not_congr Equiv.Perm.containsPattern_inv_iff.symm).symm]

end TauCeti
