/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Choose.Basic
public import TauCeti.Combinatorics.ComparisonTree.Insertion
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.FinRange
import TauCeti.Combinatorics.ComparisonTree.Counting
import TauCeti.Data.Fin.Basic

/-!
# Merging two sorted sequences by comparisons

Merging asks for the ranking of `m + k` items, given that the first `m` items are in increasing
order and so are the last `k`. Its admissible rankings are `TauCeti.mergeInputs m k`, the
rankings `σ` of `Fin (m + k)` that are strictly increasing on the items `Fin.castAdd k i` and on
the items `Fin.natAdd m j`; a tree solves merging when its output on every admissible ranking is
that ranking.

An admissible ranking is determined by the set of ranks of the first `m` items, and every set of
`m` ranks occurs, so there are `C(m + k, m)` admissible rankings and the counting bound for
comparison trees gives `⌈log₂ C(m + k, m)⌉` comparisons on some admissible ranking. Repeatedly
comparing the smallest items not yet placed of the two sequences (`TauCeti.CompTree.merge`)
merges with at most `m + k - 1` comparisons.

For two sequences of equal length `m ≥ 1` this is optimal, by an adversary argument: in the
admissible ranking in which the items of the two sequences alternate, any two items of
consecutive rank lie in different sequences, so exchanging their ranks gives another admissible
ranking on which every other comparison has the same answer. A tree that solves merging must
therefore compare each of these `2m - 1` pairs on the branch of the alternating ranking. For
`m = 1`, inserting the single item by bisection matches the counting bound `⌈log₂ (k + 1)⌉`.

## Main definitions

* `TauCeti.mergeInputs m k`: the rankings of `m + k` items that are strictly increasing on the
  first `m` items and on the last `k` items.
* `TauCeti.CompTree.merge a b`: the list-valued tree merging two lists of items by comparing
  their heads.

## Main results

* `TauCeti.card_mergeInputs`: there are `C(m + k, m)` admissible rankings.
* `TauCeti.CompTree.exists_clog_choose_le_cost`: a tree that solves merging costs at least
  `⌈log₂ C(m + k, m)⌉` comparisons on some admissible ranking.
* `TauCeti.CompTree.exists_merging_tree_depth_le`: some tree of depth at most `m + k - 1` solves
  merging.
* `TauCeti.CompTree.exists_two_mul_sub_one_le_cost`: a tree that merges two sequences of length
  `m` costs at least `2m - 1` comparisons on some admissible ranking.
* `TauCeti.isComparisonComplexity_merge_self`: the comparison complexity of merging two sequences
  of length `m` is `2m - 1`.
* `TauCeti.isComparisonComplexity_merge_one`: the comparison complexity of merging one item into
  a sequence of length `k` is `⌈log₂ (k + 1)⌉`.

## References

* Donald E. Knuth, *The Art of Computer Programming*, Volume 3, *Sorting and Searching*, second
  edition, Addison-Wesley, 1998, Section 5.3.2: the counting bound, the merging procedure and the
  lower bound `2m - 1` for sequences of equal length.
-/

public section

open Finset

namespace TauCeti

variable {m k : ℕ}

open Classical in
/-- The admissible rankings of merging: the rankings of `m + k` items that are strictly increasing
on the first `m` items `Fin.castAdd k i` and on the last `k` items `Fin.natAdd m j`. -/
noncomputable def mergeInputs (m k : ℕ) : Finset (Equiv.Perm (Fin (m + k))) :=
  {σ | StrictMono (fun i => σ (Fin.castAdd k i)) ∧ StrictMono (fun j => σ (Fin.natAdd m j))}

@[simp]
theorem mem_mergeInputs {σ : Equiv.Perm (Fin (m + k))} :
    σ ∈ mergeInputs m k ↔
      StrictMono (fun i => σ (Fin.castAdd k i)) ∧ StrictMono (fun j => σ (Fin.natAdd m j)) := by
  simp [mergeInputs]

/-- The identity is an admissible ranking of merging. -/
theorem one_mem_mergeInputs : (1 : Equiv.Perm (Fin (m + k))) ∈ mergeInputs m k :=
  mem_mergeInputs.2 ⟨Fin.strictMono_castAdd k, Fin.strictMono_natAdd m⟩

/-- There is an admissible ranking of merging. -/
theorem mergeInputs_nonempty : (mergeInputs m k).Nonempty :=
  ⟨1, one_mem_mergeInputs⟩

/-- The set of ranks of the first `m` items has `m` elements. -/
private theorem card_image_castAdd (σ : Equiv.Perm (Fin (m + k))) :
    #(univ.image fun i => σ (Fin.castAdd k i)) = m := by
  rw [card_image_of_injective univ fun _ _ h => Fin.castAdd_injective m k (σ.injective h),
    card_fin]

/-- The ranks of the last `k` items are not ranks of the first `m` items. -/
private theorem natAdd_mem_compl_image_castAdd (σ : Equiv.Perm (Fin (m + k))) (j : Fin k) :
    σ (Fin.natAdd m j) ∈ (univ.image fun i => σ (Fin.castAdd k i))ᶜ := by
  simp only [mem_compl, mem_image, mem_univ, true_and, EmbeddingLike.apply_eq_iff_eq, not_exists]
  exact fun i => Fin.castAdd_ne_natAdd i j

/-- An admissible ranking of merging is determined by the set of ranks of the first `m` items. -/
theorem eq_of_mem_mergeInputs_of_image_eq {σ τ : Equiv.Perm (Fin (m + k))}
    (hσ : σ ∈ mergeInputs m k) (hτ : τ ∈ mergeInputs m k)
    (h : (univ.image fun i => σ (Fin.castAdd k i)) = univ.image fun i => τ (Fin.castAdd k i)) :
    σ = τ := by
  rw [mem_mergeInputs] at hσ hτ
  have hS := card_image_castAdd σ
  have hc : #(univ.image fun i => σ (Fin.castAdd k i))ᶜ = k := by
    rw [card_compl, hS, Fintype.card_fin, Nat.add_sub_cancel_left]
  -- On either block both rankings are the increasing enumeration of the same set of ranks.
  have h₁ := orderEmbOfFin_unique hS (fun i => mem_image_of_mem _ (mem_univ i)) hσ.1
  have h₂ := orderEmbOfFin_unique hS (fun i => h ▸ mem_image_of_mem _ (mem_univ i)) hτ.1
  have h₃ := orderEmbOfFin_unique hc (natAdd_mem_compl_image_castAdd σ) hσ.2
  have h₄ := orderEmbOfFin_unique hc (h ▸ natAdd_mem_compl_image_castAdd τ) hτ.2
  ext x
  induction x using Fin.addCases with
  | left i => exact congrArg Fin.val (congrFun (h₁.trans h₂.symm) i)
  | right j => exact congrArg Fin.val (congrFun (h₃.trans h₄.symm) j)

/-- There are `C(m + k, m)` admissible rankings of merging, one for each set of `m` ranks given
to the first `m` items. -/
theorem card_mergeInputs (m k : ℕ) : #(mergeInputs m k) = (m + k).choose m := by
  have hN : (m + k).choose m = #(powersetCard m (univ : Finset (Fin (m + k)))) := by
    rw [card_powersetCard, card_univ, Fintype.card_fin]
  rw [hN]
  refine card_bij (fun σ _ => univ.image fun i => σ (Fin.castAdd k i))
    (fun σ _ => mem_powersetCard.2 ⟨subset_univ _, card_image_castAdd σ⟩)
    (fun σ hσ τ hτ h => eq_of_mem_mergeInputs_of_image_eq hσ hτ h) fun S hS => ?_
  -- The ranking giving the first items the ranks in `S` and the last items those outside `S`.
  rw [mem_powersetCard] at hS
  have hc : #Sᶜ = k := by rw [card_compl, hS.2, Fintype.card_fin, Nat.add_sub_cancel_left]
  let f := Fin.append (S.orderEmbOfFin hS.2) (Sᶜ.orderEmbOfFin hc)
  have hf : Function.Injective f := Fin.append_injective_iff.2
    ⟨(S.orderEmbOfFin hS.2).injective, (Sᶜ.orderEmbOfFin hc).injective, fun i j h => by
      have h₁ := S.orderEmbOfFin_mem hS.2 i
      have h₂ := Sᶜ.orderEmbOfFin_mem hc j
      rw [h] at h₁
      exact mem_compl.1 h₂ h₁⟩
  let σ : Equiv.Perm (Fin (m + k)) := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf)
  have hσ₁ : (fun i => σ (Fin.castAdd k i)) = S.orderEmbOfFin hS.2 := by
    ext i
    simp [σ, f]
  have hσ₂ : (fun j => σ (Fin.natAdd m j)) = Sᶜ.orderEmbOfFin hc := by
    ext j
    simp [σ, f]
  refine ⟨σ, mem_mergeInputs.2 ⟨hσ₁ ▸ (S.orderEmbOfFin hS.2).strictMono,
    hσ₂ ▸ (Sᶜ.orderEmbOfFin hc).strictMono⟩, ?_⟩
  rw [hσ₁, image_orderEmbOfFin_univ]

namespace CompTree

variable {n : ℕ} {α β : Type*} [LinearOrder β]

/-! ### The counting bound -/

/-- **The counting bound for merging.** A tree that solves merging costs at least
`⌈log₂ C(m + k, m)⌉` comparisons on some admissible ranking. -/
theorem exists_clog_choose_le_cost (t : CompTree (m + k) (Equiv.Perm (Fin (m + k))))
    (ht : t.Solves ↑(mergeInputs m k) fun σ τ => τ = σ) :
    ∃ σ ∈ mergeInputs m k, Nat.clog 2 ((m + k).choose m) ≤ t.cost ⇑σ := by
  rw [← card_mergeInputs]
  exact ht.exists_clog_card_le_cost (fun _ _ _ _ _ h h' => h.symm.trans h') mergeInputs_nonempty

/-! ### The merging tree -/

/-- The tree merging two lists of items: it compares the heads `i` and `j` of the two lists and
puts `i` first when item `i` is smaller and `j` first otherwise, until one list is used up. Its
output on an input along which both lists are sorted is sorted (`eval_merge_pairwise`). -/
def merge : List (Fin n) → List (Fin n) → CompTree n (List (Fin n))
  | [], b => leaf b
  | i :: a, [] => leaf (i :: a)
  | i :: a, j :: b =>
    node i j ((merge a (j :: b)).map (i :: ·)) ((merge (i :: a) b).map (j :: ·))
termination_by a b => a.length + b.length

@[simp]
theorem merge_nil_left (b : List (Fin n)) : merge [] b = leaf b := by
  rw [merge]

@[simp]
theorem merge_nil_right (a : List (Fin n)) : merge a [] = leaf a := by
  cases a <;> rw [merge]

theorem merge_cons_cons (i j : Fin n) (a b : List (Fin n)) :
    merge (i :: a) (j :: b) =
      node i j ((merge a (j :: b)).map (i :: ·)) ((merge (i :: a) b).map (j :: ·)) := by
  rw [merge]

/-- Merging two lists makes at most one comparison fewer than their total length. -/
theorem depth_merge_le (a b : List (Fin n)) :
    (merge a b).depth ≤ a.length + b.length - 1 := by
  induction a, b using merge.induct with
  | case1 b => simp
  | case2 i a => simp
  | case3 i a j b iha ihb =>
    simp only [merge_cons_cons, depth_node, depth_map, List.length_cons] at *
    omega

/-- The output of merging is a rearrangement of the two lists. -/
theorem eval_merge_perm (a b : List (Fin n)) (x : Fin n → β) :
    ((merge a b).eval x).Perm (a ++ b) := by
  induction a, b using merge.induct with
  | case1 b => simp
  | case2 i a => simp
  | case3 i a j b iha ihb =>
    rw [merge_cons_cons, eval_node]
    split_ifs
    · simpa using iha
    · simpa using (ihb.cons j).trans List.perm_middle.symm

/-- Merging two lists sorted by the input values gives a list sorted by the input values. -/
theorem eval_merge_pairwise (a b : List (Fin n)) (x : Fin n → β)
    (ha : a.Pairwise fun i j => x i ≤ x j) (hb : b.Pairwise fun i j => x i ≤ x j) :
    ((merge a b).eval x).Pairwise fun i j => x i ≤ x j := by
  induction a, b using merge.induct with
  | case1 b => simpa using hb
  | case2 i a => simpa using ha
  | case3 i a j b iha ihb =>
    rw [merge_cons_cons, eval_node]
    rw [List.pairwise_cons] at ha hb
    split_ifs with hij
    · rw [eval_map, List.pairwise_cons]
      refine ⟨fun y hy => ?_, iha ha.2 (List.pairwise_cons.2 hb)⟩
      rw [(eval_merge_perm a (j :: b) x).mem_iff] at hy
      grind
    · rw [eval_map, List.pairwise_cons]
      refine ⟨fun y hy => ?_, ihb (List.pairwise_cons.2 ha) hb.2⟩
      rw [(eval_merge_perm (i :: a) b x).mem_iff] at hy
      grind

/-! ### From sorted lists to rankings -/

/-- If a list-valued tree outputs, on every ranking of `A`, a list of all items sorted by that
ranking, then it gives pairwise different outputs on `A`. -/
theorem injOn_eval_of_perm_of_pairwise (t : CompTree n (List (Fin n)))
    {A : Set (Equiv.Perm (Fin n))}
    (hp : ∀ σ ∈ A, (t.eval ⇑σ).Perm (List.finRange n))
    (hs : ∀ σ ∈ A, (t.eval ⇑σ).Pairwise fun i j => σ i ≤ σ j) :
    Set.InjOn (fun σ : Equiv.Perm (Fin n) => t.eval ⇑σ) A := by
  -- A ranking sends the `r`-th entry of a list of all items sorted by it to `r`.
  have key (σ) (hσ : σ ∈ A) : (t.eval ⇑σ).map σ = List.finRange n :=
    (((hp σ hσ).map σ).trans σ.map_finRange_perm).eq_of_sortedLE
      (List.pairwise_map.2 (hs σ hσ)).sortedLE (List.sortedLT_finRange n).sortedLE
  intro σ hσ τ hτ h
  have hσ' := key σ hσ
  dsimp only at h
  rw [h] at hσ'
  ext i
  have hi : i ∈ t.eval ⇑τ := (hp τ hτ).mem_iff.2 (List.mem_finRange i)
  exact congrArg Fin.val (List.map_eq_map_iff.1 (hσ'.trans (key τ hτ).symm) i hi)

/-- The first `m` items are sorted along an admissible ranking of merging. -/
private theorem pairwise_ofFn_castAdd {σ : Equiv.Perm (Fin (m + k))}
    (hσ : σ ∈ mergeInputs m k) : (List.ofFn (Fin.castAdd k)).Pairwise fun i j => σ i ≤ σ j :=
  List.pairwise_ofFn.2 fun _ _ h => ((mem_mergeInputs.1 hσ).1 h).le

/-- The last `k` items are sorted along an admissible ranking of merging. -/
private theorem pairwise_ofFn_natAdd {σ : Equiv.Perm (Fin (m + k))}
    (hσ : σ ∈ mergeInputs m k) : (List.ofFn (Fin.natAdd m)).Pairwise fun i j => σ i ≤ σ j :=
  List.pairwise_ofFn.2 fun _ _ h => ((mem_mergeInputs.1 hσ).2 h).le

/-- **Merging with `m + k - 1` comparisons.** Some tree of depth at most `m + k - 1` outputs every
admissible ranking of merging. -/
theorem exists_merging_tree_depth_le (m k : ℕ) :
    ∃ t : CompTree (m + k) (Equiv.Perm (Fin (m + k))),
      t.Solves ↑(mergeInputs m k) (fun σ τ => τ = σ) ∧ t.depth ≤ m + k - 1 := by
  have hall : List.ofFn (Fin.castAdd k) ++ List.ofFn (Fin.natAdd m) = List.finRange (m + k) := by
    rw [List.finRange, List.ofFn_add]
    simp [funext_iff, Fin.ext_iff]
  let s := merge (List.ofFn (Fin.castAdd k)) (List.ofFn (Fin.natAdd m))
  obtain ⟨f, hf⟩ := s.exists_map_solves_of_injOn (s.injOn_eval_of_perm_of_pairwise
    (fun σ _ => hall ▸ eval_merge_perm _ _ _)
    fun σ hσ => eval_merge_pairwise _ _ _ (pairwise_ofFn_castAdd hσ) (pairwise_ofFn_natAdd hσ))
  refine ⟨s.map f, hf, ?_⟩
  simpa [s] using depth_merge_le (List.ofFn (Fin.castAdd k)) (List.ofFn (Fin.natAdd m))

/-! ### The adversary bound for sequences of equal length -/

/-- Exchanging two consecutive values `r` and `r'` keeps every comparison except the one between
`r` and `r'`. -/
private theorem lt_iff_swap_lt_swap {N : ℕ} {r r' x y : Fin N} (hr : (r' : ℕ) = r + 1)
    (h₁ : ¬(x = r ∧ y = r')) (h₂ : ¬(x = r' ∧ y = r)) :
    x < y ↔ Equiv.swap r r' x < Equiv.swap r r' y := by
  rw [Fin.lt_def, Fin.lt_def]
  simp only [Equiv.swap_apply_def]
  split_ifs <;> simp only [Fin.ext_iff] at * <;> omega

/-- A tree that solves merging compares, on the branch of an admissible ranking `σ`, any two items
`a` and `b` of consecutive ranks that lie in different sequences: exchanging their ranks gives an
admissible ranking on which all other comparisons have the same answers. Hence the number of
items followed in rank by an item of the other sequence bounds the cost on `σ` from below. -/
private theorem card_le_cost_of_mem_mergeInputs
    {t : CompTree (m + k) (Equiv.Perm (Fin (m + k)))}
    (ht : t.Solves ↑(mergeInputs m k) fun σ τ => τ = σ) {σ : Equiv.Perm (Fin (m + k))}
    (hσ : σ ∈ mergeInputs m k) {D : Finset (Fin (m + k))}
    (hD : ∀ a ∈ D, ∃ b, (σ b : ℕ) = σ a + 1 ∧ ((a : ℕ) < m ↔ m ≤ (b : ℕ))) :
    #D ≤ t.cost ⇑σ := by
  obtain ⟨G, hcard, hG⟩ := t.exists_comparison_certificate (γ := Fin (m + k)) (⇑σ)
  have hadj (a b : Fin (m + k)) (hab : (σ b : ℕ) = σ a + 1) (hblock : (a : ℕ) < m ↔ m ≤ (b : ℕ)) :
      G.Adj a b := by
    by_contra hnot
    let τ := σ.trans (Equiv.swap (σ a) (σ b))
    -- Every pair other than `a, b` is ordered alike by `σ` and `τ`.
    have hpair (i j : Fin (m + k)) (h₁ : ¬(i = a ∧ j = b)) (h₂ : ¬(i = b ∧ j = a)) :
        σ i < σ j ↔ τ i < τ j := by
      simp only [τ, Equiv.trans_apply]
      exact lt_iff_swap_lt_swap hab (by simpa only [σ.injective.eq_iff] using h₁)
        (by simpa only [σ.injective.eq_iff] using h₂)
    -- Two items of one sequence are never the pair `a, b`, which lies in both sequences.
    have hτ : τ ∈ mergeInputs m k := by
      obtain ⟨hσ₁, hσ₂⟩ := mem_mergeInputs.1 hσ
      refine mem_mergeInputs.2 ⟨fun i j hij => ?_, fun i j hij => ?_⟩
      · refine (hpair _ _ ?_ ?_).1 (hσ₁ hij) <;> rintro ⟨rfl, rfl⟩ <;>
          simp only [Fin.val_castAdd] at hblock <;> omega
      · refine (hpair _ _ ?_ ?_).1 (hσ₂ hij) <;> rintro ⟨rfl, rfl⟩ <;>
          simp only [Fin.val_natAdd] at hblock <;> omega
    have heval : t.eval ⇑τ = t.eval ⇑σ := hG τ fun i j hij => hpair i j
      (fun h => hnot (h.1 ▸ h.2 ▸ hij)) (fun h => hnot (h.1 ▸ h.2 ▸ hij.symm))
    have hτσ : τ = σ := (solves_iff.1 ht τ (mem_coe.2 hτ)).symm.trans
      (heval.trans (solves_iff.1 ht σ (mem_coe.2 hσ)))
    have : τ a = σ a := by rw [hτσ]
    simp only [τ, Equiv.trans_apply, Equiv.swap_apply_left] at this
    omega
  classical
  choose! b hb using hD
  calc #D = (D : Set (Fin (m + k))).ncard := (Set.ncard_coe_finset D).symm
    _ ≤ G.edgeSet.ncard := by
      refine Set.ncard_le_ncard_of_injOn (fun a => s(a, b a))
        (fun a ha => (hadj a (b a) (hb a ha).1 (hb a ha).2)) ?_ (Set.toFinite _)
      intro a ha a' ha' h
      have h₁ := (hb a ha).1
      have h₂ := (hb a' ha').1
      rcases Sym2.eq_iff.1 h with ⟨h₃, -⟩ | ⟨h₃, h₄⟩
      · exact h₃
      · rw [h₄] at h₁
        rw [← h₃] at h₂
        omega
    _ ≤ t.cost ⇑σ := hcard

/-- The admissible ranking of merging two sequences of length `m` in which their items alternate,
the first item of the first sequence being the smallest. -/
private def alternating (m : ℕ) : Equiv.Perm (Fin (m + m)) where
  toFun x := ⟨if (x : ℕ) < m then 2 * (x : ℕ) else 2 * ((x : ℕ) - m) + 1, by split_ifs <;> omega⟩
  invFun r := ⟨if (r : ℕ) % 2 = 0 then r / 2 else m + r / 2, by split_ifs <;> omega⟩
  left_inv x := by
    ext
    simp only
    split_ifs <;> omega
  right_inv r := by
    ext
    simp only
    split_ifs <;> omega

private theorem alternating_apply (x : Fin (m + m)) :
    (alternating m x : ℕ) = if (x : ℕ) < m then 2 * (x : ℕ) else 2 * ((x : ℕ) - m) + 1 :=
  (rfl)

private theorem alternating_mem_mergeInputs : alternating m ∈ mergeInputs m m := by
  refine mem_mergeInputs.2 ⟨fun i j hij => ?_, fun i j hij => ?_⟩ <;>
    simp only [Fin.lt_def, alternating_apply, Fin.val_castAdd, Fin.val_natAdd] at hij ⊢ <;>
    split_ifs <;> omega

/-- **The adversary bound for merging.** A tree that merges two sequences of length `m` costs at
least `2m - 1` comparisons on some admissible ranking, namely on the ranking in which the items
of the two sequences alternate. -/
theorem exists_two_mul_sub_one_le_cost (t : CompTree (m + m) (Equiv.Perm (Fin (m + m))))
    (ht : t.Solves ↑(mergeInputs m m) fun σ τ => τ = σ) :
    ∃ σ ∈ mergeInputs m m, 2 * m - 1 ≤ t.cost ⇑σ := by
  refine ⟨alternating m, alternating_mem_mergeInputs, ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  -- Every item except the one of the largest rank is followed in rank by an item of the other
  -- sequence.
  let top : Fin (m + m) := (alternating m).symm ⟨m + m - 1, by omega⟩
  have hD : ∀ a ∈ univ.erase top, ∃ b, (alternating m b : ℕ) = alternating m a + 1 ∧
      ((a : ℕ) < m ↔ m ≤ (b : ℕ)) := by
    intro a ha
    have hlt : (alternating m a : ℕ) + 1 < m + m := by
      have hne : alternating m a ≠ ⟨m + m - 1, by omega⟩ := fun h =>
        (mem_erase.1 ha).1 (by simp [top, ← h])
      have := (alternating m a).isLt
      rw [ne_eq, Fin.ext_iff] at hne
      simp only at hne
      omega
    refine ⟨(alternating m).symm ⟨alternating m a + 1, hlt⟩, by simp, ?_⟩
    have hb : (alternating m ((alternating m).symm ⟨alternating m a + 1, hlt⟩) : ℕ) =
        alternating m a + 1 := by
      simp
    have ha' := alternating_apply a
    rw [alternating_apply] at hb
    split_ifs at hb ha' <;> omega
  have := card_le_cost_of_mem_mergeInputs ht alternating_mem_mergeInputs hD
  rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at this
  omega

end CompTree

/-! ### Comparison complexity -/

/-- **The complexity of merging sequences of equal length.** Merging two sequences of length `m`
takes exactly `2m - 1` comparisons; for `m = 0` the truncated value `0` is the complexity. -/
theorem isComparisonComplexity_merge_self (m : ℕ) :
    IsComparisonComplexity (↑(mergeInputs m m) : Set (Equiv.Perm (Fin (m + m))))
      (fun σ τ => τ = σ) (2 * m - 1) := by
  obtain ⟨t, ht, hdepth⟩ := CompTree.exists_merging_tree_depth_le m m
  refine ⟨⟨t, ht, by omega⟩, fun t ht => ?_⟩
  obtain ⟨σ, hσ, hcost⟩ := CompTree.exists_two_mul_sub_one_le_cost t ht
  exact ⟨σ, hσ, hcost⟩

/-- **The complexity of inserting one item.** Merging a single item into a sequence of length `k`
takes exactly `⌈log₂ (k + 1)⌉` comparisons, by bisection among the `k + 1` gaps. -/
theorem isComparisonComplexity_merge_one (k : ℕ) :
    IsComparisonComplexity (↑(mergeInputs 1 k) : Set (Equiv.Perm (Fin (1 + k))))
      (fun σ τ => τ = σ) (Nat.clog 2 (k + 1)) := by
  refine ⟨?_, fun t ht => ?_⟩
  · have hall : Fin.castAdd k 0 :: List.ofFn (Fin.natAdd 1) = List.finRange (1 + k) := by
      rw [List.finRange, List.ofFn_add]
      simp [Fin.ext_iff]
    let s := CompTree.binaryInsert (Fin.castAdd k 0) (List.ofFn (Fin.natAdd 1))
    obtain ⟨f, hf⟩ := s.exists_map_solves_of_injOn (s.injOn_eval_of_perm_of_pairwise
      (fun σ _ => hall ▸ CompTree.eval_binaryInsert_perm _ _ _)
      fun σ hσ => CompTree.eval_binaryInsert_pairwise _ _ _ (CompTree.pairwise_ofFn_natAdd hσ))
    refine ⟨s.map f, hf, ?_⟩
    simpa [s] using CompTree.depth_binaryInsert_le (Fin.castAdd k 0) (List.ofFn (Fin.natAdd 1))
  · obtain ⟨σ, hσ, hcost⟩ := CompTree.exists_clog_choose_le_cost t ht
    refine ⟨σ, hσ, ?_⟩
    simpa [Nat.choose_one_right, add_comm] using hcost

end TauCeti
