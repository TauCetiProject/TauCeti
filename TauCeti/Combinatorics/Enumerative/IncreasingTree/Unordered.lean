/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Stirling
public import TauCeti.Combinatorics.Enumerative.Eulerian
public import TauCeti.Combinatorics.Enumerative.Records
import TauCeti.Combinatorics.Enumerative.Stirling.Records
import TauCeti.Data.Fintype.BigOperators

/-!
# Unordered increasing trees

An *increasing tree*, or recursive tree, on the vertices `0, 1, …, n` is a rooted tree with root `0`
in which every vertex is larger than its parent; the children of a vertex are not ordered. Such a
tree is given by its parent function `p : Fin n → Fin (n + 1)`, where `p i ≤ i` is the parent of the
vertex `i + 1`.

A permutation `σ` of `Fin n` has an increasing tree `T'(σ)`: reading the word
`σ 0, …, σ (n - 1)`, the parent of the vertex `σ k + 1` is `σ l + 1` for the last earlier position
`l < k` whose letter `σ l` is smaller than `σ k`, and it is the root if there is no such position.
This is a bijection from the permutations of `Fin n` to the increasing trees on `0, 1, …, n`. It
turns two statistics of words into statistics of trees: the children of the root come from the
left-to-right minima of `σ`, and the vertices without children come from the descents of `σ` and
its last position. (Stanley calls a vertex other than the root an *endpoint* if it has no child.)
Hence the increasing trees whose root has a given number of children are counted by a Stirling
number of the first kind, and those with a given number of vertices without children by an Eulerian
number.

The increasing trees of `TauCeti.Combinatorics.Enumerative.IncreasingTree.Binary` are binary: there
every child is a left child or a right child. An infinite sequence of parents, giving one increasing
tree for each `n`, is a `TauCeti.RandomRecursiveTree.History`.

## Main definitions

* `TauCeti.increasingTrees n`: the parent functions of the increasing trees on `0, 1, …, n`.
* `Equiv.Perm.increasingTree σ`: the parent function of the tree `T'(σ)`.
* `TauCeti.permEquivIncreasingTrees n`: the bijection from the permutations of `Fin n` to
  `increasingTrees n`.

## Main results

* `TauCeti.card_increasingTrees`: there are `n!` increasing trees on `0, 1, …, n`.
* `TauCeti.sum_increasingTrees_succ`: a sum over the increasing trees on `0, 1, …, n + 1` is a sum
  over the increasing trees on `0, 1, …, n` and the vertices to which `n + 1` can be attached.
* `Equiv.Perm.filter_increasingTree_eq_zero`: the children of the root of `T'(σ)` are the vertices
  `σ k + 1` for the left-to-right minima `k` of `σ`.
* `Equiv.Perm.forall_increasingTree_ne_succ_iff`: the vertex `σ k + 1` of `T'(σ)` has no child
  exactly when `k` is a descent of `σ` or the last position.
* `Equiv.Perm.card_filter_exists_increasingTree_eq_succ`,
  `Equiv.Perm.card_filter_forall_increasingTree_ne_succ`: among the vertices `1, …, n` of `T'(σ)`,
  as many have a child as `σ` has ascents, and for `n ≥ 1` one more than the number of descents of
  `σ` have none.
* `TauCeti.card_filter_increasingTrees`: counting increasing trees with a given property is counting
  the permutations whose tree has it.
* `Nat.card_filter_increasingTrees_card_eq_zero_eq_stirlingFirst`: the increasing trees on
  `0, 1, …, n` whose root has exactly `k` children are counted by the unsigned Stirling number of
  the first kind `c(n, k)`.
* `TauCeti.card_filter_increasingTrees_card_eq_eulerianNumber`: for `n ≥ 1` the increasing trees on
  `0, 1, …, n` in which exactly `k + 1` vertices have no child are counted by the Eulerian number
  `A(n, k)`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §1.5, p. 53, and
  Proposition 1.5.5.
* F. Bergeron, P. Flajolet, B. Salvy, *Varieties of increasing trees*, CAAP '92, Lecture Notes in
  Computer Science 581, 24–48, §1 (recursive trees).
* The statements and most proofs follow `unorderedTree`, `card_increasingTrees`,
  `unorderedTree_eq_zero_iff`, `exists_of_unorderedTree_eq_succ`,
  `symm_lt_symm_iff_of_unorderedTree_eq`, `unorderedTree_injective`,
  `unorderedTree_mem_increasingTrees`, `bijOn_unorderedTree`, `unorderedTree_eq_zero`,
  `endpoints_unorderedTree`, `card_endpoints_unorderedTree`, `card_increasingTrees_root` (statement
  only), `card_filter_increasingTrees` and `card_increasingTrees_endpoints` in
  `EnumerativeCombinatorics/Permutation/IncreasingTree.lean`, and `increasingTrees` in
  `EnumerativeCombinatorics/Definitions.lean`, of AxiomMath/EnumerativeCombinatorics by Colin
  Defant (Apache-2.0), commit 21382f1a5df31de0b713e59fd2bd0f8318cd6bfa. There the parents are
  natural numbers.
-/

public section

open Finset TauCeti
open scoped Nat

namespace TauCeti

/-- The set `P_n` of **increasing trees** on the vertices `0, 1, …, n` with root `0`, given by their
parent functions: `p i ≤ i` is the parent of the vertex `i + 1`. -/
def increasingTrees (n : ℕ) : Finset (Fin n → Fin (n + 1)) :=
  Fintype.piFinset fun i ↦ Iic i.castSucc

@[simp]
theorem mem_increasingTrees {n : ℕ} {p : Fin n → Fin (n + 1)} :
    p ∈ increasingTrees n ↔ ∀ i, p i ≤ i.castSucc := by
  simp [increasingTrees]

/-- There are `n!` increasing trees on the vertices `0, 1, …, n`. -/
@[simp]
theorem card_increasingTrees (n : ℕ) : #(increasingTrees n) = n ! := by
  simpa [increasingTrees, Fintype.card_piFinset] using Fintype.card_piFinset_range_add_one n

/-- **Increasing trees grow by one vertex.** The sum of `f` over the increasing trees on
`0, 1, …, n + 1` is the sum, over the increasing trees `p` on `0, 1, …, n` and their vertices `v`,
of the value of `f` at the tree obtained from `p` by attaching the new vertex `n + 1` to `v`. Every
increasing tree on `0, 1, …, n + 1` arises in this way exactly once. -/
theorem sum_increasingTrees_succ {M : Type*} [AddCommMonoid M] {n : ℕ}
    (f : (Fin (n + 1) → Fin (n + 2)) → M) :
    ∑ q ∈ increasingTrees (n + 1), f q = ∑ p ∈ increasingTrees n, ∑ v : Fin (n + 1),
      f (Fin.castSucc ∘ (Fin.snoc p v : Fin (n + 1) → Fin (n + 1))) := by
  rw [← sum_product']
  symm
  refine sum_bij (fun x _ ↦ Fin.castSucc ∘ (Fin.snoc x.1 x.2 : Fin (n + 1) → Fin (n + 1)))
    (fun x hx ↦ ?_) (fun x _ y _ h ↦ ?_) (fun q hq ↦ ?_) fun _ _ ↦ rfl
  · simpa [Fin.forall_fin_succ', Fin.le_last] using hx
  · exact Prod.ext_iff.2 (Fin.snoc_inj.1 ((Fin.castSucc_injective _).comp_left h))
  · rw [mem_increasingTrees] at hq
    obtain ⟨r, rfl⟩ : ∃ r : Fin (n + 1) → Fin (n + 1), Fin.castSucc ∘ r = q :=
      ⟨fun i ↦ (q i).castPred ((hq i).trans_lt i.castSucc_lt_last).ne, by ext; simp⟩
    refine ⟨(Fin.init r, r (Fin.last n)), ?_, by rw [Fin.snoc_init_self]⟩
    simpa [Fin.init] using fun i ↦ hq (Fin.castSucc i)

end TauCeti

namespace Equiv.Perm

variable {n : ℕ}

/-- The **increasing tree** `T'(σ)` of a permutation `σ` of `Fin n`, as a parent function on the
vertices `0, 1, …, n`. The parent of the vertex `i + 1` is `σ l + 1`, where `l` is the last position
before the position `σ⁻¹ i` of the letter `i` with a letter `σ l` smaller than `i`; it is the root
`0` if there is no such position. This is not the binary tree `List.increasingTree` of the word of
`σ`. -/
def increasingTree (σ : Perm (Fin n)) (i : Fin n) : Fin (n + 1) :=
  if h : ({l | l < σ⁻¹ i ∧ σ l < i} : Finset (Fin n)).Nonempty then (σ (max' _ h)).succ else 0

/-- The vertex `i + 1` is a child of the root of `T'(σ)` exactly when the letter `i` stands at a
left-to-right minimum of `σ`. -/
@[simp]
theorem increasingTree_apply_eq_zero_iff {σ : Perm (Fin n)} {i : Fin n} :
    σ.increasingTree i = 0 ↔ σ⁻¹ i ∈ ltrMinima σ := by
  have hne (l : Fin n) (hl : l < σ⁻¹ i) : σ l ≠ i := fun h ↦ by simp [← h] at hl
  rw [increasingTree]
  split_ifs with h
  · obtain ⟨l, hl⟩ := h
    rw [mem_filter_univ] at hl
    simpa using ⟨l, hl.1, hl.2.le⟩
  · rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at h
    simpa using fun l hl ↦ (not_lt.1 fun hlt ↦ h (mem_univ l) ⟨hl, hlt⟩).lt_of_ne' (hne l hl)

/-- The vertex `i + 1` is a child of the vertex `j + 1` in `T'(σ)` exactly when, among the positions
before that of `i` with a letter smaller than `i`, the last one is the position of `j`. -/
theorem increasingTree_apply_eq_succ_iff {σ : Perm (Fin n)} {i j : Fin n} :
    σ.increasingTree i = j.succ ↔ IsGreatest {l | l < σ⁻¹ i ∧ σ l < i} (σ⁻¹ j) := by
  rw [increasingTree]
  split_ifs with h
  · have hmax := isGreatest_max' _ h
    rw [coe_filter_univ] at hmax
    rw [Fin.succ_inj, ← eq_inv_iff_eq]
    exact ⟨fun hj ↦ hj ▸ hmax, hmax.unique⟩
  · exact iff_of_false (Fin.succ_ne_zero j).symm fun hj ↦ h ⟨σ⁻¹ j, by simpa using hj.1⟩

/-- The tree `T'(σ)` is increasing. -/
theorem increasingTree_mem_increasingTrees (σ : Perm (Fin n)) :
    σ.increasingTree ∈ increasingTrees n := by
  refine mem_increasingTrees.2 fun i ↦ ?_
  cases h : σ.increasingTree i using Fin.cases with
  | zero => exact Fin.zero_le _
  | succ j =>
    have := (increasingTree_apply_eq_succ_iff.1 h).1.2
    exact Fin.succ_le_castSucc_iff.2 (by simpa using this)

/-- The tree `T'(σ)` determines which of two letters comes first in the word of `σ`. -/
private theorem inv_lt_inv_iff_of_increasingTree_eq {σ τ : Perm (Fin n)}
    (h : σ.increasingTree = τ.increasingTree) (m : Fin n) :
    ∀ a < m, (σ⁻¹ a < σ⁻¹ m ↔ τ⁻¹ a < τ⁻¹ m) := by
  induction m using WellFoundedLT.induction with
  | ind m ih =>
    intro a ham
    cases hσ : σ.increasingTree m using Fin.cases with
    | zero =>
      have hτ := h ▸ hσ
      rw [increasingTree_apply_eq_zero_iff, mem_ltrMinima] at hσ hτ
      exact iff_of_false (fun hl ↦ ham.not_gt (by simpa using hσ _ hl))
        fun hl ↦ ham.not_gt (by simpa using hτ _ hl)
    | succ j =>
      have hτ := h ▸ hσ
      rw [increasingTree_apply_eq_succ_iff] at hσ hτ
      have hjm : j < m := by simpa using hσ.1.2
      -- `a` comes before `m` exactly when it does not come after the parent `j` of `m`.
      have key {ρ : Perm (Fin n)} (hρ : IsGreatest {l | l < ρ⁻¹ m ∧ ρ l < m} (ρ⁻¹ j)) :
          ρ⁻¹ a < ρ⁻¹ m ↔ ¬ ρ⁻¹ j < ρ⁻¹ a :=
        ⟨fun ha ↦ (hρ.2 ⟨ha, by simpa using ham⟩).not_gt, fun ha ↦ (not_lt.1 ha).trans_lt hρ.1.1⟩
      rw [key hσ, key hτ, not_iff_not]
      rcases lt_trichotomy j a with hja | rfl | haj
      · exact ih a ham j hja
      · simp
      · have hσa := σ⁻¹.injective.ne haj.ne
        have hτa := τ⁻¹.injective.ne haj.ne
        grind

/-- A permutation is determined by its increasing tree. -/
theorem increasingTree_injective :
    Function.Injective (increasingTree : Perm (Fin n) → Fin n → Fin (n + 1)) := by
  refine fun σ τ h ↦ inv_injective ?_
  simpa only [Tuple.standardize_coe] using
    (Tuple.standardize_eq_standardize_iff (i := ⇑σ⁻¹) (j := ⇑τ⁻¹)).2 fun a m ham ↦ by
      rw [(σ⁻¹.injective.ne ham.ne).le_iff_lt, (τ⁻¹.injective.ne ham.ne).le_iff_lt,
        inv_lt_inv_iff_of_increasingTree_eq h m a ham]

@[simp]
theorem increasingTree_inj {σ τ : Perm (Fin n)} :
    σ.increasingTree = τ.increasingTree ↔ σ = τ :=
  increasingTree_injective.eq_iff

/-- Every increasing tree on `0, 1, …, n` is the tree `T'(σ)` of a permutation `σ` of `Fin n`. -/
theorem image_univ_increasingTree :
    (univ : Finset (Perm (Fin n))).image increasingTree = increasingTrees n := by
  refine eq_of_subset_of_card_le ?_ ?_
  · exact image_subset_iff.2 fun σ _ ↦ σ.increasingTree_mem_increasingTrees
  · rw [card_image_of_injective _ increasingTree_injective, card_univ, Fintype.card_perm,
      Fintype.card_fin, card_increasingTrees]

/-- **The children of the root of `T'(σ)`** are the vertices `σ k + 1` for the left-to-right minima
`k` of `σ`. -/
theorem filter_increasingTree_eq_zero (σ : Perm (Fin n)) :
    ({i | σ.increasingTree i = 0} : Finset (Fin n)) = (ltrMinima σ).map σ.toEmbedding := by
  ext i
  rw [mem_filter_univ, increasingTree_apply_eq_zero_iff, mem_map_equiv, inv_def]

/-- The root of `T'(σ)` has as many children as `σ` has left-to-right minima. -/
theorem card_filter_increasingTree_eq_zero (σ : Perm (Fin n)) :
    #{i | σ.increasingTree i = 0} = #(ltrMinima σ) := by
  rw [filter_increasingTree_eq_zero, card_map]

/-- The vertex `σ k + 1` of `T'(σ)` has a child exactly when the letter after `σ k` in the word of
`σ` exists and is larger than `σ k`. -/
theorem exists_increasingTree_eq_succ_iff {σ : Perm (Fin n)} {k : Fin n} :
    (∃ i, σ.increasingTree i = (σ k).succ) ↔ ∃ h : k + 1 < n, σ k < σ ⟨k + 1, h⟩ := by
  simp only [increasingTree_apply_eq_succ_iff, inv_def, symm_apply_apply]
  constructor
  · rintro ⟨i, ⟨hki, hk⟩, hmax⟩
    have hle : (k : ℕ) + 1 ≤ σ.symm i := Fin.lt_def.1 hki
    refine ⟨hle.trans_lt (σ.symm i).isLt, hk.trans_le ?_⟩
    rcases hle.eq_or_lt with h | h
    · simp [h]
    · by_contra! hlt
      have : k + 1 ≤ (k : ℕ) := Fin.le_def.1 (hmax ⟨Fin.lt_def.2 h, hlt⟩)
      omega
  · rintro ⟨h, hlt⟩
    refine ⟨σ ⟨k + 1, h⟩, ⟨by simp [Fin.lt_def], hlt⟩, fun l hl ↦ ?_⟩
    simpa [Fin.lt_def, Nat.lt_succ_iff] using hl.1

/-- **The vertices without children of `T'(σ)`**: the vertex `σ k + 1` has no child exactly when
the position `k` is a descent of `σ` or the last position. -/
theorem forall_increasingTree_ne_succ_iff {σ : Perm (Fin n)} {k : Fin n} :
    (∀ i, σ.increasingTree i ≠ (σ k).succ) ↔ (k : ℕ) ∈ descentSet σ ∨ (k : ℕ) + 1 = n := by
  rw [← not_exists, exists_increasingTree_eq_succ_iff, mem_descentSet]
  have hne (h : k + 1 < n) : σ ⟨k + 1, h⟩ ≠ σ k := σ.injective.ne (by simp [Fin.ext_iff])
  grind

/-- The number of the vertices `1, …, n` of `T'(σ)` with a child is the number of ascents of `σ`. -/
theorem card_filter_exists_increasingTree_eq_succ (σ : Perm (Fin n)) :
    #{i : Fin n | ∃ j, σ.increasingTree j = i.succ} = σ.ascentCount := by
  rw [ascentCount_eq_card_fin]
  exact (card_equiv σ fun k ↦ by simp [exists_increasingTree_eq_succ_iff]).symm

/-- For `n ≥ 1`, the number of the vertices `1, …, n` of `T'(σ)` without children is one more than
the number of descents of `σ`. -/
theorem card_filter_forall_increasingTree_ne_succ (hn : 1 ≤ n) (σ : Perm (Fin n)) :
    #{i : Fin n | ∀ j, σ.increasingTree j ≠ i.succ} = σ.descentCount + 1 := by
  have h := card_filter_add_card_filter_not (s := univ)
    fun i : Fin n ↦ ∃ j, σ.increasingTree j = i.succ
  rw [card_filter_exists_increasingTree_eq_succ, card_univ, Fintype.card_fin] at h
  have := σ.descentCount_add_ascentCount
  simp only [not_exists] at h
  simp only [ne_eq]
  omega

end Equiv.Perm

namespace TauCeti

open Equiv.Perm

/-- **Permutations are increasing trees**: sending `σ` to its tree `T'(σ)` is a bijection from the
permutations of `Fin n` to the increasing trees on the vertices `0, 1, …, n`. -/
noncomputable def permEquivIncreasingTrees (n : ℕ) : Equiv.Perm (Fin n) ≃ increasingTrees n :=
  Equiv.ofBijective (fun σ ↦ ⟨σ.increasingTree, σ.increasingTree_mem_increasingTrees⟩)
    ⟨fun _ _ h ↦ increasingTree_injective (congrArg Subtype.val h), fun ⟨p, hp⟩ ↦ by
      simpa [← image_univ_increasingTree] using hp⟩

@[simp]
theorem coe_permEquivIncreasingTrees_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (permEquivIncreasingTrees n σ : Fin n → Fin (n + 1)) = σ.increasingTree :=
  (rfl)

/-- The tree of the permutation of an increasing tree is that increasing tree. -/
@[simp]
theorem increasingTree_permEquivIncreasingTrees_symm {n : ℕ} (p : increasingTrees n) :
    ((permEquivIncreasingTrees n).symm p).increasingTree = p := by
  rw [← coe_permEquivIncreasingTrees_apply, Equiv.apply_symm_apply]

/-- The number of increasing trees on `0, 1, …, n` with a property `P` is the number of permutations
`σ` of `Fin n` whose tree `T'(σ)` has the property `P`. -/
theorem card_filter_increasingTrees {n : ℕ} (P : (Fin n → Fin (n + 1)) → Prop) [DecidablePred P] :
    #{p ∈ increasingTrees n | P p} = #{σ : Equiv.Perm (Fin n) | P σ.increasingTree} := by
  rw [← image_univ_increasingTree, filter_image, card_image_of_injective _ increasingTree_injective]

/-- **Increasing trees by number of children of the root** (Stanley, EC1, Proposition 1.5.5 (b)):
the increasing trees on `0, 1, …, n` whose root has exactly `k` children are counted by the unsigned
Stirling number of the first kind `c(n, k)`, the number of permutations of `Fin n` with `k`
cycles. -/
@[simp]
theorem _root_.Nat.card_filter_increasingTrees_card_eq_zero_eq_stirlingFirst (n k : ℕ) :
    #{p ∈ increasingTrees n | #{i | p i = 0} = k} = n.stirlingFirst k := by
  simp only [card_filter_increasingTrees, card_filter_increasingTree_eq_zero,
    Nat.card_filter_card_ltrMinima_eq_stirlingFirst]

/-- **Increasing trees by number of vertices without children** (Stanley, EC1, Proposition 1.5.5
(c)): for `n ≥ 1`, the increasing trees on `0, 1, …, n` in which exactly `k + 1` of the vertices
`1, …, n` have no child are counted by the Eulerian number `A(n, k)`, the number of permutations of
`Fin n` with `k` descents. In Stanley's indexing this is `A(n, k + 1)`. -/
theorem card_filter_increasingTrees_card_eq_eulerianNumber {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    #{p ∈ increasingTrees n | #{i : Fin n | ∀ j, p j ≠ i.succ} = k + 1} = eulerianNumber n k := by
  rw [card_filter_increasingTrees, eulerianNumber_def]
  simp [card_filter_forall_increasingTree_ne_succ hn]

end TauCeti
