/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import TauCeti.Algebra.Cluster.ExchangeGraph
public import TauCeti.Combinatorics.SimpleGraph.Covering
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.List

/-!
# The regular tree

The `k`-regular tree is realised on the reduced words over the alphabet `Fin k`, the lists of
letters with no two equal adjacent letters. A word is adjacent to the words obtained from it by
prepending a letter or by removing its first letter. Equivalently, it is the Cayley graph of the
free product of `k` copies of `ℤ/2ℤ`, with respect to the `k` generators: prepending the letter
`a` to a word, and cancelling it against the first letter when that letter is `a`, is
`LinearAlgebra.FreeProduct.ReducedWord.prepend a`, and the neighbours of a word `x` are exactly
the `k` distinct words `prepend a x`.

The graph is a tree in which every vertex has exactly `k` neighbours, and it is the only such tree
up to isomorphism: a tree in which every vertex has exactly `k` neighbours is isomorphic to it.
Neighbourhoods are counted with `Set.encard`, so that no finiteness is assumed of the tree. The
`k`-regular tree is the universal cover of every connected `k`-regular graph [BH, §6.4], and it
is the model against which the spectra of large regular graphs are compared.

## Main definitions

* `TauCeti.RegularTreeVertex k`: the reduced words over `Fin k`, that is
  `LinearAlgebra.FreeProduct.ReducedWord (Fin k)`.
* `TauCeti.regularTree k`: the `k`-regular tree on the reduced words.
* `TauCeti.regularTreeRoot k`: its root, the empty word.
* `TauCeti.regularTreeIsoMutationTree k`: reversing words, an isomorphism onto the mutation tree
  `TauCeti.Mutation.mutationTree (Fin k)`.
* `TauCeti.regularTreeSphere k n`: the finset of the vertices at height `n`.

## Main results

* `TauCeti.regularTree_adj`: two words are adjacent iff one is the other with a letter
  prepended.
* `TauCeti.neighborSet_regularTree`: the neighbours of `x` are the words `prepend a x`.
* `TauCeti.isTree_regularTree`: the regular tree is a tree.
* `TauCeti.encard_neighborSet_regularTree`, `TauCeti.isRegularOfDegree_regularTree`: every vertex
  has exactly `k` neighbours.
* `TauCeti.sum_neighborFinset_regularTree`: a sum over the neighbours of `x` is the sum over the
  letters `a` of the value at `prepend a x`.
* `TauCeti.sum_comp_length_prepend_of_length_eq_zero`,
  `TauCeti.sum_comp_length_prepend_of_length_eq_succ`: all neighbours of the root have height `1`;
  of the neighbours of a vertex at height `n + 1`, one has height `n` and `k - 1` have height
  `n + 2`.
* `TauCeti.card_regularTreeSphere_succ`, `TauCeti.card_regularTreeVertex_length_eq_succ`: there are
  `k (k - 1) ^ n` vertices at height `n + 1`.
* `TauCeti.sum_biUnion_regularTreeSphere`: sums of radial functions.
* `SimpleGraph.Connected.exists_isCovering_regularTree`: `regularTree k` covers every connected
  graph in which every vertex has exactly `k` neighbours.
* `SimpleGraph.IsTree.nonempty_iso_regularTree`: every tree in which every vertex has exactly `k`
  neighbours is isomorphic to `regularTree k`.
* `TauCeti.regularTree_spec`: the three properties together.

## Implementation notes

The mutation tree joins a reduced word to the words obtained by appending a letter or removing the
last letter, so reversing words identifies it with `regularTree k`. That it is a tree is
transported along this isomorphism, and `LinearAlgebra.FreeProduct.ReducedWord.prepend a` is the
mirror image of the mutation step `LinearAlgebra.FreeProduct.ReducedWord.step a`.

For the uniqueness, numberings of the neighbourhoods of a tree `T` by `Fin k` determine,
level by level from a base vertex, a homomorphism from `regularTree k` to `T` that maps every
neighbourhood bijectively onto a neighbourhood; this needs only that `T` is connected, so
`regularTree k` covers every connected graph in which every vertex has exactly `k` neighbours.
Such a covering of an acyclic graph by a connected graph is injective
(`SimpleGraph.Hom.injective_of_injOn_neighborSet`), hence an isomorphism.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer Universitext (2012), §6.4,
  p. 95.
-/

public section

open SimpleGraph LinearAlgebra.FreeProduct

namespace TauCeti

/-- The vertices of the `k`-regular tree: the reduced words over the alphabet `Fin k`, the lists
of letters in which no two adjacent letters are equal. -/
abbrev RegularTreeVertex (k : ℕ) : Type :=
  LinearAlgebra.FreeProduct.ReducedWord (Fin k)

/-- The root of the `k`-regular tree, the empty word. -/
abbrev regularTreeRoot (k : ℕ) : RegularTreeVertex k :=
  .nil

/-- The `k`-regular tree: a reduced word is adjacent to the words obtained by prepending a letter
to it or by removing its first letter. -/
def regularTree (k : ℕ) : SimpleGraph (RegularTreeVertex k) :=
  fromRel fun x y ↦ ∃ a, y.toList = a :: x.toList

/-- **The adjacency criterion.** Two reduced words are adjacent in the regular tree iff one is the
other with a letter prepended. Such words have different lengths, so they are distinct. -/
theorem regularTree_adj {k : ℕ} {x y : RegularTreeVertex k} :
    (regularTree k).Adj x y ↔ (∃ a, y.toList = a :: x.toList) ∨ ∃ a, x.toList = a :: y.toList := by
  rw [regularTree, fromRel_adj, and_iff_right_iff_imp]
  rintro (⟨a, h⟩ | ⟨a, h⟩) rfl <;> simp at h

/-- Reversing words is an isomorphism from the regular tree `regularTree k`, in which letters are
prepended, onto the mutation tree `TauCeti.Mutation.mutationTree (Fin k)`, in which letters are
appended. -/
def regularTreeIsoMutationTree (k : ℕ) : regularTree k ≃g Mutation.mutationTree (Fin k) where
  toFun := ReducedWord.reverse
  invFun := ReducedWord.reverse
  left_inv := ReducedWord.reverse_reverse
  right_inv := ReducedWord.reverse_reverse
  map_rel_iff' {x y} := by
    simp only [Equiv.coe_fn_mk, Mutation.mutationTree_adj_iff, ← List.reverse_cons,
      List.reverse_inj, regularTree_adj]

@[simp]
theorem regularTreeIsoMutationTree_apply {k : ℕ} (x : RegularTreeVertex k) :
    regularTreeIsoMutationTree k x = x.reverse :=
  (rfl)

@[simp]
theorem regularTreeIsoMutationTree_symm_apply {k : ℕ} (y : RegularTreeVertex k) :
    (regularTreeIsoMutationTree k).symm y = y.reverse :=
  (rfl)

open LinearAlgebra.FreeProduct.ReducedWord (prepend prepend_left_injective)

/-- Adjacency in the regular tree, in terms of `LinearAlgebra.FreeProduct.ReducedWord.prepend`. -/
@[simp]
theorem regularTree_adj_iff_exists_prepend {k : ℕ} {x y : RegularTreeVertex k} :
    (regularTree k).Adj x y ↔ ∃ a, prepend a x = y := by
  rw [← (regularTreeIsoMutationTree k).map_adj_iff, regularTreeIsoMutationTree_apply,
    regularTreeIsoMutationTree_apply, Mutation.mutationTree_adj]
  refine exists_congr fun a ↦ ?_
  rw [← ReducedWord.reverse_prepend, ReducedWord.reverse_injective.eq_iff]

/-- Each vertex of the regular tree is adjacent to the word obtained by prepending any letter. -/
theorem regularTree_adj_prepend {k : ℕ} (a : Fin k) (x : RegularTreeVertex k) :
    (regularTree k).Adj x (prepend a x) :=
  regularTree_adj_iff_exists_prepend.2 ⟨a, rfl⟩

/-- The neighbours of a reduced word `x` in the regular tree are the words `prepend a x`. -/
theorem neighborSet_regularTree {k : ℕ} (x : RegularTreeVertex k) :
    (regularTree k).neighborSet x = Set.range fun a ↦ prepend a x := by
  ext y
  rw [mem_neighborSet, regularTree_adj_iff_exists_prepend, Set.mem_range]

/-- Every vertex of the regular tree `regularTree k` has exactly `k` neighbours. -/
theorem encard_neighborSet_regularTree {k : ℕ} (x : RegularTreeVertex k) :
    ((regularTree k).neighborSet x).encard = k := by
  rw [neighborSet_regularTree, (prepend_left_injective x).encard_range,
    ENat.card_eq_coe_fintype_card, Fintype.card_fin]

noncomputable instance {k : ℕ} : (regularTree k).LocallyFinite := fun x ↦
  (Set.finite_of_encard_eq_coe (encard_neighborSet_regularTree x)).fintype

/-- The regular tree `regularTree k` is `k`-regular. -/
theorem isRegularOfDegree_regularTree (k : ℕ) : (regularTree k).IsRegularOfDegree k :=
  fun x ↦ by exact_mod_cast (encard_neighborSet _ x).symm.trans (encard_neighborSet_regularTree x)

/-- The regular tree is a tree. -/
theorem isTree_regularTree (k : ℕ) : (regularTree k).IsTree :=
  (regularTreeIsoMutationTree k).isTree_iff.2 Mutation.mutationTree_isTree

/-! ### Sums over neighbours -/

open Finset

open LinearAlgebra.FreeProduct.ReducedWord
  (prepend_prepend toList_prepend_of_head?_eq toList_prepend_of_head?_ne)

/-- A sum over the neighbours of a reduced word is a sum over the letters. -/
theorem sum_neighborFinset_regularTree {k : ℕ} {M : Type*} [AddCommMonoid M]
    (x : RegularTreeVertex k) (f : RegularTreeVertex k → M) :
    ∑ y ∈ (regularTree k).neighborFinset x, f y = ∑ a, f (prepend a x) := by
  have h : (regularTree k).neighborFinset x = univ.image fun a ↦ prepend a x := by
    ext y
    simp
  rw [h, sum_image (prepend_left_injective x).injOn]

/-- All `k` neighbours of the root have length `1`: a function of the length sums over them to
`k • F 1`. -/
theorem sum_comp_length_prepend_of_length_eq_zero {k : ℕ} {M : Type*} [AddCommMonoid M]
    {x : RegularTreeVertex k} (hx : x.toList.length = 0) (F : ℕ → M) :
    ∑ a, F (prepend a x).toList.length = k • F 1 := by
  have h (a : Fin k) : (prepend a x).toList.length = 1 := by
    rw [toList_prepend_of_head?_ne (by simp [List.length_eq_zero_iff.1 hx]), List.length_cons, hx]
  simp [h]

/-- Of the `k` neighbours of a word of length `n + 1`, one has length `n` and `k - 1` have length
`n + 2`: a function of the length sums over them to `F n + (k - 1) • F (n + 2)`. -/
theorem sum_comp_length_prepend_of_length_eq_succ {k : ℕ} {M : Type*} [AddCommMonoid M]
    {x : RegularTreeVertex k} {n : ℕ} (hx : x.toList.length = n + 1) (F : ℕ → M) :
    ∑ a, F (prepend a x).toList.length = F n + (k - 1) • F (n + 2) := by
  obtain ⟨b, t, hbt⟩ := List.exists_cons_of_length_eq_add_one hx
  have hb : x.toList.head? = some b := by simp [hbt]
  have ht : t.length = n := by simpa [hbt] using hx
  have hne : ∀ a ∈ univ.erase b, F (prepend a x).toList.length = F (n + 2) := fun a ha ↦ by
    rw [toList_prepend_of_head?_ne (by simpa [hb] using (ne_of_mem_erase ha).symm),
      List.length_cons, hx]
  rw [← add_sum_erase _ _ (mem_univ b), sum_congr rfl hne, toList_prepend_of_head?_eq hb]
  simp [hbt, ht]

/-! ### The vertices at a given height -/

/-- The vertices of the `k`-regular tree at height `n`, that is, the reduced words of length
`n`. -/
noncomputable def regularTreeSphere (k n : ℕ) : Finset (RegularTreeVertex k) :=
  ((List.finite_length_eq (Fin k) n).preimage fun _ _ _ _ h ↦ ReducedWord.ext h).toFinset

@[simp]
theorem mem_regularTreeSphere {k n : ℕ} {x : RegularTreeVertex k} :
    x ∈ regularTreeSphere k n ↔ x.toList.length = n := by
  simp [regularTreeSphere]

/-- Double counting of the edges between two consecutive spheres. -/
private theorem card_regularTreeSphere_succ_eq_sum (k n : ℕ) :
    #(regularTreeSphere k (n + 1)) =
      ∑ x ∈ regularTreeSphere k n, ∑ a, if (prepend a x).toList.length = n + 1 then 1 else 0 := by
  have h : #(regularTreeSphere k (n + 1)) =
      ∑ y ∈ regularTreeSphere k (n + 1), ∑ a,
        if (prepend a y).toList.length = n then 1 else 0 := by
    rw [card_eq_sum_ones]
    refine sum_congr rfl fun y hy ↦ ?_
    simp [sum_comp_length_prepend_of_length_eq_succ (mem_regularTreeSphere.1 hy)
      fun m ↦ if m = n then 1 else 0]
  rw [h, sum_comm, sum_comm (s := regularTreeSphere k n)]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [← card_filter, ← card_filter]
  refine card_nbij' (prepend a) (prepend a) ?_ ?_ ?_ ?_ <;>
    simp +contextual [Set.MapsTo, Set.LeftInvOn]

/-- The root is the only vertex at height `0`. -/
@[simp]
theorem card_regularTreeSphere_zero (k : ℕ) : #(regularTreeSphere k 0) = 1 :=
  card_eq_one.2 ⟨regularTreeRoot k, by ext x; simp⟩

/-- There are `k (k - 1) ^ n` vertices of the `k`-regular tree at height `n + 1`. -/
@[simp]
theorem card_regularTreeSphere_succ (k n : ℕ) :
    #(regularTreeSphere k (n + 1)) = k * (k - 1) ^ n := by
  induction n with
  | zero =>
    rw [card_regularTreeSphere_succ_eq_sum, sum_congr rfl fun x hx ↦
      sum_comp_length_prepend_of_length_eq_zero (mem_regularTreeSphere.1 hx)
        fun m ↦ if m = 0 + 1 then 1 else 0]
    simp
  | succ n ih =>
    rw [card_regularTreeSphere_succ_eq_sum, sum_congr rfl fun x hx ↦
      sum_comp_length_prepend_of_length_eq_succ (mem_regularTreeSphere.1 hx)
        fun m ↦ if m = n + 1 + 1 then 1 else 0]
    simp [ih, pow_succ, mul_assoc, show n ≠ n + 1 + 1 by omega]

/-- There are `k (k - 1) ^ n` reduced words of length `n + 1`, counted with `Nat.card`. -/
theorem card_regularTreeVertex_length_eq_succ (k n : ℕ) :
    Nat.card {x : RegularTreeVertex k // x.toList.length = n + 1} = k * (k - 1) ^ n := by
  rw [← card_regularTreeSphere_succ]
  exact Nat.subtype_card _ fun x ↦ mem_regularTreeSphere

/-- At least `(k - 1) ^ n` vertices of the `k`-regular tree have height `n`. -/
theorem pow_le_card_regularTreeSphere (k n : ℕ) : (k - 1) ^ n ≤ #(regularTreeSphere k n) := by
  cases n with
  | zero => simp
  | succ n =>
    rw [card_regularTreeSphere_succ, pow_succ']
    gcongr
    omega

/-- At most `2 (k - 1) ^ n` vertices of the `k`-regular tree have height `n`, for `k ≥ 2`. -/
theorem card_regularTreeSphere_le {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    #(regularTreeSphere k n) ≤ 2 * (k - 1) ^ n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [card_regularTreeSphere_succ, pow_succ', ← mul_assoc]
    gcongr
    omega

/-- The sum of a radial function over the vertices whose heights lie in `T`. -/
theorem sum_biUnion_regularTreeSphere {k : ℕ} {M : Type*} [AddCommMonoid M] (T : Finset ℕ)
    (φ : ℕ → M) :
    ∑ x ∈ T.biUnion (regularTreeSphere k), φ x.toList.length =
      ∑ n ∈ T, #(regularTreeSphere k n) • φ n := by
  rw [sum_biUnion fun m _ n _ hmn ↦ disjoint_left.2 fun x hm hn ↦
    hmn ((mem_regularTreeSphere.1 hm).symm.trans (mem_regularTreeSphere.1 hn))]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [sum_congr rfl fun x hx ↦ by rw [mem_regularTreeSphere.1 hx], sum_const]

end TauCeti

namespace SimpleGraph

open TauCeti

open LinearAlgebra.FreeProduct.ReducedWord
  (prepend toList_prepend_of_head?_eq toList_prepend_of_head?_ne)

variable {W : Type*} {T : SimpleGraph W} {k : ℕ}

/-- Given a base vertex `w₀` and a numbering `e v` of the neighbours of every vertex `v` of `T`
by `Fin k`, the vertex of `T` reached along a word, read from its last letter, together with a
numbering of its neighbours in which the first letter of the word numbers the vertex reached along
the rest of the word. -/
private noncomputable def treeFrame (w₀ : W) (e : ∀ v, Fin k ≃ T.neighborSet v) :
    List (Fin k) → Σ v : W, Fin k ≃ T.neighborSet v
  | [] => ⟨w₀, e w₀⟩
  | a :: l =>
    let v := (treeFrame w₀ e l).snd a
    ⟨v, (Equiv.swap a ((e v).symm ⟨(treeFrame w₀ e l).fst, v.property.symm⟩)).trans (e v)⟩

private theorem treeFrame_cons_fst (w₀ : W) (e : ∀ v, Fin k ≃ T.neighborSet v) (a : Fin k)
    (l : List (Fin k)) : (treeFrame w₀ e (a :: l)).fst = (treeFrame w₀ e l).snd a :=
  rfl

private theorem treeFrame_cons_snd_self (w₀ : W) (e : ∀ v, Fin k ≃ T.neighborSet v) (a : Fin k)
    (l : List (Fin k)) : ((treeFrame w₀ e (a :: l)).snd a : W) = (treeFrame w₀ e l).fst := by
  rw [treeFrame]
  dsimp only
  rw [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.apply_symm_apply]

/-- The vertex of `T` reached along `prepend a x` is the neighbour numbered `a` of the vertex
reached along `x`. -/
private theorem treeFrame_prepend (w₀ : W) (e : ∀ v, Fin k ≃ T.neighborSet v) (a : Fin k)
    (x : RegularTreeVertex k) :
    (treeFrame w₀ e (prepend a x).toList).fst = (treeFrame w₀ e x.toList).snd a := by
  by_cases hx : x.toList.head? = some a
  · obtain ⟨l, hl⟩ := List.head?_eq_some_iff.mp hx
    rw [toList_prepend_of_head?_eq hx, hl, List.tail_cons, treeFrame_cons_snd_self]
  · rw [toList_prepend_of_head?_ne hx, treeFrame_cons_fst]

/-- The homomorphism from the regular tree attached to a base vertex and numberings of the
neighbourhoods. -/
private noncomputable def treeHom (w₀ : W) (e : ∀ v, Fin k ≃ T.neighborSet v) :
    regularTree k →g T where
  toFun x := (treeFrame w₀ e x.toList).fst
  map_rel' {x y} h := by
    obtain ⟨a, rfl⟩ := regularTree_adj_iff_exists_prepend.mp h
    have := ((treeFrame w₀ e x.toList).snd a).property
    rwa [← treeFrame_prepend] at this

private theorem treeHom_prepend (w₀ : W) (e : ∀ v, Fin k ≃ T.neighborSet v) (a : Fin k)
    (x : RegularTreeVertex k) : treeHom w₀ e (prepend a x) = (treeFrame w₀ e x.toList).snd a :=
  treeFrame_prepend w₀ e a x

private theorem bijOn_treeHom (w₀ : W) (e : ∀ v, Fin k ≃ T.neighborSet v)
    (x : RegularTreeVertex k) :
    Set.BijOn (treeHom w₀ e) ((regularTree k).neighborSet x) (T.neighborSet (treeHom w₀ e x)) := by
  rw [neighborSet_regularTree]
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨a, rfl⟩
    rw [treeHom_prepend]
    exact ((treeFrame w₀ e x.toList).snd a).property
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ h
    rw [treeHom_prepend, treeHom_prepend] at h
    rw [(treeFrame w₀ e x.toList).snd.injective (Subtype.ext h)]
  · intro w hw
    obtain ⟨a, ha⟩ := (treeFrame w₀ e x.toList).snd.surjective ⟨w, hw⟩
    exact ⟨prepend a x, ⟨a, rfl⟩, by rw [treeHom_prepend, ha]⟩

/-- **The regular tree covers.** The regular tree `regularTree k` covers every connected graph in
which every vertex has exactly `k` neighbours. -/
theorem Connected.exists_isCovering_regularTree (hT : T.Connected)
    (hdeg : ∀ v, (T.neighborSet v).encard = k) : ∃ f : regularTree k →g T, f.IsCovering := by
  obtain ⟨w₀⟩ := hT.nonempty
  have e : ∀ v, Fin k ≃ T.neighborSet v := fun v ↦ by
    have hfin := Set.finite_of_encard_eq_coe (hdeg v)
    have := hfin.to_subtype
    refine (Finite.equivFinOfCardEq ?_).symm
    rw [Nat.card_coe_set_eq, ← Nat.cast_inj (R := ℕ∞), hfin.cast_ncard_eq, hdeg v]
  let f := treeHom w₀ e
  exact ⟨f, Hom.isCovering_iff.mpr
    ⟨f.surjective_of_surjOn_neighborSet hT.preconnected
      fun x ↦ (bijOn_treeHom w₀ e x).surjOn, bijOn_treeHom w₀ e⟩⟩

/-- **Uniqueness of the regular tree.** Every tree in which every vertex has exactly `k`
neighbours is isomorphic to the regular tree `regularTree k`. -/
theorem IsTree.nonempty_iso_regularTree (hT : T.IsTree)
    (hdeg : ∀ v, (T.neighborSet v).encard = k) : Nonempty (T ≃g regularTree k) := by
  obtain ⟨f, hf⟩ := hT.connected.exists_isCovering_regularTree hdeg
  exact ⟨(hf.isoOfInjective (f.injective_of_injOn_neighborSet
    (isTree_regularTree k).connected.preconnected hT.isAcyclic
    fun x ↦ (hf.bijOn_neighborSet x).injOn)).symm⟩

end SimpleGraph

namespace TauCeti

/-- **The regular tree.** The regular tree `regularTree k` is a tree, every vertex has exactly `k`
neighbours, and every tree in which every vertex has exactly `k` neighbours is isomorphic to it.
Neighbourhoods are counted with `Set.encard`, so that a vertex of infinite degree does not count
as having `0` neighbours. -/
theorem regularTree_spec (k : ℕ) :
    (regularTree k).IsTree ∧ (∀ v, ((regularTree k).neighborSet v).encard = k) ∧
      ∀ {W : Type*} (T : SimpleGraph W), T.IsTree →
        (∀ v, (T.neighborSet v).encard = k) → Nonempty (T ≃g regularTree k) :=
  ⟨isTree_regularTree k, encard_neighborSet_regularTree, fun _ hT hdeg ↦
    hT.nonempty_iso_regularTree hdeg⟩

end TauCeti
