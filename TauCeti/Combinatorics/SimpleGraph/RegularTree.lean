/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import TauCeti.Algebra.Cluster.ExchangeGraph
import Mathlib.Data.Set.Card
import TauCeti.Combinatorics.SimpleGraph.Covering

/-!
# The regular tree

The `k`-regular tree is realised on the reduced words over the alphabet `Fin k`, the lists of
letters with no two equal adjacent letters. A word is adjacent to the words obtained from it by
prepending a letter or by removing its first letter. Equivalently, it is the Cayley graph of the
free product of `k` copies of `ℤ/2ℤ`, with respect to the `k` generators: prepending the letter
`a` to a word, and cancelling it against the first letter when that letter is `a`, is
`TauCeti.RegularTreeVertex.prepend a`, and the neighbours of a word `x` are exactly the `k`
distinct words `prepend a x`.

The graph is a tree in which every vertex has exactly `k` neighbours, and it is the only such tree
up to isomorphism: a tree in which every vertex has exactly `k` neighbours is isomorphic to it.
Neighbourhoods are counted with `Set.encard`, so that no finiteness is assumed of the tree. The
`k`-regular tree is the universal cover of every connected `k`-regular graph [BH, §6.4], and it
is the model against which the spectra of large regular graphs are compared.

## Main definitions

* `TauCeti.RegularTreeVertex k`: the reduced words over `Fin k`, that is
  `LinearAlgebra.FreeProduct.ReducedWord (Fin k)`.
* `TauCeti.RegularTreeVertex.prepend a x`: prepend the letter `a` to `x`, with cancellation.
* `TauCeti.regularTree k`: the `k`-regular tree on the reduced words.
* `TauCeti.regularTreeRoot k`: its root, the empty word.
* `TauCeti.regularTreeIsoMutationTree k`: reversing words, an isomorphism onto the mutation tree
  `TauCeti.Mutation.mutationTree (Fin k)`.

## Main results

* `TauCeti.regularTree_adj`: two words are adjacent iff one is the other with a letter
  prepended.
* `TauCeti.neighborSet_regularTree`: the neighbours of `x` are the words `prepend a x`.
* `TauCeti.isTree_regularTree`: the regular tree is a tree.
* `TauCeti.encard_neighborSet_regularTree`, `TauCeti.isRegularOfDegree_regularTree`: every vertex
  has exactly `k` neighbours.
* `SimpleGraph.IsTree.nonempty_iso_regularTree`: every tree in which every vertex has exactly `k`
  neighbours is isomorphic to `regularTree k`.
* `TauCeti.regularTree_spec`: the three properties together.

## Implementation notes

The mutation tree joins a reduced word to the words obtained by appending a letter or removing the
last letter, so reversing words identifies it with `regularTree k`. That it is a tree is
transported along this isomorphism, and `TauCeti.RegularTreeVertex.prepend a` is the mirror image
of the mutation step `LinearAlgebra.FreeProduct.ReducedWord.step a`.

For the uniqueness, numberings of the neighbourhoods of a tree `T` by `Fin k` determine,
level by level from a base vertex, a homomorphism from `regularTree k` to `T` that maps every
neighbourhood bijectively onto a neighbourhood. Such a covering of an acyclic graph by a connected
graph is injective (`SimpleGraph.Hom.injective_of_injOn_neighborSet`), hence an isomorphism.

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
@[simp]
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

namespace RegularTreeVertex

variable {k : ℕ}

/-- Prepend the letter `a` to the reduced word `x`, cancelling it against the first letter of `x`
when that letter is `a`. This is left multiplication by the generator `a` in the free product of
`k` copies of `ℤ/2ℤ`, and the mirror image of the mutation step
`LinearAlgebra.FreeProduct.ReducedWord.step a`, which acts on the last letter. -/
def prepend (a : Fin k) (x : RegularTreeVertex k) : RegularTreeVertex k :=
  (ReducedWord.step a x.reverse).reverse

@[simp]
theorem toList_prepend_of_head?_eq (a : Fin k) {x : RegularTreeVertex k}
    (hx : x.toList.head? = some a) : (prepend a x).toList = x.toList.tail := by
  rw [prepend, ReducedWord.toList_reverse,
    ReducedWord.toList_step_of_getLast?_eq (by rwa [ReducedWord.toList_reverse,
      List.getLast?_reverse]), List.dropLast_reverse, List.reverse_reverse]

@[simp]
theorem toList_prepend_of_head?_ne (a : Fin k) {x : RegularTreeVertex k}
    (hx : x.toList.head? ≠ some a) : (prepend a x).toList = a :: x.toList := by
  rw [prepend, ReducedWord.toList_reverse,
    ReducedWord.toList_step_of_getLast?_ne (by rwa [ReducedWord.toList_reverse,
      List.getLast?_reverse]), List.reverse_append, ReducedWord.toList_reverse,
    List.reverse_reverse, List.reverse_singleton, List.singleton_append]

/-- Prepending the same letter twice cancels. -/
@[simp]
theorem prepend_prepend (a : Fin k) (x : RegularTreeVertex k) : prepend a (prepend a x) = x := by
  simp [prepend]

/-- Prepending a letter is a bijection of the reduced words. -/
theorem prepend_involutive (a : Fin k) : Function.Involutive (prepend a) :=
  prepend_prepend a

/-- Prepending distinct letters to the same reduced word gives distinct words. -/
theorem prepend_left_injective (x : RegularTreeVertex k) :
    Function.Injective fun a ↦ prepend a x :=
  fun _ _ h ↦ ReducedWord.step_inj.1 (ReducedWord.reverse_injective h)

end RegularTreeVertex

open RegularTreeVertex

/-- Adjacency in the regular tree, in terms of `RegularTreeVertex.prepend`. -/
theorem regularTree_adj_iff_exists_prepend {k : ℕ} {x y : RegularTreeVertex k} :
    (regularTree k).Adj x y ↔ ∃ a, prepend a x = y := by
  rw [← (regularTreeIsoMutationTree k).map_adj_iff, regularTreeIsoMutationTree_apply,
    regularTreeIsoMutationTree_apply, Mutation.mutationTree_adj]
  refine exists_congr fun a ↦ ?_
  rw [prepend, ← ReducedWord.reverse_injective.eq_iff, ReducedWord.reverse_reverse]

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
theorem isRegularOfDegree_regularTree (k : ℕ) : (regularTree k).IsRegularOfDegree k := by
  intro x
  rw [← card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
    Set.ncard_def, encard_neighborSet_regularTree, ENat.toNat_natCast]

/-- The regular tree is a tree. -/
theorem isTree_regularTree (k : ℕ) : (regularTree k).IsTree :=
  (regularTreeIsoMutationTree k).isTree_iff.2 Mutation.mutationTree_isTree

end TauCeti

namespace SimpleGraph.IsTree

open TauCeti TauCeti.RegularTreeVertex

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
    rw [toList_prepend_of_head?_eq _ hx, hl, List.tail_cons, treeFrame_cons_snd_self]
  · rw [toList_prepend_of_head?_ne _ hx, treeFrame_cons_fst]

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

/-- **Uniqueness of the regular tree.** Every tree in which every vertex has exactly `k`
neighbours is isomorphic to the regular tree `regularTree k`. -/
theorem nonempty_iso_regularTree (hT : T.IsTree) (hdeg : ∀ v, (T.neighborSet v).encard = k) :
    Nonempty (T ≃g regularTree k) := by
  obtain ⟨w₀⟩ := hT.connected.nonempty
  have e : ∀ v, Fin k ≃ T.neighborSet v := fun v ↦ by
    have hfin := Set.finite_of_encard_eq_coe (hdeg v)
    have := hfin.fintype
    refine (Fintype.equivFinOfCardEq ?_).symm
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_def, hdeg v, ENat.toNat_natCast]
  let f := treeHom w₀ e
  have hf : f.IsCovering := Hom.isCovering_iff.mpr
    ⟨f.surjective_of_surjOn_neighborSet hT.connected.preconnected
      fun x ↦ (bijOn_treeHom w₀ e x).surjOn, bijOn_treeHom w₀ e⟩
  exact ⟨(hf.isoOfInjective (f.injective_of_injOn_neighborSet
    (isTree_regularTree k).connected.preconnected hT.isAcyclic
    fun x ↦ (bijOn_treeHom w₀ e x).injOn)).symm⟩

end SimpleGraph.IsTree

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
