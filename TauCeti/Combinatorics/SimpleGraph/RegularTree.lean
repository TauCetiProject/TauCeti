/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Set.Card
import TauCeti.Combinatorics.SimpleGraph.Acyclic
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

* `TauCeti.RegularTreeVertex k`: the reduced words over `Fin k`.
* `TauCeti.RegularTreeVertex.prepend a x`: prepend the letter `a` to `x`, with cancellation.
* `TauCeti.regularTree k`: the `k`-regular tree on the reduced words.
* `TauCeti.regularTreeRoot k`: its root, the empty word.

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

For the uniqueness, numberings of the neighbourhoods of a tree `T` by `Fin k` determine,
level by level from a base vertex, a homomorphism from `regularTree k` to `T` that maps every
neighbourhood bijectively onto a neighbourhood. Such a covering of an acyclic graph by a connected
graph is injective (`SimpleGraph.Hom.injective_of_injOn_neighborSet`), hence an isomorphism.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer Universitext (2012), §6.4,
  p. 95.
-/

public section

open SimpleGraph

namespace TauCeti

/-- The vertices of the `k`-regular tree: the reduced words over the alphabet `Fin k`, the lists
of letters in which no two adjacent letters are equal. -/
@[ext]
structure RegularTreeVertex (k : ℕ) where
  /-- The underlying list of letters. -/
  word : List (Fin k)
  /-- No two adjacent letters are equal. -/
  isChain_word : word.IsChain (· ≠ ·)
  deriving DecidableEq

/-- The root of the `k`-regular tree, the empty word. -/
def regularTreeRoot (k : ℕ) : RegularTreeVertex k :=
  ⟨[], List.isChain_nil⟩

@[simp]
theorem word_regularTreeRoot (k : ℕ) : (regularTreeRoot k).word = [] :=
  (rfl)

instance (k : ℕ) : Inhabited (RegularTreeVertex k) :=
  ⟨regularTreeRoot k⟩

/-- The `k`-regular tree: a reduced word is adjacent to the words obtained by prepending a letter
to it or by removing its first letter. -/
def regularTree (k : ℕ) : SimpleGraph (RegularTreeVertex k) :=
  fromRel fun x y ↦ ∃ a, y.word = a :: x.word

/-- **The adjacency criterion.** Two reduced words are adjacent in the regular tree iff one is the
other with a letter prepended. Such words have different lengths, so they are distinct. -/
@[simp]
theorem regularTree_adj {k : ℕ} {x y : RegularTreeVertex k} :
    (regularTree k).Adj x y ↔ (∃ a, y.word = a :: x.word) ∨ ∃ a, x.word = a :: y.word := by
  rw [regularTree, fromRel_adj, and_iff_right_iff_imp]
  rintro (⟨a, h⟩ | ⟨a, h⟩) rfl <;> simp at h

namespace RegularTreeVertex

variable {k : ℕ}

/-- Prepend the letter `a` to the reduced word `x`, cancelling it against the first letter of `x`
when that letter is `a`. This is left multiplication by the generator `a` in the free product of
`k` copies of `ℤ/2ℤ`. -/
def prepend (a : Fin k) : RegularTreeVertex k → RegularTreeVertex k
  | ⟨[], _⟩ => ⟨[a], List.isChain_singleton a⟩
  | ⟨b :: l, h⟩ =>
    if hab : a = b then ⟨l, h.tail⟩ else ⟨a :: b :: l, h.cons_cons hab⟩

theorem word_prepend (a : Fin k) (x : RegularTreeVertex k) :
    (prepend a x).word = if x.word.head? = some a then x.word.tail else a :: x.word := by
  obtain ⟨_ | ⟨b, l⟩, h⟩ := x
  · rfl
  · by_cases hab : a = b
    · subst hab
      simp [prepend]
    · simp [prepend, hab, Ne.symm hab]

@[simp]
theorem word_prepend_of_head?_eq (a : Fin k) {x : RegularTreeVertex k}
    (hx : x.word.head? = some a) : (prepend a x).word = x.word.tail := by
  simp [word_prepend, hx]

@[simp]
theorem word_prepend_of_head?_ne (a : Fin k) {x : RegularTreeVertex k}
    (hx : x.word.head? ≠ some a) : (prepend a x).word = a :: x.word := by
  simp [word_prepend, hx]

/-- Prepending the same letter twice cancels. -/
@[simp]
theorem prepend_prepend (a : Fin k) (x : RegularTreeVertex k) : prepend a (prepend a x) = x := by
  obtain ⟨_ | ⟨b, _ | ⟨c, l⟩⟩, h⟩ := x
  · simp [prepend]
  · by_cases hab : a = b <;> simp [prepend, hab]
  · by_cases hab : a = b
    · subst hab
      simp [prepend, (List.isChain_cons_cons.mp h).1]
    · simp [prepend, hab]

/-- Prepending a letter is a bijection of the reduced words. -/
theorem prepend_involutive (a : Fin k) : Function.Involutive (prepend a) :=
  prepend_prepend a

/-- Prepending distinct letters to the same reduced word gives distinct words. -/
theorem prepend_left_injective (x : RegularTreeVertex k) :
    Function.Injective fun a ↦ prepend a x := by
  intro a b hab
  have hw := congrArg word hab
  simp only at hw
  rw [word_prepend, word_prepend] at hw
  split_ifs at hw with ha hb hb
  · exact Option.some_injective _ (ha.symm.trans hb)
  · exact absurd (congrArg List.length hw) (by simp)
  · exact absurd (congrArg List.length hw) (by simp; omega)
  · exact (List.cons_eq_cons.mp hw).1

end RegularTreeVertex

open RegularTreeVertex

/-- The neighbours of a reduced word `x` in the regular tree are the words `prepend a x`. -/
theorem neighborSet_regularTree {k : ℕ} (x : RegularTreeVertex k) :
    (regularTree k).neighborSet x = Set.range fun a ↦ prepend a x := by
  ext y
  rw [mem_neighborSet, regularTree_adj, Set.mem_range]
  constructor
  · rintro (⟨a, h⟩ | ⟨a, h⟩)
    · refine ⟨a, RegularTreeVertex.ext ?_⟩
      rw [h, word_prepend_of_head?_ne]
      intro hx
      obtain ⟨l, hl⟩ := List.head?_eq_some_iff.mp hx
      have := y.isChain_word
      rw [h, hl, List.isChain_cons_cons] at this
      exact this.1 rfl
    · exact ⟨a, RegularTreeVertex.ext (by simp [h])⟩
  · rintro ⟨a, rfl⟩
    by_cases hx : x.word.head? = some a
    · obtain ⟨l, hl⟩ := List.head?_eq_some_iff.mp hx
      exact Or.inr ⟨a, by simp [hl]⟩
    · exact Or.inl ⟨a, word_prepend_of_head?_ne _ hx⟩

/-- Adjacency in the regular tree, in terms of `RegularTreeVertex.prepend`. -/
theorem regularTree_adj_iff_exists_prepend {k : ℕ} {x y : RegularTreeVertex k} :
    (regularTree k).Adj x y ↔ ∃ a, prepend a x = y := by
  rw [← mem_neighborSet, neighborSet_regularTree, Set.mem_range]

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

/-- Every reduced word is joined to the root by a walk. -/
private theorem reachable_regularTreeRoot {k : ℕ} (x : RegularTreeVertex k) :
    (regularTree k).Reachable (regularTreeRoot k) x := by
  obtain ⟨l, hl⟩ := x
  induction l with
  | nil => rfl
  | cons a l ih =>
    exact (ih hl.tail).trans (regularTree_adj.mpr (Or.inl ⟨a, rfl⟩)).reachable

/-- The regular tree is a tree. -/
theorem isTree_regularTree (k : ℕ) : (regularTree k).IsTree := by
  refine ⟨.mk fun x y ↦ (reachable_regularTreeRoot x).symm.trans (reachable_regularTreeRoot y),
    isAcyclic_of_forall_adj_le_eq (fun x ↦ x.word.length) ?_⟩
  -- The only neighbour of a word that is not longer than it is the word without its first letter.
  have key : ∀ {v u : RegularTreeVertex k}, (regularTree k).Adj v u →
      u.word.length ≤ v.word.length → u.word = v.word.tail := by
    intro v u h hle
    rcases regularTree_adj.mp h with ⟨a, h⟩ | ⟨a, h⟩
    · rw [h, List.length_cons] at hle
      omega
    · simp [h]
  intro v u w hu hw hule hwle
  exact RegularTreeVertex.ext ((key hu hule).trans (key hw hwle).symm)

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
    (treeFrame w₀ e (prepend a x).word).fst = (treeFrame w₀ e x.word).snd a := by
  by_cases hx : x.word.head? = some a
  · obtain ⟨l, hl⟩ := List.head?_eq_some_iff.mp hx
    rw [word_prepend_of_head?_eq _ hx, hl, List.tail_cons, treeFrame_cons_snd_self]
  · rw [word_prepend_of_head?_ne _ hx, treeFrame_cons_fst]

/-- The homomorphism from the regular tree attached to a base vertex and numberings of the
neighbourhoods. -/
private noncomputable def treeHom (w₀ : W) (e : ∀ v, Fin k ≃ T.neighborSet v) :
    regularTree k →g T where
  toFun x := (treeFrame w₀ e x.word).fst
  map_rel' {x y} h := by
    obtain ⟨a, rfl⟩ := regularTree_adj_iff_exists_prepend.mp h
    have := ((treeFrame w₀ e x.word).snd a).property
    rwa [← treeFrame_prepend] at this

private theorem treeHom_prepend (w₀ : W) (e : ∀ v, Fin k ≃ T.neighborSet v) (a : Fin k)
    (x : RegularTreeVertex k) : treeHom w₀ e (prepend a x) = (treeFrame w₀ e x.word).snd a :=
  treeFrame_prepend w₀ e a x

private theorem bijOn_treeHom (w₀ : W) (e : ∀ v, Fin k ≃ T.neighborSet v)
    (x : RegularTreeVertex k) :
    Set.BijOn (treeHom w₀ e) ((regularTree k).neighborSet x) (T.neighborSet (treeHom w₀ e x)) := by
  rw [neighborSet_regularTree]
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨a, rfl⟩
    rw [treeHom_prepend]
    exact ((treeFrame w₀ e x.word).snd a).property
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ h
    rw [treeHom_prepend, treeHom_prepend] at h
    rw [(treeFrame w₀ e x.word).snd.injective (Subtype.ext h)]
  · intro w hw
    obtain ⟨a, ha⟩ := (treeFrame w₀ e x.word).snd.surjective ⟨w, hw⟩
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
