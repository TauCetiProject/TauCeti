/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.SignType.Specializes
public import TauCeti.Data.Finset.Powerset
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Basic
import TauCeti.Combinatorics.Tucker.Octahedral
import TauCeti.Order.Chain
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset

/-!
# The octahedral Tucker lemma on the octagon

For `n = 2` the barycentric subdivision of the boundary of the cross-polytope is an octagon. Its
vertices are the eight nonzero sign vectors of length two, and its edges join comparable ones. This
file lists the octagon and its flag of hemispheres, and states the octahedral Tucker lemma
`TauCeti.octahedral_tucker` on it: an antipodal labelling by `±1` changes sign along an edge. For
`n = 1` no labelling with nonzero labels satisfies the hypotheses of the lemma.

## Main results

* `comparable_iff_exists_octagon`: two different nonzero sign vectors of length two are comparable
  exactly when they are neighbours on the octagon.
* `mem_faces_octagon_zero_iff`: the smallest hemisphere is the vertex `(1, 0)`.
* `mem_faces_octagonPath_iff`: the upper hemisphere is a path of four edges from `(1, 0)` to
  `(-1, 0)`.
* `exists_octagon_opposite_labels`: an antipodal labelling of the octagon by `±1` changes sign along
  an edge.

## References

* G. M. Ziegler, *Generalized Kneser coloring theorems with combinatorial proofs*, Invent. Math.
  147 (2002), 671–691, arXiv:math/0103146: Lemma 4.1.
* J. Matoušek, *A combinatorial proof of Kneser's conjecture*, Combinatorica 24 (2004),
  163–170: §2.
* T. Prescott and F. E. Su, *A constructive proof of Ky Fan's generalization of Tucker's lemma*,
  J. Combin. Theory Ser. A 111 (2005), 257–265, arXiv:math/0310444: the flag of hemispheres
  (p. 2).
-/

public section

open Finset

namespace TauCeti.Examples.Tucker

/-- The nonzero sign vectors of length two, in cyclic order. -/
@[expose] def octagon : Fin 8 → Fin 2 → SignType :=
  ![![1, 0], ![1, 1], ![0, 1], ![-1, 1], ![-1, 0], ![-1, -1], ![0, -1], ![1, -1]]

/-- The eight vertices of the octagon are different. -/
theorem octagon_injective : Function.Injective octagon := by decide +kernel

/-- The vertices of the octagon are the nonzero sign vectors. -/
@[simp] theorem exists_octagon_eq_iff {X : Fin 2 → SignType} : (∃ i, octagon i = X) ↔ X ≠ 0 :=
  (by decide +kernel : ∀ X, (∃ i, octagon i = X) ↔ X ≠ 0) X

/-- Opposite vertices of the octagon are antipodal. -/
@[simp] theorem octagon_add_four (i : Fin 8) : octagon (i + 4) = -octagon i := by
  revert i
  decide +kernel

/-- Two different nonzero sign vectors of length two are comparable exactly when they are neighbours
on the octagon. -/
theorem comparable_iff_exists_octagon {X Y : Fin 2 → SignType} (hX : X ≠ 0) (hY : Y ≠ 0)
    (hXY : X ≠ Y) : SignSpecializes X Y ∨ SignSpecializes Y X ↔
      ∃ i, ({X, Y} : Finset (Fin 2 → SignType)) = {octagon i, octagon (i + 1)} :=
  (by decide +kernel : ∀ X Y : Fin 2 → SignType, X ≠ 0 → Y ≠ 0 → X ≠ Y →
    (SignSpecializes X Y ∨ SignSpecializes Y X ↔
      ∃ i, ({X, Y} : Finset (Fin 2 → SignType)) = {octagon i, octagon (i + 1)})) X Y hX hY hXY

/-- For `n = 2` the members of the `0`-th hemisphere of the flag used for the octahedral Tucker
lemma, the chains of nonzero sign vectors `X` with `X 1 = 0` and `0 ≤ X 0`, are the faces of the
vertex `(1, 0)`. -/
theorem mem_faces_octagon_zero_iff {s : Finset (Fin 2 → SignType)} :
    s ∈ faces {{octagon 0}} ↔
      IsChain SignSpecializes (s : Set (Fin 2 → SignType)) ∧
        ∀ X ∈ s, X ≠ 0 ∧ X 1 = 0 ∧ 0 ≤ X 0 :=
  (by decide +kernel : ∀ s : Finset (Fin 2 → SignType), s ∈ faces {{octagon 0}} ↔
    IsChain SignSpecializes (s : Set (Fin 2 → SignType)) ∧
      ∀ X ∈ s, X ≠ 0 ∧ X 1 = 0 ∧ 0 ≤ X 0) s

/-- The path `(1, 0), (1, 1), (0, 1), (-1, 1), (-1, 0)` in the octagon, as its set of edges. -/
@[expose] def octagonPath : Finset (Finset (Fin 2 → SignType)) :=
  {{![1, 0], ![1, 1]}, {![1, 1], ![0, 1]}, {![0, 1], ![-1, 1]}, {![-1, 1], ![-1, 0]}}

/-- The four edges of the path are its faces with two vertices. -/
theorem mem_octagonPath_iff {s : Finset (Fin 2 → SignType)} :
    s ∈ octagonPath ↔ s ∈ faces octagonPath ∧ #s = 2 :=
  mem_iff_mem_faces_and_card_eq (by decide +kernel)

/-- For `n = 2` the members of the `1`-st hemisphere of that flag, the chains of nonzero sign
vectors `X` with `0 ≤ X 1`, are the faces of the path `(1, 0), (1, 1), (0, 1), (-1, 1), (-1, 0)`. -/
theorem mem_faces_octagonPath_iff {s : Finset (Fin 2 → SignType)} :
    s ∈ faces octagonPath ↔
      IsChain SignSpecializes (s : Set (Fin 2 → SignType)) ∧ ∀ X ∈ s, X ≠ 0 ∧ 0 ≤ X 1 :=
  (by decide +kernel : ∀ s : Finset (Fin 2 → SignType), s ∈ faces octagonPath ↔
    IsChain SignSpecializes (s : Set (Fin 2 → SignType)) ∧ ∀ X ∈ s, X ≠ 0 ∧ 0 ≤ X 1) s

/-- An antipodal labelling of the vertices of the octagon by `±1` changes sign along an edge. -/
theorem exists_octagon_opposite_labels (lab : (Fin 2 → SignType) → ℤ)
    (hlab : ∀ X, X ≠ 0 → lab X = 1 ∨ lab X = -1) (hanti : ∀ X, X ≠ 0 → lab (-X) = -lab X) :
    ∃ i, lab (octagon (i + 1)) = -lab (octagon i) := by
  obtain ⟨A, B, hA, hAB, h⟩ := octahedral_tucker two_pos lab
    (fun X hX => by rcases hlab X hX with h | h <;> rw [h] <;> decide) hanti
  have hB : B ≠ 0 := by
    rintro rfl
    exact hA (funext fun j => (signSpecializes_iff.1 hAB j).elim id id)
  have hne : A ≠ B := by
    rintro rfl
    have := hlab A hA
    omega
  obtain ⟨i, hi⟩ := (comparable_iff_exists_octagon hA hB hne).1 (.inl hAB)
  refine ⟨i, ?_⟩
  rw [← coe_inj, coe_pair, coe_pair, Set.pair_eq_pair_iff] at hi
  rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

/-- For `n = 1` no labelling satisfies the hypotheses of the octahedral Tucker lemma together with
the condition that the labels are nonzero. -/
example : ¬∃ lab : (Fin 1 → SignType) → ℤ, ∀ X, X ≠ 0 → lab X ≠ 0 ∧ |lab X| < (1 : ℕ) := by
  rintro ⟨lab, h⟩
  have := h 1 (by decide)
  exact this.1 (by simpa using this.2)

end TauCeti.Examples.Tucker
