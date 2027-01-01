/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SetFamily.ColorabilityDefect
public import TauCeti.Combinatorics.SimpleGraph.Kneser.ChromaticNumber
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# Examples of Kneser graphs, their colourings and colourability defects

Small cases of Kneser's conjecture and of Dol'nikov's theorem, and examples showing that their
hypotheses are needed.

* The Petersen graph `KG(5, 2)` coloured by least elements, capped at `2` (`petersenColoring`), with
  its colour classes of `4`, `3` and `3` vertices.
* The chromatic numbers of `KG(6, 2)`, `KG(7, 2)` and `KG(7, 3)`, and the size and degree of
  `KG(7, 3)`.
* Kneser's formula fails for `k = 0`, and for `n = k = 2`, where `2k ≤ n + 1` fails.
* Dol'nikov's bound is an equality for the `k`-subsets of an `n`-set with `k ≥ 1` and
  `2k ≤ n + 1`. It is strict for the `2`-subsets of `Fin 4` containing `0`, a 2-colourable family
  whose Kneser graph has no edge but has a vertex.
* Dol'nikov's bound fails for the family `{∅}`, whose Kneser graph has chromatic number `1` and
  whose defect is infinite.

## References

* G. M. Ziegler, *Generalized Kneser coloring theorems with combinatorial proofs*, Invent. Math.
  147 (2002), 671–691, arXiv:math/0103146: §2, Lemmas 3.1 and 3.2, and Theorem 4.2.
-/

public section

open Finset SimpleGraph

namespace TauCeti.Examples.Kneser

/-! ### The Petersen graph -/

/-- The colouring of the Petersen graph `KG(5, 2)` by least elements, capped at `2`: a pair
containing `0` has colour `0`, a pair of least element `1` has colour `1`, and the three pairs in
`{2, 3, 4}` have colour `2`. -/
def petersenColoring : petersenGraph.Coloring (Fin 3) :=
  Coloring.mk (fun S => if 0 ∈ S.val then 0 else if 1 ∈ S.val then 1 else 2) (by decide)

/-- The colour of a vertex of the Petersen graph. -/
@[simp]
theorem petersenColoring_apply (S : {S : Finset (Fin 5) | #S = 2}) :
    petersenColoring S = if 0 ∈ S.val then 0 else if 1 ∈ S.val then 1 else 2 :=
  (rfl)

/-- The three colour classes have `4`, `3` and `3` vertices. -/
example : (fun i => #{S | petersenColoring S = i}) = ![4, 3, 3] := by decide

/-- No colouring of the Petersen graph uses fewer colours. -/
example : IsLeast {r | petersenGraph.Colorable r} 3 :=
  ⟨⟨petersenColoring⟩, fun _ hr => by
    simpa using card_add_two_le_of_colorable_kneserGraph two_pos hr⟩

/-! ### Other chromatic numbers -/

/-- `KG(6, 2)` has chromatic number `4`. -/
example : (kneserGraph (Fin 6) 2).chromaticNumber = 4 := by
  simpa using chromaticNumber_kneserGraph (α := Fin 6) two_pos (by simp)

/-- `KG(7, 2)` has chromatic number `5`. -/
example : (kneserGraph (Fin 7) 2).chromaticNumber = 5 := by
  simpa using chromaticNumber_kneserGraph (α := Fin 7) two_pos (by simp)

/-- `KG(7, 3)` has `35` vertices, is `4`-regular and has chromatic number `3`. -/
example : Fintype.card {S : Finset (Fin 7) | #S = 3} = 35 ∧
    (kneserGraph (Fin 7) 3).IsRegularOfDegree 4 ∧
    (kneserGraph (Fin 7) 3).chromaticNumber = 3 :=
  ⟨by simp [Nat.choose],
    by simpa using isRegularOfDegree_kneserGraph (α := Fin 7) three_pos,
    by simpa using chromaticNumber_kneserGraph (α := Fin 7) three_pos (by simp)⟩

/-- For `k ≥ 1` and `n = 2k - 1` the graph has vertices but no edge, and the formula gives `1`. -/
example {k : ℕ} (hk : 0 < k) : (kneserGraph (Fin (2 * k - 1)) k).chromaticNumber = 1 := by
  have h : 2 * k - 1 + 2 - 2 * k = 1 := by omega
  simpa [h] using chromaticNumber_kneserGraph (α := Fin (2 * k - 1)) hk (by simp; omega)

/-- The hypothesis `k ≥ 1` of Kneser's conjecture is needed: `KG(n, 0)` has chromatic number `1`,
not `n + 2`. -/
example (n : ℕ) : (kneserGraph (Fin n) 0).chromaticNumber = 1 ∧
    (1 : ℕ∞) ≠ (Fintype.card (Fin n) + 2 - 2 * 0 : ℕ) := by
  refine ⟨by rw [kneserGraph_zero, chromaticNumber_bot], ?_⟩
  rw [← Nat.cast_one, Ne, Nat.cast_inj]
  omega

/-- The hypothesis `2k ≤ n + 1` of Kneser's conjecture is needed: `KG(2, 2)` has chromatic number
`1`, while `n + 2 - 2k = 0`. -/
example : (kneserGraph (Fin 2) 2).chromaticNumber = 1 ∧
    Fintype.card (Fin 2) + 2 - 2 * 2 = 0 := by
  have : Nonempty {S : Finset (Fin 2) | #S = 2} := ⟨⟨univ, by simp⟩⟩
  exact ⟨by rw [kneserGraph_eq_bot (by simp), chromaticNumber_bot], by simp⟩

/-! ### The colourability defect and Dol'nikov's bound -/

/-- Dol'nikov's bound is an equality for the `k`-subsets of an `n`-set with `k ≥ 1` and
`2k ≤ n + 1`. -/
example {n k : ℕ} (hk : 0 < k) (h : 2 * k ≤ n + 1) :
    {S : Finset (Fin n) | #S = k}.twoColorabilityDefect =
      (kneserGraph (Fin n) k).chromaticNumber := by
  rw [Set.twoColorabilityDefect_setOf_card_eq hk, chromaticNumber_kneserGraph hk (by simpa using h)]

/-- The `2`-subsets of `Fin 4` containing `0` form a 2-colourable family: give `0` one colour and
the other points the other. -/
example : {S : Finset (Fin 4) | #S = 2 ∧ 0 ∈ S}.twoColorabilityDefect = 0 := by
  refine Set.twoColorabilityDefect_eq_zero_iff.2 ⟨fun a => decide (a = 0), fun S hS => ?_⟩
  obtain ⟨b, hb, hb0⟩ := exists_mem_ne (one_lt_two.trans_eq hS.1.symm) 0
  exact ⟨0, hS.2, b, hb, by simp [hb0]⟩

/-- Their Kneser graph has no edge, since any two of them meet, and it has vertices. So its
chromatic number is `1`, and Dol'nikov's bound is strict. -/
example : kneserGraphOf {S : Finset (Fin 4) | #S = 2 ∧ 0 ∈ S} = ⊥ ∧
    (kneserGraphOf {S : Finset (Fin 4) | #S = 2 ∧ 0 ∈ S}).chromaticNumber = 1 := by
  have h : kneserGraphOf {S : Finset (Fin 4) | #S = 2 ∧ 0 ∈ S} = ⊥ := by
    ext A B
    simp only [kneserGraphOf_adj, bot_adj, iff_false, not_and]
    exact fun _ h => disjoint_left.1 h A.property.right B.property.right
  exact ⟨h, chromaticNumber_eq_one_iff.2 ⟨h, ⟨⟨{0, 1}, by decide⟩⟩⟩⟩

/-- Members of the family must be nonempty in Dol'nikov's theorem: the Kneser graph of `{∅}` is a
single vertex, of chromatic number `1`, while no removal of points makes `{∅}` 2-colourable. -/
example (α : Type*) : (kneserGraphOf {(∅ : Finset α)}).chromaticNumber = 1 ∧
    ({∅} : Set (Finset α)).twoColorabilityDefect = ⊤ :=
  ⟨chromaticNumber_eq_one_iff.2 ⟨Subsingleton.elim _ _, inferInstance⟩,
    Set.twoColorabilityDefect_eq_top_of_empty_mem rfl⟩

end TauCeti.Examples.Kneser
