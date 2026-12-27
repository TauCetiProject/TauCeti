/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Markoff.VietaGroup
public import TauCeti.NumberTheory.Markoff.Hurwitz
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Data.ZMod.Basic
import TauCeti.GroupTheory.GroupAction.Transitive
import TauCeti.NumberTheory.Markoff.PointCount

/-!
# Markoff graphs at small primes

The ordered nonzero solutions of the coefficient-three Markoff equation form a single
Vieta orbit modulo each of 2, 3, 5, 7 and 13. The orbit sizes are respectively 4, 8, 40,
28 and 208. At 2 the graph is a star, and at 3 it is the cube of sign triples.
The coefficient-one equation at 3 has only the origin.

For connectivity at 5, 7 and 13 we use the sum of the least residues of the coordinates
after subtracting 1. Every vertex other than the root admits a word of at most four moves
which strictly lowers this sum, although a single decreasing move need not exist.

## References

* D. E. Martin, *A new proof of Chen's theorem for Markoff graphs*, Invent. Math. 241
  (2025), 623–626, §1.
-/

public section

namespace TauCeti

open SimpleGraph

/-- The ordered graph modulo 2 is the star centred at the constant triple 1. -/
theorem markoffNonzeroGraph_zmod_two :
    markoffNonzeroGraph (ZMod 2) =
      starGraph ⟨1, by decide⟩ := by
  ext x y
  simp only [markoffNonzeroGraph_adj, starGraph_adj, Subtype.ext_iff, coe_markoffVietaPerm_apply]
  revert x y
  decide

/-- At a leaf of the star modulo 2, the two moves at nonzero coordinates fix the leaf.
At the centre every move changes the triple. -/
theorem markoffVieta_zmod_two_eq_self_iff (x : markoffSetNonzero (ZMod 2)) (i : Fin 3) :
    markoffVieta i x.val = x.val ↔ x.val ≠ 1 ∧ x.val i ≠ 0 := by
  revert x i
  decide

/-- Modulo 3 the nonzero coefficient-three solutions are exactly the sign triples:
each coordinate can independently be either nonzero residue. -/
theorem mem_markoffSetNonzero_zmod_three {x : Fin 3 → ZMod 3} :
    x ∈ markoffSetNonzero (ZMod 3) ↔ ∀ i, x i ≠ 0 := by
  rw [mem_markoffSetNonzero, mem_markoffSet]
  revert x
  decide

/-- In the sign cube modulo 3, two vertices are adjacent precisely when they differ at a
unique coordinate. -/
theorem markoffNonzeroGraph_zmod_three_adj {x y : markoffSetNonzero (ZMod 3)} :
    (markoffNonzeroGraph (ZMod 3)).Adj x y ↔ ∃! i, x.val i ≠ y.val i := by
  simp only [markoffNonzeroGraph_adj, Subtype.ext_iff, coe_markoffVietaPerm_apply,
    markoffVieta_eq_update_neg (by decide : (3 : ZMod 3) = 0), ExistsUnique]
  revert x y
  decide

/-- The coefficient-one Markoff surface modulo 3 consists only of the origin. -/
@[simp] theorem markoffHurwitzSet_one_zmod_three :
    markoffHurwitzSet 3 (1 : ZMod 3) 0 = {0} := by
  ext x
  simp only [mem_markoffHurwitzSet, Set.mem_singleton_iff]
  revert x
  decide

/-! ## Descent to the root -/

private def residueHeight {p : ℕ} (x : Fin 3 → ZMod p) : ℕ :=
  (x 0 - 1).val + (x 1 - 1).val + (x 2 - 1).val

/-- Does a word of length at most the given bound reach a vertex of height below `h`? -/
private def descendsWithin {p : ℕ} (h : ℕ) (x : Fin 3 → ZMod p) : ℕ → Bool
  | 0 => decide (residueHeight x < h)
  | n + 1 => decide (residueHeight x < h) ||
      decide (∃ i : Fin 3, descendsWithin h (markoffVieta i x) n = true)

private theorem exists_reachable_of_descendsWithin {p h n : ℕ}
    (x : markoffSetNonzero (ZMod p)) (hx : descendsWithin h x.val n = true) :
    ∃ y : markoffSetNonzero (ZMod p), (markoffNonzeroGraph (ZMod p)).Reachable x y ∧
      residueHeight y.val < h := by
  induction n generalizing x with
  | zero => exact ⟨x, .rfl, of_decide_eq_true hx⟩
  | succ n ih =>
    simp only [descendsWithin, Bool.or_eq_true, decide_eq_true_eq] at hx
    obtain hlt | ⟨i, hi⟩ := hx
    · exact ⟨x, .rfl, hlt⟩
    · obtain ⟨y, hy, hlt⟩ := ih (markoffVietaPerm _ i x) (by simpa using hi)
      exact ⟨y, (markoffNonzeroGraph_reachable_markoffVietaPerm i x).trans hy, hlt⟩

private theorem connected_of_residue_descent {p n : ℕ} (hroot : 1 ∈ markoffSetNonzero (ZMod p))
    (h : ∀ x ∈ markoffSetNonzero (ZMod p), x ≠ 1 → descendsWithin (residueHeight x) x n = true) :
    (markoffNonzeroGraph (ZMod p)).Connected := by
  let root : markoffSetNonzero (ZMod p) := ⟨1, hroot⟩
  refine (connected_iff_exists_forall_reachable _).mpr ⟨root, fun x => ?_⟩
  induction x using (measure fun x : markoffSetNonzero (ZMod p) => residueHeight x.val).wf.induction
    with
  | h x ih =>
    by_cases hx : x.val = 1
    · exact (Subtype.ext hx : x = root) ▸ .rfl
    · obtain ⟨y, hxy, hlt⟩ := exists_reachable_of_descendsWithin x (h _ x.property hx)
      exact (ih y hlt).trans hxy.symm

/-- The ordered nonzero Markoff graph is connected modulo 2, 3, 5, 7 and 13. -/
theorem markoffNonzeroGraph_connected_of_small_prime {p : ℕ}
    (hp : p ∈ ({2, 3, 5, 7, 13} : Finset ℕ)) : (markoffNonzeroGraph (ZMod p)).Connected := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · rw [markoffNonzeroGraph_zmod_two]
    exact connected_starGraph _
  all_goals exact connected_of_residue_descent (n := 4) (by decide) (by decide +kernel)

/-- The Vieta group and every permutation subgroup containing it, in particular the Markoff
group, act transitively on the nonzero triples at the five small primes. -/
theorem isPretransitive_of_markoffVietaGroup_le_of_small_prime {p : ℕ}
    (hp : p ∈ ({2, 3, 5, 7, 13} : Finset ℕ))
    {H : Subgroup (Equiv.Perm (markoffSetNonzero (ZMod p)))} (hH : markoffVietaGroup (ZMod p) ≤ H) :
    MulAction.IsPretransitive H (markoffSetNonzero (ZMod p)) := by
  have := markoffNonzeroGraph_preconnected_iff_isPretransitive.mp
    (markoffNonzeroGraph_connected_of_small_prime hp).preconnected
  exact MulAction.IsPretransitive.of_le hH

/-! ## Cardinalities of the five orbits -/

/-- There are four nonzero ordered Markoff triples modulo 2. -/
theorem natCard_markoffSetNonzero_zmod_two :
    Nat.card (markoffSetNonzero (ZMod 2)) = 4 := by
  rw [Nat.card_eq_fintype_card]
  decide

/-- There are eight nonzero ordered Markoff triples modulo 3. -/
theorem natCard_markoffSetNonzero_zmod_three :
    Nat.card (markoffSetNonzero (ZMod 3)) = 8 := by
  rw [Nat.card_eq_fintype_card]
  decide

/-- There are forty nonzero ordered Markoff triples modulo 5. -/
theorem natCard_markoffSetNonzero_zmod_five :
    Nat.card (markoffSetNonzero (ZMod 5)) = 40 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  simpa using natCard_markoffSetNonzero_zmod (p := 5) (by norm_num) (by norm_num)

/-- There are twenty-eight nonzero ordered Markoff triples modulo 7. -/
theorem natCard_markoffSetNonzero_zmod_seven :
    Nat.card (markoffSetNonzero (ZMod 7)) = 28 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  simpa using natCard_markoffSetNonzero_zmod (p := 7) (by norm_num) (by norm_num)

/-- There are 208 nonzero ordered Markoff triples modulo 13. -/
theorem natCard_markoffSetNonzero_zmod_thirteen :
    Nat.card (markoffSetNonzero (ZMod 13)) = 208 := by
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  simpa using natCard_markoffSetNonzero_zmod (p := 13) (by norm_num) (by norm_num)

end TauCeti
