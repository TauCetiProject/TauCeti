/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import TauCeti.Combinatorics.SimpleGraph.Coloring.Fractional.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Bounds on the fractional chromatic number

For a graph `G` on `n` vertices with independence number `α` and chromatic number `χ`, the
fractional chromatic number satisfies `n / α ≤ χ_f ≤ χ`. Summing the covering constraints of a
fractional colouring `w` gives `n ≤ α Σ_s w s`, since every set of nonzero weight is a coclique
and so has at most `α` vertices; and the colour classes of a proper colouring with `k` colours,
each of weight `1`, form a fractional colouring of total weight `k`.

## Main results

* `SimpleGraph.IsFractionalColoring.card_le_indepNum_mul_sum`: `n ≤ α Σ_s w s` for every
  fractional colouring `w`.
* `SimpleGraph.Coloring.fractionalChromaticNumber_le`,
  `SimpleGraph.Colorable.fractionalChromaticNumber_le`: a proper colouring with `k` colours gives
  `χ_f ≤ k`.
* `SimpleGraph.card_div_indepNum_le_fractionalChromaticNumber`: `n / α ≤ χ_f ≤ χ`.

## References

* C. Godsil, G. Royle, *Algebraic Graph Theory*, Springer GTM 207, 2001, §7.1, p. 136, and
  Corollary 7.5.3, p. 142.

The bounds are adapted from lean-ASGT, <https://github.com/bjbraams/lean-ASGT>, file
`ASGT/CocliquesColouringsAndTheta/Colouring.lean`
(`card_div_indepNum_le_sum_of_fractionalColouring`,
`card_div_indepNum_le_fractionalChromaticNumber`).
-/

public section

open Finset

namespace SimpleGraph

variable {V α : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {w : Finset V → ℝ}

/-- **Summing the covering constraints.** For a fractional colouring `w` of a graph on `n`
vertices with independence number `α`, `n ≤ α Σ_s w s`: every vertex is covered with weight at
least `1`, and every set of nonzero weight is a coclique, with at most `α` vertices. -/
theorem IsFractionalColoring.card_le_indepNum_mul_sum (hw : G.IsFractionalColoring w) :
    (Fintype.card V : ℝ) ≤ G.indepNum * ∑ s, w s := by
  have hcover := (isFractionalColoring_iff_isFractionalCover.1 hw).1
  have hunion : (univ : Finset (Finset V)).biUnion id = univ :=
    eq_univ_of_forall fun x ↦ mem_biUnion.2 ⟨{x}, mem_univ _, mem_singleton_self x⟩
  calc
    (Fintype.card V : ℝ) ≤ ∑ s : Finset V, (#s : ℝ) * w s := by
      simpa [hunion] using hcover.sum_le_sum_mul (y := fun _ ↦ 1) (c := fun s ↦ (#s : ℝ))
        (fun _ _ ↦ zero_le_one) (fun _ ↦ by simp)
    _ ≤ ∑ s : Finset V, (G.indepNum : ℝ) * w s := by
      refine sum_le_sum fun s _ ↦ ?_
      rcases eq_or_ne (w s) 0 with hs | hs
      · simp [hs]
      · exact mul_le_mul_of_nonneg_right (by exact_mod_cast (hw.isIndepSet hs).card_le_indepNum)
          (hw.nonneg s)
    _ = G.indepNum * ∑ s, w s := (mul_sum _ _ _).symm

/-- **A proper colouring is a fractional colouring.** A proper colouring of `G` with colours in
a finite type `α` gives `χ_f(G) ≤ |α|`: its colour classes, each of weight `1`, form a fractional
colouring of total weight `|α|`. -/
theorem Coloring.fractionalChromaticNumber_le [Fintype α] (C : G.Coloring α) :
    G.fractionalChromaticNumber ≤ Fintype.card α := by
  classical
  obtain ⟨w, hw, hsum⟩ := exists_isFractionalColoring_sum_eq_of_cover
    (fun i : α ↦ univ.filter fun x ↦ C x = i) (fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_le_one)
    (fun i _ ↦ by rw [coe_filter_univ]; exact C.isIndepSet_colorClass i)
    (fun x ↦ by simp [filter_eq])
  simpa [hsum] using fractionalChromaticNumber_le_sum hw

/-- A graph colourable with `k` colours has fractional chromatic number at most `k`. -/
theorem Colorable.fractionalChromaticNumber_le {k : ℕ} (h : G.Colorable k) :
    G.fractionalChromaticNumber ≤ k := by
  simpa using h.some.fractionalChromaticNumber_le

variable (G) in
/-- **`n / α ≤ χ_f ≤ χ`.** For a graph on `n` vertices with independence number `α` and
chromatic number `χ`, the fractional chromatic number lies between `n / α` and `χ`. On the empty
vertex type all three are `0` (with `n / α = 0 / 0 = 0`). -/
theorem card_div_indepNum_le_fractionalChromaticNumber :
    (Fintype.card V : ℝ) / G.indepNum ≤ G.fractionalChromaticNumber ∧
      G.fractionalChromaticNumber ≤ G.chromaticNumber.toNat := by
  refine ⟨le_fractionalChromaticNumber fun w hw ↦ ?_, ?_⟩
  · rcases (Nat.zero_le G.indepNum).eq_or_lt with hα | hα
    · simpa [← hα] using hw.sum_nonneg
    · rw [div_le_iff₀' (by exact_mod_cast hα)]
      exact hw.card_le_indepNum_mul_sum
  · obtain ⟨C⟩ := G.colorable_chromaticNumber_of_fintype
    exact Colorable.fractionalChromaticNumber_le ⟨C⟩

end SimpleGraph
