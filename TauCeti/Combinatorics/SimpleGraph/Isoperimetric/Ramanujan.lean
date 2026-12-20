/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Isoperimetric.Cheeger
public import TauCeti.Combinatorics.SimpleGraph.Isoperimetric.ExpanderFamily
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.PerronFrobenius

/-!
# Ramanujan graphs are expanders

The second largest adjacency eigenvalue `θ₂` of a connected Ramanujan graph for the parameter `q`
is at most `2 √q`. If the graph is also `(q + 1)`-regular, its spectral gap is therefore at least
`q + 1 - 2 √q = (√q - 1)²`, and by the Cheeger inequality its isoperimetric constant is at least
`(√q - 1)² / 2`. For `q ≥ 2` this bound is positive, so connected `(q + 1)`-regular Ramanujan graphs
whose orders tend to infinity form an expander family. For `q = 1` the bound is `0`, and the
statement fails: the cycles are Ramanujan graphs and not an expander family
(`SimpleGraph.not_isExpanderFamily_cycleGraph`).

## Main results

* `SimpleGraph.IsRamanujan.secondAdjEigenvalue_le`: `θ₂ ≤ 2 √q` for a connected Ramanujan graph.
* `SimpleGraph.IsRamanujan.le_isoperimetricConstant`: `(√q - 1)² / 2 ≤ h(G)` for a connected
  `(q + 1)`-regular Ramanujan graph.
* `SimpleGraph.isExpanderFamily_of_isRamanujan`: for `q ≥ 2`, connected `(q + 1)`-regular Ramanujan
  graphs whose orders tend to infinity form an expander family.

## References

* G. Davidoff, P. Sarnak and A. Valette, *Elementary Number Theory, Group Theory, and Ramanujan
  Graphs*, London Mathematical Society Student Texts 55, Cambridge University Press, 2003,
  the discussion after Definition 0.9.9, p. 4.

The bound on `θ₂` follows `isExpanderFamily_of_isRamanujan` in `ASGT/ExpanderGraphs/Expansion.lean`
of B. Braams, `lean-ASGT` (<https://github.com/bjbraams/lean-ASGT>), and is extended here to graphs
that are not regular.
-/

public section

open Filter Matrix

namespace SimpleGraph

section

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ}

/-- The second largest adjacency eigenvalue of a connected Ramanujan graph for the parameter `q`
is at most `2 √q`. The graph need not be regular. -/
theorem IsRamanujan.secondAdjEigenvalue_le (hR : G.IsRamanujan q) (hG : G.Connected) :
    G.secondAdjEigenvalue ≤ 2 * √q := by
  have := hG.nonempty
  rcases lt_or_ge (Fintype.card V) 2 with hV | hV
  · rw [G.secondAdjEigenvalue_of_card_lt_two hV]
    positivity
  by_contra! h
  -- an eigenvalue above `2 √q` is `q + 1`, so `θ₂ = θ₁`
  have key (i : Fin (Fintype.card V)) (hi : 2 * √q < G.adjEigenvalues i) :
      G.adjEigenvalues i = q + 1 := by
    have hle := (G.isRamanujan_def q).1 hR (Fintype.equivOfCardEq (Fintype.card_fin _) i)
    rw [IsHermitian.eigenvalues_apply_equivOfCardEq, ← adjEigenvalues_def] at hle
    rw [← abs_of_pos ((by positivity : 0 ≤ 2 * √(q : ℝ)).trans_lt hi)]
    exact by_contra fun hne ↦ (hi.trans_le (le_abs_self _)).not_ge (hle hne)
  have hlt := hG.secondAdjEigenvalue_lt_largestEigenvalue hV
  rw [G.secondAdjEigenvalue_eq hV] at h hlt
  rw [G.largestEigenvalue_def] at hlt
  exact hlt.ne ((key _ h).trans (key _ (h.trans hlt)).symm)

/-- The isoperimetric constant of a connected `(q + 1)`-regular Ramanujan graph is at
least `(√q - 1)² / 2`. -/
theorem IsRamanujan.le_isoperimetricConstant (hR : G.IsRamanujan q) (hG : G.Connected)
    (hr : G.IsRegularOfDegree (q + 1)) : (√q - 1) ^ 2 / 2 ≤ G.isoperimetricConstant := by
  have := hG.nonempty
  have hgap : (√q - 1) ^ 2 ≤ (q + 1 : ℕ) - G.secondAdjEigenvalue := by
    push_cast
    linarith [hR.secondAdjEigenvalue_le hG, Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) q)]
  exact (div_le_div_of_nonneg_right hgap zero_le_two).trans
    (isoperimetricConstant_bounds_of_isRegularOfDegree hr).1

end

/-- **Ramanujan families are expanders.** For `q ≥ 2`, connected `(q + 1)`-regular Ramanujan graphs
whose orders tend to infinity form an expander family. -/
theorem isExpanderFamily_of_isRamanujan {q : ℕ} (hq : 2 ≤ q) {V : ℕ → Type*}
    [∀ m, Fintype (V m)] [∀ m, DecidableEq (V m)] (X : ∀ m, SimpleGraph (V m))
    [∀ m, DecidableRel (X m).Adj] (hc : ∀ m, (X m).Connected)
    (hr : ∀ m, (X m).IsRegularOfDegree (q + 1)) (hR : ∀ m, (X m).IsRamanujan q)
    (hn : Tendsto (fun m ↦ Fintype.card (V m)) atTop atTop) : IsExpanderFamily (q + 1) X := by
  have h1 : 1 < √(q : ℝ) := Real.lt_sqrt_of_sq_lt (by exact_mod_cast (by omega : 1 ^ 2 < q))
  exact ⟨hc, hr, hn, (√q - 1) ^ 2 / 2, half_pos (pow_pos (sub_pos.2 h1) 2),
    fun m _ ↦ (hR m).le_isoperimetricConstant (hc m) (hr m)⟩

end SimpleGraph
