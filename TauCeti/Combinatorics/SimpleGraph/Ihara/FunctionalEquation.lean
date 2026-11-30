/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Hashimoto
import TauCeti.Combinatorics.SimpleGraph.Degree
import TauCeti.Combinatorics.SimpleGraph.Ihara.Bass

/-!
# The functional equation of the Ihara zeta function of a regular graph

Let `G` be a finite `(q + 1)`-regular simple graph with `q ≥ 1`, with `n` vertices, `e` edges,
adjacency matrix `A` and Hashimoto matrix `B`. The Ihara zeta function of `G` is the formal power
series `ζ = det (1 - X B)⁻¹` (`SimpleGraph.iharaZeta_eq_inv_charpolyRev`, an identity in `ℚ⟦X⟧`),
so it is the rational function `ζ(u) = det (1 - u B)⁻¹`. With
`ξ(u) = (1 + u) ^ (e - n) (1 - u) ^ e (1 - q u) ^ n ζ(u)`, the functional equation is the identity
of rational functions `ξ(u) = ξ(1 / (q u))`. This file proves it cross-multiplied, at every `u`,
so that no determinant is inverted:

`(1 + u) ^ (e - n) (1 - u) ^ e (1 - q u) ^ n det (1 - w B)`
`  = (1 + w) ^ (e - n) (1 - w) ^ e (1 - u⁻¹) ^ n det (1 - u B)` for `w = (q u)⁻¹`.

If `u ≠ 0`, `det (1 - u B) ≠ 0` and `det (1 - w B) ≠ 0`, division by both determinants gives the
pointwise equality `ξ(u) = ξ(w)`. At `u = 0` both sides of the cross-multiplied identity are `1`,
by the convention `0⁻¹ = 0`.

The identity holds over every field in which `q` is nonzero. Bass's formula for a regular graph
gives `det (1 - u B) = (1 - u²) ^ (e - n) det ((1 + q u²) - u A)` over every commutative ring
(`SimpleGraph.det_one_sub_smul_hashimotoMatrix_of_isRegularOfDegree`). For `u ≠ 0`, the vertex
matrix at `w` is `(1 + q w²) - w A = (q u²)⁻¹ ((1 + q u²) - u A)`, and
`(1 - w) (1 - q w) = (1 - u) (1 - q u) / (q u²)`; these two facts give the identity for `u ≠ 0`.
Connectivity is not used. The hypothesis on `q` is needed: for `K₂` (`q = 0`) at `u = 2` the left
side is `-1` and the right side is `1 / 4`.

## Main results

* `SimpleGraph.det_one_sub_smul_hashimotoMatrix_functional_equation_of_isRegularOfDegree`: the
  functional equation, over every field in which `q` is nonzero, for instance over `ℂ` for `q ≥ 1`.

## References

* A. Terras, *A Stroll Through the Garden of Graph Zeta Functions*, draft of 29 December 2009:
  Proposition 3 (2), p. 28, for connected regular graphs, with its proof as Exercise 21, p. 29.
  The book *Zeta Functions of Graphs: A Stroll through the Garden* (Cambridge University Press,
  2011) grew from this draft.
-/

public section

open Finset Matrix Polynomial

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {q : ℕ}

/-- **The functional equation of the Ihara zeta function of a regular graph.** If `G` is
`(q + 1)`-regular and `q` is nonzero in the field `K`, then for every `u : K`, with
`w = (q u)⁻¹`, `n` vertices and `e` edges,
`(1 + u) ^ (e - n) (1 - u) ^ e (1 - q u) ^ n det (1 - w B)`
`  = (1 + w) ^ (e - n) (1 - w) ^ e (1 - u⁻¹) ^ n det (1 - u B)`.
This is the functional equation `ξ(u) = ξ(w)` of the rational function
`ξ(u) = (1 + u) ^ (e - n) (1 - u) ^ e (1 - q u) ^ n det (1 - u B)⁻¹`, cross-multiplied. If `u ≠ 0`
and both determinants are nonzero, it gives the pointwise equality `ξ(u) = ξ(w)`. At `u = 0` both
sides are `1`, since `0⁻¹ = 0`. Over `ℂ`, or any field of characteristic zero, the hypothesis on
`q` is `1 ≤ q`. -/
theorem det_one_sub_smul_hashimotoMatrix_functional_equation_of_isRegularOfDegree
    {K : Type*} [Field K] (hq : (q : K) ≠ 0) (hG : G.IsRegularOfDegree (q + 1)) (u : K) :
    (1 + u) ^ (#G.edgeFinset - Fintype.card V) * (1 - u) ^ #G.edgeFinset *
        (1 - q * u) ^ Fintype.card V * Matrix.det (1 - (q * u)⁻¹ • G.hashimotoMatrix K) =
      (1 + (q * u)⁻¹) ^ (#G.edgeFinset - Fintype.card V) * (1 - (q * u)⁻¹) ^ #G.edgeFinset *
        (1 - u⁻¹) ^ Fintype.card V * Matrix.det (1 - u • G.hashimotoMatrix K) := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.2 fun h ↦ hq (by simp [h])
  have hne := hG.card_le_card_edgeFinset (by omega)
  set c : K := (q * u ^ 2)⁻¹
  -- The vertex matrix at `w = (q u)⁻¹` is the vertex matrix at `u` scaled by `(q u²)⁻¹`.
  have hscale : scalar V (1 + q * (q * u)⁻¹ ^ 2) - (q * u)⁻¹ • G.adjMatrix K =
      c • (scalar V (1 + q * u ^ 2) - u • G.adjMatrix K) := by
    simp only [c, scalar_apply, ← smul_one_eq_diagonal, smul_sub, smul_smul]
    congr 2 <;> field_simp
    ring
  have hkey : (1 - (q * u)⁻¹) * (1 - u⁻¹) = (1 - u) * (1 - q * u) * c := by
    simp only [c]
    field_simp
    ring
  have hsq (x : K) : 1 - x ^ 2 = (1 + x) * (1 - x) := by simpa only [one_pow] using sq_sub_sq 1 x
  rw [det_one_sub_smul_hashimotoMatrix_of_isRegularOfDegree hG hq1,
    det_one_sub_smul_hashimotoMatrix_of_isRegularOfDegree hG hq1, hscale, det_smul]
  set P := (scalar V (1 + q * u ^ 2) - u • G.adjMatrix K).det
  -- Split `e = (e - n) + n` in the edge power of each side and factor `1 - x²`; then the factors
  -- with exponent `n` are the two sides of `hkey`.
  calc _ = (1 + u) ^ (#G.edgeFinset - Fintype.card V) * (1 - u) ^ (#G.edgeFinset - Fintype.card V) *
        (1 + (q * u)⁻¹) ^ (#G.edgeFinset - Fintype.card V) *
        (1 - (q * u)⁻¹) ^ (#G.edgeFinset - Fintype.card V) * P *
        ((1 - u) * (1 - q * u) * c) ^ Fintype.card V := by
        rw [← pow_sub_mul_pow (1 - u) hne]
        simp only [hsq, mul_pow]
        ring
    _ = _ := by
        rw [← hkey, ← pow_sub_mul_pow (1 - (q * u)⁻¹) hne]
        simp only [hsq, mul_pow]
        ring

end SimpleGraph
