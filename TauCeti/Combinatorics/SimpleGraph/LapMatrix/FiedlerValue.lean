/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.LapMatrix.AlgebraicConnectivity
public import TauCeti.Combinatorics.WeightedGraph.SpectralGap
import Mathlib.Algebra.Order.Star.Real

/-!
# The spectral gap of a weight with constant degree

The spectral gap `TauCeti.WeightedGraph.fiedlerValue W` of a weight matrix `W` is the infimum of
the Rayleigh quotient `gᵀ L g / ∑ᵢ dᵢ gᵢ²` of its Laplacian `L` over the nonzero `g` with
`∑ᵢ dᵢ gᵢ = 0`. When every degree `dᵢ` equals the same `k > 0`, the constraint says that `g` is
orthogonal to the all-ones vector and the denominator is `k ‖g‖²`. If moreover `L` is the
Laplacian `G.lapMatrix ℝ` of a simple graph `G`, the infimum is therefore `1 / k` times the least
Rayleigh quotient of `G.lapMatrix ℝ` on the vectors orthogonal to the all-ones vector, which is the
algebraic connectivity `a(G)` by its variational form.

## Main results

* `SimpleGraph.fiedlerValue_eq_algebraicConnectivity_div`: if `W` has constant degree `k ≥ 0` and
  Laplacian `G.lapMatrix ℝ`, then `fiedlerValue W = a(G) / k`. For `k = 0` both sides are `0`,
  and on fewer than two vertices both sides are `0` as well.
* `SimpleGraph.IsRegularOfDegree.fiedlerValue_adjMatrix`: for a `d`-regular graph `G`,
  `fiedlerValue (G.adjMatrix ℝ) = a(G) / d`.

## References

* M. Fiedler, *Algebraic connectivity of graphs*, Czechoslovak Math. J. 23 (1973), 298–305.
* F. R. K. Chung, *Spectral Graph Theory*, CBMS Regional Conference Series in Mathematics 92,
  American Mathematical Society, 1997, Lemma 1.7, pp. 6–7 (the spectral gap as an infimum of
  Rayleigh quotients).
-/

public section

open Finset Matrix TauCeti.WeightedGraph

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **The spectral gap of a weight with constant degree.** If every degree of the weight matrix
`W` is the same `k ≥ 0` and the Laplacian of `W` is `G.lapMatrix ℝ`, then the spectral gap of `W`
is the algebraic connectivity of `G` divided by `k`. (For `k = 0` both sides are `0`.) -/
theorem fiedlerValue_eq_algebraicConnectivity_div {W : Matrix V V ℝ} {k : ℝ} (hk : 0 ≤ k)
    (hD : TauCeti.WeightedGraph.degree W = fun _ ↦ k) (hL : laplacian W = G.lapMatrix ℝ) :
    fiedlerValue W = G.algebraicConnectivity / k := by
  rcases hk.eq_or_lt with rfl | hk
  · simp only [fiedlerValue_def, hD, zero_mul, sum_const_zero, div_zero, Real.iInf_const_zero]
  -- With constant degree `k`, the constraint is `∑ g = 0` and the quotient is `gᵀLg / (k gᵀg)`.
  have hadm (g : V → ℝ) : ∑ i, TauCeti.WeightedGraph.degree W i * g i = 0 ↔ ∑ i, g i = 0 := by
    rw [hD, ← mul_sum, mul_eq_zero, or_iff_right hk.ne']
  have hq (g : V → ℝ) :
      (g ⬝ᵥ (laplacian W *ᵥ g)) / ∑ i, TauCeti.WeightedGraph.degree W i * g i ^ 2 =
        (g ⬝ᵥ (G.lapMatrix ℝ *ᵥ g)) / (k * (g ⬝ᵥ g)) := by
    simp only [hL, hD, ← mul_sum, sq, dotProduct]
  have hpos (g : V → ℝ) (hg : g ≠ 0) : 0 < g ⬝ᵥ g := by
    simpa only [star_trivial] using dotProduct_self_star_pos_iff.2 hg
  have hle (g : V → ℝ) (hg : g ≠ 0) (hgs : ∑ i, g i = 0) :
      G.algebraicConnectivity / k ≤ (g ⬝ᵥ (G.lapMatrix ℝ *ᵥ g)) / (k * (g ⬝ᵥ g)) := by
    rw [div_le_div_iff₀ hk (mul_pos hk (hpos g hg)), mul_comm k, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (G.algebraicConnectivity_mul_dotProduct_self_le hgs) hk.le
  by_cases hn : 2 ≤ Fintype.card V
  · obtain ⟨x, hx0, hx, hxle⟩ := G.exists_dotProduct_mulVec_le_algebraicConnectivity_mul hn
    refine le_antisymm ?_ (le_fiedlerValue hx0 ((hadm x).2 hx) fun g hg hgs ↦
      (hle g hg ((hadm g).1 hgs)).trans_eq (hq g).symm)
    rw [fiedlerValue_def]
    refine le_trans (ciInf_le ⟨G.algebraicConnectivity / k, Set.forall_mem_range.2 fun g ↦ ?_⟩
      ⟨x, hx0, (hadm x).2 hx⟩) ?_
    · exact (hle g.val g.property.1 ((hadm g.val).1 g.property.2)).trans_eq (hq g.val).symm
    rw [hq, div_le_div_iff₀ (mul_pos hk (hpos x hx0)) hk]
    calc (x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x)) * k ≤ G.algebraicConnectivity * (x ⬝ᵥ x) * k :=
          mul_le_mul_of_nonneg_right hxle hk.le
      _ = G.algebraicConnectivity * (k * (x ⬝ᵥ x)) := by ring
  -- On at most one vertex no nonzero `g` has `∑ g = 0`, and both sides are `0`.
  have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.1 (by omega)
  have : IsEmpty {g : V → ℝ // g ≠ 0 ∧ ∑ i, TauCeti.WeightedGraph.degree W i * g i = 0} :=
    ⟨fun g ↦ g.property.1 (funext fun i ↦ by
      rw [← Fintype.sum_subsingleton g.val i, (hadm g.val).1 g.property.2, Pi.zero_apply])⟩
  rw [G.algebraicConnectivity_of_lt_two (by omega), zero_div, fiedlerValue_def,
    Real.iInf_of_isEmpty]

variable {G} in
/-- For a `d`-regular graph `G`, the spectral gap of the adjacency matrix is the algebraic
connectivity divided by `d`. (For `d = 0` both sides are `0`.) -/
theorem IsRegularOfDegree.fiedlerValue_adjMatrix {d : ℕ} (hG : G.IsRegularOfDegree d) :
    fiedlerValue (G.adjMatrix ℝ) = G.algebraicConnectivity / d :=
  G.fiedlerValue_eq_algebraicConnectivity_div d.cast_nonneg
    (funext fun i ↦ by rw [degree_adjMatrix, hG i]) G.laplacian_adjMatrix

end SimpleGraph
