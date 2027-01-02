/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Eigenvalues
public import TauCeti.Combinatorics.SimpleGraph.LovaszTheta.Basic

import TauCeti.Combinatorics.SimpleGraph.LovaszTheta.ThreeForms
import TauCeti.Data.Matrix.DotProduct

/-!
# The ratio bound for the Lovász theta function

Let `G` be a `d`-regular graph on `n` vertices with smallest adjacency eigenvalue `λₙ`
(`SimpleGraph.smallestEigenvalue`). Then the Lovász theta function satisfies

`ϑ(G) (d - λₙ) ≤ n (-λₙ)`,

so that `ϑ(G) ≤ n (-λₙ) / (d - λₙ)` for `d ≥ 1`; for `d = 0` both sides vanish. Since
`α(G) ≤ ϑ(G)`, this sharpens Hoffman's ratio bound `SimpleGraph.indepNum_mul_le` for the
independence number. It is attained, for instance, by the cycles `Cₙ` with `n ≥ 3`
(`SimpleGraph.lovaszTheta_cycleGraph_mul_two_sub_smallestEigenvalue`) and by the Petersen graph
(`TauCeti.lovaszTheta_petersenGraph`).

Regularity is needed: the star `K_{1,3}`, with maximum degree `3`, has `ϑ = 3` and `λₙ = -√3`,
and `3 (3 + √3) > 4 √3`.

## Main results

* `SimpleGraph.lovaszTheta_mul_le`: the ratio bound `ϑ(G) (d - λₙ) ≤ n (-λₙ)` for a `d`-regular
  graph on a nonempty vertex type.

## Implementation notes

For `d > λₙ`, the matrix `A = J - (n / (d - λₙ)) • adj`, `J` the all-ones matrix, equals `1` at
the nonadjacent pairs, so its largest eigenvalue bounds `ϑ(G)` from above
(`SimpleGraph.lovaszTheta_le_of_posSemidef_smul_one_sub`). For `t = n (-λₙ) / (d - λₙ)`, the
matrix `t • 1 - A` is `n / (d - λₙ)` times `adj - λₙ I - ((d - λₙ) / n) J`, which is positive
semidefinite by the lower Rayleigh bound of a regular graph
(`SimpleGraph.IsRegularOfDegree.le_dotProduct_mulVec_adjMatrix`).

## References

* D. E. Knuth, *The sandwich theorem*, Electron. J. Combin. 1 (1994), #A1, §24, Lemma 24 and
  (24.2), pp. 27–28.
* L. Lovász, *On the Shannon capacity of a graph*, IEEE Trans. Inform. Theory 25 (1979), 1–7,
  Theorem 9.
-/

public section

open Matrix

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **The ratio bound for `ϑ`.** The Lovász theta function of a `d`-regular graph on `n` vertices
with smallest adjacency eigenvalue `λₙ` satisfies `ϑ(G) (d - λₙ) ≤ n (-λₙ)`; for `d ≥ 1` this
reads `ϑ(G) ≤ n (-λₙ) / (d - λₙ)` (Lovász, Theorem 9; Knuth, Lemma 24). -/
theorem lovaszTheta_mul_le [Nonempty V] {d : ℕ} (hd : G.IsRegularOfDegree d) :
    G.lovaszTheta * (d - G.smallestEigenvalue) ≤ Fintype.card V * -G.smallestEigenvalue := by
  set θ := G.smallestEigenvalue
  set n : ℝ := (Fintype.card V : ℝ)
  have hθ : θ ≤ 0 := G.smallestEigenvalue_nonpos
  have hn : 0 < n := Nat.cast_pos.2 Fintype.card_pos
  rcases (show (0 : ℝ) ≤ d - θ by linarith [d.cast_nonneg (α := ℝ)]).eq_or_lt with h | h
  · rw [← h, mul_zero]
    exact mul_nonneg hn.le (neg_nonneg.2 hθ)
  rw [← le_div_iff₀ h]
  -- The certificate `A = J - c • adj` with `c = n / (d - λₙ)` is `1` at the nonadjacent pairs.
  set c := n / (d - θ)
  have hc : 0 ≤ c := div_nonneg hn.le h.le
  refine G.lovaszTheta_le_of_posSemidef_smul_one_sub
    (A := of (fun _ _ ↦ (1 : ℝ)) - c • G.adjMatrix ℝ) (fun i j hij ↦ by simp [hij]) ?_
  have hJ : (of fun _ _ ↦ (1 : ℝ) : Matrix V V ℝ).IsHermitian := IsHermitian.ext fun _ _ ↦ by simp
  refine .of_dotProduct_mulVec_nonneg ((isHermitian_one.smul (IsSelfAdjoint.all _)).sub
    (hJ.sub ((G.isHermitian_adjMatrix ℝ).smul (IsSelfAdjoint.all c)))) fun y ↦ ?_
  -- The quadratic form of `t • 1 - A` at `y` is `t ‖y‖² - (∑ v, y v)² + c yᵀ adj y`, which is
  -- `c` times the nonnegative `yᵀ adj y - λₙ ‖y‖² - ((d - λₙ) / n) (∑ v, y v)²`.
  have hR := hd.le_dotProduct_mulVec_adjMatrix y
  simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, of_const_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, one_mul, TauCeti.dotProduct_const]
  have key : c * (θ * (y ⬝ᵥ y) + (d - θ) * (∑ v, y v) ^ 2 / n) ≤
      c * (y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y)) := mul_le_mul_of_nonneg_left hR hc
  have hcθ : c * ((d - θ) * (∑ v, y v) ^ 2 / n) = (∑ v, y v) * (∑ v, y v) := by
    simp only [c]
    field_simp
  have ht : n * -θ / (d - θ) = -(c * θ) := by
    simp only [c]
    ring
  rw [mul_add, hcθ] at key
  rw [ht]
  linarith

end SimpleGraph
