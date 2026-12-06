/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.LovaszTheta.Basic
public import TauCeti.Combinatorics.SimpleGraph.LovaszTheta.Duality

import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# The three forms of the Lovász theta function agree

The Lovász theta function `SimpleGraph.lovaszTheta G` is defined by its semidefinite form: the
largest entry sum `∑ i, ∑ j, B i j` of a positive semidefinite real matrix `B` of trace `1` that
vanishes on the edges of `G`. This file proves that, on a nonempty vertex type, `ϑ(G)` is also

* the least `t` for which `G` has an orthonormal representation in some `ℝ^N`, that is unit
  vectors `u i` with `⟪u i, u j⟫ = 0` for distinct nonadjacent `i` and `j`, together with a unit
  vector `c` (a handle) such that `1 ≤ t * ⟪c, u i⟫ ^ 2` for every vertex `i`; and
* the least largest eigenvalue of a real symmetric matrix `A` with `A i j = 1` whenever `i` and
  `j` are not adjacent (in particular on the diagonal),

and that both minima are attained. These are the descriptions of `ϑ` used to bound it from
above: an orthonormal representation or a matrix `A` of the second kind certifies an upper bound
on `ϑ(G)`, while an admissible matrix `B` certifies a lower bound.

The statements combine the comparisons of `TauCeti.Combinatorics.SimpleGraph.LovaszTheta.Duality`,
which are proved for an arbitrary bound `t`, with the attainment of the semidefinite form and its
homogeneous version `SimpleGraph.sum_sum_le_lovaszTheta_mul_trace`.

## Main results

* `SimpleGraph.lovaszTheta_le_of_orthonormalRepresentation`,
  `SimpleGraph.lovaszTheta_le_of_posSemidef_smul_one_sub`,
  `SimpleGraph.lovaszTheta_le_eigenvalues₀`: upper bounds on `ϑ(G)` from an orthonormal
  representation with a handle, and from a matrix that is `1` at the nonadjacent pairs.
* `SimpleGraph.exists_orthonormalRepresentation_lovaszTheta`,
  `SimpleGraph.exists_posSemidef_lovaszTheta_smul_one_sub`: both upper bounds are attained at
  `ϑ(G)` itself.
* `SimpleGraph.isLeast_orthonormalRepresentation`: the orthonormal representation form.
* `SimpleGraph.isLeast_eigenvalue`: the eigenvalue form.

## References

* D. E. Knuth, *The sandwich theorem*, Electron. J. Combin. 1 (1994), #A1, Theorem 12, (12.1).
* L. Lovász, *On the Shannon capacity of a graph*, IEEE Trans. Inform. Theory 25 (1979), 1–7.
-/

public section

open Matrix
open scoped InnerProductSpace

namespace SimpleGraph

variable {V : Type*} [Fintype V]

/-- **An orthonormal representation bounds `ϑ`.** Let `u i` be vectors of norm at most `1` with
`⟪u i, u j⟫ = 0` for distinct nonadjacent `i` and `j` (for unit vectors, an orthonormal
representation of `G`), and let `c` be a vector of norm at most `1` with `1 ≤ t * ⟪c, u i⟫ ^ 2`
for every vertex `i`. Then `ϑ(G) ≤ t`. -/
theorem lovaszTheta_le_of_orthonormalRepresentation [Nonempty V] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (G : SimpleGraph V) {u : V → E} {c : E}
    {t : ℝ} (hu : ∀ i, ‖u i‖ ≤ 1) (huG : ∀ i j, i ≠ j → ¬G.Adj i j → ⟪u i, u j⟫_ℝ = 0)
    (hc : ‖c‖ ≤ 1) (ht : ∀ i, 1 ≤ t * ⟪c, u i⟫_ℝ ^ 2) :
    G.lovaszTheta ≤ t := by
  obtain ⟨B, hB, htr, hBG, hsum⟩ := (isGreatest_lovaszTheta G).1
  simpa [hsum, htr] using
    G.sum_sum_le_mul_trace_of_orthonormalRepresentation hu huG hc ht hB hBG

/-- **A matrix that is `1` at the nonadjacent pairs bounds `ϑ`.** If `A` is a real matrix with
`A i j = 1` whenever `i` and `j` are not adjacent and `t • 1 - A` is positive semidefinite, then
`ϑ(G) ≤ t`. -/
theorem lovaszTheta_le_of_posSemidef_smul_one_sub [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) {A : Matrix V V ℝ} {t : ℝ} (hAG : ∀ i j, ¬G.Adj i j → A i j = 1)
    (hA : (t • 1 - A).PosSemidef) : G.lovaszTheta ≤ t := by
  obtain ⟨B, hB, htr, hBG, hsum⟩ := (isGreatest_lovaszTheta G).1
  simpa [hsum, htr] using G.sum_sum_le_mul_trace_of_posSemidef_smul_one_sub hAG hA hB hBG

/-- **The largest eigenvalue bounds `ϑ`.** If `A` is a real symmetric matrix with `A i j = 1`
whenever `i` and `j` are not adjacent, then `ϑ(G)` is at most the largest eigenvalue of `A`. -/
theorem lovaszTheta_le_eigenvalues₀ [Nonempty V] [DecidableEq V] (G : SimpleGraph V)
    {A : Matrix V V ℝ} (hA : A.IsHermitian) (hAG : ∀ i j, ¬G.Adj i j → A i j = 1) :
    G.lovaszTheta ≤ hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ :=
  G.lovaszTheta_le_of_posSemidef_smul_one_sub hAG
    ((hA.posSemidef_smul_one_sub_iff _).2 fun i ↦ hA.eigenvalues₀_antitone (Fin.zero_le i))

/-- **`ϑ` is attained by a matrix that is `1` at the nonadjacent pairs.** Some real matrix `A`
with `A i j = 1` whenever `i` and `j` are not adjacent has `ϑ(G) • 1 - A` positive semidefinite,
so that every eigenvalue of `A` is at most `ϑ(G)`. -/
theorem exists_posSemidef_lovaszTheta_smul_one_sub [DecidableEq V] (G : SimpleGraph V) :
    ∃ A : Matrix V V ℝ, (∀ i j, ¬G.Adj i j → A i j = 1) ∧
      (G.lovaszTheta • 1 - A).PosSemidef :=
  G.exists_posSemidef_smul_one_sub_of_sum_sum_le fun _ hB hBG ↦
    sum_sum_le_lovaszTheta_mul_trace hB hBG

/-- **`ϑ` is attained by an orthonormal representation.** The graph `G` has an orthonormal
representation in some `ℝ^N`, unit vectors `u i` with `⟪u i, u j⟫ = 0` for distinct nonadjacent
`i` and `j`, together with a unit vector `c` such that `ϑ(G) * ⟪c, u i⟫ ^ 2 = 1` for every
vertex `i`. -/
theorem exists_orthonormalRepresentation_lovaszTheta (G : SimpleGraph V) :
    ∃ (N : ℕ) (u : V → EuclideanSpace ℝ (Fin N)) (c : EuclideanSpace ℝ (Fin N)),
      ‖c‖ = 1 ∧ (∀ i, ‖u i‖ = 1) ∧ (∀ i j, i ≠ j → ¬G.Adj i j → ⟪u i, u j⟫_ℝ = 0) ∧
      ∀ i, G.lovaszTheta * ⟪c, u i⟫_ℝ ^ 2 = 1 := by
  classical
  obtain ⟨A, hAG, hA⟩ := G.exists_posSemidef_lovaszTheta_smul_one_sub
  exact G.exists_orthonormalRepresentation_of_posSemidef_smul_one_sub hAG hA

/-- **The orthonormal representation form of the Lovász theta function.** On a nonempty vertex
type, `ϑ(G)` is the least real `t` for which there are a dimension `N`, unit vectors `u i` in
`ℝ^N` with `⟪u i, u j⟫ = 0` for distinct nonadjacent `i` and `j`, and a unit vector `c` with
`1 ≤ t * ⟪c, u i⟫ ^ 2` for every vertex `i`; the minimum is attained. -/
theorem isLeast_orthonormalRepresentation [Nonempty V] (G : SimpleGraph V) :
    IsLeast {t : ℝ | ∃ (N : ℕ) (u : V → EuclideanSpace ℝ (Fin N)) (c : EuclideanSpace ℝ (Fin N)),
      ‖c‖ = 1 ∧ (∀ i, ‖u i‖ = 1) ∧ (∀ i j, i ≠ j → ¬G.Adj i j → ⟪u i, u j⟫_ℝ = 0) ∧
      ∀ i, 1 ≤ t * ⟪c, u i⟫_ℝ ^ 2} G.lovaszTheta := by
  refine ⟨?_, fun t ⟨N, u, c, hc, hu, huG, ht⟩ ↦
    G.lovaszTheta_le_of_orthonormalRepresentation (fun i ↦ (hu i).le) huG hc.le ht⟩
  obtain ⟨N, u, c, hc, hu, huG, ht⟩ := G.exists_orthonormalRepresentation_lovaszTheta
  exact ⟨N, u, c, hc, hu, huG, fun i ↦ (ht i).ge⟩

/-- **The eigenvalue form of the Lovász theta function.** On a nonempty vertex type, `ϑ(G)` is the
least largest eigenvalue of a real symmetric matrix `A` with `A i j = 1` whenever `i` and `j` are
not adjacent (in particular on the diagonal); the minimum is attained. -/
theorem isLeast_eigenvalue [Nonempty V] [DecidableEq V] (G : SimpleGraph V) :
    IsLeast {t : ℝ | ∃ (A : Matrix V V ℝ) (hA : A.IsHermitian),
      (∀ i j, ¬G.Adj i j → A i j = 1) ∧ hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = t}
      G.lovaszTheta := by
  refine ⟨?_, fun t ⟨A, hA, hAG, ht⟩ ↦ ht ▸ G.lovaszTheta_le_eigenvalues₀ hA hAG⟩
  obtain ⟨A, hAG, hA⟩ := G.exists_posSemidef_lovaszTheta_smul_one_sub
  -- `A` is symmetric, being the difference of the symmetric matrices `ϑ(G) • 1` and
  -- `ϑ(G) • 1 - A`.
  have hAh : A.IsHermitian := by
    simpa using (isHermitian_one.smul (IsSelfAdjoint.all G.lovaszTheta)).sub hA.isHermitian
  exact ⟨A, hAh, hAG, le_antisymm ((hAh.posSemidef_smul_one_sub_iff _).1 hA _)
    (G.lovaszTheta_le_eigenvalues₀ hAh hAG)⟩

end SimpleGraph
