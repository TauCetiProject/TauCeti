/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.RootRepresentation
public import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.CoordinateRoots
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.Rank.Hadamard

/-!
# Graphs with a root representation are bounded

A graph with a root representation in `ℚ^N` (`SimpleGraph.RootRepresentation`) has at most
`N (N + 1) / 2` vertices, and each of its vertices has degree at most `N (N - 1) / 2`. For the
root system `E₈` (`TauCeti.rootsE8`) these are the bounds `36` and `28` of Cameron, Goethals,
Seidel and Shult on the graphs represented in `E₈`, among which are the *exceptional graphs*: the
connected graphs with least eigenvalue at least `-2` that are not generalized line graphs.

The bounds are absolute bounds in the sense of Delsarte, Goethals and Seidel. If `M` is the Gram
matrix of a family of vectors in `ℚ^N`, of rank at most `N`, then its entrywise square `M ⊙ M`,
whose entries are the squared dot products, has rank at most `N (N + 1) / 2`
(`Matrix.two_mul_rank_hadamard_self_le`). For the vectors of a root representation, `M = A + 2I`
and `M ⊙ M = A + 4I = M + 2I`, which is positive definite and so has full rank. For the degree, the
neighbours `y` of a vertex `x` give the vectors `r y - r x / 2`, which lie in the hyperplane
orthogonal to `r x`. Their Gram matrix is `M - J / 2` on the neighbourhood, of rank at most
`N - 1`, and its entrywise square is `J / 4 + 2I`, again positive definite.

## Main results

* `SimpleGraph.RootRepresentation.card_le_choose`: a graph with a root representation in `ℚ^N` has
  at most `(N + 1).choose 2` vertices.
* `SimpleGraph.RootRepresentation.degree_le_choose`: its vertices have degree at most
  `N.choose 2`.
* `SimpleGraph.RootRepresentation.card_le_and_degree_le`: a graph represented in `E₈` has at most
  `36` vertices and maximum degree at most `28`.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer Universitext (2012),
  Theorem 8.4.1(iii), p. 112.
* P. J. Cameron, J.-M. Goethals, J. J. Seidel and E. E. Shult, *Line graphs, root systems, and
  elliptic geometry*, J. Algebra 43 (1976), 305–327.
* P. Delsarte, J.-M. Goethals and J. J. Seidel, *Spherical codes and designs*, Geom. Dedicata 6
  (1977), 363–388.
-/

public section

open Matrix

namespace SimpleGraph.RootRepresentation

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {N : ℕ}
  {Φ : Set (Fin N → ℚ)}

/-- **The vertex bound.** A graph with a root representation in `ℚ^N` has at most
`N (N + 1) / 2` vertices. -/
theorem card_le_choose [Fintype V] (r : G.RootRepresentation Φ) :
    Fintype.card V ≤ (N + 1).choose 2 := by
  -- The Gram matrix `M = A * Aᴴ` of the vectors is `A + 2I`.
  let A : Matrix V (Fin N) ℚ := of r
  have hM : ∀ x y, (A * Aᴴ) x y = if x = y then 2 else if G.Adj x y then 1 else 0 := by
    intro x y
    simp only [A, mul_apply', conjTranspose_eq_transpose_of_trivial, transpose_apply, of_apply]
    exact r.dotProduct_apply x y
  -- Its entrywise square `A + 4I = M + 2I` is positive definite, hence of full rank.
  have hsq : (A * Aᴴ) ⊙ (A * Aᴴ) = A * Aᴴ + (2 : ℚ) • 1 := by
    ext x y
    rw [hadamard_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, hM]
    split_ifs <;> norm_num
  have hdef : ((A * Aᴴ) ⊙ (A * Aᴴ)).PosDef :=
    hsq ▸ PosDef.posSemidef_add (posSemidef_self_mul_conjTranspose A) (PosDef.one.smul two_pos)
  have h := two_mul_rank_hadamard_self_le (A * Aᴴ)
  rw [rank_of_isUnit _ hdef.isUnit] at h
  have hA : (A * Aᴴ).rank ≤ N :=
    (rank_mul_le_left _ _).trans ((rank_le_card_width A).trans_eq (Fintype.card_fin N))
  rw [Nat.choose_two_right, Nat.add_sub_cancel, Nat.le_div_iff_mul_le two_pos, mul_comm]
  calc 2 * Fintype.card V ≤ (A * Aᴴ).rank * ((A * Aᴴ).rank + 1) := h
    _ ≤ N * (N + 1) := Nat.mul_le_mul hA (Nat.add_le_add_right hA 1)
    _ = (N + 1) * N := mul_comm _ _

/-- **The degree bound.** In a graph with a root representation in `ℚ^N`, every vertex has degree
at most `N (N - 1) / 2`. -/
theorem degree_le_choose (r : G.RootRepresentation Φ) (x : V) [Fintype (G.neighborSet x)] :
    G.degree x ≤ N.choose 2 := by
  -- The neighbours `y` of `x` give the vectors `r y - r x / 2`, orthogonal to `r x`.
  let C : Matrix (G.neighborSet x) (Fin N) ℚ := of fun y ↦ r y - (1 / 2 : ℚ) • r x
  have hadj : ∀ y : G.neighborSet x, r x ⬝ᵥ r y = 1 := fun y ↦ r.dotProduct_of_adj y.property
  have hrow : ∀ y : G.neighborSet x, (fun k ↦ C y k) = r y - (1 / 2 : ℚ) • r x := fun y ↦ by
    ext
    simp [C]
  -- Their Gram matrix is `M - J / 2` on the neighbourhood.
  have hT : ∀ y z : G.neighborSet x, (C * Cᴴ) y z = r y ⬝ᵥ r z - 1 / 2 := by
    intro y z
    have hy := hadj y
    have hz := hadj z
    rw [dotProduct_comm] at hy
    rw [mul_apply', conjTranspose_eq_transpose_of_trivial]
    simp only [transpose_apply, hrow, sub_dotProduct, dotProduct_sub, smul_dotProduct,
      dotProduct_smul, hy, hz, dotProduct_self, smul_eq_mul]
    ring
  -- Its entrywise square `J / 4 + 2I` is positive definite, hence of full rank.
  let D : Matrix (G.neighborSet x) Unit ℚ := of fun _ _ ↦ 1 / 2
  have hsq : (C * Cᴴ) ⊙ (C * Cᴴ) = D * Dᴴ + (2 : ℚ) • 1 := by
    ext y z
    have hDD : (D * Dᴴ) y z = 1 / 4 := by
      simp only [D, Matrix.mul_apply, conjTranspose_apply, of_apply, star_trivial,
        Finset.univ_unique, Finset.sum_singleton]
      norm_num
    rw [hadamard_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, hT, hDD,
      r.dotProduct_apply y z]
    simp only [Subtype.ext_iff]
    split_ifs <;> norm_num
  have hdef : ((C * Cᴴ) ⊙ (C * Cᴴ)).PosDef :=
    hsq ▸ PosDef.posSemidef_add (posSemidef_self_mul_conjTranspose D) (PosDef.one.smul two_pos)
  have h := two_mul_rank_hadamard_self_le (C * Cᴴ)
  rw [rank_of_isUnit _ hdef.isUnit, card_neighborSet_eq_degree] at h
  -- The rows of `C` are orthogonal to the nonzero vector `r x`, so `C` has rank less than `N`.
  have hC : (C * Cᴴ).rank < N := by
    have hx : r x ≠ 0 := fun h0 ↦ by simpa [h0] using r.dotProduct_self x
    refine (rank_mul_le_left _ _).trans_lt <|
      ((rank_lt_card_iff_exists_mulVec_eq_zero C).2 ⟨r x, hx, ?_⟩).trans_eq (Fintype.card_fin N)
    ext y
    simp only [mulVec, hrow, Pi.zero_apply]
    rw [sub_dotProduct, smul_dotProduct, dotProduct_self, dotProduct_comm, hadj y]
    norm_num
  rw [Nat.choose_two_right, Nat.le_div_iff_mul_le two_pos, mul_comm]
  calc 2 * G.degree x ≤ (C * Cᴴ).rank * ((C * Cᴴ).rank + 1) := h
    _ ≤ (N - 1) * N := Nat.mul_le_mul (by omega) (by omega)
    _ = N * (N - 1) := mul_comm _ _

/-- **The exceptional graphs are bounded.** A graph with a root representation in `E₈` has at
most `36` vertices and maximum degree at most `28`. -/
theorem card_le_and_degree_le [Fintype V] (r : G.RootRepresentation TauCeti.rootsE8) :
    Fintype.card V ≤ 36 ∧ ∀ x, G.degree x ≤ 28 :=
  ⟨r.card_le_choose, fun x ↦ r.degree_le_choose x⟩

end SimpleGraph.RootRepresentation
