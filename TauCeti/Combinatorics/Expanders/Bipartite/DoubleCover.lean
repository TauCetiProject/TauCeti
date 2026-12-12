/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Expanders.Bipartite.Basic
public import TauCeti.Combinatorics.Expanders.RotationMap.Spectral

/-!
# Double covers of rotation maps

A rotation map of a `D`-regular multigraph on the vertices `V` is an involution
`R : V × P → V × P` with `D = Fintype.card P`. Read as a map from right ports to left ports with
left and right vertices both `V`, it is a bipartite multigraph with ports, the double cover of the
multigraph: the edge `(v, i)` joins the right copy of `v` to the left copy of `(R (v, i)).1`,
the end of the `i`-th edge at `v`. This file shows that the expansion parameters of the two readings
agree up to the factor `D`: the second singular value of the biadjacency matrix of the double cover
is `D` times the spectral parameter `TauCeti.secondEigenvalue R` of the rotation map.

## Main results

* `TauCeti.biadjMatrix_eq_card_smul_normAdj`: for an involution `R`, the biadjacency matrix of
  the double cover is `D` times the normalized adjacency matrix `TauCeti.normAdj R`.
* `TauCeti.secondSingularValue_eq_card_mul_secondEigenvalue`: for an involution `R`,
  `σ₂(R) = D λ(R)`. Both sides vanish when `V` has at most one element or `P` is empty.

For at least two vertices, the proof compares the two variational characterizations: the
biadjacency matrix `B = D M` is symmetric and fixes the constant vectors up to the factor `D`,
which is its largest singular value, so `σ₂` is the largest stretch of `B` on the vectors of
coordinate sum zero; on these the
symmetric matrix `M` has largest stretch `λ(R)`, attained at an eigenvector
(`TauCeti.isGreatest_secondEigenvalue`). With at most one vertex both parameters vanish, so no
variational witness is needed. In Spielman's terms, the Laplacian eigenvalues of the
double cover are those of the multigraph together with their reflections `2D - λ`.

## References

* D. A. Spielman, *Spectral and Algebraic Graph Theory*, draft of April 2, 2025, §29.1,
  Definition 29.1.1 and Proposition 29.1.2, pp. 236–237.
-/

public section

open Finset Matrix
open scoped InnerProductSpace

namespace TauCeti

variable {V P : Type*} [Fintype V] [DecidableEq V] [Fintype P]

omit [Fintype V] in
/-- For an involution `R`, the biadjacency matrix of the double cover is `D` times the normalized
adjacency matrix: the ports of `v` with end `u` correspond to the ports of `u` with end `v`. This
holds also for an empty port type, where both sides vanish. -/
theorem biadjMatrix_eq_card_smul_normAdj {R : V × P → V × P} (hR : Function.Involutive R) :
    biadjMatrix R = (Fintype.card P : ℝ) • normAdj R := by
  ext u v
  rcases isEmpty_or_nonempty P with hP | hP
  · simp
  have hsymm := (isSymm_adjCount hR).apply u v
  simp only [Matrix.smul_apply, smul_eq_mul, normAdj_apply,
    mul_div_cancel₀ (adjCount R u v : ℝ)
      (Nat.cast_ne_zero.2 (Fintype.card_ne_zero (α := P)))]
  simpa only [biadjMatrix_apply, adjCount_apply] using congrArg (Nat.cast : ℕ → ℝ) hsymm

/-- On vectors of coordinate sum zero, the biadjacency matrix of the double cover of an involution
stretches by at most `D λ(R)`. -/
private theorem norm_toEuclideanLin_biadjMatrix_apply_le_of_sum_eq_zero {R : V × P → V × P}
    (hR : Function.Involutive R) {x : EuclideanSpace ℝ V} (hx : ∑ v, x v = 0) :
    ‖toEuclideanLin (biadjMatrix R) x‖ ≤ Fintype.card P * secondEigenvalue R * ‖x‖ := by
  have h := norm_toLp_normAdj_mulVec_le hR (x := x.ofLp) hx
  simp only [toLpLin_apply, biadjMatrix_eq_card_smul_normAdj hR, smul_mulVec, WithLp.toLp_smul,
    norm_smul, Real.norm_natCast, WithLp.toLp_ofLp] at h ⊢
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)

/-- **The double cover of a rotation map.** For an involutive rotation map `R` with `D` ports, the
second singular value of the biadjacency matrix of its double cover is `D` times the spectral
parameter of `R`: `σ₂(R) = D λ(R)`. Both sides vanish when there is at most one vertex or no
port. -/
theorem secondSingularValue_eq_card_mul_secondEigenvalue (R : V × P → V × P)
    (hR : Function.Involutive R) :
    secondSingularValue R = Fintype.card P * secondEigenvalue R := by
  set A := toEuclideanLin (biadjMatrix R)
  rw [secondSingularValue_def]
  refine le_antisymm (A.singularValues_one_le_of_norm_apply_le_of_inner_eq_zero
    (mul_nonneg (Nat.cast_nonneg _) (secondEigenvalue_nonneg R)) (WithLp.toLp 2 1) fun x hx ↦
      norm_toEuclideanLin_biadjMatrix_apply_le_of_sum_eq_zero hR
        (by simpa [PiLp.inner_apply] using hx)) ?_
  rcases subsingleton_or_nontrivial V with hV | hV
  · rw [secondEigenvalue_eq_zero_of_subsingleton, mul_zero]
    exact LinearMap.singularValues_nonneg _ 1
  obtain ⟨⟨μ, x, hx0, hx, hμ, hlam⟩, -⟩ := isGreatest_secondEigenvalue hR
  have hT : (biadjMatrix R)ᵀ = biadjMatrix R := by
    rw [biadjMatrix_eq_card_smul_normAdj hR, transpose_smul, (isSymm_normAdj hR).eq]
  have h := norm_toEuclideanLin_transpose_biadjMatrix_apply_le_secondSingularValue_mul
    hR.bijective (x := WithLp.toLp 2 x) hx
  rw [hT, secondSingularValue_def] at h
  have hBx : toEuclideanLin (biadjMatrix R) (WithLp.toLp 2 x) =
      ((Fintype.card P : ℝ) * μ) • WithLp.toLp 2 x := by
    simp [toLpLin_apply, biadjMatrix_eq_card_smul_normAdj hR, hμ, smul_smul]
  simp only [hBx, norm_smul, Real.norm_eq_abs, abs_mul, Nat.abs_cast, ← hlam] at h
  exact le_of_mul_le_mul_right h (norm_pos_iff.2 (by simpa using hx0))

end TauCeti
