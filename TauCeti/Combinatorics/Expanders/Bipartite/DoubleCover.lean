/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Expanders.Bipartite.Basic
public import TauCeti.Combinatorics.Expanders.RotationMap.Spectral
import TauCeti.Analysis.Matrix.EuclideanLin.Transpose

/-!
# Double covers of rotation maps

A rotation map of a `D`-regular multigraph on the vertices `V` is an involution
`R : V × P → V × P` with `D = Fintype.card P`. Read as a map from right ports to left ports with
left and right vertices both `V`, it is a bipartite multigraph with ports, the double cover of the
multigraph: the edge `(v, i)` joins the left copy of `v` to the right copy of the end of the
`i`-th edge at `v`. This file shows that the expansion parameters of the two readings agree up to
the factor `D`: the second singular value of the biadjacency matrix of the double cover is `D`
times the spectral parameter `TauCeti.secondEigenvalue R` of the rotation map.

## Main results

* `TauCeti.biadjMatrix_eq_card_smul_normAdj`: for an involution `R`, the biadjacency matrix of
  the double cover is `D` times the normalized adjacency matrix `TauCeti.normAdj R`.
* `TauCeti.secondSingularValue_eq_card_mul_secondEigenvalue`: for an involution `R`,
  `σ₂(R) = D λ(R)`. Both sides vanish when `V` has at most one element or `P` is empty.

The proof compares the two variational characterizations: the biadjacency matrix `B = D M` is
symmetric and fixes the constant vectors up to the factor `D`, which is its largest singular
value, so `σ₂` is the largest stretch of `B` on the vectors of coordinate sum zero; on these the
symmetric matrix `M` has largest stretch `λ(R)`, attained at an eigenvector
(`TauCeti.isGreatest_secondEigenvalue`). In Spielman's terms, the Laplacian eigenvalues of the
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
  rw [biadjMatrix_apply, Matrix.smul_apply, normAdj_apply, smul_eq_mul,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), ← hsymm, adjCount_apply]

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

/-- With at most one vertex, the spectral parameter vanishes: the only vector of coordinate sum
zero is `0`. -/
private theorem secondEigenvalue_eq_zero_of_subsingleton [Subsingleton V] (R : V × P → V × P) :
    secondEigenvalue R = 0 := by
  refine le_antisymm ((secondEigenvalue_le_iff R).2 fun x hx _ ↦ ?_) (secondEigenvalue_nonneg R)
  have hx0 : x = 0 := funext fun v ↦ by rwa [Fintype.sum_subsingleton _ v] at hx
  simp [hx0]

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
  -- The constant vector attains the largest singular value `D`: `Bᵀ B 𝟙 = D² 𝟙`.
  have hw : LinearMap.adjoint A (A (WithLp.toLp 2 1)) =
        ((Fintype.card P : ℝ) ^ 2) • WithLp.toLp 2 (1 : V → ℝ) := by
    simp only [A, adjoint_toEuclideanLin_eq_toEuclideanLin_transpose, toLpLin_apply,
      mulVec_transpose, biadjMatrix_mulVec_one hR.bijective, smul_vecMul, one_vecMul_biadjMatrix,
      smul_smul, sq, WithLp.toLp_smul, WithLp.ofLp_smul]
  have h := A.norm_apply_le_singularValues_one_mul_norm_of_inner_eq_zero
    (norm_toEuclideanLin_biadjMatrix_apply_le hR.bijective) (x := WithLp.toLp 2 x)
    (by simp) hw (by simpa [PiLp.inner_apply] using hx)
  have hBx : A (WithLp.toLp 2 x) = ((Fintype.card P : ℝ) * μ) • WithLp.toLp 2 x := by
    simp [A, toLpLin_apply, biadjMatrix_eq_card_smul_normAdj hR, hμ, smul_smul]
  rw [hBx, norm_smul, norm_mul, Real.norm_natCast, Real.norm_eq_abs, ← hlam] at h
  exact le_of_mul_le_mul_right h (norm_pos_iff.2 (by simpa using hx0))

end TauCeti
