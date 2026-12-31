/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.MainEigenvalue
public import TauCeti.Combinatorics.SimpleGraph.StronglyRegular.Idempotents
import TauCeti.Analysis.InnerProductSpace.Projection.Constant
import TauCeti.Data.Matrix.DotProduct

/-!
# Orthogonal projections onto the restricted eigenspaces of a strongly regular graph

The two spectral idempotents project onto the intersections of the corresponding adjacency
eigenspaces with the orthogonal complement of the all-ones vector. This distinguishes the
restricted eigenspace for the larger root from the full eigenspace when that root is the degree,
as for a disjoint union of equal-sized cliques.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer, 2012, §11.2, p. 167.
-/

public section

open Matrix

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {n k ℓ μ : ℕ}

private theorem toEuclideanLin_eq_starProjection_of_formula {E : Matrix V V ℝ} {a b d : ℝ}
    (hab : a ≠ b)
    (hE : E = (a - b)⁻¹ • (G.adjMatrix ℝ - b • 1 -
      (d - b) • ((Fintype.card V : ℝ)⁻¹ • of (fun _ _ ↦ (1 : ℝ)))))
    (hA : G.adjMatrix ℝ * E = a • E)
    (hJ : ((Fintype.card V : ℝ)⁻¹ • of (fun _ _ ↦ (1 : ℝ))) * E = 0) :
    toEuclideanLin E = ((G.adjEigenspace a ⊓ (ℝ ∙ onesVec)ᗮ).starProjection :
      EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V) := by
  let C := ℝ ∙ (onesVec : EuclideanSpace ℝ V)
  let K := G.adjEigenspace a ⊓ Cᗮ
  have hC : toEuclideanLin ((Fintype.card V : ℝ)⁻¹ • of (fun _ _ ↦ (1 : ℝ))) =
      (C.starProjection : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V) := by
    rw [map_smul]
    refine LinearMap.ext fun x ↦ WithLp.ofLp_injective 2 (funext fun i ↦ ?_)
    simp [C, onesVec_def, EuclideanSpace.starProjection_span_const,
      TauCeti.finiteMean_eq_inv_smul_sum, Matrix.of_const_mulVec]
  have hL : toEuclideanLin E = (a - b)⁻¹ • (toEuclideanLin (G.adjMatrix ℝ) -
      b • LinearMap.id - (d - b) • (C.starProjection : EuclideanSpace ℝ V →ₗ[ℝ] _)) := by
    rw [hE]
    simp only [map_smul, map_sub, toLpLin_one, hC]
  have hsym : (toEuclideanLin E).IsSymmetric := by
    rw [hL]
    exact (((isSymmetric_toEuclideanLin_iff.mpr (G.isHermitian_adjMatrix ℝ)).sub
      (LinearMap.IsSymmetric.id.smul (conj_trivial _))).sub
      (C.starProjection_isSymmetric.smul (conj_trivial _))).smul (conj_trivial _)
  have hmem (x : EuclideanSpace ℝ V) : toEuclideanLin E x ∈ K := by
    refine Submodule.mem_inf.mpr ⟨?_, C.starProjection_apply_eq_zero_iff.mp ?_⟩
    · refine (G.adjEigenspace_def a).symm ▸ Module.End.mem_eigenspace_iff.mpr ?_
      simpa only [toLpLin_mul_same, LinearMap.comp_apply, map_smul, LinearMap.smul_apply] using
        congrArg (fun M : Matrix V V ℝ ↦ toEuclideanLin M x) hA
    · simpa only [toLpLin_mul_same, LinearMap.comp_apply, hC, ContinuousLinearMap.coe_coe,
        map_zero, LinearMap.zero_apply] using
        congrArg (fun M : Matrix V V ℝ ↦ toEuclideanLin M x) hJ
  have hfix (x : K) : toEuclideanLin E x = x := by
    have ha := Module.End.mem_eigenspace_iff.mp (G.adjEigenspace_def a ▸ x.property.1)
    have hc := C.starProjection_apply_eq_zero_iff.mpr x.property.2
    simp only [hL, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply,
      ContinuousLinearMap.coe_coe, ha, hc, smul_zero, sub_zero, ← sub_smul,
      inv_smul_smul₀ (sub_ne_zero.mpr hab)]
  refine LinearMap.ext fun x ↦ (K.eq_starProjection_of_mem_orthogonal (hmem x) ?_).symm
  apply K.sub_mem_orthogonal_of_inner_right
  intro y
  rw [← hsym, hfix y]

/-- The larger-root idempotent is the orthogonal projection onto the part of the corresponding
adjacency eigenspace orthogonal to the all-ones vector. -/
theorem IsSRGWith.toEuclideanLin_idempotentR (h : G.IsSRGWith n k ℓ μ)
    (htop : G ≠ ⊤) (hbot : G ≠ ⊥) :
    toEuclideanLin (G.idempotentR k ℓ μ) =
      ((G.adjEigenspace (TauCeti.srgEigenvalueR k ℓ μ) ⊓ (ℝ ∙ onesVec)ᗮ).starProjection :
        EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V) := by
  exact toEuclideanLin_eq_starProjection_of_formula
    (h.srgEigenvalueS_lt_srgEigenvalueR htop hbot).ne'
    (G.idempotentR_def k ℓ μ) h.adjMatrix_mul_idempotentR
    ((h.completeOrthogonalIdempotents htop hbot).ortho (i := 0) (j := 1) (by decide))

/-- The smaller-root idempotent is the orthogonal projection onto the part of the corresponding
adjacency eigenspace orthogonal to the all-ones vector. -/
theorem IsSRGWith.toEuclideanLin_idempotentS (h : G.IsSRGWith n k ℓ μ)
    (htop : G ≠ ⊤) (hbot : G ≠ ⊥) :
    toEuclideanLin (G.idempotentS k ℓ μ) =
      ((G.adjEigenspace (TauCeti.srgEigenvalueS k ℓ μ) ⊓ (ℝ ∙ onesVec)ᗮ).starProjection :
        EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V) := by
  refine toEuclideanLin_eq_starProjection_of_formula (d := k)
    (h.srgEigenvalueS_lt_srgEigenvalueR htop hbot).ne ?_ h.adjMatrix_mul_idempotentS
    ((h.completeOrthogonalIdempotents htop hbot).ortho (i := 0) (j := 2) (by decide))
  rw [G.idempotentS_def, ← neg_sub (TauCeti.srgEigenvalueR k ℓ μ) (TauCeti.srgEigenvalueS k ℓ μ),
    inv_neg, neg_smul]
  module

end SimpleGraph
