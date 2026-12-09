/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# The Jacobian of the projection between two hyperplanes

For unit vectors `ν` and `e` in a finite-dimensional real inner product space, the orthogonal
projection onto the hyperplane `(ℝ ∙ e)ᗮ`, restricted to the hyperplane `(ℝ ∙ ν)ᗮ`, has Jacobian
`LinearMap.normDet` equal to `|⟪ν, e⟫|`, the cosine of the angle between the hyperplanes
(`LinearMap.normDet_domRestrict_orthogonalProjectionOnto`). This is the tangential Jacobian of the
projection onto `(ℝ ∙ e)ᗮ` along a hypersurface with unit normal `ν`, the factor in the area
formula that slices a hypersurface by the lines parallel to `e`.

The computation rests on a general fact (`LinearMap.normDet_eq_sqrt_one_sub_norm_sq_of_inner`): a
linear map whose Gram form is `⟪v, w⟫ - ⟪a, v⟫ ⟪a, w⟫` has Jacobian `√(1 - ‖a‖²)`, since in an
orthonormal basis its Gram matrix is a rank-one perturbation of the identity, whose determinant is
given by the matrix determinant lemma `Matrix.det_one_add_replicateCol_mul_replicateRow`.
-/

public section

open scoped RealInnerProductSpace

namespace LinearMap

variable {U F : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- **`normDet` of a rank-one contraction of the Gram form.** If the Gram form of `f` is the
inner product minus the square of the functional `⟪a, ·⟫`, then `f.normDet = √(1 - ‖a‖²)`. -/
theorem normDet_eq_sqrt_one_sub_norm_sq_of_inner (f : U →ₗ[ℝ] F) (a : U)
    (hf : ∀ v w, ⟪f v, f w⟫ = ⟪v, w⟫ - ⟪a, v⟫ * ⟪a, w⟫) :
    f.normDet = √(1 - ‖a‖ ^ 2) := by
  classical
  let b := stdOrthonormalBasis ℝ U
  have h := f.normDet_sq_eq_det_gram b
  have hgram : Matrix.gram ℝ (fun i => f (b i)) =
      1 + Matrix.replicateCol Unit (fun i => -⟪a, b i⟫) *
        Matrix.replicateRow Unit (fun i => ⟪a, b i⟫) := by
    ext i j
    simp [Matrix.gram_apply, hf, Matrix.one_apply, b.inner_eq_ite, sub_eq_add_neg,
      Matrix.mul_apply]
  rw [hgram, Matrix.det_one_add_replicateCol_mul_replicateRow] at h
  have hsum : (fun i => ⟪a, b i⟫) ⬝ᵥ (fun i => -⟪a, b i⟫) = -‖a‖ ^ 2 := by
    simp only [dotProduct, mul_neg, Finset.sum_neg_distrib, neg_inj]
    rw [← b.sum_sq_norm_inner_right a]
    simp [sq, real_inner_comm]
  rw [hsum, ← sub_eq_add_neg] at h
  simp only [RCLike.ofReal_real_eq_id, id_eq] at h
  rw [← h, Real.sqrt_sq f.normDet_nonneg]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Projecting one hyperplane onto another.** For unit vectors `ν` and `e`, the orthogonal
projection onto `(ℝ ∙ e)ᗮ`, restricted to the hyperplane `(ℝ ∙ ν)ᗮ`, has Jacobian `|⟪ν, e⟫|`. -/
theorem normDet_domRestrict_orthogonalProjectionOnto {ν e : E} (hν : ‖ν‖ = 1) (he : ‖e‖ = 1) :
    ((ℝ ∙ e)ᗮ.orthogonalProjectionOnto.toLinearMap.domRestrict (ℝ ∙ ν)ᗮ).normDet =
      |⟪ν, e⟫| := by
  have hcoe {v : E} (hv : ‖v‖ = 1) (x : E) :
      ((ℝ ∙ v)ᗮ.orthogonalProjectionOnto x : E) = x - ⟪v, x⟫ • v := by
    rw [← Submodule.starProjection_apply, Submodule.starProjection_orthogonal_val,
      Submodule.starProjection_unit_singleton ℝ hv]
  set a := (ℝ ∙ ν)ᗮ.orthogonalProjectionOnto e
  have ha : ‖a‖ ^ 2 = 1 - ⟪ν, e⟫ ^ 2 := by
    rw [← Submodule.norm_coe, hcoe hν, @norm_sub_sq_real, he, norm_smul, hν,
      real_inner_smul_right, real_inner_comm e, Real.norm_eq_abs, mul_one, sq_abs]
    ring
  have key (u : (ℝ ∙ ν)ᗮ) : ⟪a, u⟫ = ⟪e, (u : E)⟫ :=
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right u e
  rw [normDet_eq_sqrt_one_sub_norm_sq_of_inner _ a fun v w => ?_, ha, sub_sub_cancel,
    Real.sqrt_sq_eq_abs]
  rw [key, key]
  simp only [domRestrict_apply, ContinuousLinearMap.coe_coe, hcoe he, inner_sub_left,
    inner_sub_right, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, he,
    real_inner_comm e, Submodule.coe_inner]
  ring

end LinearMap
