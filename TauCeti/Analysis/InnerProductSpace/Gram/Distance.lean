/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Distances and the inverse Gram matrix

For a finite linearly independent family, the diagonal of the inverse Gram matrix is the
reciprocal squared distance of each vector from the span of the others. Summing gives a
geometric formula for the trace of the inverse Gram matrix. These formulas are used in the
negative second-moment identity for singular values.

The columns of the inverse Gram matrix give a family biorthogonal to the original one, so the inner
products of a vector with a linearly independent family can be prescribed arbitrarily
(`LinearIndependent.exists_forall_inner_eq`).

The ambient real or complex inner product space need not be complete or finite-dimensional.

## References

* T. Tao, *Topics in Random Matrix Theory*, Section 2.7, negative second-moment identity.
-/

public section

noncomputable section

open Matrix Submodule
open scoped InnerProductSpace

namespace LinearIndependent

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [Fintype ι] [DecidableEq ι] {v : ι → E}

/-- The columns of the inverse Gram matrix give vectors biorthogonal to the original family. -/
@[simp]
theorem inner_sum_smul_gram_inv (hv : LinearIndependent 𝕜 v) (i j : ι) :
    ⟪v j, ∑ k, (gram 𝕜 v)⁻¹ k i • v k⟫_𝕜 = if j = i then 1 else 0 := by
  have h := congr_fun (congr_fun (mul_nonsing_inv (gram 𝕜 v)
    (isUnit_iff_ne_zero.2 (det_gram_ne_zero_iff_linearIndependent.2 hv))) j) i
  simp only [Matrix.mul_apply, Matrix.one_apply, gram_apply] at h
  simpa only [inner_sum, inner_smul_right, mul_comm] using h

/-- Biorthogonality of the inverse-Gram vectors, with the inner product reversed. -/
@[simp]
theorem sum_smul_gram_inv_inner (hv : LinearIndependent 𝕜 v) (i j : ι) :
    ⟪∑ k, (gram 𝕜 v)⁻¹ k i • v k, v j⟫_𝕜 = if j = i then 1 else 0 := by
  rw [← inner_conj_symm _ (v j), hv.inner_sum_smul_gram_inv]
  split_ifs <;> simp

omit [Fintype ι] [DecidableEq ι] in
/-- For a finite linearly independent family there is a vector with prescribed inner products with
the members of the family. -/
theorem exists_forall_inner_eq [Finite ι] (hv : LinearIndependent 𝕜 v) (c : ι → 𝕜) :
    ∃ a : E, ∀ i, ⟪a, v i⟫_𝕜 = c i := by
  classical
  have := Fintype.ofFinite ι
  refine ⟨∑ j, starRingEnd 𝕜 (c j) • ∑ k, (gram 𝕜 v)⁻¹ k j • v k, fun i ↦ ?_⟩
  simp_rw [sum_inner, inner_smul_left, hv.sum_smul_gram_inv_inner]
  simp

/-- An inverse-Gram diagonal entry is the squared norm of the corresponding dual vector. -/
theorem gram_inv_apply_self_eq_norm_sum_smul_sq (hv : LinearIndependent 𝕜 v) (i : ι) :
    (gram 𝕜 v)⁻¹ i i = (‖∑ k, (gram 𝕜 v)⁻¹ k i • v k‖ : 𝕜) ^ 2 := by
  calc
    _ = ⟪∑ k, (gram 𝕜 v)⁻¹ k i • v k, ∑ k, (gram 𝕜 v)⁻¹ k i • v k⟫_𝕜 := by
      rw [inner_sum]
      simp [inner_smul_right, hv.sum_smul_gram_inv_inner]
    _ = _ := inner_self_eq_norm_sq_to_K _

/-- The inverse-Gram dual vector is orthogonal to the span of the other family members. -/
theorem sum_smul_gram_inv_inner_eq_zero (hv : LinearIndependent 𝕜 v) (i : ι) {z : E}
    (hz : z ∈ span 𝕜 (v '' {i}ᶜ)) :
    ⟪∑ k, (gram 𝕜 v)⁻¹ k i • v k, z⟫_𝕜 = 0 := by
  refine span_induction (fun y hy ↦ ?_) (by simp)
    (fun x y _ _ hx hy ↦ by simp [inner_add_right, hx, hy])
    (fun a x _ hx ↦ by simp [inner_smul_right, hx]) hz
  obtain ⟨j, hj, rfl⟩ := hy
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hj
  simp [hv.sum_smul_gram_inv_inner, hj]

/-- The diagonal of the inverse Gram matrix is the reciprocal squared distance from a vector
to the span of the other vectors. -/
theorem gram_inv_apply_self_eq_inv_infDist_sq (hv : LinearIndependent 𝕜 v) (i : ι) :
    (gram 𝕜 v)⁻¹ i i =
      (((Metric.infDist (v i) (span 𝕜 (v '' {i}ᶜ) : Set E)) ^ 2)⁻¹ : ℝ) := by
  let u : E := ∑ k, (gram 𝕜 v)⁻¹ k i • v k
  have hu (j : ι) : ⟪v j, u⟫_𝕜 = if j = i then 1 else 0 :=
    inner_sum_smul_gram_inv hv i j
  have hnorm : (gram 𝕜 v)⁻¹ i i = (‖u‖ : 𝕜) ^ 2 :=
    hv.gram_inv_apply_self_eq_norm_sum_smul_sq i
  have hune : u ≠ 0 := by
    intro h
    simpa [h] using hu i
  have hdiag : (gram 𝕜 v)⁻¹ i i ≠ 0 := by
    rw [hnorm]
    exact pow_ne_zero _ (RCLike.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hune))
  let c : 𝕜 := ((gram 𝕜 v)⁻¹ i i)⁻¹
  let K := span 𝕜 (v '' {i}ᶜ)
  -- Subtracting the scaled dual vector cancels the coefficient of the selected vector.
  have hmem : v i - c • u ∈ K := by
    have heq : v i - c • u =
        ∑ j, ((if j = i then 1 else 0) - c * (gram 𝕜 v)⁻¹ j i) • v j := by
      simp [sub_smul, Finset.sum_sub_distrib, mul_smul, Finset.smul_sum, u]
    rw [heq]
    apply K.sum_mem
    intro j _
    by_cases hji : j = i
    · subst j
      simp [c, inv_mul_cancel₀ hdiag]
    · exact K.smul_mem _ (subset_span ⟨j, hji, rfl⟩)
  -- Orthogonality makes this decomposition minimize the distance to the other vectors' span.
  have hdist : Metric.infDist (v i) (K : Set E) = ‖c • u‖ := by
    rw [Metric.infDist_eq_iInf]
    simp_rw [dist_eq_norm]
    have hmin := K.norm_eq_iInf_iff_inner_eq_zero (u := v i) hmem
    convert (hmin.2 fun z hz ↦ by
      simp [inner_smul_left, u, hv.sum_smul_gram_inv_inner_eq_zero i hz]).symm using 1
    simp only [sub_sub_cancel]
  rw [hdist, hnorm]
  simp [norm_smul, c, hnorm, mul_pow]
  field_simp

/-- The real trace of the inverse Gram matrix is the sum of reciprocal squared distances to
the spans of the other vectors. The empty family gives zero on both sides. -/
theorem re_trace_gram_inv_eq_sum_inv_infDist_sq (hv : LinearIndependent 𝕜 v) :
    RCLike.re (gram 𝕜 v)⁻¹.trace =
      ∑ i, ((Metric.infDist (v i) (span 𝕜 (v '' {i}ᶜ) : Set E)) ^ 2)⁻¹ := by
  simp only [trace, diag, gram_inv_apply_self_eq_inv_infDist_sq hv, map_sum,
    RCLike.ofReal_re]

end LinearIndependent
