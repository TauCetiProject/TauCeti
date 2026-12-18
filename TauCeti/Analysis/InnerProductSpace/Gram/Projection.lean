/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import TauCeti.Analysis.InnerProductSpace.Gram.ChangeOfFamily
public import TauCeti.Analysis.InnerProductSpace.Gram.Fischer
import TauCeti.Analysis.InnerProductSpace.Gram.Basic

/-!
# Gram determinants of a family completed by a second family

Let `u` be a finite family spanning a subspace `W` of an inner product space, and let `v` be a
second finite family. The Gram determinant of the concatenated family `(u, v)` is the Gram
determinant of `u` times the Gram determinant of the projections of the `v j` to `Wᗮ`
(`Matrix.det_gram_sumElim_eq_mul_det_gram_starProjection`). Subtracting from each `v j` its
component in `W`, a combination of the `u i`, is a block unitriangular change of family, and the
resulting family is the orthogonal concatenation of `u` and the projected family, whose Gram matrix
is block diagonal.

This is the Gram-matrix form of the statement that the volume of a parallelepiped is the volume of
a face times the height over it. Applied to a lattice basis whose first vectors span a subspace
`W`, it computes the covolume of the projection of the lattice to `Wᗮ`. No independence or
finite-dimensionality hypothesis is needed, and either family may be empty.

## Main results

* `Matrix.gram_starProjection_orthogonal_sub_of_le`: for nested subspaces `K ≤ K'` admitting
  orthogonal projections,
  `gram 𝕜 (fun i ↦ Kᗮ.starProjection (v i)) - gram 𝕜 (fun i ↦ K'ᗮ.starProjection (v i))` equals
  `gram 𝕜 (fun i ↦ K'.starProjection (v i) - K.starProjection (v i))`.
* `Matrix.det_gram_sumElim_eq_mul_det_gram_starProjection`: if `span (range u) = W`, then
  `det (gram (Sum.elim u v)) = det (gram u) * det (gram (fun j ↦ Wᗮ.starProjection (v j)))`.
* `Matrix.det_gram_sumElim_eq_mul_infDist_sq`: for one extra vector `g`,
  `det (gram (v, g)) = det (gram v) * dist (g, span v) ^ 2`.
* `Matrix.iInf_norm_sub_sum_smul_sq`: `dist (g, span v) ^ 2` is the least value of
  `‖g - ∑ i, c i • v i‖ ^ 2`.

## References

* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Grundlehren der mathematischen
  Wissenschaften 303, Springer, 1993, Chapter 11, Proposition 5.3, p. 346.
* J. M. Borwein and T. Erdélyi, *Polynomials and Polynomial Inequalities*, Graduate Texts in
  Mathematics 161, Springer, 1995, §4.2, E.2 a], p. 176.
* T. Horesh and Y. Karasik, *Equidistribution of primitive lattices in ℝⁿ*, Q. J. Math. 74
  (2023), 1253–1294, Proposition B.4, p. 1290.
-/

public section

open Submodule
open scoped InnerProductSpace

namespace Matrix

/-- For nested subspaces `K ≤ K'` admitting orthogonal projections, projecting onto `Kᗮ` rather
than `K'ᗮ` increases the Gram matrix by the Gram matrix of the projection difference
`K'.starProjection - K.starProjection`. -/
theorem gram_starProjection_orthogonal_sub_of_le {𝕜 E ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] {K K' : Submodule 𝕜 E}
    [K.HasOrthogonalProjection] [K'.HasOrthogonalProjection] (h : K ≤ K') (v : ι → E) :
    gram 𝕜 (fun i ↦ Kᗮ.starProjection (v i)) -
        gram 𝕜 (fun i ↦ K'ᗮ.starProjection (v i)) =
      gram 𝕜 (fun i ↦ K'.starProjection (v i) - K.starProjection (v i)) := by
  have hsplit : (fun i ↦ Kᗮ.starProjection (v i)) =
      (fun i ↦ K'ᗮ.starProjection (v i)) +
        (fun i ↦ K'.starProjection (v i) - K.starProjection (v i)) := by
    ext i
    simp [Submodule.starProjection_orthogonal_val]
  rw [hsplit, gram_add_of_inner_eq_zero, add_sub_cancel_left]
  intro i j
  exact Submodule.inner_left_of_mem_orthogonal
    (K'.sub_mem (K'.starProjection_apply_mem _) (h (K.starProjection_apply_mem _)))
    (K'ᗮ.starProjection_apply_mem _)

variable {𝕜 E ι κ : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- **The Gram determinant of a completed family.** If a finite family `u` spans `W`, then the Gram
determinant of the concatenation of `u` and `v` is the Gram determinant of `u` times the Gram
determinant of the orthogonal projections of the `v j` to `Wᗮ`. -/
theorem det_gram_sumElim_eq_mul_det_gram_starProjection (u : ι → E) (v : κ → E)
    {W : Submodule 𝕜 E} [W.HasOrthogonalProjection] (hu : span 𝕜 (Set.range u) = W) :
    (gram 𝕜 (Sum.elim u v)).det =
      (gram 𝕜 u).det * (gram 𝕜 fun j ↦ Wᗮ.starProjection (v j)).det := by
  -- The component of each `v j` in `W` is a combination `∑ i, a j i • u i`.
  have hmem (j : κ) : W.starProjection (v j) ∈ span 𝕜 (Set.range u) :=
    hu ▸ W.starProjection_apply_mem (v j)
  choose a ha using fun j ↦ (mem_span_range_iff_exists_fun 𝕜).1 (hmem j)
  -- Subtracting these components is a block unitriangular change of family.
  have hchange : Sum.elim u v = fun x ↦
      ∑ y, fromBlocks (1 : Matrix ι ι 𝕜) 0 (of a) 1 x y •
        Sum.elim u (fun j ↦ Wᗮ.starProjection (v j)) y := by
    ext (i | j)
    · simp [Fintype.sum_sum_type, Matrix.one_apply]
    · simp [Fintype.sum_sum_type, Matrix.one_apply, ha]
  have hdet : (fromBlocks (1 : Matrix ι ι 𝕜) 0 (of a) 1).det = 1 := by
    simp
  -- The changed family is an orthogonal concatenation, with block diagonal Gram matrix.
  have horth : (of fun i j ↦ ⟪u i, Wᗮ.starProjection (v j)⟫_𝕜) = 0 := by
    ext i j
    exact inner_right_of_mem_orthogonal (hu ▸ subset_span ⟨i, rfl⟩)
      (Wᗮ.starProjection_apply_mem (v j))
  rw [hchange, det_gram_sum_smul_of_det_eq_one hdet, gram_sumElim, horth, conjTranspose_zero,
    det_fromBlocks_zero₂₁]

end Matrix

namespace Matrix

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype ι]

/-- **Gram determinant and distance** (DeVore–Lorentz, Chapter 11, Proposition 5.3; Borwein–Erdélyi,
§4.2, E.2 a]). For a finite family `v` and a vector `g`, the Gram determinant of `(v, g)` is the
Gram determinant of `v` times the squared distance from `g` to the span of `v`. For a linearly
dependent family `v` both sides are `0`. -/
theorem det_gram_sumElim_eq_mul_infDist_sq [DecidableEq ι] (v : ι → E) (g : E) :
    (gram 𝕜 (Sum.elim v fun _ : Unit ↦ g)).det =
      (gram 𝕜 v).det * ((Metric.infDist g (span 𝕜 (Set.range v) : Set E) ^ 2 : ℝ) : 𝕜) := by
  have : FiniteDimensional 𝕜 (span 𝕜 (Set.range v)) :=
    FiniteDimensional.span_of_finite 𝕜 (Set.finite_range v)
  rw [det_gram_sumElim_eq_mul_det_gram_starProjection v (fun _ : Unit ↦ g) rfl]
  congr 1
  rw [det_unique, gram_apply, inner_self_eq_norm_sq_to_K, starProjection_orthogonal_val,
    ← dist_eq_norm, dist_starProjection_eq_infDist]
  norm_cast

/-- The squared distance from `g` to the span of a finite family `v` is the least value of
`‖g - ∑ i, c i • v i‖ ^ 2` over the coefficients `c`. -/
theorem iInf_norm_sub_sum_smul_sq (v : ι → E) (g : E) :
    ⨅ c : ι → 𝕜, ‖g - ∑ i, c i • v i‖ ^ 2 =
      Metric.infDist g (span 𝕜 (Set.range v) : Set E) ^ 2 := by
  set K := span 𝕜 (Set.range v)
  have : FiniteDimensional 𝕜 K := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range v)
  obtain ⟨c₀, hc₀⟩ := (mem_span_range_iff_exists_fun 𝕜).1 (K.starProjection_apply_mem g)
  refine le_antisymm ((ciInf_le ⟨0, Set.forall_mem_range.2 fun _ ↦ by positivity⟩ c₀).trans ?_)
    (le_ciInf fun c ↦ pow_le_pow_left₀ Metric.infDist_nonneg ?_ 2)
  · rw [hc₀, ← dist_eq_norm, dist_starProjection_eq_infDist]
  · rw [← dist_eq_norm]
    exact Metric.infDist_le_dist_of_mem (sum_mem fun i _ ↦ smul_mem _ _ (subset_span ⟨i, rfl⟩))

end Matrix
