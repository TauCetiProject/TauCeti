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
* `Matrix.det_gram_sumElim_eq_mul_infDist_sq`: completing a finite family `u` by one vector `g`
  multiplies its Gram determinant by the squared distance from `g` to `span (range u)`.
* `Matrix.det_gram_finSnoc`: appending one vector `v` to a finite family `u : Fin k → E` multiplies
  its Gram determinant by the squared norm of `(span (range u))ᗮ.starProjection v`.

## References

* T. Horesh and Y. Karasik, *Equidistribution of primitive lattices in ℝⁿ*, Q. J. Math. 74
  (2023), 1253–1294, Proposition B.4, p. 1290.
* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Grundlehren der mathematischen
  Wissenschaften 303, Springer, Berlin, 1993, Chapter 11, Proposition 5.3, p. 346.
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

/-- **The Gram determinant and the distance to a span.** Completing a finite family `u` by one
vector `g` multiplies its Gram determinant by the squared distance from `g` to the span of `u`:
`det G(u, g) = det G(u) * dist(g, span (range u)) ^ 2`. For linearly independent `u` this is the
classical formula `dist(g, span (range u)) ^ 2 = det G(u, g) / det G(u)`; for dependent `u` both
sides vanish. -/
theorem det_gram_sumElim_eq_mul_infDist_sq (u : ι → E) (g : E) :
    (gram 𝕜 (Sum.elim u fun _ : Unit ↦ g)).det =
      (gram 𝕜 u).det * ((Metric.infDist g (span 𝕜 (Set.range u) : Set E) ^ 2 : ℝ) : 𝕜) := by
  have : FiniteDimensional 𝕜 (span 𝕜 (Set.range u)) :=
    FiniteDimensional.span_of_finite 𝕜 (Set.finite_range u)
  rw [det_gram_sumElim_eq_mul_det_gram_starProjection u (fun _ : Unit ↦ g) rfl]
  congr 1
  rw [det_unique, gram_apply, inner_self_eq_norm_sq_to_K, starProjection_orthogonal_val,
    ← dist_eq_norm, dist_starProjection_eq_infDist]
  norm_cast

/-- Appending one vector `v` to a finite family `u` multiplies its Gram determinant by the squared
norm of the orthogonal projection of `v` onto `(span 𝕜 (Set.range u))ᗮ`. -/
theorem det_gram_finSnoc {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {k : ℕ} (u : Fin k → E) (v : E)
    [(span 𝕜 (Set.range u)).HasOrthogonalProjection] :
    (gram 𝕜 (Fin.snoc u v)).det =
      (gram 𝕜 u).det * ((‖(span 𝕜 (Set.range u))ᗮ.starProjection v‖ ^ 2 : ℝ) : 𝕜) := by
  have hcomp : Fin.snoc u v ∘ finSumFinEquiv = Sum.elim u fun _ : Fin 1 ↦ v := by
    rw [← Fin.append_right_eq_snoc u (fun _ : Fin 1 ↦ v)]
    exact Fin.append_comp_sumElim
  have hsub : (gram 𝕜 (Fin.snoc u v)).submatrix finSumFinEquiv finSumFinEquiv =
      gram 𝕜 (Sum.elim u fun _ : Fin 1 ↦ v) := by
    ext x y
    simpa [Matrix.submatrix_apply, Matrix.gram_apply] using
      congrArg₂ (inner 𝕜) (congrFun hcomp x) (congrFun hcomp y)
  rw [← Matrix.det_submatrix_equiv_self finSumFinEquiv, hsub,
    det_gram_sumElim_eq_mul_det_gram_starProjection u (fun _ : Fin 1 ↦ v) rfl,
    Matrix.det_fin_one, Matrix.gram_apply, inner_self_eq_norm_sq_to_K]
  norm_cast

end Matrix
