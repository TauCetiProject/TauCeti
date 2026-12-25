/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.Shape.Procrustes
import TauCeti.Analysis.Matrix.SingularValues

/-!
# Checks of the pre-shapes and the Procrustes cosine

* Two points at `±1/√2` on an axis of the plane form a pre-shape. One point at distance `1` from
  another one at the origin is not centred, and points that all lie at the origin have size `0`.
* On the line, where the only rotation is the identity, the Procrustes cosine of a pre-shape and its
  reflection is `-1`. So `TauCeti.procrustesCos_nonneg` excludes dimension one.
* For the triangle with vertices `(0, 0)`, `(1, 0)`, `(0, 1)` and its mirror image, the Procrustes
  cosine is `1 / 2`, although the largest trace over all orthogonal matrices is `1`: the reflection
  superimposes the two. The singular values are `3 / 4` and `1 / 4`, so the change of sign of the
  smallest one in `TauCeti.procrustesCos_eq` is needed.
-/

public section

open Matrix

namespace TauCeti

/-! ### Pre-shapes -/

example : IsPreshape ((√2)⁻¹ • !![(1 : ℝ), 0; -1, 0]) where
  sum_apply_eq_zero j := by fin_cases j <;> simp
  sum_sum_sq_eq_one := by
    simp [Fin.sum_univ_two]
    norm_num

example : ¬ IsPreshape !![(1 : ℝ), 0; 0, 0] := fun h ↦ by
  simpa using h.sum_apply_eq_zero 0

example {k m : Type*} [Fintype k] [Fintype m] : ¬ IsPreshape (0 : Matrix k m ℝ) := fun h ↦ by
  simpa using h.sum_sum_sq_eq_one

/-! ### The line -/

/-- On the line, a pre-shape and its reflection in the origin have Procrustes cosine `-1`. -/
theorem procrustesCos_neg_of_unique {k m : Type*} [Fintype k] [Fintype m] [DecidableEq m]
    [Unique m] {Z : Matrix k m ℝ} (hZ : IsPreshape Z) : procrustesCos Z (-Z) = -1 := by
  have hR (R : specialOrthogonalGroup m ℝ) : (R : Matrix m m ℝ) = 1 := by
    ext i j
    have h := (mem_specialOrthogonalGroup_iff.1 R.property).2
    rw [det_unique] at h
    rw [Subsingleton.elim i default, Subsingleton.elim j default, h, one_apply_eq]
  have h : (Zᵀ * Z).trace = 1 := by
    have h₁ := (isGreatest_procrustesCos Z Z).1
    simpa [hR, hZ.procrustesCos_self, eq_comm] using h₁
  simp [procrustesCos_def, hR, h]

/-! ### A triangle and its mirror image -/

/-- The pre-shape of the triangle with vertices `(0, 0)`, `(1, 0)`, `(0, 1)`: the centroid
`(1/3, 1/3)` is subtracted and the size is divided by `2 / √3`. -/
noncomputable def triangle : Matrix (Fin 3) (Fin 2) ℝ :=
  (√3 / 2) • !![-1 / 3, -1 / 3; 2 / 3, -1 / 3; -1 / 3, 2 / 3]

/-- The mirror image of `TauCeti.triangle` under `y ↦ -y`. -/
noncomputable def mirrorTriangle : Matrix (Fin 3) (Fin 2) ℝ :=
  triangle * !![(1 : ℝ), 0; 0, -1]

/-- The triangle is a pre-shape. -/
theorem isPreshape_triangle : IsPreshape triangle where
  sum_apply_eq_zero j := by
    fin_cases j <;> simp [triangle, Fin.sum_univ_three] <;> ring
  sum_sum_sq_eq_one := by
    simp [triangle, Fin.sum_univ_three, mul_pow, div_pow]
    norm_num

/-- The mirror image of the triangle is a pre-shape. -/
theorem isPreshape_mirrorTriangle : IsPreshape mirrorTriangle :=
  isPreshape_triangle.mul_of_mem_orthogonalGroup <| by
    rw [mem_orthogonalGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- The matrix `Z₂ᵀ Z₁` for the triangle `Z₁` and its mirror image `Z₂`. -/
theorem mirrorTriangle_transpose_mul_triangle :
    mirrorTriangleᵀ * triangle = !![1 / 2, -1 / 4; 1 / 4, -1 / 2] := by
  have h : √3 / 2 * (√3 / 2) = 3 / 4 := by
    rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]
    norm_num
  simp only [mirrorTriangle, triangle, Matrix.smul_mul, transpose_smul, Matrix.mul_smul, smul_smul,
    h]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

/-- The reflection superimposes the triangle on its mirror image: over all orthogonal matrices the
largest trace is `1`. -/
example : IsGreatest
    (Set.range fun R : orthogonalGroup (Fin 2) ℝ ↦
      (mirrorTriangleᵀ * triangle * (R : Matrix (Fin 2) (Fin 2) ℝ)).trace) 1 := by
  refine ⟨⟨⟨!![1, 0; 0, -1], ?_⟩, ?_⟩, ?_⟩
  · rw [mem_orthogonalGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  · rw [mirrorTriangle_transpose_mul_triangle]
    simp [trace_fin_two]
    norm_num
  · rintro _ ⟨⟨R, hR⟩, rfl⟩
    have h := sum_sum_sq_sub_mul triangle mirrorTriangle hR
    have h₀ : 0 ≤ ∑ i, ∑ j, (mirrorTriangle - triangle * R) i j ^ 2 := by positivity
    rw [isPreshape_triangle.sum_sum_sq_eq_one, isPreshape_mirrorTriangle.sum_sum_sq_eq_one] at h
    simp only
    linarith

/-- **Reflections are not divided out.** The Procrustes cosine of the triangle and its mirror image
is `1 / 2`. -/
theorem procrustesCos_triangle_mirrorTriangle : procrustesCos triangle mirrorTriangle = 1 / 2 := by
  refine (isGreatest_procrustesCos _ _).unique ⟨⟨⟨!![0, 1; -1, 0], ?_⟩, ?_⟩, ?_⟩
  · simp [of_mem_specialOrthogonalGroup_fin_two_iff]
  · rw [mirrorTriangle_transpose_mul_triangle]
    simp [trace_fin_two]
    norm_num
  · rintro _ ⟨⟨R, hR⟩, rfl⟩
    rw [eta_fin_two R, of_mem_specialOrthogonalGroup_fin_two_iff] at hR
    obtain ⟨h₁, h₂, h₃⟩ := hR
    rw [mirrorTriangle_transpose_mul_triangle]
    simp only [trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, of_apply, cons_val',
      cons_val_zero, cons_val_one, cons_val_fin_one]
    nlinarith [sq_nonneg (R 0 1 - 1), sq_nonneg (R 0 0)]

/-- The singular values of `Z₂ᵀ Z₁` for the triangle and its mirror image are `3 / 4` and `1 / 4`,
and the determinant is negative. -/
example : (mirrorTriangleᵀ * triangle).det < 0 ∧
    (mirrorTriangleᵀ * triangle).toEuclideanLin.singularValues 0 = 3 / 4 ∧
    (mirrorTriangleᵀ * triangle).toEuclideanLin.singularValues 1 = 1 / 4 := by
  have hdet : (mirrorTriangleᵀ * triangle).det = -(3 / 16) := by
    rw [mirrorTriangle_transpose_mul_triangle, det_fin_two_of]
    norm_num
  have h := procrustesCos_eq_kyFanSum_sub triangle mirrorTriangle
  have h' := norm_det_eq_prod_singularValues (mirrorTriangleᵀ * triangle)
  have h₁ := (mirrorTriangleᵀ * triangle).toEuclideanLin.singularValues_nonneg 1
  rw [procrustesCos_triangle_mirrorTriangle, ite_eq_left (by rw [hdet]; norm_num),
    LinearMap.kyFanSum_def, LinearMap.minimalStretch_def, finrank_euclideanSpace] at h
  rw [hdet, Fin.prod_univ_eq_prod_range] at h'
  rw [hdet]
  generalize (mirrorTriangleᵀ * triangle).toEuclideanLin.singularValues = σ at *
  norm_num [Finset.sum_range_succ, Finset.prod_range_succ] at h h'
  generalize σ 0 = a at *
  generalize σ 1 = b at *
  have hb : (b - 1 / 4) * (b + 3 / 4) = 0 := by nlinarith
  have hb' : b = 1 / 4 := by
    rcases mul_eq_zero.1 hb with h | h <;> linarith
  exact ⟨by norm_num, by linarith, hb'⟩

end TauCeti
