/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Algebra.Star.Module
public import Mathlib.Algebra.CharP.Invertible

/-!
# Hermitian matrices over `RCLike` fields

A diagonal matrix with real entries is Hermitian after scalar inclusion into any `RCLike`
field. This supplies Hermiticity witnesses for real diagonal perturbations. The self-adjoint part
`(X + Xᴴ) / 2` of a matrix is Hermitian (`Matrix.isHermitian_selfAdjointPart`), and a skew-Hermitian
matrix `Xᴴ = -X` has purely imaginary diagonal entries
(`Matrix.re_apply_self_eq_zero_of_conjTranspose_eq_neg`). A Hermitian matrix over a singleton
index type, such as a `1 × 1` matrix, is the real scalar given by the real part of its unique entry
(`Matrix.IsHermitian.eq_algebraMap_re`). If a Hermitian matrix over an `RCLike` field is a scalar
multiple of another Hermitian matrix, the scalar can be taken real
(`Matrix.IsHermitian.exists_eq_real_smul_of_eq_smul`). Finally, if two matrices `G` (invertible)
and `A` are both preserved by `M ↦ S'ᴴ * M * S'` with `S' * S = 1`, then `G⁻¹ * A` commutes with
`S` (`Matrix.commute_inv_mul_of_conjTranspose_mul_mul_eq`).
-/

public section

namespace Matrix

/-- A real diagonal matrix is Hermitian over any `RCLike` field. -/
@[simp]
theorem isHermitian_diagonal_ofReal {n 𝕜 : Type*} [DecidableEq n] [RCLike 𝕜]
    (d : n → ℝ) : (diagonal fun i ↦ (d i : 𝕜)).IsHermitian := by
  simp [isHermitian_diagonal_iff, isSelfAdjoint_iff]

/-- The self-adjoint part `(X + Xᴴ) / 2` of a matrix is Hermitian. -/
theorem isHermitian_selfAdjointPart {n 𝕜 : Type*} [RCLike 𝕜] (X : Matrix n n 𝕜) :
    (selfAdjointPart ℝ X : Matrix n n 𝕜).IsHermitian :=
  (selfAdjoint.isSelfAdjoint (x := selfAdjointPart ℝ X)).isHermitian

/-- A skew-Hermitian matrix `Xᴴ = -X` over an `RCLike` field has purely imaginary diagonal
entries (`RCLike.re (X i i) = 0`). -/
theorem re_apply_self_eq_zero_of_conjTranspose_eq_neg {𝕜 ι : Type*} [RCLike 𝕜]
    {X : Matrix ι ι 𝕜} (hX : Xᴴ = -X) (i : ι) :
    RCLike.re (X i i) = 0 := by
  have h : star (X i i) = -X i i := by
    simpa [conjTranspose_apply] using congrFun (congrFun hX i) i
  have hre := congrArg RCLike.re h
  simp only [RCLike.star_def, RCLike.conj_re, map_neg] at hre
  exact self_eq_neg.mp hre

/-- A Hermitian matrix over a singleton index type, such as a `1 × 1` matrix, is the real scalar
given by the real part of its unique entry. -/
theorem IsHermitian.eq_algebraMap_re {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [Unique n]
    [RCLike 𝕜] {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    A = algebraMap ℝ (Matrix n n 𝕜) (RCLike.re (A default default)) := by
  ext i j
  rw [Subsingleton.elim i default, Subsingleton.elim j default]
  simpa [algebraMap_matrix_apply] using (RCLike.conj_eq_iff_re.1 (hA.apply default default)).symm

/-- If a Hermitian matrix `A` over an `RCLike` field `𝕜` is a scalar multiple of a Hermitian
matrix `G`, then `A` is a real scalar multiple of `G`. -/
theorem IsHermitian.exists_eq_real_smul_of_eq_smul {ι 𝕜 : Type*} [RCLike 𝕜]
    {A G : Matrix ι ι 𝕜} {c : 𝕜} (hA : A.IsHermitian) (hG : G.IsHermitian) (hc : A = c • G) :
    ∃ r : ℝ, A = (r : 𝕜) • G := by
  by_cases hG0 : G = 0
  · exact ⟨0, by simp [hc, hG0]⟩
  · have hstar : star c • G = c • G := by
      calc star c • G = (c • G)ᴴ := by rw [conjTranspose_smul, hG.eq]
        _ = Aᴴ := by rw [← hc]
        _ = A := hA.eq
        _ = c • G := hc
    obtain ⟨i, j, hij⟩ : ∃ i j, G i j ≠ 0 := by
      by_contra h
      push Not at h
      exact hG0 (Matrix.ext h)
    have hc_conj : star c = c :=
      mul_right_cancel₀ hij (by simpa using congrFun (congrFun hstar i) j)
    refine ⟨RCLike.re c, ?_⟩
    rw [hc, RCLike.conj_eq_iff_re.mp (by simpa [RCLike.star_def] using hc_conj)]

/-- If `G` is invertible and `S' * S = 1`, and both `G` and `A` are preserved under
`M ↦ S'ᴴ * M * S'`, then `G⁻¹ * A` commutes with `S`. -/
theorem commute_inv_mul_of_conjTranspose_mul_mul_eq {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [StarRing R] {G A S S' : Matrix ι ι R}
    (hG : IsUnit G.det) (hS : S' * S = 1) (hG_inv : S'ᴴ * G * S' = G) (hA_inv : S'ᴴ * A * S' = A) :
    (G⁻¹ * A) * S = S * (G⁻¹ * A) := by
  have hG_comm : S'ᴴ * G = G * S := by
    calc S'ᴴ * G = (S'ᴴ * G * S') * S := by rw [Matrix.mul_assoc, hS, Matrix.mul_one]
      _ = G * S := by rw [hG_inv]
  have hA_comm : S'ᴴ * A = A * S := by
    calc S'ᴴ * A = (S'ᴴ * A * S') * S := by rw [Matrix.mul_assoc, hS, Matrix.mul_one]
      _ = A * S := by rw [hA_inv]
  have hmul : G * (S * (G⁻¹ * A)) = G * ((G⁻¹ * A) * S) := by
    calc G * (S * (G⁻¹ * A)) = (S'ᴴ * G) * (G⁻¹ * A) := by rw [← Matrix.mul_assoc, hG_comm]
      _ = S'ᴴ * A := by simp only [Matrix.mul_assoc, ← Matrix.mul_assoc G,
            Matrix.mul_nonsing_inv G hG, Matrix.one_mul]
      _ = (G * G⁻¹) * A * S := by rw [hA_comm, Matrix.mul_nonsing_inv G hG, Matrix.one_mul]
      _ = G * ((G⁻¹ * A) * S) := by simp only [Matrix.mul_assoc]
  simpa only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul G hG, Matrix.one_mul] using
    (congrArg (G⁻¹ * ·) hmul).symm

end Matrix
