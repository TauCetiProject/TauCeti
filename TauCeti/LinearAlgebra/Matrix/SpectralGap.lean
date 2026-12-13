/-
Copyright (c) 2026 Eduardo Nava-Hernandez. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernández, The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import TauCeti.Analysis.Matrix.SpectralMeasure.Vector

/-!
# The bilinear spectral bound behind the expander mixing lemma

For a real Hermitian matrix `T` with eigenvalues `μ_j` and eigen-coordinates
`c_j(x) = hT.eigenvectorBasis.repr (WithLp.toLp 2 x) j`, the quadratic form of a
power splits as `x ⬝ Tᵏ x = ∑_j μ_jᵏ c_j(x)²`, and polarization gives the
bilinear form `x ⬝ T y = ∑_j μ_j c_j(x) c_j(y)`. If every eigenvalue except
possibly `μ_{i₀}` satisfies `|μ_j| ≤ β`, then for `x, y` orthogonal to the
`i₀`-th basis vector, `|x ⬝ T y| ≤ β ‖x‖ ‖y‖` by Cauchy–Schwarz over the
remaining eigenbasis. This is the bilinear step in the proof of the expander
mixing lemma (SpectralGraphBounds §4.1), where `T` is the adjacency matrix of a
regular graph, `i₀` indexes the constant eigenvector, and `β` bounds the
nontrivial eigenvalues.

The eigen-coordinate expansion is Mathlib's spectral theorem for Hermitian
matrices (`Matrix.IsHermitian.eigenvectorBasis`), via TauCeti's vector spectral
measure (`integral_vectorSpectralMeasure`). The quadratic case `x = y`, `k = 1`
is also on main in inner-product form
(`LinearMap.IsSymmetric.re_inner_apply_self_eq_sum_eigenvalues_mul_sq`); the
power form below is proved from the spectral measure and is what polarization
consumes.

## Main results

- `Matrix.IsHermitian.dotProduct_pow_mulVec_eq` : `x ⬝ Tᵏ x = ∑_j μ_jᵏ c_j(x)²`.
- `Matrix.IsHermitian.dotProduct_mulVec_eq_sum` :
  `x ⬝ T y = ∑_j μ_j c_j(x) c_j(y)`.
- `Matrix.IsHermitian.sq_dotProduct_mulVec_le_of_orthogonal` and
  `Matrix.IsHermitian.abs_dotProduct_mulVec_le_of_orthogonal` :
  `|x ⬝ T y| ≤ β ‖x‖ ‖y‖` off the `i₀`-th eigendirection.
-/

public section

open Matrix Finset

namespace Matrix.IsHermitian

variable {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ}

/-- **Power expansion of a Hermitian quadratic form.** For a real Hermitian
matrix `T`, `x ⬝ Tᵏ x = ∑_j μ_jᵏ c_j²`, where `μ_j` are the eigenvalues and
`c_j` the eigen-coordinates of `x`. -/
theorem dotProduct_pow_mulVec_eq (hT : T.IsHermitian) (m : ℕ) (x : Fin n → ℝ) :
    x ⬝ᵥ ((T ^ m) *ᵥ x) =
      ∑ j, hT.eigenvalues j ^ m * ‖hT.eigenvectorBasis.repr (WithLp.toLp 2 x) j‖ ^ 2 := by
  have h := hT.integral_pow_vectorSpectralMeasure x m
  rw [hT.integral_vectorSpectralMeasure] at h
  simpa [mul_comm] using h.symm

/-- Entry symmetry of a real Hermitian matrix. -/
private theorem entry_comm (hT : T.IsHermitian) (i j : Fin n) : T i j = T j i := by
  have h := congrFun (congrFun hT j) i
  simpa [Matrix.conjTranspose] using h

/-- Symmetry of the bilinear form of a real Hermitian matrix. -/
private theorem dotProduct_mulVec_comm (hT : T.IsHermitian) (x y : Fin n → ℝ) :
    x ⬝ᵥ (T *ᵥ y) = y ⬝ᵥ (T *ᵥ x) := by
  simp only [Matrix.dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [hT.entry_comm j i]; ring

/-- **Bilinear expansion of a Hermitian form.** For a real Hermitian matrix `T`,
`x ⬝ T y = ∑_j μ_j c_j(x) c_j(y)`, by polarization of
`dotProduct_pow_mulVec_eq` at `k = 1`. -/
theorem dotProduct_mulVec_eq_sum (hT : T.IsHermitian) (x y : Fin n → ℝ) :
    x ⬝ᵥ (T *ᵥ y) =
      ∑ j, hT.eigenvalues j *
        (hT.eigenvectorBasis.repr (WithLp.toLp 2 x) j *
          hT.eigenvectorBasis.repr (WithLp.toLp 2 y) j) := by
  have hxy := hT.dotProduct_pow_mulVec_eq 1 (x + y)
  have hx := hT.dotProduct_pow_mulVec_eq 1 x
  have hy := hT.dotProduct_pow_mulVec_eq 1 y
  simp only [pow_one] at hxy hx hy
  have hexp : (x + y) ⬝ᵥ (T *ᵥ (x + y)) =
      x ⬝ᵥ (T *ᵥ x) + 2 * (x ⬝ᵥ (T *ᵥ y)) + y ⬝ᵥ (T *ᵥ y) := by
    rw [Matrix.mulVec_add, Matrix.add_dotProduct,
      Matrix.dotProduct_add, Matrix.dotProduct_add, hT.dotProduct_mulVec_comm y x]
    ring
  have hrepr : ∀ j, hT.eigenvectorBasis.repr (WithLp.toLp 2 (x + y)) j =
      hT.eigenvectorBasis.repr (WithLp.toLp 2 x) j +
        hT.eigenvectorBasis.repr (WithLp.toLp 2 y) j := by
    intro j
    rw [WithLp.toLp_add, map_add]
    rfl
  rw [hexp, hx, hy] at hxy
  have hsum : (∑ j, hT.eigenvalues j * ‖hT.eigenvectorBasis.repr (WithLp.toLp 2 (x + y)) j‖ ^ 2) =
      (∑ j, hT.eigenvalues j * ‖hT.eigenvectorBasis.repr (WithLp.toLp 2 x) j‖ ^ 2) +
        2 * (∑ j, hT.eigenvalues j *
          (hT.eigenvectorBasis.repr (WithLp.toLp 2 x) j *
            hT.eigenvectorBasis.repr (WithLp.toLp 2 y) j)) +
        (∑ j, hT.eigenvalues j * ‖hT.eigenvectorBasis.repr (WithLp.toLp 2 y) j‖ ^ 2) := by
    rw [Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [hrepr j, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
        sq_abs, sq_abs, sq_abs]
      ring
  rw [hsum] at hxy
  linarith

/-- The squared norm is the sum of squared eigen-coordinates. -/
private theorem sq_norm_eq_sum (hT : T.IsHermitian) (x : Fin n → ℝ) :
    ‖WithLp.toLp 2 x‖ ^ 2 =
      ∑ j, ‖hT.eigenvectorBasis.repr (WithLp.toLp 2 x) j‖ ^ 2 := by
  have h0 := hT.dotProduct_pow_mulVec_eq 0 x
  simp only [pow_zero, one_mul, Matrix.one_mulVec] at h0
  rw [← h0, EuclideanSpace.norm_eq,
    Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
  simp only [Matrix.dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simp [pow_two, Real.norm_eq_abs]

/-- **Squared bilinear spectral bound.** If `|μ_j| ≤ β` for every `j ≠ i₀` and
`x, y` are orthogonal to the `i₀`-th basis vector, then
`(x ⬝ T y)² ≤ β² ‖x‖² ‖y‖²`. -/
theorem sq_dotProduct_mulVec_le_of_orthogonal (hT : T.IsHermitian) (i0 : Fin n)
    {β : ℝ} (hβ : ∀ j, j ≠ i0 → |hT.eigenvalues j| ≤ β)
    {x y : Fin n → ℝ}
    (hx : hT.eigenvectorBasis.repr (WithLp.toLp 2 x) i0 = 0)
    (hy : hT.eigenvectorBasis.repr (WithLp.toLp 2 y) i0 = 0) :
    (x ⬝ᵥ (T *ᵥ y)) ^ 2 ≤ β ^ 2 * ‖WithLp.toLp 2 x‖ ^ 2 * ‖WithLp.toLp 2 y‖ ^ 2 := by
  rw [hT.dotProduct_mulVec_eq_sum x y]
  have hterm : ∀ j ∈ Finset.univ.erase i0,
      |hT.eigenvalues j * (hT.eigenvectorBasis.repr (WithLp.toLp 2 x) j *
        hT.eigenvectorBasis.repr (WithLp.toLp 2 y) j)| ≤
        β * (|hT.eigenvectorBasis.repr (WithLp.toLp 2 x) j| *
          |hT.eigenvectorBasis.repr (WithLp.toLp 2 y) j|) := by
    intro j hj
    have hj' : j ≠ i0 := Finset.ne_of_mem_erase hj
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right (hβ j hj')
      (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have hsum0 : (∑ j, hT.eigenvalues j *
        (hT.eigenvectorBasis.repr (WithLp.toLp 2 x) j *
          hT.eigenvectorBasis.repr (WithLp.toLp 2 y) j)) =
      ∑ j ∈ Finset.univ.erase i0, hT.eigenvalues j *
        (hT.eigenvectorBasis.repr (WithLp.toLp 2 x) j *
          hT.eigenvectorBasis.repr (WithLp.toLp 2 y) j) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0), hx, hy]
    simp
  have habs : |∑ j, hT.eigenvalues j *
        (hT.eigenvectorBasis.repr (WithLp.toLp 2 x) j *
          hT.eigenvectorBasis.repr (WithLp.toLp 2 y) j)| ≤
      β * ∑ j ∈ Finset.univ.erase i0,
        (|hT.eigenvectorBasis.repr (WithLp.toLp 2 x) j| *
          |hT.eigenvectorBasis.repr (WithLp.toLp 2 y) j|) := by
    rw [hsum0, Finset.mul_sum]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    exact Finset.sum_le_sum hterm
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.erase i0)
    (fun j ↦ |hT.eigenvectorBasis.repr (WithLp.toLp 2 x) j|)
    (fun j ↦ |hT.eigenvectorBasis.repr (WithLp.toLp 2 y) j|)
  have hnormx : (∑ j ∈ Finset.univ.erase i0,
        |hT.eigenvectorBasis.repr (WithLp.toLp 2 x) j| ^ 2) = ‖WithLp.toLp 2 x‖ ^ 2 := by
    rw [hT.sq_norm_eq_sum x, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0), hx]
    simp [Real.norm_eq_abs, sq_abs]
  have hnormy : (∑ j ∈ Finset.univ.erase i0,
        |hT.eigenvectorBasis.repr (WithLp.toLp 2 y) j| ^ 2) = ‖WithLp.toLp 2 y‖ ^ 2 := by
    rw [hT.sq_norm_eq_sum y, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0), hy]
    simp [Real.norm_eq_abs, sq_abs]
  rw [hnormx, hnormy] at hcs
  have h1 : (∑ j, hT.eigenvalues j *
        (hT.eigenvectorBasis.repr (WithLp.toLp 2 x) j *
          hT.eigenvectorBasis.repr (WithLp.toLp 2 y) j)) ^ 2 ≤
      (β * ∑ j ∈ Finset.univ.erase i0,
        (|hT.eigenvectorBasis.repr (WithLp.toLp 2 x) j| *
          |hT.eigenvectorBasis.repr (WithLp.toLp 2 y) j|)) ^ 2 :=
    sq_le_sq' (abs_le.mp habs).1 (abs_le.mp habs).2
  refine le_trans h1 ?_
  rw [mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left hcs (sq_nonneg β)

/-- **Bilinear spectral bound (expander mixing step).** If `|μ_j| ≤ β` for
every `j ≠ i₀`, `0 ≤ β`, and `x, y` are orthogonal to the `i₀`-th basis vector,
then `|x ⬝ T y| ≤ β ‖x‖ ‖y‖`. -/
theorem abs_dotProduct_mulVec_le_of_orthogonal (hT : T.IsHermitian) (i0 : Fin n)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ : ∀ j, j ≠ i0 → |hT.eigenvalues j| ≤ β)
    {x y : Fin n → ℝ}
    (hx : hT.eigenvectorBasis.repr (WithLp.toLp 2 x) i0 = 0)
    (hy : hT.eigenvectorBasis.repr (WithLp.toLp 2 y) i0 = 0) :
    |x ⬝ᵥ (T *ᵥ y)| ≤ β * ‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 y‖ := by
  have h := hT.sq_dotProduct_mulVec_le_of_orthogonal i0 hβ hx hy
  have h2 : |x ⬝ᵥ (T *ᵥ y)| =
      Real.sqrt ((x ⬝ᵥ (T *ᵥ y)) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
  have h3 : β * ‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 y‖ =
      Real.sqrt (β ^ 2 * ‖WithLp.toLp 2 x‖ ^ 2 * ‖WithLp.toLp 2 y‖ ^ 2) := by
    rw [Real.sqrt_mul (mul_nonneg (sq_nonneg β) (sq_nonneg _)), Real.sqrt_mul (sq_nonneg β),
      Real.sqrt_sq hβ0, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _), mul_assoc]
  rw [h2, h3]
  exact Real.sqrt_le_sqrt h

end Matrix.IsHermitian
