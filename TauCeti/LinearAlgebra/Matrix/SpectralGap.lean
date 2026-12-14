/-
Copyright (c) 2026 Eduardo Nava-Hernandez. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernández, The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Coordinates
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Sum

/-!
# The bilinear spectral bound behind the expander mixing lemma

For a real Hermitian matrix `T` with eigenvalues `μ_j` and eigen-coordinates
`c_j(x) = hT.eigenvectorBasis.repr (WithLp.toLp 2 x) j`, the bilinear form
splits as `x ⬝ T y = ∑_j μ_j c_j(x) c_j(y)`. If every eigenvalue except
possibly `μ_{i₀}` satisfies `|μ_j| ≤ β`, then for `x, y` orthogonal to the
`i₀`-th basis vector, `|x ⬝ T y| ≤ β ‖x‖ ‖y‖` by Cauchy–Schwarz over the
remaining eigenbasis. This is the bilinear step in the proof of the expander
mixing lemma (SpectralGraphBounds §4.1), where `T` is the adjacency matrix of a
regular graph, `i₀` indexes the constant eigenvector, and `β` bounds the
nontrivial eigenvalues.

The eigen-coordinate expansion is Mathlib's spectral theorem for Hermitian
matrices (`Matrix.IsHermitian.eigenvectorBasis`) read in coordinates: the
inner product in an orthonormal basis (`OrthonormalBasis.inner_eq_sum_repr`)
with the coordinates of `T y` scaled by the eigenvalues
(`OrthonormalBasis.repr_apply_of_eigenbasis` and
`Matrix.IsHermitian.toEuclideanLin_eigenvectorBasis`). The quadratic case
`x = y` is also on main in inner-product form
(`LinearMap.IsSymmetric.re_inner_apply_self_eq_sum_eigenvalues_mul_sq`).

## Main results

- `Matrix.IsHermitian.dotProduct_mulVec_eq_sum` :
  `x ⬝ T y = ∑_j μ_j c_j(x) c_j(y)`.
- `Matrix.IsHermitian.sq_dotProduct_mulVec_le_of_orthogonal` and
  `Matrix.IsHermitian.abs_dotProduct_mulVec_le_of_orthogonal` :
  `|x ⬝ T y| ≤ β ‖x‖ ‖y‖` off the `i₀`-th eigendirection.
-/

public section

open Matrix Finset
open scoped InnerProductSpace

namespace Matrix.IsHermitian

variable {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ}

/-- **Bilinear expansion of a Hermitian form.** For a real Hermitian matrix `T`,
`x ⬝ T y = ∑_j μ_j c_j(x) c_j(y)`, where `μ_j` are the eigenvalues and
`c_j` the eigen-coordinates. -/
theorem dotProduct_mulVec_eq_sum (hT : T.IsHermitian) (x y : Fin n → ℝ) :
    x ⬝ᵥ (T *ᵥ y) =
      ∑ j, hT.eigenvalues j *
        (hT.eigenvectorBasis.repr (WithLp.toLp 2 x) j *
          hT.eigenvectorBasis.repr (WithLp.toLp 2 y) j) := by
  have hb : ∀ i, T.toEuclideanLin (hT.eigenvectorBasis i) =
      hT.eigenvalues i • hT.eigenvectorBasis i := fun i ↦ by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using
      hT.toEuclideanLin_eigenvectorBasis i
  have hcoord : ∀ j, hT.eigenvectorBasis.repr
        (T.toEuclideanLin (WithLp.toLp 2 y)) j =
      hT.eigenvalues j * hT.eigenvectorBasis.repr (WithLp.toLp 2 y) j :=
    fun j ↦ hT.eigenvectorBasis.repr_apply_of_eigenbasis T.toEuclideanLin hb
      (WithLp.toLp 2 y) j
  calc x ⬝ᵥ (T *ᵥ y) =
        ⟪WithLp.toLp 2 x, T.toEuclideanLin (WithLp.toLp 2 y)⟫_ℝ := by
        simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp,
          EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]
    _ = ∑ j, hT.eigenvalues j *
          (hT.eigenvectorBasis.repr (WithLp.toLp 2 x) j *
            hT.eigenvectorBasis.repr (WithLp.toLp 2 y) j) := by
        rw [hT.eigenvectorBasis.inner_eq_sum_repr]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hcoord j]
        simp only [conj_trivial]
        ring

/-- Off the `i₀`-th eigendirection, the squared norm is the sum of the squared
eigen-coordinates over the remaining indices: Parseval
(`OrthonormalBasis.sum_sq_norm_inner_right`) with the `i₀` term removed. -/
private theorem sum_erase_sq_repr_eq (hT : T.IsHermitian) {i0 : Fin n}
    {x : Fin n → ℝ} (hx : hT.eigenvectorBasis.repr (WithLp.toLp 2 x) i0 = 0) :
    (∑ j ∈ Finset.univ.erase i0,
      |hT.eigenvectorBasis.repr (WithLp.toLp 2 x) j| ^ 2) = ‖WithLp.toLp 2 x‖ ^ 2 := by
  rw [← hT.eigenvectorBasis.sum_sq_norm_inner_right (WithLp.toLp 2 x),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
  simp only [← hT.eigenvectorBasis.repr_apply_apply, hx, norm_zero,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
    Real.norm_eq_abs]

/-- Termwise bound for the bilinear expansion off the `i₀`-th eigendirection:
`|∑_j μ_j c_j(x) c_j(y)| ≤ β ∑_{j ≠ i₀} |c_j(x)| |c_j(y)|`. -/
private theorem abs_sum_eigenvalues_mul_repr_le (hT : T.IsHermitian) (i0 : Fin n)
    {β : ℝ} (hβ : ∀ j, j ≠ i0 → |hT.eigenvalues j| ≤ β)
    {x y : Fin n → ℝ}
    (hx : hT.eigenvectorBasis.repr (WithLp.toLp 2 x) i0 = 0)
    (hy : hT.eigenvectorBasis.repr (WithLp.toLp 2 y) i0 = 0) :
    |∑ j, hT.eigenvalues j *
        (hT.eigenvectorBasis.repr (WithLp.toLp 2 x) j *
          hT.eigenvectorBasis.repr (WithLp.toLp 2 y) j)| ≤
      β * ∑ j ∈ Finset.univ.erase i0,
        (|hT.eigenvectorBasis.repr (WithLp.toLp 2 x) j| *
          |hT.eigenvectorBasis.repr (WithLp.toLp 2 y) j|) := by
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
  rw [hsum0, Finset.mul_sum]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  exact Finset.sum_le_sum hterm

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
  have habs := hT.abs_sum_eigenvalues_mul_repr_le i0 hβ hx hy
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.erase i0)
    (fun j ↦ |hT.eigenvectorBasis.repr (WithLp.toLp 2 x) j|)
    (fun j ↦ |hT.eigenvectorBasis.repr (WithLp.toLp 2 y) j|)
  rw [hT.sum_erase_sq_repr_eq hx, hT.sum_erase_sq_repr_eq hy] at hcs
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
  exact abs_le_of_sq_le_sq (by simpa only [mul_pow] using h) (by positivity)

end Matrix.IsHermitian
