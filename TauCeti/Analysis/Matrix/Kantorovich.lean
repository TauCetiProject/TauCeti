/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.DotProduct
import TauCeti.Analysis.Matrix.Resolvent.Basic
import TauCeti.Analysis.MeanInequalities.Kantorovich

/-!
# The matrix Kantorovich inequality

Let `A` be a Hermitian matrix over an `RCLike` field whose spectrum lies in `[a, b]` with
`0 < a`, so that `A` is positive definite. Then for every vector `x`,
`(xᴴ A x) (xᴴ A⁻¹ x) ≤ (a + b) ^ 2 / (4 a b) (xᴴ x) ^ 2`, where the three quadratic forms are
real and are taken as real parts.

## Main results

* `Matrix.IsHermitian.re_star_dotProduct_mulVec_mul_re_star_dotProduct_inv_mulVec_le`: the matrix
  Kantorovich inequality over an `RCLike` field.
* `Matrix.IsHermitian.dotProduct_mulVec_mul_dotProduct_inv_mulVec_le`: its form for real
  symmetric (that is, real Hermitian) matrices,
  `(xᵀ A x) (xᵀ A⁻¹ x) ≤ (a + b) ^ 2 / (4 a b) (xᵀ x) ^ 2`.

## Proof

Write `A = U D Uᴴ` with `U = hA.eigenvectorUnitary` unitary and `D` the diagonal matrix of the
eigenvalues `μ i ∈ [a, b]` (Mathlib's `Matrix.IsHermitian.spectral_theorem`). Then
`A⁻¹ = U D⁻¹ Uᴴ`, and with `y = Uᴴ x` the three forms are `∑ μ i ‖y i‖ ^ 2`,
`∑ ‖y i‖ ^ 2 / μ i` and `∑ ‖y i‖ ^ 2`. The inequality is the finite weighted Kantorovich
inequality `TauCeti.sum_mul_mul_sum_div_le_mul_sq` for the weights `‖y i‖ ^ 2` at the eigenvalues.

## References

* M. L. Stein, *Interpolation of Spatial Data: Some Theory for Kriging*, Springer, 1999, proof of
  Theorem 1 of §3.2, p. 61, where the inequality is quoted from C. R. Rao.
-/

public section

open Set

namespace Matrix.IsHermitian

variable {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι 𝕜}

/-- **The matrix Kantorovich inequality.** If `A` is a Hermitian matrix whose spectrum lies in
`[a, b]` with `0 < a`, then for every vector `x`,
`re (xᴴ A x) * re (xᴴ A⁻¹ x) ≤ (a + b) ^ 2 / (4 * a * b) * re (xᴴ x) ^ 2`.
Stein, proof of Theorem 1 of §3.2, p. 61, citing Rao. -/
theorem re_star_dotProduct_mulVec_mul_re_star_dotProduct_inv_mulVec_le (hA : A.IsHermitian)
    {a b : ℝ} (ha : 0 < a) (hspec : spectrum ℝ A ⊆ Icc a b) (x : ι → 𝕜) :
    RCLike.re (star x ⬝ᵥ A *ᵥ x) * RCLike.re (star x ⬝ᵥ A⁻¹ *ᵥ x) ≤
      (a + b) ^ 2 / (4 * a * b) * RCLike.re (star x ⬝ᵥ x) ^ 2 := by
  set U : Matrix ι ι 𝕜 := (hA.eigenvectorUnitary : Matrix ι ι 𝕜)
  set μ := hA.eigenvalues
  have hμ (i : ι) : μ i ∈ Icc a b := hspec (hA.eigenvalues_mem_spectrum_real i)
  have hμ0 (i : ι) : μ i ≠ 0 := (ha.trans_le (hμ i).1).ne'
  -- The form of `U * diagonal d * Uᴴ` is `∑ ‖y i‖ ^ 2 * d i` in the coordinates `y = Uᴴ x`.
  have hform (d : ι → ℝ) (M : Matrix ι ι 𝕜) (hM : M = U * diagonal (RCLike.ofReal ∘ d) * Uᴴ) :
      RCLike.re (star x ⬝ᵥ M *ᵥ x) = ∑ i, ‖(Uᴴ *ᵥ x) i‖ ^ 2 * d i := by
    rw [hM, star_dotProduct_mul_diagonal_mul_conjTranspose_mulVec, map_sum]
    simp only [Function.comp_apply, ← RCLike.ofReal_mul, RCLike.ofReal_re, mul_comm (d _)]
  -- `A`, `A⁻¹` and `1` are `U D Uᴴ`, `U D⁻¹ Uᴴ` and `U 1 Uᴴ`.
  have hA' : A = U * diagonal (RCLike.ofReal ∘ μ) * Uᴴ := by
    simpa [star_eq_conjTranspose] using hA.spectral_theorem
  have hinv : A⁻¹ = U * diagonal (RCLike.ofReal ∘ μ⁻¹) * Uᴴ := by
    have h0 : (0 : 𝕜) ∉ spectrum 𝕜 A := by
      rw [hA.spectrum_eq_image_range]
      rintro ⟨_, ⟨i, rfl⟩, h⟩
      exact hμ0 i (RCLike.ofReal_eq_zero.1 h)
    simpa [Function.comp_def, star_eq_conjTranspose] using
      hA.inv_sub_smul_one_eq_conjStarAlgAut_diagonal h0
  have hone : (1 : Matrix ι ι 𝕜) = U * diagonal (RCLike.ofReal ∘ fun _ ↦ 1) * Uᴴ := by
    simpa [Function.comp_def, star_eq_conjTranspose] using
      (Unitary.mul_star_self_of_mem hA.eigenvectorUnitary.property).symm
  have h3 := hform _ 1 hone
  rw [one_mulVec] at h3
  rw [hform μ A hA', hform μ⁻¹ _ hinv, h3]
  simp only [Pi.inv_apply, ← div_eq_mul_inv, mul_one]
  -- This is the finite Kantorovich inequality for the weights `‖y i‖ ^ 2` at the eigenvalues.
  convert TauCeti.sum_mul_mul_sum_div_le_mul_sq (s := Finset.univ)
    (w := fun i ↦ ‖(Uᴴ *ᵥ x) i‖ ^ 2) (x := μ) (fun i _ ↦ by positivity) ha (fun i _ ↦ hμ i)
    using 1
  ring

/-- **The matrix Kantorovich inequality** for a real symmetric (that is, real Hermitian) matrix
`A` whose spectrum lies in `[a, b]` with `0 < a`:
`(xᵀ A x) * (xᵀ A⁻¹ x) ≤ (a + b) ^ 2 / (4 * a * b) * (xᵀ x) ^ 2`. -/
theorem dotProduct_mulVec_mul_dotProduct_inv_mulVec_le {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    {a b : ℝ} (ha : 0 < a) (hspec : spectrum ℝ A ⊆ Icc a b) (x : ι → ℝ) :
    (x ⬝ᵥ A *ᵥ x) * (x ⬝ᵥ A⁻¹ *ᵥ x) ≤ (a + b) ^ 2 / (4 * a * b) * (x ⬝ᵥ x) ^ 2 := by
  simpa using hA.re_star_dotProduct_mulVec_mul_re_star_dotProduct_inv_mulVec_le ha hspec x

end Matrix.IsHermitian
