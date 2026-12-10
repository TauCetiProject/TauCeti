/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.EnergyNorm
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.ShiftedResidual
import Mathlib.Algebra.Polynomial.Div
import TauCeti.Analysis.Matrix.SpectralMeasure.Moments

/-!
# Chebyshev iteration for a linear system

Given `A *ᵥ x = b`, a starting vector `x₀` and a spectral interval `[α, β]`,
Chebyshev iteration corrects `x₀` by applying a polynomial in `A` to the initial
residual `b - A *ᵥ x₀`. If `p` is the Chebyshev residual polynomial, the correction
polynomial is `(1 - p) / X`. The resulting error is `p(A) (x₀ - x)`.

For Hermitian `A` with spectrum in `[α, β]`, where `0 < α < β`, the error in
either the energy norm of `A` or the Euclidean norm shrinks by a factor at most
`1 / T_k((β + α) / (β - α))`. The estimates use the polynomial bounds in
`Matrix.IsHermitian.norm_aeval_mulVec_le` and
`Matrix.PosSemidef.sqrt_re_star_dotProduct_mulVec_aeval_mulVec_le`.

## References

* Yousef Saad, *Iterative Methods for Sparse Linear Systems*, second edition, SIAM, 2003,
  §12.3.2, pp. 397–399.
-/

public section

open Polynomial TauCeti
open scoped ComplexOrder

namespace Matrix

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]

/-- The Chebyshev iterate `x₀ + q(A) (b - A x₀)`, where `q` is the quotient of `1 - p` by `X`
and `p` is the Chebyshev residual polynomial of degree at most `k` for `[α, β]`. -/
noncomputable def chebyshevIterate (A : Matrix ι ι 𝕜) (b : ι → 𝕜) (α β : ℝ) (k : ℕ)
    (x₀ : ι → 𝕜) : ι → 𝕜 :=
  x₀ + aeval A ((1 - chebyshevResidual α β k) /ₘ X) *ᵥ (b - A *ᵥ x₀)

/-- The defining formula for `Matrix.chebyshevIterate`. -/
theorem chebyshevIterate_def (A : Matrix ι ι 𝕜) (b : ι → 𝕜) (α β : ℝ) (k : ℕ)
    (x₀ : ι → 𝕜) :
    A.chebyshevIterate b α β k x₀ =
      x₀ + aeval A ((1 - chebyshevResidual α β k) /ₘ X) *ᵥ (b - A *ᵥ x₀) :=
  (rfl)

/-- The zeroth Chebyshev iterate is the starting vector. -/
@[simp]
theorem chebyshevIterate_zero (A : Matrix ι ι 𝕜) (b : ι → 𝕜) (α β : ℝ) (x₀ : ι → 𝕜) :
    A.chebyshevIterate b α β 0 x₀ = x₀ := by
  simp [chebyshevIterate_def, chebyshevResidual_def]

/-- The error relative to a solution is the Chebyshev residual polynomial in `A` applied to
the initial error, provided the polynomial takes the value `1` at zero. -/
theorem chebyshevIterate_sub_of_mulVec_eq (A : Matrix ι ι 𝕜) {b x : ι → 𝕜}
    (hx : A *ᵥ x = b) {α β : ℝ} {k : ℕ} (hp : (chebyshevResidual α β k).eval 0 = 1)
    (x₀ : ι → 𝕜) :
    A.chebyshevIterate b α β k x₀ - x = aeval A (chebyshevResidual α β k) *ᵥ (x₀ - x) := by
  let p := chebyshevResidual α β k
  have hp0 : p.eval 0 = 1 := hp
  have hrem : (1 - p) %ₘ X = 0 := by
    rw [modByMonic_X, eval_sub, eval_one, hp0, sub_self, C_0]
  have hdiv : ((1 - p) /ₘ X) * X = 1 - p := by
    have h := modByMonic_add_div (1 - p) X
    rw [hrem, zero_add, mul_comm] at h
    exact h
  have hmat := congrArg (aeval A) hdiv
  simp only [map_mul, aeval_X, map_sub, map_one] at hmat
  rw [chebyshevIterate_def, ← hx, ← mulVec_sub, mulVec_mulVec, hmat, sub_mulVec, one_mulVec,
    ← neg_sub x₀ x, mulVec_neg]
  abel

/-- For Hermitian `A` with eigenvalues in `[α, β]` and `0 < α < β`, the error of the Chebyshev
iterate is at most `1 / T_k((β + α) / (β - α))` times the initial error, in both the energy
norm of `A` and the Euclidean norm. -/
theorem energyNorm_chebyshevIterate_sub_le {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) {α β : ℝ}
    (hα : 0 < α) (hαβ : α < β) (hspec : ∀ i, hA.eigenvalues i ∈ Set.Icc α β)
    (b x₀ : ι → 𝕜) (k : ℕ) :
    A.energyNorm (A.chebyshevIterate b α β k x₀ - A⁻¹ *ᵥ b) ≤
        ((Chebyshev.T ℝ k).eval ((β + α) / (β - α)))⁻¹ * A.energyNorm (x₀ - A⁻¹ *ᵥ b) ∧
      energyNorm (1 : Matrix ι ι 𝕜) (A.chebyshevIterate b α β k x₀ - A⁻¹ *ᵥ b) ≤
        ((Chebyshev.T ℝ k).eval ((β + α) / (β - α)))⁻¹ *
          energyNorm (1 : Matrix ι ι 𝕜) (x₀ - A⁻¹ *ᵥ b) := by
  have hpos : A.PosDef := hA.posDef_iff_eigenvalues_pos.mpr fun i ↦ hα.trans_le (hspec i).1
  have hx : A *ᵥ (A⁻¹ *ᵥ b) = b := by
    rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hpos.isUnit), one_mulVec]
  rw [A.chebyshevIterate_sub_of_mulVec_eq hx (eval_zero_chebyshevResidual hα.le hαβ k)]
  let e := x₀ - A⁻¹ *ᵥ b
  have hbound (t) (ht : t ∈ (hA.vectorSpectralMeasure e).support) :
      |(chebyshevResidual α β k).eval t| ≤ ((Chebyshev.T ℝ k).eval ((β + α) / (β - α)))⁻¹ := by
    obtain ⟨i, rfl, -⟩ :=
      (hA.mem_support_vectorSpectralMeasure_iff_exists_eigenvectorBasis_repr_ne_zero e).mp ht
    exact abs_eval_chebyshevResidual_le hα.le hαβ k (hspec i)
  refine ⟨?_, ?_⟩
  · simpa only [energyNorm_def] using
      hpos.posSemidef.sqrt_re_star_dotProduct_mulVec_aeval_mulVec_le e hbound
  · simpa only [energyNorm_one] using hA.norm_aeval_mulVec_le e hbound

end Matrix
