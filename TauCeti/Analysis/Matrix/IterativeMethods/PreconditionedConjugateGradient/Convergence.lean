/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IterativeMethods.PreconditionedConjugateGradient
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Matrix.IterativeMethods.Chebyshev
import TauCeti.Analysis.Matrix.PosDef.Pencil
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Convergence of preconditioned conjugate gradients

Let `M` be positive definite and let `γ M ≤ A ≤ Γ M` in the Loewner order with `0 < γ`. Then the
preconditioned conjugate gradient iterates for `A x = b` converge at the rate of the conjugate
gradient method for a matrix of condition number `κ = Γ / γ`: the energy norm of the error after
`k` steps is at most `2 ((√κ - 1)/(√κ + 1))^k` times the initial one
(`Matrix.IsPCGIterate.energyNorm_sub_le`). The constants `γ` and `Γ` are lower and upper bounds of
the spectrum of the preconditioned matrix `M⁻¹ A` (`Matrix.IsHermitian.posSemidef_sub_smul_iff`),
so `κ` bounds the spectral condition number of `M⁻¹ A`.

With `C = √M`, so that `M = C Cᴴ`, the preconditioned iterates are the conjugate gradient iterates
of the Hermitian matrix `C⁻¹ A C⁻¹` after the change of variables `u = C x`
(`Matrix.isPCGIterate_iff_isCGIterate`). That matrix has the characteristic polynomial of `M⁻¹ A`,
so its eigenvalues lie in `[γ, Γ]`, and the bound is `Matrix.IsCGIterate.energyNorm_sub_le` for
it. That `A` is Hermitian follows from `γ M ≤ A`, and `γ ≤ Γ` is not needed: when it fails, the
hypotheses force the index type to be empty.

## Main results

* `Matrix.IsPCGIterate.energyNorm_sub_le`: if `M` is positive definite and `γ M ≤ A ≤ Γ M` with
  `0 < γ`, every `k`-th preconditioned conjugate gradient iterate satisfies
  `‖x - A⁻¹ b‖_A ≤ 2 ((√κ - 1)/(√κ + 1))^k ‖x₀ - A⁻¹ b‖_A` with `κ = Γ / γ`.

## References

* W. Hackbusch, *Iterative Solution of Large Sparse Systems of Equations*, second edition,
  Applied Mathematical Sciences 95, Springer, 2016, Theorem 10.17 and (10.24), p. 242.
* Y. Saad, *Iterative Methods for Sparse Linear Systems*, 2nd ed., SIAM, 2003, §9.2.1,
  pp. 276–278.
-/

public section

open scoped ComplexOrder MatrixOrder

namespace Matrix

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜] {A M : Matrix ι ι 𝕜}

/-- **Convergence of preconditioned conjugate gradients.** If `M` is positive definite and
`γ M ≤ A ≤ Γ M` in the Loewner order with `0 < γ`, the energy norm of the error after `k` steps of
the preconditioned conjugate gradient method is at most `2 ((√κ - 1)/(√κ + 1))^k` times the initial
energy error, where `κ = Γ / γ`. -/
theorem IsPCGIterate.energyNorm_sub_le (hM : M.PosDef) {γ Γ : ℝ} (hγ : 0 < γ)
    (hlo : (A - γ • M).PosSemidef) (hhi : (Γ • M - A).PosSemidef) {b x₀ x : ι → 𝕜} {k : ℕ}
    (hx : IsPCGIterate A M b x₀ k x) :
    energyNorm A (x - A⁻¹ *ᵥ b) ≤
      2 * ((√(Γ / γ) - 1) / (√(Γ / γ) + 1)) ^ k * energyNorm A (x₀ - A⁻¹ *ᵥ b) := by
  -- Write `M = C Cᴴ` with `C = √M` and pass to conjugate gradients for `C⁻¹ A C⁻¹`.
  set C := CFC.sqrt M
  have hC : IsUnit C := hM.isStrictlyPositive.isUnit_cfcSqrt M
  have hCh : Cᴴ = C := (LE.le.posSemidef (CFC.sqrt_nonneg M)).isHermitian.eq
  have hMC : M = C * Cᴴ := by rw [hCh, CFC.sqrt_mul_sqrt_self M hM.posSemidef.nonneg]
  have hA : A.IsHermitian := by
    simpa only [sub_add_cancel] using
      hlo.isHermitian.add (hM.isHermitian.smul (IsSelfAdjoint.all γ))
  have hcg := (isPCGIterate_iff_isCGIterate hC hMC b x₀ k x).1 hx
  have hnorm (z : ι → 𝕜) := energyNorm_conjTranspose_mulVec_sub_inv_mulVec hC A b z
  rw [conjTranspose_nonsing_inv, hCh] at hcg hnorm
  have hB : (C⁻¹ * A * C⁻¹).IsHermitian := isHermitian_inv_sqrt_mul_mul_inv_sqrt M hA
  -- `C⁻¹ A C⁻¹` has the spectrum of `M⁻¹ A`, which the pencil bounds place in `[γ, Γ]`.
  have hspec (i : ι) : hB.eigenvalues i ∈ Set.Icc γ Γ := by
    have hmem : (hB.eigenvalues i : 𝕜) ∈ spectrum 𝕜 (M⁻¹ * A) := by
      rw [mem_spectrum_iff_isRoot_charpoly, ← hM.posSemidef.charpoly_inv_sqrt_mul_mul_inv_sqrt,
        ← mem_spectrum_iff_isRoot_charpoly, hB.spectrum_eq_image_range]
      exact ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨RCLike.ofReal_le_ofReal.1 ((hA.posSemidef_sub_smul_iff hM γ).1.1 hlo _ hmem),
      RCLike.ofReal_le_ofReal.1 ((hA.posSemidef_sub_smul_iff hM Γ).2.1 hhi _ hmem)⟩
  simpa only [hnorm] using hcg.energyNorm_sub_le hB hγ hspec

end Matrix
