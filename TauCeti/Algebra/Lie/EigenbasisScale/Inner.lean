/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Derivation.Killing
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.Algebra.Lie.EigenbasisScale
import Mathlib.Analysis.SpecialFunctions.Exponential
import TauCeti.LinearAlgebra.Matrix.Diagonal.Basic

/-!
# The eigenbasis scaling `sqrtAbsLieEquiv` is inner

Let `b` be a basis of eigenvectors of a bracket-preserving endomorphism `N` of a complex Lie
algebra `L` with nonzero real eigenvalues `ν`. Since `log √|s t| = log √|s| + log √|t|` for
nonzero `s` and `t`, the scaling of each eigenvector of eigenvalue `ν` by `log √|ν|` is a derivation
of `L` (`Module.Basis.logSqrtAbsLieDerivation`, an instance of `Module.Basis.scaleLieDerivation`),
the logarithm of the automorphism `Module.Basis.sqrtAbsLieEquiv` scaling each eigenvector of
eigenvalue `ν` by `√|ν|`.

When the Killing form of `L` is nondegenerate every derivation is inner
(`LieDerivation.IsKilling.exists_eq_ad`), so `log √|·|` scaling is `ad X` for some `X ∈ L`, and
`sqrtAbsLieEquiv` is the inner automorphism `exp (ad X)`: in the basis `b`, its matrix is the
matrix exponential of the matrix of `ad X`
(`Module.Basis.exists_toMatrix_sqrtAbsLieEquiv_eq_exp_ad`). Both matrices are diagonal, with entries
`√|ν i|` and `log √|ν i|`.

## Main definitions

* `Module.Basis.logSqrtAbsLieDerivation`: the derivation scaling each eigenvector of eigenvalue
  `ν ≠ 0` by `log √|ν|`.

## Main results

* `Module.Basis.logSqrtAbsLieDerivation_apply_of_eigenvector`: `logSqrtAbsLieDerivation` acts on
  an eigenvector of eigenvalue `μ` by `log √|μ|`.
* `Module.Basis.exists_toMatrix_sqrtAbsLieEquiv_eq_exp_ad`: `sqrtAbsLieEquiv` is `exp (ad X)`.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Birkhäuser, 2002, Chapter VI, §2.
-/

public section

namespace Module.Basis

variable {ι L : Type*} [LieRing L] [LieAlgebra ℂ L] (b : Basis ι ℂ L) (ν : ι → ℝ)
  {N : L →ₗ[ℂ] L} (hb : ∀ i, N (b i) = (ν i : ℂ) • b i)
include hb

/-- The derivation scaling each eigenvector of eigenvalue `ν ≠ 0` of a bracket-preserving
endomorphism by `log √|ν|`, the logarithm of `Module.Basis.sqrtAbsLieEquiv`. -/
noncomputable def logSqrtAbsLieDerivation (hN : ∀ x y, N ⁅x, y⁆ = ⁅N x, N y⁆)
    (hν : ∀ i, ν i ≠ 0) : LieDerivation ℂ L L :=
  b.scaleLieDerivation ν (b.apply_eq_algebraMap_smul_of_apply_eq_ofReal_smul ν hb) hN hν
    (fun t ↦ Real.log √|t|)
    fun s t hs ht ↦ by
      rw [abs_mul, Real.sqrt_mul (abs_nonneg s), Real.log_mul
        (Real.sqrt_pos.2 (abs_pos.2 hs)).ne' (Real.sqrt_pos.2 (abs_pos.2 ht)).ne']

variable (hN : ∀ x y, N ⁅x, y⁆ = ⁅N x, N y⁆) (hν : ∀ i, ν i ≠ 0)

/-- `logSqrtAbsLieDerivation` is the scaling by `log √|·|`. -/
@[simp]
theorem logSqrtAbsLieDerivation_apply (x : L) :
    b.logSqrtAbsLieDerivation ν hb hN hν x = b.scale ν (fun t ↦ Real.log √|t|) x := by
  rw [logSqrtAbsLieDerivation, scaleLieDerivation_apply]

/-- `logSqrtAbsLieDerivation` scales an eigenvector of eigenvalue `μ` by `log √|μ|`. -/
theorem logSqrtAbsLieDerivation_apply_of_eigenvector {v : L} {μ : ℝ} (hv : N v = (μ : ℂ) • v) :
    b.logSqrtAbsLieDerivation ν hb hN hν v = ((Real.log √|μ| : ℝ) : ℂ) • v := by
  rw [logSqrtAbsLieDerivation_apply,
    b.scale_apply_of_eigenvector ν (b.apply_eq_algebraMap_smul_of_apply_eq_ofReal_smul ν hb) _
    (by rwa [Complex.coe_algebraMap]), Complex.coe_algebraMap]

/-- `logSqrtAbsLieDerivation` scales `b i` by `log √|ν i|`. -/
theorem logSqrtAbsLieDerivation_apply_basis (i : ι) :
    b.logSqrtAbsLieDerivation ν hb hN hν (b i) = ((Real.log √|ν i| : ℝ) : ℂ) • b i :=
  b.logSqrtAbsLieDerivation_apply_of_eigenvector ν hb hN hν (hb i)

/-- **`sqrtAbsLieEquiv` is inner.** For a Lie algebra with nondegenerate Killing form, the
automorphism `b.sqrtAbsLieEquiv ν`, scaling each eigenvector of eigenvalue `ν i` by `√|ν i|`, is
`exp (ad X)` for some `X ∈ L`, with `⁅X, b i⁆ = log √|ν i| • b i`: in the basis `b`, its matrix
is the matrix exponential of the matrix of `ad X`. -/
theorem exists_toMatrix_sqrtAbsLieEquiv_eq_exp_ad [Fintype ι] [DecidableEq ι]
    [LieAlgebra.IsKilling ℂ L] :
    ∃ X : L, (∀ i, ⁅X, b i⁆ = ((Real.log √|ν i| : ℝ) : ℂ) • b i) ∧
      LinearMap.toMatrix b b (b.sqrtAbsLieEquiv ν hb hN hν : L →ₗ[ℂ] L) =
        NormedSpace.exp (LinearMap.toMatrix b b (LieAlgebra.ad ℂ L X)) := by
  have := Module.Finite.of_basis b
  obtain ⟨X, hX⟩ := LieDerivation.IsKilling.exists_eq_ad (b.logSqrtAbsLieDerivation ν hb hN hν)
  have hXb (i : ι) : ⁅X, b i⁆ = ((Real.log √|ν i| : ℝ) : ℂ) • b i := by
    rw [← logSqrtAbsLieDerivation_apply_basis b ν hb hN hν, ← hX]
    exact (LinearMap.congr_fun (LieDerivation.coe_ad_apply_eq_ad_apply X) (b i)).symm
  refine ⟨X, hXb, ?_⟩
  rw [(b.toMatrix_eq_diagonal_iff b (LieAlgebra.ad ℂ L X) _).2 hXb,
    (b.toMatrix_eq_diagonal_iff b (b.sqrtAbsLieEquiv ν hb hN hν : L →ₗ[ℂ] L) _).2
      fun i ↦ b.sqrtAbsLieEquiv_apply_of_eigenvector ν hb hN hν (hb i),
    Matrix.exp_diagonal]
  congr 1
  ext i
  simp [← Complex.exp_eq_exp_ℂ, ← Complex.ofReal_exp, Real.exp_log, hν i]

end Module.Basis
