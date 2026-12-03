/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Coordinates
import TauCeti.LinearAlgebra.Matrix.MulVec

/-!
# Scalar spectral measures of Hermitian matrices

Using the orthonormal eigenbasis from `Mathlib.Analysis.Matrix.Spectrum`,
`Matrix.IsHermitian.spectralMeasure` assigns each eigenvalue the squared norm of the
corresponding coordinates of a vector, rather than counting eigenvalues with equal weights
as in the empirical `Matrix.spectralMeasure`. Its mass is the vector's squared Euclidean norm
(`Matrix.IsHermitian.spectralMeasure_univ`), and its monomial integrals are matrix power moments
(`Matrix.IsHermitian.integral_pow_spectralMeasure`).
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace Matrix.IsHermitian

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜] {A : Matrix ι ι 𝕜}

/-- The scalar spectral measure of a Hermitian matrix `A` at `b`: at each eigenvalue it
places a Dirac mass weighted by the squared modulus of the corresponding eigenbasis
coordinate of `b`. Weights at repeated eigenvalues add. -/
noncomputable def spectralMeasure (hA : A.IsHermitian) (b : ι → 𝕜) : Measure ℝ :=
  ∑ i, ENNReal.ofReal (‖hA.eigenvectorBasis.repr (WithLp.toLp 2 b) i‖ ^ 2) •
    Measure.dirac (hA.eigenvalues i)

/-- The mass of a set `s` under `hA.spectralMeasure b` sums the squared coordinate weights
from precisely the eigenvalues in `s`. -/
@[simp] theorem spectralMeasure_apply (hA : A.IsHermitian) (b : ι → 𝕜) (s : Set ℝ) :
    hA.spectralMeasure b s =
      ∑ i, ENNReal.ofReal (‖hA.eigenvectorBasis.repr (WithLp.toLp 2 b) i‖ ^ 2) *
        s.indicator 1 (hA.eigenvalues i) := by
  rw [spectralMeasure]
  simp only [sum_apply, smul_apply, smul_eq_mul, Measure.dirac_apply]

/-- The total mass of `hA.spectralMeasure b` is the squared Euclidean norm of `b`. -/
theorem spectralMeasure_univ (hA : A.IsHermitian) (b : ι → 𝕜) :
    hA.spectralMeasure b Set.univ = ENNReal.ofReal (‖WithLp.toLp 2 b‖ ^ 2) := by
  simp only [spectralMeasure_apply, Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ sq_nonneg _]
  simp only [hA.eigenvectorBasis.repr_apply_apply, hA.eigenvectorBasis.sum_sq_norm_inner_right]

/-- The scalar spectral measure of a vector is finite. -/
instance (hA : A.IsHermitian) (b : ι → 𝕜) : IsFiniteMeasure (hA.spectralMeasure b) := by
  constructor
  rw [spectralMeasure_univ]
  exact ENNReal.ofReal_lt_top

/-- The integral of `x ^ k` against `hA.spectralMeasure b`, cast to `𝕜`, is the moment
`star b ⬝ᵥ ((A ^ k) *ᵥ b)`. -/
theorem integral_pow_spectralMeasure (hA : A.IsHermitian) (b : ι → 𝕜) (k : ℕ) :
    ((∫ x : ℝ, x ^ k ∂hA.spectralMeasure b : ℝ) : 𝕜) = star b ⬝ᵥ ((A ^ k) *ᵥ b) := by
  let v : EuclideanSpace 𝕜 ι := WithLp.toLp 2 b
  let S := (A ^ k).toEuclideanLin
  have heig (i : ι) :
      S (hA.eigenvectorBasis i) = ((hA.eigenvalues i : 𝕜) ^ k) • hA.eigenvectorBasis i := by
    have h := Matrix.pow_mulVec_eq_pow_smul (hA.mulVec_eigenvectorBasis i) k
    simpa only [S, Matrix.toLpLin_apply, h, ← RCLike.ofReal_pow,
      ← RCLike.real_smul_eq_coe_smul (K := 𝕜)] using
      WithLp.toLp_smul 2 ((hA.eigenvalues i) ^ k) (⇑(hA.eigenvectorBasis i))
  have hinner : ⟪v, S v⟫_𝕜 = star b ⬝ᵥ ((A ^ k) *ᵥ b) := by
    simp only [S, v, Matrix.toLpLin_apply, EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
  have hIntegrable (i : ι) : Integrable (fun x : ℝ ↦ x ^ k)
      (ENNReal.ofReal (‖hA.eigenvectorBasis.repr v i‖ ^ 2) • Measure.dirac (hA.eigenvalues i)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [spectralMeasure, integral_finsetSum_measure (fun i _ ↦ hIntegrable i), ← hinner,
    ← hA.eigenvectorBasis.sum_inner_mul_inner]
  simp only [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (sq_nonneg _),
    smul_eq_mul, RCLike.ofReal_sum, RCLike.ofReal_mul, RCLike.ofReal_pow]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcoord : hA.eigenvectorBasis.repr (S v) i =
      (hA.eigenvalues i : 𝕜) ^ k * hA.eigenvectorBasis.repr v i :=
    hA.eigenvectorBasis.repr_apply_of_eigenbasis S heig v i
  rw [← inner_conj_symm v (hA.eigenvectorBasis i),
    ← hA.eigenvectorBasis.repr_apply_apply v i,
    ← hA.eigenvectorBasis.repr_apply_apply (S v) i, hcoord, ← RCLike.conj_mul]
  ac_rfl

end Matrix.IsHermitian
