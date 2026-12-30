/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Coordinates
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Sum
import TauCeti.Analysis.Matrix.Resolvent.Secular

/-!
# Scalar spectral measures of Hermitian matrices

Using the orthonormal eigenbasis from `Mathlib.Analysis.Matrix.Spectrum`,
`Matrix.IsHermitian.vectorSpectralMeasure` assigns each eigenvalue the squared norm of the
corresponding coordinates of a vector, rather than counting eigenvalues with equal weights
as in the empirical `Matrix.spectralMeasure`. Its total mass is the vector's squared Euclidean
norm (`Matrix.IsHermitian.vectorSpectralMeasure_univ`,
`Matrix.IsHermitian.vectorSpectralMeasure_real_univ`), and arbitrary functions are integrated by
a weighted sum (`Matrix.IsHermitian.integral_vectorSpectralMeasure`).
For real polynomials, these integrals are quadratic forms of the polynomial in the matrix
(`Matrix.IsHermitian.integral_eval_vectorSpectralMeasure`), and the integral of `(x - z)⁻¹` is the
quadratic form of the resolvent
(`Matrix.IsHermitian.star_dotProduct_inv_sub_smul_one_mulVec_eq_integral`).
Every measure carried by finitely many eigenvalues, with finite masses, is the scalar spectral
measure of some vector (`Matrix.IsHermitian.exists_vectorSpectralMeasure_eq_sum`).
-/

public section

open MeasureTheory
open scoped InnerProductSpace NNReal

namespace Matrix.IsHermitian

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜] {A : Matrix ι ι 𝕜}

/-- The scalar spectral measure of a Hermitian matrix `A` at `b`: at each eigenvalue it
places a Dirac mass weighted by the squared modulus of the corresponding eigenbasis
coordinate of `b`. Weights at repeated eigenvalues add. -/
noncomputable def vectorSpectralMeasure (hA : A.IsHermitian) (b : ι → 𝕜) : Measure ℝ :=
  ∑ i, ENNReal.ofReal (‖hA.eigenvectorBasis.repr (WithLp.toLp 2 b) i‖ ^ 2) •
    Measure.dirac (hA.eigenvalues i)

/-- The measure `hA.vectorSpectralMeasure b` is the weighted sum of Dirac measures at
the eigenvalues of `A`. -/
theorem vectorSpectralMeasure_eq_sum (hA : A.IsHermitian) (b : ι → 𝕜) :
    hA.vectorSpectralMeasure b =
      ∑ i, ENNReal.ofReal (‖hA.eigenvectorBasis.repr (WithLp.toLp 2 b) i‖ ^ 2) •
        Measure.dirac (hA.eigenvalues i) := by
  rw [vectorSpectralMeasure]

/-- For a finite set `s` of eigenvalues of `A` and weights `w x ≥ 0`, some vector has the scalar
spectral measure `∑ x ∈ s, w x • δ_x`. -/
theorem exists_vectorSpectralMeasure_eq_sum (hA : A.IsHermitian) {s : Finset ℝ}
    (hs : ↑s ⊆ Set.range hA.eigenvalues) (w : ℝ → ℝ≥0) :
    ∃ b : ι → 𝕜, hA.vectorSpectralMeasure b = ∑ x ∈ s, w x • Measure.dirac x := by
  classical
  -- `s` is the injective image of a set `t` of indices; take `b = ∑ i ∈ t, √(w λ_i) • u_i`
  obtain ⟨t, -, hinj, rfl⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn Set.univ s
    (f := hA.eigenvalues) (by rwa [Set.SurjOn, Set.image_univ])
  refine ⟨(hA.eigenvectorBasis.repr.symm (WithLp.toLp 2 fun i ↦
    if i ∈ t then ((√(w (hA.eigenvalues i)) : ℝ) : 𝕜) else 0)).ofLp, ?_⟩
  simp only [vectorSpectralMeasure_eq_sum, WithLp.toLp_ofLp, LinearIsometryEquiv.apply_symm_apply]
  rw [Finset.sum_image hinj, ← Finset.sum_subset t.subset_univ fun i _ hi ↦ by simp [hi]]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [ite_eq_left hi, RCLike.norm_ofReal, sq_abs, Real.sq_sqrt NNReal.zero_le_coe,
    ENNReal.ofReal_coe_nnreal, ENNReal.smul_def]

/-- The mass of a set `s` under `hA.vectorSpectralMeasure b` sums the squared coordinate weights
from precisely the eigenvalues in `s`. -/
@[simp] theorem vectorSpectralMeasure_apply (hA : A.IsHermitian) (b : ι → 𝕜) (s : Set ℝ) :
    hA.vectorSpectralMeasure b s =
      ∑ i, ENNReal.ofReal (‖hA.eigenvectorBasis.repr (WithLp.toLp 2 b) i‖ ^ 2) *
        s.indicator 1 (hA.eigenvalues i) := by
  rw [vectorSpectralMeasure_eq_sum]
  simp only [sum_apply, smul_apply, smul_eq_mul, Measure.dirac_apply]

/-- The mass of a set `s` under `hA.vectorSpectralMeasure b`, as a real number, sums the squared
coordinate weights from precisely the eigenvalues in `s`. -/
theorem vectorSpectralMeasure_real_apply (hA : A.IsHermitian) (b : ι → 𝕜) (s : Set ℝ) :
    (hA.vectorSpectralMeasure b).real s =
      ∑ i, ‖hA.eigenvectorBasis.repr (WithLp.toLp 2 b) i‖ ^ 2 *
        s.indicator 1 (hA.eigenvalues i) := by
  classical
  rw [measureReal_def, vectorSpectralMeasure_apply, ENNReal.toReal_sum fun i _ ↦ ?_]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : hA.eigenvalues i ∈ s <;> simp [h]
  · by_cases h : hA.eigenvalues i ∈ s <;> simp [h]

/-- The total mass of `hA.vectorSpectralMeasure b` is the squared Euclidean norm of `b`. -/
theorem vectorSpectralMeasure_univ (hA : A.IsHermitian) (b : ι → 𝕜) :
    hA.vectorSpectralMeasure b Set.univ = ENNReal.ofReal (‖WithLp.toLp 2 b‖ ^ 2) := by
  simp only [vectorSpectralMeasure_apply, Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ sq_nonneg _]
  simp only [hA.eigenvectorBasis.repr_apply_apply, hA.eigenvectorBasis.sum_sq_norm_inner_right]

/-- The total mass of `hA.vectorSpectralMeasure b`, as a real number, is the squared Euclidean
norm of `b`. -/
@[simp]
theorem vectorSpectralMeasure_real_univ (hA : A.IsHermitian) (b : ι → 𝕜) :
    (hA.vectorSpectralMeasure b).real Set.univ = ‖WithLp.toLp 2 b‖ ^ 2 := by
  rw [measureReal_def, vectorSpectralMeasure_univ, ENNReal.toReal_ofReal (sq_nonneg _)]

/-- The scalar spectral measure of a vector is finite. -/
instance (hA : A.IsHermitian) (b : ι → 𝕜) : IsFiniteMeasure (hA.vectorSpectralMeasure b) := by
  constructor
  rw [vectorSpectralMeasure_univ]
  exact ENNReal.ofReal_lt_top

/-- Every function into a seminormed additive commutative group is integrable against
`hA.vectorSpectralMeasure b`, which is concentrated on finitely many eigenvalues. -/
theorem integrable_vectorSpectralMeasure (hA : A.IsHermitian) (b : ι → 𝕜)
    {E : Type*} [SeminormedAddCommGroup E] (f : ℝ → E) :
    Integrable f (hA.vectorSpectralMeasure b) := by
  rw [vectorSpectralMeasure_eq_sum]
  exact integrable_finsetSum_measure.mpr fun _ _ ↦
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

/-- Integrating `f` against `hA.vectorSpectralMeasure b` sums its values at the eigenvalues
weighted by the squared norms of the eigen-coordinates of `b`. -/
theorem integral_vectorSpectralMeasure (hA : A.IsHermitian) (b : ι → 𝕜)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (f : ℝ → E) :
    ∫ x, f x ∂hA.vectorSpectralMeasure b =
      ∑ i, ‖hA.eigenvectorBasis.repr (WithLp.toLp 2 b) i‖ ^ 2 • f (hA.eigenvalues i) := by
  have hf := hA.integrable_vectorSpectralMeasure b f
  rw [vectorSpectralMeasure_eq_sum, integrable_finsetSum_measure] at hf
  rw [vectorSpectralMeasure_eq_sum, integral_finsetSum_measure hf]
  simp only [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (sq_nonneg _)]

/-- **The resolvent as a Stieltjes transform.** For a Hermitian matrix `A` and `z` outside its
spectrum, the quadratic form `b* (A - z)⁻¹ b` of the resolvent is the integral of `(x - z)⁻¹`
against the scalar spectral measure of `A` at `b`. -/
theorem star_dotProduct_inv_sub_smul_one_mulVec_eq_integral (hA : A.IsHermitian) (b : ι → 𝕜)
    {z : 𝕜} (hz : z ∉ spectrum 𝕜 A) :
    star b ⬝ᵥ (A - z • 1)⁻¹ *ᵥ b = ∫ x : ℝ, ((x : 𝕜) - z)⁻¹ ∂hA.vectorSpectralMeasure b := by
  rw [integral_vectorSpectralMeasure, hA.star_dotProduct_inv_sub_smul_one_mulVec hz]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hc : ((hA.eigenvectorUnitary : Matrix ι ι 𝕜)ᴴ *ᵥ b) j =
      hA.eigenvectorBasis.repr (WithLp.toLp 2 b) j := by
    simp [mulVec, dotProduct, hA.eigenvectorBasis.repr_apply_apply, PiLp.inner_apply, mul_comm]
  rw [RCLike.real_smul_eq_coe_mul, div_eq_mul_inv, hc]

/-- The integral of `x ^ k` against `hA.vectorSpectralMeasure b`, cast to `𝕜`, is the moment
`star b ⬝ᵥ ((A ^ k) *ᵥ b)`. -/
theorem integral_pow_vectorSpectralMeasure (hA : A.IsHermitian) (b : ι → 𝕜) (k : ℕ) :
    ((∫ x : ℝ, x ^ k ∂hA.vectorSpectralMeasure b : ℝ) : 𝕜) =
      star b ⬝ᵥ ((A ^ k) *ᵥ b) := by
  let v : EuclideanSpace 𝕜 ι := WithLp.toLp 2 b
  let S := (A ^ k).toEuclideanLin
  calc
    _ = ∑ i, (‖hA.eigenvectorBasis.repr v i‖ : 𝕜) ^ 2 * (hA.eigenvalues i : 𝕜) ^ k := by
      rw [integral_vectorSpectralMeasure]
      simp only [v, smul_eq_mul, RCLike.ofReal_sum, RCLike.ofReal_mul, RCLike.ofReal_pow]
    _ = ⟪v, S v⟫_𝕜 := by
      rw [hA.eigenvectorBasis.inner_eq_sum_repr]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hcoord : hA.eigenvectorBasis.repr (S v) i =
          (hA.eigenvalues i : 𝕜) ^ k * hA.eigenvectorBasis.repr v i :=
        hA.eigenvectorBasis.repr_apply_of_eigenbasis S
          (hA.toEuclideanLin_pow_eigenvectorBasis k) v i
      simp only [hcoord, ← RCLike.conj_mul]
      ring
    _ = _ := by
      simp only [S, v, Matrix.toLpLin_apply, EuclideanSpace.inner_toLp_toLp, dotProduct_comm]

/-- Integrating the values of a real polynomial `p` against `hA.vectorSpectralMeasure b`
gives the quadratic form of `Polynomial.aeval A p` at `b`, after casting to `𝕜`. -/
theorem integral_eval_vectorSpectralMeasure (hA : A.IsHermitian) (b : ι → 𝕜)
    (p : Polynomial ℝ) :
    ((∫ x, p.eval x ∂hA.vectorSpectralMeasure b : ℝ) : 𝕜) =
      star b ⬝ᵥ (Polynomial.aeval A p *ᵥ b) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add, map_add, Matrix.add_mulVec, dotProduct_add]
    rw [integral_add (hA.integrable_vectorSpectralMeasure b p.eval)
      (hA.integrable_vectorSpectralMeasure b q.eval), RCLike.ofReal_add, hp, hq]
  | monomial k a =>
    simp only [Polynomial.eval_monomial, Polynomial.aeval_monomial, integral_const_mul,
      RCLike.ofReal_mul, hA.integral_pow_vectorSpectralMeasure, ← Algebra.smul_def,
      Matrix.smul_mulVec, dotProduct_smul]

end Matrix.IsHermitian
