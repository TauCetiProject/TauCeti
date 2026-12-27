/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.SpectralMeasure.Basic
public import TauCeti.Analysis.Matrix.SpectralMeasure.Vector
public import TauCeti.Analysis.Complex.Basic
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.MeasureTheory.Measure.ResolventTransform.Basic

/-!
# Spectral measures weighted by quadratic forms of eigenvectors

For a Hermitian matrix `A` with eigenvalues `λᵢ` and orthonormal eigenvectors `uᵢ`, and a matrix `T`
of the same size `p`, this file defines the measure `p⁻¹ ∑ᵢ (uᵢ* T uᵢ) δ_{λᵢ}` on the real line. For
`T = 1` it is the empirical spectral measure of `A`, and for `T = b bᴴ` it is `p⁻¹` times the scalar
spectral measure `Matrix.IsHermitian.vectorSpectralMeasure` of `b`. If `T` is positive semidefinite
the weights are nonnegative, the total mass is the normalized trace of `T`, and the resolvent
transform at `z` is the normalized trace of `T (A - z)⁻¹`.

The weights `uᵢ* T uᵢ` are the oracle eigenvalues, which minimize the Frobenius distance to `T`
among the matrices that are diagonal in the basis `uᵢ`. The measure of `(-∞, x]` is the average of
these weights over the eigenvalues at most `x`, counting the others as `0`.

## Main definitions

* `Matrix.IsHermitian.weightedSpectralMeasure`: the spectral measure of `A` weighted by `T`.

## Main results

* `Matrix.IsHermitian.weightedSpectralMeasure_one` and
  `Matrix.IsHermitian.weightedSpectralMeasure_vecMulVec_star`: the identity and rank-one weights.
* `Matrix.IsHermitian.integral_weightedSpectralMeasure`: integrals are weighted sums over the
  eigenvalues.
* `Matrix.IsHermitian.weightedSpectralMeasure_real_univ`: the total mass is `p⁻¹ tr T`.
* `Matrix.IsHermitian.resolventTransform_weightedSpectralMeasure`: the resolvent transform is
  `p⁻¹ tr (T (A - z)⁻¹)`.
-/

public section

noncomputable section

open MeasureTheory
open scoped ComplexOrder ENNReal

namespace Matrix.IsHermitian

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜] {A T : Matrix n n 𝕜}

/-- The spectral measure of a Hermitian matrix `A` weighted by the quadratic form of a matrix `T`:
with eigenvalues `λᵢ` and orthonormal eigenvectors `uᵢ` of `A`, it is the measure
`(card n)⁻¹ ∑ᵢ (uᵢ* T uᵢ) δ_{λᵢ}`. The weights are the positive parts of the real parts of
`uᵢ* T uᵢ`, which are these numbers themselves if `T` is positive semidefinite. -/
def weightedSpectralMeasure (hA : A.IsHermitian) (T : Matrix n n 𝕜) : Measure ℝ :=
  (Fintype.card n : ℝ≥0∞)⁻¹ • ∑ i, ENNReal.ofReal (RCLike.re
    (star ⇑(hA.eigenvectorBasis i) ⬝ᵥ T *ᵥ ⇑(hA.eigenvectorBasis i))) •
      Measure.dirac (hA.eigenvalues i)

/-- The weighted spectral measure as a sum of Dirac measures. -/
theorem weightedSpectralMeasure_def (hA : A.IsHermitian) (T : Matrix n n 𝕜) :
    hA.weightedSpectralMeasure T = (Fintype.card n : ℝ≥0∞)⁻¹ • ∑ i, ENNReal.ofReal (RCLike.re
      (star ⇑(hA.eigenvectorBasis i) ⬝ᵥ T *ᵥ ⇑(hA.eigenvectorBasis i))) •
        Measure.dirac (hA.eigenvalues i) := (rfl)

/-- The mass of a set sums the weights of the eigenvalues in it. -/
theorem weightedSpectralMeasure_apply (hA : A.IsHermitian) (T : Matrix n n 𝕜) (s : Set ℝ) :
    hA.weightedSpectralMeasure T s = (Fintype.card n : ℝ≥0∞)⁻¹ * ∑ i, ENNReal.ofReal (RCLike.re
      (star ⇑(hA.eigenvectorBasis i) ⬝ᵥ T *ᵥ ⇑(hA.eigenvectorBasis i))) *
        s.indicator 1 (hA.eigenvalues i) := by
  simp only [weightedSpectralMeasure_def, sum_apply, smul_apply, smul_eq_mul, Measure.dirac_apply]

/-- The weighted spectral measure is finite. -/
instance (hA : A.IsHermitian) (T : Matrix n n 𝕜) :
    IsFiniteMeasure (hA.weightedSpectralMeasure T) := by
  constructor
  rw [weightedSpectralMeasure_apply]
  rcases isEmpty_or_nonempty n with hn | hn
  · simp
  · simp only [Set.indicator_univ, Pi.one_apply, mul_one]
    exact ENNReal.mul_lt_top (by simp [Fintype.card_pos])
      (ENNReal.sum_lt_top.2 fun _ _ ↦ ENNReal.ofReal_lt_top)

/-- Weighting by the identity matrix gives the empirical spectral measure. -/
@[simp]
theorem weightedSpectralMeasure_one [Nonempty n] (hA : A.IsHermitian) :
    hA.weightedSpectralMeasure 1 = (A.spectralMeasure hA : Measure ℝ) := by
  ext s hs
  have h (i : n) : star ⇑(hA.eigenvectorBasis i) ⬝ᵥ ⇑(hA.eigenvectorBasis i) = 1 := by
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,
      hA.eigenvectorBasis.inner_eq_one]
  rw [weightedSpectralMeasure_apply, spectralMeasure_apply _ _ hs]
  simp [h]

/-- Weighting by the rank-one matrix `b bᴴ` gives the scalar spectral measure of `b`, divided by the
size of the matrix. -/
theorem weightedSpectralMeasure_vecMulVec_star (hA : A.IsHermitian) (b : n → 𝕜) :
    hA.weightedSpectralMeasure (vecMulVec b (star b)) =
      (Fintype.card n : ℝ≥0∞)⁻¹ • hA.vectorSpectralMeasure b := by
  rw [weightedSpectralMeasure_def, vectorSpectralMeasure_eq_sum]
  congr! with i
  rw [vecMulVec_mulVec, dotProduct_smul, hA.eigenvectorBasis.repr_apply_apply,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm b, star_dotProduct b,
    op_smul_eq_mul, RCLike.star_def, RCLike.mul_conj, ← RCLike.ofReal_pow, RCLike.ofReal_re]

/-- The weight of an eigenvector as a diagonal entry in the eigenbasis. -/
private lemma star_dotProduct_mulVec_eigenvectorBasis (hA : A.IsHermitian) (T : Matrix n n 𝕜)
    (i : n) : star ⇑(hA.eigenvectorBasis i) ⬝ᵥ T *ᵥ ⇑(hA.eigenvectorBasis i) =
      ((hA.eigenvectorUnitary : Matrix n n 𝕜)ᴴ * T *
        (hA.eigenvectorUnitary : Matrix n n 𝕜)) i i := by
  rw [Matrix.mul_assoc, Matrix.mul_apply', ← hA.eigenvectorUnitary_col_eq]
  rfl

section Integral

variable {E : Type*} [NormedAddCommGroup E]

/-- Every function is integrable against the weighted spectral measure, which is concentrated on
finitely many points. -/
theorem integrable_weightedSpectralMeasure (hA : A.IsHermitian) (T : Matrix n n 𝕜) (f : ℝ → E) :
    Integrable f (hA.weightedSpectralMeasure T) := by
  rcases isEmpty_or_nonempty n with hn | hn
  · rw [weightedSpectralMeasure_def, Finset.univ_eq_empty, Finset.sum_empty, smul_zero]
    exact integrable_zero_measure
  · rw [weightedSpectralMeasure_def]
    exact (integrable_finsetSum_measure.mpr fun _ _ ↦
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).smul_measure (by simp)

/-- For positive semidefinite `T`, integrating against the weighted spectral measure sums the values
at the eigenvalues with the weights `uᵢ* T uᵢ`. -/
theorem integral_weightedSpectralMeasure [NormedSpace ℝ E] [CompleteSpace E] (hA : A.IsHermitian)
    (hT : T.PosSemidef) (f : ℝ → E) :
    ∫ x, f x ∂hA.weightedSpectralMeasure T = (Fintype.card n : ℝ)⁻¹ • ∑ i, RCLike.re
      (star ⇑(hA.eigenvectorBasis i) ⬝ᵥ T *ᵥ ⇑(hA.eigenvectorBasis i)) • f (hA.eigenvalues i) := by
  rw [weightedSpectralMeasure_def, integral_smul_measure, integral_finsetSum_measure fun _ _ ↦
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top]
  simp only [integral_smul_measure, integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (RCLike.nonneg_iff.1 (hT.dotProduct_mulVec_nonneg _)).1]

end Integral

/-- For positive semidefinite `T`, the mass of `(-∞, x]` is the average of the weights `uᵢ* T uᵢ`,
counted as `0` for the eigenvalues larger than `x`. -/
theorem weightedSpectralMeasure_real_Iic (hA : A.IsHermitian) (hT : T.PosSemidef) (x : ℝ) :
    (hA.weightedSpectralMeasure T).real (Set.Iic x) = (Fintype.card n : ℝ)⁻¹ *
      ∑ i with hA.eigenvalues i ≤ x, RCLike.re
        (star ⇑(hA.eigenvectorBasis i) ⬝ᵥ T *ᵥ ⇑(hA.eigenvectorBasis i)) := by
  rw [← integral_indicator_one measurableSet_Iic, hA.integral_weightedSpectralMeasure hT,
    smul_eq_mul, Finset.sum_filter]
  simp [Set.indicator_apply]

/-- For positive semidefinite `T`, the total mass of the weighted spectral measure is the normalized
trace of `T`. -/
theorem weightedSpectralMeasure_real_univ (hA : A.IsHermitian) (hT : T.PosSemidef) :
    (hA.weightedSpectralMeasure T).real Set.univ =
      (Fintype.card n : ℝ)⁻¹ * RCLike.re T.trace := by
  have h := hA.integral_weightedSpectralMeasure hT fun _ ↦ (1 : ℝ)
  rw [integral_const, smul_eq_mul, mul_one] at h
  have htr : ((hA.eigenvectorUnitary : Matrix n n 𝕜)ᴴ * T *
      (hA.eigenvectorUnitary : Matrix n n 𝕜)).trace = T.trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← star_eq_conjTranspose,
      Unitary.mul_star_self_of_mem hA.eigenvectorUnitary.property, Matrix.one_mul]
  rw [h, ← htr, trace, map_sum]
  simp only [diag_apply, smul_eq_mul, mul_one, star_dotProduct_mulVec_eigenvectorBasis]

/-- **The resolvent transform of the weighted spectral measure.** For positive semidefinite `T` and
`z` off the real axis, it is the normalized trace of `T (A - z)⁻¹`, computed in the complex
matrices. -/
theorem resolventTransform_weightedSpectralMeasure (hA : A.IsHermitian) (hT : T.PosSemidef) {z : ℂ}
    (hz : z.im ≠ 0) :
    resolventTransform (hA.weightedSpectralMeasure T) z = (Fintype.card n : ℂ)⁻¹ *
      (T.map (TauCeti.toComplexStarAlgHom 𝕜) *
        (A.map (TauCeti.toComplexStarAlgHom 𝕜) - z • 1)⁻¹).trace := by
  set f := TauCeti.toComplexStarAlgHom 𝕜
  set U : Matrix n n 𝕜 := (hA.eigenvectorUnitary : Matrix n n 𝕜) with hU
  set d : n → ℂ := fun i ↦ (hA.eigenvalues i : ℂ) - z with hdef
  have hd (i : n) : d i ≠ 0 := fun h ↦ hz (by simpa [d] using congrArg Complex.im h)
  have hUf : (U.map f)ᴴ = Uᴴ.map f := (conjTranspose_map _ (map_star f)).symm
  have hUU : (U.map f)ᴴ * U.map f = 1 := by
    rw [hUf, ← Matrix.map_mul, ← star_eq_conjTranspose,
      Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.property]
    simp
  have hUU' : U.map f * (U.map f)ᴴ = 1 := mul_eq_one_comm.1 hUU
  -- The eigenvectors of `A` diagonalize the resolvent.
  have hdiag : (U.map f)ᴴ * A.map f * U.map f = diagonal fun i ↦ (hA.eigenvalues i : ℂ) := by
    rw [hUf, ← Matrix.map_mul, ← Matrix.map_mul, ← star_eq_conjTranspose,
      hA.star_eigenvectorUnitary_mul_mul_eigenvectorUnitary, diagonal_map (map_zero f)]
    simp [f]
  have hAd : (A.map f - z • 1) * (U.map f * diagonal (fun i ↦ (d i)⁻¹) * (U.map f)ᴴ) = 1 := by
    have h : (A.map f - z • 1) * U.map f = U.map f * diagonal d := by
      have hsub : diagonal d = (U.map f)ᴴ * A.map f * U.map f - z • 1 := by
        rw [hdiag, smul_one_eq_diagonal, diagonal_sub]
      rw [hsub, Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hUU', Matrix.one_mul,
        Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h, Matrix.mul_assoc (U.map f),
      diagonal_mul_diagonal]
    simp [mul_inv_cancel₀ (hd _), hUU']
  have hw (i : n) : ((RCLike.re (star ⇑(hA.eigenvectorBasis i) ⬝ᵥ
      T *ᵥ ⇑(hA.eigenvectorBasis i)) : ℝ) : ℂ) = ((U.map f)ᴴ * T.map f * U.map f) i i := by
    rw [hUf, ← Matrix.map_mul, ← Matrix.map_mul, map_apply, hU,
      ← star_dotProduct_mulVec_eigenvectorBasis, TauCeti.toComplexStarAlgHom_apply,
      (RCLike.nonneg_iff.1 (hT.dotProduct_mulVec_nonneg _)).2]
    simp
  rw [inv_eq_right_inv hAd, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, resolventTransform_apply, hA.integral_weightedSpectralMeasure hT, trace]
  simp only [diag_apply, mul_diagonal, ← hw, Complex.resolvent_real_eq_inv, Complex.real_smul,
    Complex.ofReal_inv, Complex.ofReal_natCast, hdef]

end Matrix.IsHermitian
