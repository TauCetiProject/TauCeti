/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan Braams, Claude
-/
module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.Spectrum

/-!
# Approximate inverses and verified error bounds for matrix linear systems

An *approximate inverse* `R` of a matrix `A` is one whose defect `I - R A` is small.
The tests below give nonzero determinants, and invertibility when the scalars form a field.
The norm test also bounds the error of an approximate solution `x` of `A y = b` by its
preconditioned residual `R (b - A x)`.

* **Spectral test.** If the spectral radius of `I - R A` after mapping into a normed field is
  less than `1`, then `A` and `R` have nonzero determinants over the original commutative ring.
* **Residual bound.** If `‖I - R A‖ < 1` in the `∞`-operator norm (the largest absolute row sum,
  `Matrix.Norms.Operator`), then every solution `y` of `A y = b` satisfies
  `‖y - x‖ ≤ ‖R (b - A x)‖ / (1 - ‖I - R A‖)`, giving componentwise error bars.
  For square matrices over a normed field, `A` and `R` are then invertible, so the bound applies
  to `y = A⁻¹ b`.

## Main results

* `Matrix.mulVec_sub_mulVec_add_one_sub_mul_mulVec_sub`: over a ring, if `A y = b`, then
  `R (b - A x) + (1 - R A) (y - x) = y - x` for every `x`.
* `Matrix.norm_sub_le_of_norm_one_sub_mul_lt_one`: the residual bound for any solution, with no
  invertibility or completeness assumption.
* `Matrix.det_ne_zero_of_spectralRadius_lt_one`: the spectral test.
* `Matrix.det_ne_zero_and_norm_inv_mulVec_sub_le`: invertibility and the residual bound for
  square matrices over a normed field in the `∞`-norm.

`Matrix.coefficient_enclosure_of_approximate_system` transfers matrix and right-hand-side
perturbation bounds to an exact system. Its defect and residual estimates hold independently
of contraction; a strict defect bound gives the final coefficient enclosure.

The operator forms are in `TauCeti.Analysis.Normed.Operator.ApproximateInverse`.

## References

* S. M. Rump, *Verification methods: rigorous results using floating-point arithmetic*,
  Acta Numerica **19** (2010), 287–449, Theorem 1.1, pp. 299–300, and Theorem 10.2, p. 339.
* The matrix residual bound follows the proof of
  `NASC.norm_sub_le_of_norm_one_sub_comp_lt_one`, and the determinant argument of
  `Matrix.det_ne_zero_and_norm_inv_mulVec_sub_le` is adapted from
  `NASC.norm_error_le_of_approximateInverse` (Euclidean-norm form), in
  `NASC/VerifiedComputation.lean` of https://github.com/bjbraams/lean-NASC at commit
  `92a6dbabd2a62bc8ba107c8959ee0b90a54f70e0`.
-/

public section

open scoped Matrix

namespace Matrix

/-- **Spectral test.** Let `A`, `R` be square matrices over a commutative ring `K`, and let the
spectral radius of `I - R A`, mapped into a normed field `𝕜`, be less than `1` (for instance
`K = ℝ`, `𝕜 = ℂ`). Then `A` and `R` have nonzero determinants, so they are invertible when
`K` is a field. -/
theorem det_ne_zero_of_spectralRadius_lt_one {K 𝕜 n : Type*} [CommRing K] [NormedField 𝕜]
    [Algebra K 𝕜] [Fintype n] [DecidableEq n] (A R : Matrix n n K)
    (h : spectralRadius 𝕜 ((1 - R * A).map (algebraMap K 𝕜)) < 1) :
    A.det ≠ 0 ∧ R.det ≠ 0 := by
  -- `1` is not in the spectrum of `I - R A`, so `R A` is invertible after the change of scalars.
  have h1 : (1 : 𝕜) ∈ resolventSet 𝕜 ((1 - R * A).map (algebraMap K 𝕜)) :=
    spectrum.mem_resolventSet_of_spectralRadius_lt (by rwa [eNorm_one])
  rw [spectrum.mem_resolventSet_iff] at h1
  have hunit : IsUnit ((R * A).map (algebraMap K 𝕜)) := by
    simpa [← RingHom.mapMatrix_apply] using h1
  have hdet_unit : IsUnit (algebraMap K 𝕜 (R.det * A.det)) := by
    simpa only [← RingHom.mapMatrix_apply, ← RingHom.map_det, det_mul] using
      (isUnit_iff_isUnit_det _).1 hunit
  have hdet : R.det * A.det ≠ 0 := fun h0 ↦ by simp [h0] at hdet_unit
  exact ⟨right_ne_zero_of_mul hdet, left_ne_zero_of_mul hdet⟩

/-- **Residual identity.** Let `A` be an `m × n` matrix and `R` an `n × m` matrix over a ring.
If `A y = b`, then `R (b - A x) + (1 - R A) (y - x) = y - x` for every `x`, so the error `y - x`
is a fixed point of the affine map `e ↦ R (b - A x) + (1 - R A) e`. -/
theorem mulVec_sub_mulVec_add_one_sub_mul_mulVec_sub {α m n : Type*} [Ring α] [Fintype m]
    [Fintype n] [DecidableEq n] (A : Matrix m n α) (R : Matrix n m α) {b : m → α}
    {x y : n → α} (hy : A *ᵥ y = b) :
    R *ᵥ (b - A *ᵥ x) + (1 - R * A) *ᵥ (y - x) = y - x := by
  subst b
  simp only [mulVec_sub, sub_mulVec, one_mulVec, mulVec_mulVec]
  abel

open scoped Matrix.Norms.Operator

/-- **Residual bound for an approximate inverse, matrix form.** In the `∞`-operator norm, if
`‖1 - R A‖ < 1`, then every solution `y` of `A y = b` lies within
`‖R (b - A x)‖ / (1 - ‖1 - R A‖)` of any `x`. -/
theorem norm_sub_le_of_norm_one_sub_mul_lt_one {α m n : Type*} [SeminormedRing α] [Fintype m]
    [Fintype n] [DecidableEq n] (A : Matrix m n α) (R : Matrix n m α) {b : m → α}
    {x y : n → α} (hy : A *ᵥ y = b) (h : ‖1 - R * A‖ < 1) :
    ‖y - x‖ ≤ ‖R *ᵥ (b - A *ᵥ x)‖ / (1 - ‖1 - R * A‖) := by
  have hbound := linfty_opNorm_mulVec (1 - R * A) (y - x)
  have htri := norm_add_le (R *ᵥ (b - A *ᵥ x)) ((1 - R * A) *ᵥ (y - x))
  rw [mulVec_sub_mulVec_add_one_sub_mul_mulVec_sub A R hy] at htri
  rw [le_div_iff₀ (sub_pos.mpr h)]
  nlinarith only [htri, hbound]

/-- **Residual bound in the `∞`-norm.** Let `A`, `R` be square matrices over a normed field with
`‖1 - R A‖ < 1` in the `∞`-operator norm (largest absolute row sum). Then `A` and `R` are
nonsingular, and `‖A⁻¹ b - x‖ ≤ ‖R (b - A x)‖ / (1 - ‖1 - R A‖)` in the sup norm. -/
theorem det_ne_zero_and_norm_inv_mulVec_sub_le {𝕜 n : Type*} [NormedField 𝕜] [Fintype n]
    [DecidableEq n] (A R : Matrix n n 𝕜) (h : ‖1 - R * A‖ < 1) (b x : n → 𝕜) :
    A.det ≠ 0 ∧ R.det ≠ 0 ∧ ‖A⁻¹ *ᵥ b - x‖ ≤ ‖R *ᵥ (b - A *ᵥ x)‖ / (1 - ‖1 - R * A‖) := by
  -- `R A` is injective: the residual bound for `R A` with the approximate inverse `1`.
  have hinj : Function.Injective ((R * A) *ᵥ ·) := by
    refine (injective_iff_map_eq_zero (mulVecLin (R * A))).2 fun v hv ↦ ?_
    have hv' := norm_sub_le_of_norm_one_sub_mul_lt_one (R * A) 1 (x := 0) hv
      (by rwa [one_mul])
    simpa only [sub_zero, mulVec_zero, norm_zero, zero_div, norm_le_zero_iff] using hv'
  have hdet : R.det * A.det ≠ 0 := by
    rw [← det_mul]
    exact ((isUnit_iff_isUnit_det _).1 (mulVec_injective_iff_isUnit.1 hinj)).ne_zero
  have hA := right_ne_zero_of_mul hdet
  refine ⟨hA, left_ne_zero_of_mul hdet, norm_sub_le_of_norm_one_sub_mul_lt_one A R ?_ h⟩
  rw [mulVec_mulVec, mul_nonsing_inv A (isUnit_iff_ne_zero.2 hA), one_mulVec]

end Matrix

namespace Matrix

open scoped Matrix.Norms.Operator

/-- Approximate rectangular matrix data transfer a preconditioner defect bound to the exact
matrix. -/
theorem norm_one_sub_mul_le_of_approximate_matrix
    {𝕜 m n : Type*} [SeminormedRing 𝕜] [Fintype m] [Fintype n] [DecidableEq n]
    (A A₀ : Matrix m n 𝕜) (R : Matrix n m 𝕜) (a η₀ σ : ℝ)
    (hA : ‖A - A₀‖ ≤ a) (hdefect : ‖1 - R * A₀‖ ≤ η₀) (hR : ‖R‖ ≤ σ) :
    ‖1 - R * A‖ ≤ η₀ + σ * a := by
  have hσ0 : 0 ≤ σ := (norm_nonneg R).trans hR
  have hA' : ‖A₀ - A‖ ≤ a := by rwa [norm_sub_rev]
  calc
    ‖(1 : Matrix n n 𝕜) - R * A‖ =
        ‖((1 : Matrix n n 𝕜) - R * A₀) + R * (A₀ - A)‖ := by
          congr 1
          rw [Matrix.mul_sub]
          abel
    _ ≤ ‖(1 : Matrix n n 𝕜) - R * A₀‖ + ‖R * (A₀ - A)‖ := norm_add_le _ _
    _ ≤ η₀ + ‖R‖ * ‖A₀ - A‖ := add_le_add hdefect (Matrix.linfty_opNorm_mul _ _)
    _ ≤ η₀ + σ * a := by
      gcongr

/-- Matrix and right-hand-side perturbations transfer a preconditioned residual bound. -/
theorem norm_mulVec_residual_le_of_approximate_system
    {𝕜 m n : Type*} [SeminormedRing 𝕜] [Fintype m] [Fintype n]
    (A A₀ : Matrix m n 𝕜) (R : Matrix n m 𝕜) (b b₀ : m → 𝕜) (c₀ : n → 𝕜)
    (a β δ₀ σ : ℝ)
    (hA : ‖A - A₀‖ ≤ a) (hb : ‖b - b₀‖ ≤ β)
    (hresidual : ‖R *ᵥ (b₀ - A₀ *ᵥ c₀)‖ ≤ δ₀) (hR : ‖R‖ ≤ σ) :
    ‖R *ᵥ (b - A *ᵥ c₀)‖ ≤ δ₀ + σ * (β + a * ‖c₀‖) := by
  have hσ0 : 0 ≤ σ := (norm_nonneg R).trans hR
  have hA' : ‖A₀ - A‖ ≤ a := by rwa [norm_sub_rev]
  have herr : ‖(b - b₀) + (A₀ - A) *ᵥ c₀‖ ≤ β + a * ‖c₀‖ := by
    calc
      ‖(b - b₀) + (A₀ - A) *ᵥ c₀‖ ≤
          ‖b - b₀‖ + ‖(A₀ - A) *ᵥ c₀‖ := norm_add_le _ _
      _ ≤ β + ‖A₀ - A‖ * ‖c₀‖ :=
        add_le_add hb (Matrix.linfty_opNorm_mulVec (A₀ - A) c₀)
      _ ≤ β + a * ‖c₀‖ := by
        gcongr
  have hsplit :
      R *ᵥ (b - A *ᵥ c₀) =
        R *ᵥ (b₀ - A₀ *ᵥ c₀) + R *ᵥ ((b - b₀) + (A₀ - A) *ᵥ c₀) := by
    simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.sub_mulVec]
    abel
  rw [hsplit]
  calc
    ‖R *ᵥ (b₀ - A₀ *ᵥ c₀) + R *ᵥ ((b - b₀) + (A₀ - A) *ᵥ c₀)‖ ≤
        ‖R *ᵥ (b₀ - A₀ *ᵥ c₀)‖ + ‖R *ᵥ ((b - b₀) + (A₀ - A) *ᵥ c₀)‖ := norm_add_le _ _
    _ ≤ δ₀ + ‖R‖ * ‖(b - b₀) + (A₀ - A) *ᵥ c₀‖ :=
      add_le_add hresidual (Matrix.linfty_opNorm_mulVec R _)
    _ ≤ δ₀ + σ * (β + a * ‖c₀‖) := by
      gcongr

/-- Given an exact solution `A *ᵥ c = b` and approximate data `A₀`, `b₀`, `c₀`, the first two
conclusions bound the preconditioned defect and residual. If that defect bound is strictly below
one, the third conclusion encloses the exact coefficient vector `c` around `c₀`. The matrices may
be rectangular, with `A : Matrix m n 𝕜` and `R : Matrix n m 𝕜`. -/
theorem coefficient_enclosure_of_approximate_system
    {𝕜 m n : Type*} [SeminormedRing 𝕜] [Fintype m] [Fintype n] [DecidableEq n]
    (A A₀ : Matrix m n 𝕜) (R : Matrix n m 𝕜)
    (b b₀ : m → 𝕜) (c c₀ : n → 𝕜)
    (a β η₀ δ₀ σ : ℝ)
    (hc : A *ᵥ c = b)
    (hA : ‖A - A₀‖ ≤ a) (hb : ‖b - b₀‖ ≤ β)
    (hdefect : ‖(1 : Matrix n n 𝕜) - R * A₀‖ ≤ η₀)
    (hresidual : ‖R *ᵥ (b₀ - A₀ *ᵥ c₀)‖ ≤ δ₀)
    (hR : ‖R‖ ≤ σ) :
    ‖(1 : Matrix n n 𝕜) - R * A‖ ≤ η₀ + σ * a ∧
    ‖R *ᵥ (b - A *ᵥ c₀)‖ ≤ δ₀ + σ * (β + a * ‖c₀‖) ∧
    (η₀ + σ * a < 1 →
      ‖c - c₀‖ ≤ (δ₀ + σ * (β + a * ‖c₀‖)) / (1 - (η₀ + σ * a))) := by
  have ha0 : 0 ≤ a := (norm_nonneg (A - A₀)).trans hA
  have hβ0 : 0 ≤ β := (norm_nonneg (b - b₀)).trans hb
  have hδ0 : 0 ≤ δ₀ := (norm_nonneg (R *ᵥ (b₀ - A₀ *ᵥ c₀))).trans hresidual
  have hσ0 : 0 ≤ σ := (norm_nonneg R).trans hR
  have hdefectA := norm_one_sub_mul_le_of_approximate_matrix A A₀ R a η₀ σ hA hdefect hR
  have hresidualA := norm_mulVec_residual_le_of_approximate_system
    A A₀ R b b₀ c₀ a β δ₀ σ hA hb hresidual hR
  refine ⟨hdefectA, hresidualA, ?_⟩
  intro hcontract
  have hstrict : ‖(1 : Matrix n n 𝕜) - R * A‖ < 1 :=
    lt_of_le_of_lt hdefectA hcontract
  calc
    ‖c - c₀‖ ≤ ‖R *ᵥ (b - A *ᵥ c₀)‖ / (1 - ‖(1 : Matrix n n 𝕜) - R * A‖) :=
      Matrix.norm_sub_le_of_norm_one_sub_mul_lt_one A R hc hstrict
    _ ≤ (δ₀ + σ * (β + a * ‖c₀‖)) / (1 - ‖(1 : Matrix n n 𝕜) - R * A‖) := by
      exact div_le_div_of_nonneg_right hresidualA (sub_nonneg.mpr (le_of_lt hstrict))
    _ ≤ (δ₀ + σ * (β + a * ‖c₀‖)) / (1 - (η₀ + σ * a)) := by
      exact div_le_div_of_nonneg_left (by positivity)
        (sub_pos.mpr hcontract)
        (sub_le_sub_left hdefectA 1)


end Matrix
