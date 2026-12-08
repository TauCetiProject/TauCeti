/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Integrals of positive-semidefinite matrices

An entrywise integral of an almost everywhere positive-semidefinite family of real or complex
matrices is positive semidefinite: its quadratic form is the integral of the pointwise quadratic
forms.  This is how positive semidefiniteness passes from a pointwise identity to a matrix of
moments, such as the connection matrices of a homomorphism density.  If moreover the family is
positive definite on a set of positive measure, the entrywise integral is positive definite.

## Main results

* `TauCeti.dotProduct_mulVec_integral` — the bilinear form of an entrywise integral of matrices
  with integrable entries is the integral of the pointwise bilinear forms.
* `TauCeti.posSemidef_integral` — the entrywise integral of an a.e. positive-semidefinite family of
  matrices over an `RCLike` field with integrable entries is positive semidefinite.
* `TauCeti.posDef_integral` — if the family is moreover positive definite on a set of nonzero
  measure, the entrywise integral is positive definite.

## References

The strict-positivity argument is adapted from B. Braams, `lean-NASC`
(<https://github.com/bjbraams/lean-NASC>), file
`NASC/MatrixFunctions/FunctionalCalculusAndEquations.lean`, `posDef_integral_Ioi`.
-/

public section

namespace TauCeti

open Matrix MeasureTheory
open scoped ComplexOrder

/-- The bilinear form `b ⬝ᵥ (M x *ᵥ c)` of a family of matrices with integrable entries is
integrable. -/
theorem integrable_dotProduct_mulVec {α ι κ 𝕜 : Type*} [MeasurableSpace α] {μ : Measure α}
    [Fintype ι] [Fintype κ] [NormedRing 𝕜] {M : α → Matrix ι κ 𝕜}
    (hint : ∀ i j, Integrable (fun x => M x i j) μ) (b : ι → 𝕜) (c : κ → 𝕜) :
    Integrable (fun x => b ⬝ᵥ (M x *ᵥ c)) μ := by
  simp only [dotProduct, Matrix.mulVec]
  exact integrable_finsetSum _ fun i _ =>
    (integrable_finsetSum _ fun j _ => (hint i j).mul_const (c j)).const_mul _

/-- The bilinear form of an **entrywise integral of matrices** with integrable entries is the
integral of the pointwise bilinear forms. -/
theorem dotProduct_mulVec_integral {α ι κ 𝕜 : Type*} [MeasurableSpace α] {μ : Measure α}
    [Fintype ι] [Fintype κ] [NormedRing 𝕜] [NormedSpace ℝ 𝕜] {M : α → Matrix ι κ 𝕜}
    (hint : ∀ i j, Integrable (fun x => M x i j) μ) (b : ι → 𝕜) (c : κ → 𝕜) :
    b ⬝ᵥ ((Matrix.of fun i j => ∫ x, M x i j ∂μ) *ᵥ c) = ∫ x, b ⬝ᵥ (M x *ᵥ c) ∂μ := by
  -- Multiplication by a constant is additive and continuous, hence real linear.
  have : IsScalarTower ℝ 𝕜 𝕜 := ⟨fun r x y =>
    map_real_smul (AddMonoidHom.mulRight y) (continuous_id.mul continuous_const) r x⟩
  have : SMulCommClass ℝ 𝕜 𝕜 := ⟨fun r x y =>
    (map_real_smul (AddMonoidHom.mulLeft x) (continuous_const.mul continuous_id) r y).symm⟩
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply]
  rw [integral_finsetSum _ fun i _ =>
    (integrable_finsetSum _ fun j _ => (hint i j).mul_const (c j)).const_mul _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul_of_integrable
      (integrable_finsetSum _ fun j _ => (hint i j).mul_const (c j)),
    integral_finsetSum _ fun j _ => (hint i j).mul_const (c j)]
  simp only [integral_mul_const_of_integrable (hint i _)]

-- Prove both positivity conclusions together so the finite-submatrix reduction below is shared.
private theorem integral_positivity_of_finite {α ι 𝕜 : Type*} [MeasurableSpace α]
    {μ : Measure α} [Finite ι] [RCLike 𝕜] {M : α → Matrix ι ι 𝕜}
    (hM : ∀ᵐ x ∂μ, (M x).PosSemidef) (hint : ∀ i j, Integrable (fun x => M x i j) μ) :
    (Matrix.of fun i j => ∫ x, M x i j ∂μ).PosSemidef ∧
      (μ {x | (M x).PosDef} ≠ 0 → (Matrix.of fun i j => ∫ x, M x i j ∂μ).PosDef) := by
  let := Fintype.ofFinite ι
  have hsemi : (Matrix.of fun i j => ∫ x, M x i j ∂μ).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun c => ?_
    · refine Matrix.IsHermitian.ext fun i j => ?_
      rw [Matrix.of_apply, Matrix.of_apply, RCLike.star_def, ← integral_conj]
      exact integral_congr_ae (hM.mono fun x hx => hx.isHermitian.apply i j)
    · rw [dotProduct_mulVec_integral hint]
      exact integral_nonneg_of_ae (hM.mono fun x hx => hx.dotProduct_mulVec_nonneg c)
  refine ⟨hsemi, fun hpos => ?_⟩
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsemi.isHermitian fun c hc => ?_
  refine lt_of_le_of_ne (hsemi.dotProduct_mulVec_nonneg c) fun h => ?_
  have hg := integrable_dotProduct_mulVec hint (star c) c
  -- The real quadratic form is nonnegative, and positive where the matrix is definite.
  have hre : 0 < ∫ x, RCLike.re (star c ⬝ᵥ (M x *ᵥ c)) ∂μ := by
    rw [integral_pos_iff_support_of_nonneg_ae (hM.mono fun x hx =>
      (RCLike.nonneg_iff.mp (hx.dotProduct_mulVec_nonneg c)).1) hg.re]
    refine (pos_iff_ne_zero.mpr hpos).trans_le (measure_mono fun x hx => ?_)
    exact (RCLike.pos_iff.mp (hx.dotProduct_mulVec_pos hc)).1.ne'
  rw [integral_re hg, ← dotProduct_mulVec_integral hint, ← h, map_zero] at hre
  exact lt_irrefl 0 hre

-- This joint proof is internal; the two public conclusions below are the canonical API.
private theorem integral_positivity {α ι 𝕜 : Type*} [MeasurableSpace α] {μ : Measure α}
    [RCLike 𝕜] {M : α → Matrix ι ι 𝕜} (hM : ∀ᵐ x ∂μ, (M x).PosSemidef)
    (hint : ∀ i j, Integrable (fun x => M x i j) μ) :
    (Matrix.of fun i j => ∫ x, M x i j ∂μ).PosSemidef ∧
      (μ {x | (M x).PosDef} ≠ 0 → (Matrix.of fun i j => ∫ x, M x i j ∂μ).PosDef) := by
  -- Both properties can be tested on the same finite principal submatrices.
  suffices ∀ s : Finset ι,
      ((Matrix.of fun i j => ∫ x, M x i j ∂μ).submatrix (↑) (↑) : Matrix s s 𝕜).PosSemidef ∧
        (μ {x | (M x).PosDef} ≠ 0 →
          ((Matrix.of fun i j => ∫ x, M x i j ∂μ).submatrix (↑) (↑) : Matrix s s 𝕜).PosDef) by
    exact ⟨Matrix.posSemidef_iff_submatrix_finset.mpr fun s => (this s).1,
      fun hpos => Matrix.posDef_iff_submatrix_finset.mpr fun s => (this s).2 hpos⟩
  intro s
  -- State the entrywise form of `submatrix_map` for the finite-matrix argument.
  have hsub :
      (Matrix.of fun i j => ∫ x, M x i j ∂μ).submatrix (fun i : s => (i : ι))
          (fun i : s => (i : ι)) =
        (Matrix.of fun i j => ∫ x, (M x).submatrix (↑) (↑) i j ∂μ : Matrix s s 𝕜) :=
    Matrix.submatrix_map (fun f : α → 𝕜 => ∫ x, f x ∂μ) _ _
      (Matrix.of fun i j x => M x i j)
  rw [hsub]
  have hint' (i j : s) : Integrable (fun x => (M x).submatrix (↑) (↑) i j) μ := by
    simpa only [Matrix.submatrix_apply] using hint i j
  obtain ⟨hsemi, hdef⟩ := integral_positivity_of_finite
    (hM.mono fun x hx => hx.submatrix ((↑) : s → ι)) hint'
  refine ⟨hsemi, fun hpos => hdef ?_⟩
  exact ne_zero_of_lt (lt_of_lt_of_le (pos_iff_ne_zero.mpr hpos)
    (measure_mono fun x hx => hx.submatrix Subtype.coe_injective))

/-- The **entrywise integral of positive-semidefinite matrices** is positive semidefinite: if
`M x` is positive semidefinite for almost every `x` and every entry of `M` is integrable, then the
matrix of entrywise integrals is positive semidefinite. The index type may be infinite. -/
theorem posSemidef_integral {α ι 𝕜 : Type*} [MeasurableSpace α] {μ : Measure α}
    [RCLike 𝕜] {M : α → Matrix ι ι 𝕜} (hM : ∀ᵐ x ∂μ, (M x).PosSemidef)
    (hint : ∀ i j, Integrable (fun x => M x i j) μ) :
    (Matrix.of fun i j => ∫ x, M x i j ∂μ).PosSemidef :=
  (integral_positivity hM hint).1

/-- The **entrywise integral of positive-definite matrices** is positive definite: if `M x` is
positive semidefinite for almost every `x`, positive definite for `x` in a set of nonzero measure,
and every entry of `M` is integrable, then the matrix of entrywise integrals is positive
definite. The index type may be infinite. -/
theorem posDef_integral {α ι 𝕜 : Type*} [MeasurableSpace α] {μ : Measure α}
    [RCLike 𝕜] {M : α → Matrix ι ι 𝕜} (hM : ∀ᵐ x ∂μ, (M x).PosSemidef)
    (hint : ∀ i j, Integrable (fun x => M x i j) μ) (hpos : μ {x | (M x).PosDef} ≠ 0) :
    (Matrix.of fun i j => ∫ x, M x i j ∂μ).PosDef :=
  (integral_positivity hM hint).2 hpos

end TauCeti
