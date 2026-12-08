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

/-- The **entrywise integral of positive-semidefinite matrices** is positive semidefinite: if
`M x` is positive semidefinite for almost every `x` and every entry of `M` is integrable, then the
matrix of entrywise integrals is positive semidefinite. The index type may be infinite. -/
theorem posSemidef_integral {α ι 𝕜 : Type*} [MeasurableSpace α] {μ : Measure α}
    [RCLike 𝕜] {M : α → Matrix ι ι 𝕜} (hM : ∀ᵐ x ∂μ, (M x).PosSemidef)
    (hint : ∀ i j, Integrable (fun x => M x i j) μ) :
    (Matrix.of fun i j => ∫ x, M x i j ∂μ).PosSemidef := by
  -- It suffices to treat the finite principal submatrices.
  refine Matrix.posSemidef_iff_submatrix_finset.mpr fun s => ?_
  -- State the entrywise form of `submatrix_map` for the subsequent integral rewrites.
  have hsub :
      (Matrix.of fun i j => ∫ x, M x i j ∂μ).submatrix (fun i : s => (i : ι))
          (fun i : s => (i : ι)) =
        (Matrix.of fun i j => ∫ x, (M x).submatrix (↑) (↑) i j ∂μ : Matrix s s 𝕜) :=
    Matrix.submatrix_map (fun f : α → 𝕜 => ∫ x, f x ∂μ) _ _
      (Matrix.of fun i j x => M x i j)
  rw [hsub]
  replace hM : ∀ᵐ x ∂μ, ((M x).submatrix (↑) (↑) : Matrix s s 𝕜).PosSemidef :=
    hM.mono fun x hx => hx.submatrix _
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun c => ?_
  · refine Matrix.IsHermitian.ext fun i j => ?_
    rw [Matrix.of_apply, Matrix.of_apply, RCLike.star_def, ← integral_conj]
    exact integral_congr_ae (hM.mono fun x hx => hx.isHermitian.apply i j)
  · have hint' (i j : s) : Integrable (fun x => (M x).submatrix (↑) (↑) i j) μ := hint i j
    rw [dotProduct_mulVec_integral hint']
    exact integral_nonneg_of_ae (hM.mono fun x hx => hx.dotProduct_mulVec_nonneg c)

/-- The **entrywise integral of positive-definite matrices** is positive definite: if `M x` is
positive semidefinite for almost every `x`, positive definite for `x` in a set of nonzero measure,
and every entry of `M` is integrable, then the matrix of entrywise integrals is positive
definite. The index type may be infinite. -/
theorem posDef_integral {α ι 𝕜 : Type*} [MeasurableSpace α] {μ : Measure α}
    [RCLike 𝕜] {M : α → Matrix ι ι 𝕜} (hM : ∀ᵐ x ∂μ, (M x).PosSemidef)
    (hint : ∀ i j, Integrable (fun x => M x i j) μ) (hpos : μ {x | (M x).PosDef} ≠ 0) :
    (Matrix.of fun i j => ∫ x, M x i j ∂μ).PosDef := by
  have hsemi := posSemidef_integral hM hint
  -- It suffices to treat the finite principal submatrices.
  refine Matrix.posDef_iff_submatrix_finset.mpr fun s => ?_
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (hsemi.submatrix _).isHermitian fun c hc => ?_
  refine lt_of_le_of_ne ((hsemi.submatrix _).dotProduct_mulVec_nonneg c) fun h => ?_
  -- State the entrywise form of `submatrix_map` for the subsequent integral rewrites.
  have hsub :
      (Matrix.of fun i j => ∫ x, M x i j ∂μ).submatrix (fun i : s => (i : ι))
          (fun i : s => (i : ι)) =
        (Matrix.of fun i j => ∫ x, (M x).submatrix (↑) (↑) i j ∂μ : Matrix s s 𝕜) :=
    Matrix.submatrix_map (fun f : α → 𝕜 => ∫ x, f x ∂μ) _ _
      (Matrix.of fun i j x => M x i j)
  rw [hsub] at h
  have hint' (i j : s) : Integrable (fun x => (M x).submatrix (↑) (↑) i j) μ := hint i j
  have hg := integrable_dotProduct_mulVec hint' (star c) c
  -- The real part of the quadratic form is nonnegative, and positive where `M x` is definite.
  have hre : 0 < ∫ x, RCLike.re (star c ⬝ᵥ ((M x).submatrix (↑) (↑) *ᵥ c)) ∂μ := by
    rw [integral_pos_iff_support_of_nonneg_ae (hM.mono fun x hx =>
      (RCLike.nonneg_iff.mp ((hx.submatrix _).dotProduct_mulVec_nonneg c)).1) hg.re]
    refine (pos_iff_ne_zero.mpr hpos).trans_le (measure_mono fun x hx => ?_)
    exact (RCLike.pos_iff.mp
      ((hx.submatrix Subtype.coe_injective).dotProduct_mulVec_pos hc)).1.ne'
  rw [integral_re hg, ← dotProduct_mulVec_integral hint', ← h, map_zero] at hre
  exact lt_irrefl 0 hre

end TauCeti
