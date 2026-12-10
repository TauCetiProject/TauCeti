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
moments, such as the connection matrices of a homomorphism density.

## Main results

* `TauCeti.sum_sum_mul_integral_nonneg` — if `∑ a b, R a b * f a b x` is nonnegative for almost
  every `x`, for a fixed finite matrix `R` and integrable `f a b`, then so is
  `∑ a b, R a b * ∫ f a b`.
* `TauCeti.posSemidef_integral` — the entrywise integral of an a.e. positive-semidefinite family of
  finite matrices over an `RCLike` field with integrable entries is positive semidefinite.

## References

* The statement of `TauCeti.sum_sum_mul_integral_nonneg` is that of
  `New.Floors.sum_sum_mul_integral_nonneg` in the folder `grh` of
  https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207.
-/

public section

namespace TauCeti

open Matrix MeasureTheory
open scoped ComplexOrder

/-- **Nonnegativity of a matrix pairing passes to integrals.** For a finite matrix `R` over an
`RCLike` field and integrable functions `f a b`, if `∑ a b, R a b * f a b x` is nonnegative (a
nonnegative real) for almost every `x`, then so is `∑ a b, R a b * ∫ f a b`. -/
theorem sum_sum_mul_integral_nonneg {α ι κ 𝕜 : Type*} [MeasurableSpace α] {μ : Measure α}
    [Fintype ι] [Fintype κ] [RCLike 𝕜] (R : Matrix ι κ 𝕜) {f : ι → κ → α → 𝕜}
    (hf : ∀ a b, Integrable (f a b) μ) (h : ∀ᵐ x ∂μ, 0 ≤ ∑ a, ∑ b, R a b * f a b x) :
    0 ≤ ∑ a, ∑ b, R a b * ∫ x, f a b x ∂μ := by
  -- the pairing commutes with the integral
  have hint : ∫ x, ∑ a, ∑ b, R a b * f a b x ∂μ = ∑ a, ∑ b, R a b * ∫ x, f a b x ∂μ := by
    rw [integral_finsetSum _ fun a _ =>
      integrable_finsetSum _ fun b _ => (hf a b).const_mul (R a b)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum _ fun b _ => (hf a b).const_mul (R a b)]
    simp only [integral_const_mul]
  exact hint ▸ integral_nonneg_of_ae h

/-- The **entrywise integral of positive-semidefinite matrices** is positive semidefinite: if
`M x` is positive semidefinite for almost every `x` and every entry of `M` is integrable, then the
matrix of entrywise integrals is positive semidefinite. -/
theorem posSemidef_integral {α ι 𝕜 : Type*} [MeasurableSpace α] {μ : Measure α} [Finite ι]
    [RCLike 𝕜] {M : α → Matrix ι ι 𝕜} (hM : ∀ᵐ x ∂μ, (M x).PosSemidef)
    (hint : ∀ i j, Integrable (fun x => M x i j) μ) :
    (Matrix.of fun i j => ∫ x, M x i j ∂μ).PosSemidef := by
  have := Fintype.ofFinite ι
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun c => ?_
  · refine Matrix.IsHermitian.ext fun i j => ?_
    rw [Matrix.of_apply, Matrix.of_apply, RCLike.star_def, ← integral_conj]
    exact integral_congr_ae (hM.mono fun x hx => hx.isHermitian.apply i j)
  · -- the quadratic form of `N` is the pairing of `N` with the matrix `star (c i) * c j`
    have hquad (N : Matrix ι ι 𝕜) :
        star c ⬝ᵥ (N *ᵥ c) = ∑ i, ∑ j, star (c i) * c j * N i j := by
      rw [dot_mulVec_eq_sum_sum, Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_right_comm _ _ _
    rw [hquad]
    simpa using sum_sum_mul_integral_nonneg (Matrix.of fun i j => star (c i) * c j) hint
      (hM.mono fun x hx => by simpa [hquad] using hx.dotProduct_mulVec_nonneg c)

end TauCeti
