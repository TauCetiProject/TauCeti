/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# The first-order condition of ridge regression in an inner product space

Let `φ : ι → H` be finitely many vectors of a real inner product space, `v : ι → ℝ` targets and
`c, λ ≥ 0`. The ridge objective

`J(f) = c ∑ᵢ (vᵢ - ⟪f, φᵢ⟫)² + λ ‖f‖²`

is a convex quadratic function of `f`, and

`J(f + h) = J(f) + 2 ⟪λ f - c ∑ᵢ (vᵢ - ⟪f, φᵢ⟫) φᵢ, h⟫ + c ∑ᵢ ⟪h, φᵢ⟫² + λ ‖h‖²`.

So a vector `f` at which the gradient vanishes, `λ f = c ∑ᵢ (vᵢ - ⟪f, φᵢ⟫) φᵢ`, minimizes `J` over
the whole space. With `c = n⁻¹` this is the normal equation of kernel ridge regression, whose
solutions lie in the span of the `φᵢ` when `λ > 0`.

## Main results

* `TauCeti.isMinOn_mul_sum_sub_inner_sq_add_mul_norm_sq`: a stationary point of the ridge
  objective is a global minimizer.
-/

public section

open Set
open scoped InnerProductSpace

namespace TauCeti

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype ι]

/-- **The first-order condition of ridge regression.** For vectors `φ i` and targets `v i` and
weights `c, λ ≥ 0`, a vector `f` with `λ f = c ∑ᵢ (vᵢ - ⟪f, φᵢ⟫) φᵢ` minimizes the ridge
objective `f' ↦ c ∑ᵢ (vᵢ - ⟪f', φᵢ⟫)² + λ ‖f'‖²` over the whole space. -/
theorem isMinOn_mul_sum_sub_inner_sq_add_mul_norm_sq (φ : ι → H) (v : ι → ℝ) {c lam : ℝ}
    (hc : 0 ≤ c) (hlam : 0 ≤ lam) {f : H}
    (hf : lam • f = c • ∑ i, (v i - ⟪f, φ i⟫_ℝ) • φ i) :
    IsMinOn (fun f' : H ↦ c * ∑ i, (v i - ⟪f', φ i⟫_ℝ) ^ 2 + lam * ‖f'‖ ^ 2) univ f := by
  refine isMinOn_iff.2 fun f' _ ↦ ?_
  obtain ⟨h, rfl⟩ : ∃ h, f' = f + h := ⟨f' - f, by abel⟩
  -- The cross term vanishes by the first-order condition.
  have hcross : c * ∑ i, (v i - ⟪f, φ i⟫_ℝ) * ⟪h, φ i⟫_ℝ = lam * ⟪f, h⟫_ℝ := by
    have := congrArg (fun g ↦ ⟪g, h⟫_ℝ) hf
    simp only [real_inner_smul_left, sum_inner] at this
    rw [this]
    exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm (φ i) h])
  have hsq : ∑ i, (v i - ⟪f + h, φ i⟫_ℝ) ^ 2 = ∑ i, (v i - ⟪f, φ i⟫_ℝ) ^ 2 -
      2 * ∑ i, (v i - ⟪f, φ i⟫_ℝ) * ⟪h, φ i⟫_ℝ + ∑ i, ⟪h, φ i⟫_ℝ ^ 2 := by
    simp only [inner_add_left, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hnonneg : 0 ≤ ∑ i, ⟪h, φ i⟫_ℝ ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  rw [hsq, norm_add_sq_real]
  nlinarith [mul_nonneg hc hnonneg, mul_nonneg hlam (sq_nonneg ‖h‖)]

end TauCeti
