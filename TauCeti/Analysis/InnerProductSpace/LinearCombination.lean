/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import TauCeti.Algebra.Order.BigOperators.Ring.Finset
import TauCeti.Analysis.InnerProductSpace.OrthogonalGeometry

/-!
# Comparing linear combinations by their Gram kernels

Two families with the same pairwise inner products give linear combinations with the same
pairwise inner products, hence of the same norm, when supplied with the same finitely supported
coefficients. This comparison applies in seminormed inner product spaces and is useful for
comparing realizations of a positive-definite kernel before constructing an isometry between
their closed spans.

In a real inner product space, the squared norm of a linear combination `g = ∑ sᵢ aᵢ` is
`∑ sᵢ ⟪g, aᵢ⟫` (`Finset.norm_sum_smul_sq`). So for nonnegative coefficients, `g` vanishes as soon
as `∑ sᵢ ⟪g, aᵢ⟫² = 0` (`Finset.sum_smul_eq_zero_of_sum_mul_inner_sq_eq_zero`).
-/

public section

open InnerProductSpace

namespace Finsupp

variable {𝕜 α E F : Type*} [RCLike 𝕜]
  [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [SeminormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- Families with equal pairwise inner products give linear combinations with equal inner
products for the same finitely supported coefficients. -/
theorem inner_linearCombination_eq_of_inner_eq (f g : α →₀ 𝕜) {φ : α → E} {ψ : α → F}
    (h : ∀ a b, ⟪φ a, φ b⟫_𝕜 = ⟪ψ a, ψ b⟫_𝕜) :
    ⟪linearCombination 𝕜 φ f, linearCombination 𝕜 φ g⟫_𝕜 =
      ⟪linearCombination 𝕜 ψ f, linearCombination 𝕜 ψ g⟫_𝕜 := by
  simp only [TauCeti.inner_linearCombination_linearCombination, h]

/-- Families with equal pairwise inner products give linear combinations of equal norm
for the same finitely supported coefficients. -/
theorem norm_linearCombination_eq_of_inner_eq (f : α →₀ 𝕜) {φ : α → E} {ψ : α → F}
    (h : ∀ a b, ⟪φ a, φ b⟫_𝕜 = ⟪ψ a, ψ b⟫_𝕜) :
    ‖linearCombination 𝕜 φ f‖ = ‖linearCombination 𝕜 ψ f‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := 𝕜), norm_eq_sqrt_re_inner (𝕜 := 𝕜),
    inner_linearCombination_eq_of_inner_eq f f h]

end Finsupp

namespace Finset

variable {ι E : Type*}

/-- The squared norm of a real linear combination `g = ∑ sᵢ aᵢ` is `∑ sᵢ ⟪g, aᵢ⟫`. -/
theorem norm_sum_smul_sq [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] (T : Finset ι)
    (a : ι → E) (s : ι → ℝ) :
    ‖∑ i ∈ T, s i • a i‖ ^ 2 = ∑ i ∈ T, s i * ⟪∑ j ∈ T, s j • a j, a i⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, inner_sum]
  simp only [inner_smul_right]

/-- A real linear combination `g = ∑ sᵢ aᵢ` with nonnegative coefficients vanishes as soon as
`∑ sᵢ ⟪g, aᵢ⟫² = 0`. -/
theorem sum_smul_eq_zero_of_sum_mul_inner_sq_eq_zero [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {T : Finset ι} {a : ι → E} {s : ι → ℝ} (hs : ∀ i ∈ T, 0 ≤ s i)
    (h : ∑ i ∈ T, s i * ⟪∑ j ∈ T, s j • a j, a i⟫_ℝ ^ 2 = 0) : ∑ i ∈ T, s i • a i = 0 := by
  have : ‖∑ i ∈ T, s i • a i‖ ^ 2 = 0 := by
    rw [norm_sum_smul_sq]
    exact sum_eq_zero (mul_eq_zero_of_sum_mul_sq_eq_zero hs h)
  simpa using this

end Finset
