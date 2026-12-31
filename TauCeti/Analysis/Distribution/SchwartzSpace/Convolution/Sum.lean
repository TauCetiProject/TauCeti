/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.Convolution

/-!
# Sums of convolutions of Schwartz functions

Let `k i` be complex-valued Schwartz functions on a finite-dimensional real inner product space and
let `h i` be Schwartz functions.

* `SchwartzMap.integral_norm_sum_convolution_sq_le`: `‖∑ i, k i ⋆ h i‖₂² ≤ C ∑ i, ‖h i‖₂²` if the
  Fourier transforms of the `k i` have a sum of squares bounded by `C`.
* `SchwartzMap.tsupport_sum_convolution_subset`: the support of such a sum if the `k i` and the
  `h i` are supported in balls.
-/

public section

open ContinuousLinearMap FourierTransform MeasureTheory Metric
open scoped Convolution SchwartzMap

namespace SchwartzMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **The `L²` bound for a sum of convolutions.** If the Fourier transforms of the Schwartz
functions `k i` satisfy `∑ i ∈ s, ‖𝓕 (k i) ξ‖ ^ 2 ≤ C` for every `ξ`, then
`‖∑ i ∈ s, k i ⋆ h i‖₂² ≤ C ∑ i ∈ s, ‖h i‖₂²` for all Schwartz functions `h i` with values in a
complex Hilbert space. -/
theorem integral_norm_sum_convolution_sq_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {ι : Type*} {s : Finset ι} {k : ι → 𝓢(E, ℂ)} {C : ℝ}
    (hk : ∀ ξ, ∑ i ∈ s, ‖𝓕 (k i) ξ‖ ^ 2 ≤ C) (h : ι → 𝓢(E, H)) :
    ∫ x, ‖(∑ i ∈ s, convolution (lsmul ℂ ℂ) (k i) (h i)) x‖ ^ 2 ≤
      C * ∑ i ∈ s, ∫ x, ‖h i x‖ ^ 2 := by
  have hF (ξ : E) : 𝓕 (∑ i ∈ s, convolution (lsmul ℂ ℂ) (k i) (h i)) ξ =
      ∑ i ∈ s, 𝓕 (k i) ξ • 𝓕 (h i) ξ := by
    simp only [FourierTransform.fourier_sum, fourier_convolution, sum_apply,
      pairing_apply_apply, lsmul_apply]
  have hi (i : ι) : Integrable fun ξ ↦ ‖𝓕 (h i) ξ‖ ^ 2 :=
    (memLp_two_iff_integrable_sq_norm (𝓕 (h i)).continuous.aestronglyMeasurable).1
      ((𝓕 (h i)).memLp 2 two_ne_zero)
  -- The Cauchy–Schwarz inequality at a point of the Fourier side.
  have hle (ξ : E) : ‖∑ i ∈ s, 𝓕 (k i) ξ • 𝓕 (h i) ξ‖ ^ 2 ≤ C * ∑ i ∈ s, ‖𝓕 (h i) ξ‖ ^ 2 :=
    calc ‖∑ i ∈ s, 𝓕 (k i) ξ • 𝓕 (h i) ξ‖ ^ 2
      _ ≤ (∑ i ∈ s, ‖𝓕 (k i) ξ‖ * ‖𝓕 (h i) ξ‖) ^ 2 := by
        gcongr
        exact norm_sum_le_of_le s fun i _ ↦ (norm_smul _ _).le
      _ ≤ (∑ i ∈ s, ‖𝓕 (k i) ξ‖ ^ 2) * ∑ i ∈ s, ‖𝓕 (h i) ξ‖ ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ C * ∑ i ∈ s, ‖𝓕 (h i) ξ‖ ^ 2 := by
        gcongr
        exact hk ξ
  rw [← integral_norm_sq_fourier]
  simp only [hF]
  refine (integral_mono_of_nonneg (.of_forall fun _ ↦ sq_nonneg _)
    ((integrable_finsetSum s fun i _ ↦ hi i).const_mul C) (.of_forall hle)).trans_eq ?_
  rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hi i]
  simp only [integral_norm_sq_fourier]

/-- Let the `h i` have values in a complex Banach space. If the `k i`, `i ∈ s`, are supported in
`closedBall 0 ρ` and the `h i`, `i ∈ s`, in `closedBall x₀ r`, then `∑ i ∈ s, k i ⋆ h i` has its
topological support in `closedBall x₀ (ρ + r)`. -/
theorem tsupport_sum_convolution_subset {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [CompleteSpace H] {ι : Type*} {s : Finset ι} {k : ι → 𝓢(E, ℂ)} {h : ι → 𝓢(E, H)} {x₀ : E}
    {ρ r : ℝ}
    (hk : ∀ i ∈ s, Function.support (k i) ⊆ closedBall 0 ρ)
    (hh : ∀ i ∈ s, Function.support (h i) ⊆ closedBall x₀ r) :
    tsupport (∑ i ∈ s, convolution (lsmul ℂ ℂ) (k i) (h i) : 𝓢(E, H)) ⊆
      closedBall x₀ (ρ + r) := by
  refine closure_minimal (fun x hx ↦ ?_) isClosed_closedBall
  rw [Function.mem_support, sum_apply] at hx
  obtain ⟨i, hi, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
  rw [convolution_apply] at hx
  obtain ⟨y, hy, z, hz, hyz⟩ := support_convolution_subset _ hx
  obtain rfl : y + z = x := hyz
  have hy' := mem_closedBall_zero_iff.1 (hk i hi hy)
  have hz' := mem_closedBall_iff_norm.1 (hh i hi hz)
  rw [mem_closedBall_iff_norm, add_sub_assoc]
  linarith [norm_add_le y (z - x₀)]

end SchwartzMap
