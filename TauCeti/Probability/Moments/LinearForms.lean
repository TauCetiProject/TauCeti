/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Moments.Sample.Mean

/-!
# Second moments of linear forms in independent variables

The second moment of a linear form in pairwise independent centred square-integrable variables is
the sum of their second moments weighted by the squared absolute values of the coefficients. This is
Bienaymé's identity `TauCeti.integral_norm_sum_sq_of_pairwise_indepFun` for the weighted variables.
For a real random matrix `A` it gives the second moment `∑ⱼ xⱼ² E[Aᵢⱼ²]` of the linear form
`Aᵢ ⬝ᵥ x` of a row with pairwise independent centred square-integrable entries.

## Main results

* `TauCeti.integral_norm_sum_star_mul_sq_of_pairwise_indepFun`: the second moment of a linear form
  in the conjugates of real or complex variables.
* `TauCeti.integral_sq_sum_mul_of_pairwise_indepFun`: the second moment of a linear form in real
  variables.
* `TauCeti.integral_matrix_dotProduct_sq_of_pairwise_indepFun`: the second moment of a linear form
  of a row of a real random matrix.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Matrix

namespace TauCeti

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- For pairwise independent centered square-integrable real or complex variables `Z i`, `i ∈ s`,
the second moment of `∑ i ∈ s, star (Z i) * a i` is `∑ i ∈ s, ‖a i‖ ^ 2 * E‖Z i‖ ^ 2`. -/
theorem integral_norm_sum_star_mul_sq_of_pairwise_indepFun {𝕜 : Type*} [RCLike 𝕜]
    [MeasurableSpace 𝕜] [BorelSpace 𝕜] {s : Finset ι} {Z : ι → Ω → 𝕜}
    (hZ : ∀ i ∈ s, MemLp (Z i) 2 μ) (hmean : ∀ i ∈ s, ∫ ω, Z i ω ∂μ = 0)
    (hind : Set.Pairwise ↑s fun i j ↦ Z i ⟂ᵢ[μ] Z j) (a : ι → 𝕜) :
    ∫ ω, ‖∑ i ∈ s, star (Z i ω) * a i‖ ^ 2 ∂μ = ∑ i ∈ s, ‖a i‖ ^ 2 * ∫ ω, ‖Z i ω‖ ^ 2 ∂μ := by
  rw [integral_norm_sum_sq_of_pairwise_indepFun (X := fun i ω ↦ star (Z i ω) * a i)
    (fun i hi ↦ (hZ i hi).star.mul_const _)
    (fun i hi ↦ by simp [integral_mul_const, integral_conj, hmean i hi])
    fun i hi j hj hij ↦ (hind hi hj hij).comp (φ := fun z ↦ star z * a i)
      (ψ := fun z ↦ star z * a j) (by fun_prop) (by fun_prop)]
  simp only [norm_mul, norm_star, mul_pow, integral_mul_const, mul_comm]

/-- The second moment of a linear form in pairwise independent centered coordinates is the
sum of the coordinate second moments weighted by the squared coefficients. -/
theorem integral_sq_sum_mul_of_pairwise_indepFun {s : Finset ι}
    {X : ι → Ω → ℝ} (hX : ∀ i ∈ s, MemLp (X i) 2 μ) (hmean : ∀ i ∈ s, ∫ ω, X i ω ∂μ = 0)
    (hind : Set.Pairwise ↑s fun i j ↦ X i ⟂ᵢ[μ] X j) (a : ι → ℝ) :
    ∫ ω, (∑ i ∈ s, a i * X i ω) ^ 2 ∂μ = ∑ i ∈ s, a i ^ 2 * ∫ ω, X i ω ^ 2 ∂μ := by
  simpa only [star_trivial, Real.norm_eq_abs, sq_abs, mul_comm] using
    integral_norm_sum_star_mul_sq_of_pairwise_indepFun hX hmean hind a

/-- If the entries of row `i` of a random matrix are pairwise independent, centered and
square-integrable, then the second moment of a linear form `A_i ⬝ᵥ x` of this row is
`∑ j, x j ^ 2 * E[A_ij²]`. The other rows are arbitrary. -/
theorem integral_matrix_dotProduct_sq_of_pairwise_indepFun {m n : Type*} [Fintype n]
    {A : Ω → Matrix m n ℝ} (i : m) (hL2 : ∀ j, MemLp (fun ω ↦ A ω i j) 2 μ)
    (hmean : ∀ j, ∫ ω, A ω i j ∂μ = 0)
    (hind : Pairwise fun j k ↦ (fun ω ↦ A ω i j) ⟂ᵢ[μ] fun ω ↦ A ω i k) (x : n → ℝ) :
    ∫ ω, (A ω i ⬝ᵥ x) ^ 2 ∂μ = ∑ j, x j ^ 2 * ∫ ω, A ω i j ^ 2 ∂μ := by
  simp only [dotProduct, mul_comm (A _ _ _) (x _)]
  exact integral_sq_sum_mul_of_pairwise_indepFun (fun j _ ↦ hL2 j) (fun j _ ↦ hmean j)
    (fun _ _ _ _ hjk ↦ hind hjk) x

end TauCeti
