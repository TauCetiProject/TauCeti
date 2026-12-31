/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Malliavin.Derivative.Basic
public import TauCeti.Probability.Malliavin.OrnsteinUhlenbeck
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.Probability.Distributions.Gaussian.Stein.SmartPath
import TauCeti.Probability.Malliavin.IntegrationByParts

/-!
# Multivariate normal approximation on a Gaussian space

Let `W` be an isonormal Gaussian process on a complete real inner product space `H`, with Malliavin
derivative `D` and pseudo-inverse `L⁻¹` of the Ornstein–Uhlenbeck generator, and let
`F₁, …, F_d ∈ 𝔻^{1,2}` be centred. By Malliavin integration by parts
(`TauCeti.IsIsonormal.integral_mul_comp_euclidean`), the random matrix `⟪DFⱼ, -DL⁻¹Fᵢ⟫` is a Stein
kernel of the vector `F = (F₁, …, F_d)`. The smart path bound
`TauCeti.Probability.abs_integral_sub_multivariateGaussian_le_of_steinKernel` then compares the law
of `F` with a centred Gaussian law `N(0, C)`, whose covariance may be singular.

## Main results

* `TauCeti.IsIsonormal.abs_integral_sub_multivariateGaussian_le`: for `h` of class `C²` with second
  partial derivatives bounded by `K`,
  `|E h(F) - ∫ h dN(0, C)| ≤ (K / 2) ∑ᵢⱼ E|Cᵢⱼ - ⟪DFⱼ, -DL⁻¹Fᵢ⟫|`.

## References

* I. Nourdin, G. Peccati, *Normal Approximations with Malliavin Calculus*, Cambridge University
  Press, 2012, Theorem 6.1.2, pp. 117–118.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace TauCeti

variable {Ω H : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {W : H → Ω → ℝ}

namespace IsIsonormal

/-- **The multivariate smart path bound.** For an isonormal process on a complete `H`, let
`F₁, …, F_d ∈ 𝔻^{1,2}` be centred, `C` a positive semidefinite `d × d` matrix and `h : ℝᵈ → ℝ` of
class `C²` with every second partial derivative bounded by `K`. Then
`|E h(F) - ∫ h dN(0, C)| ≤ (K / 2) ∑ᵢⱼ E|Cᵢⱼ - ⟪DFⱼ, -DL⁻¹Fᵢ⟫|`
(Nourdin–Peccati, Theorem 6.1.2). -/
theorem abs_integral_sub_multivariateGaussian_le (hW : IsIsonormal W P) {d : ℕ}
    {F : Fin d → Lp ℝ 2 P} (hF : ∀ i, F i ∈ sobolev12 W P) (hF0 : ∀ i, ∫ ω, F i ω ∂P = 0)
    {C : Matrix (Fin d) (Fin d) ℝ} (hC : C.PosSemidef) {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : ContDiff ℝ 2 h) {K : ℝ}
    (hK : ∀ x i j, |iteratedFDeriv ℝ 2 h x
      ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]| ≤ K) :
    |∫ ω, h (WithLp.toLp 2 fun i ↦ F i ω) ∂P - ∫ x, h x ∂multivariateGaussian 0 C| ≤
      K / 2 * ∑ i, ∑ j, ∫ ω, |C i j - ⟪malliavinDeriv W P (F j) ω,
        -malliavinDeriv W P (ouPseudoInverse W P (F i)) ω⟫| ∂P := by
  have := hW.isProbabilityMeasure
  refine Probability.abs_integral_sub_multivariateGaussian_le_of_steinKernel
    (MemLp.of_eval_piLp fun i ↦ Lp.memLp (F i)).aestronglyMeasurable
    (fun i j ↦ ?_) (fun φ hφ hφ' i ↦ ?_) hC hh hK
  · simpa only [inner_neg_right, Pi.neg_def] using (L2.integrable_inner (𝕜 := ℝ) _ _).neg
  · simp_rw [hW.integral_mul_comp_euclidean hF hφ hφ', hF0, zero_mul, zero_add, mul_comm]

end IsIsonormal

end TauCeti
