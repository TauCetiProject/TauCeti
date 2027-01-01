/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Stein.Multivariate
public import TauCeti.Probability.Malliavin.IntegrationByParts
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# The multivariate Malliavin–Stein bound

For a centred vector of Gaussian functionals `F`, Malliavin integration by parts provides
the random matrix with entries `⟪DFⱼ, −DL⁻¹Fᵢ⟫` in the multivariate Stein identity.
`TauCeti.IsIsonormal.abs_integral_sub_multivariateGaussian_le` bounds the error of Gaussian
approximation for smooth tests by the mean absolute differences between these entries and
the target covariances. In particular, the bound applies to sine and cosine tests for
joint convergence in distribution.

## References

* I. Nourdin and G. Peccati, *Normal Approximations with Malliavin Calculus*, Cambridge
  University Press, 2012, Theorem 6.1.2, pp. 117–118.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace TauCeti.IsIsonormal

variable {Ω H : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {W : H → Ω → ℝ}

/-- **Multivariate smart-path bound.** For centred components in `𝔻^{1,2}` and a `C²` test
function whose second partial derivatives are bounded by `K`, the error relative to
`N(0, C)` is at most `K / 2` times the sum of the mean absolute discrepancies of the
random entries `⟪DFⱼ, −DL⁻¹Fᵢ⟫` from `C i j`. The covariance may be singular. -/
theorem abs_integral_sub_multivariateGaussian_le (hW : IsIsonormal W P) {d : ℕ}
    {F : Fin d → Lp ℝ 2 P} (hF : ∀ i, F i ∈ sobolev12 W P) (hF0 : ∀ i, ∫ ω, F i ω ∂P = 0)
    {C : Matrix (Fin d) (Fin d) ℝ} (hC : C.PosSemidef) {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : ContDiff ℝ 2 h) {K : ℝ}
    (hK : ∀ x i j, |iteratedFDeriv ℝ 2 h x
      ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]| ≤ K) :
    |(∫ ω, h (WithLp.toLp 2 fun i ↦ F i ω) ∂P) - ∫ x, h x ∂multivariateGaussian 0 C| ≤
      K / 2 * ∑ i, ∑ j, ∫ ω, |C i j - ⟪malliavinDeriv W P (F j) ω,
        -malliavinDeriv W P (ouPseudoInverse W P (F i)) ω⟫| ∂P := by
  have := hW.isProbabilityMeasure
  have hX : MemLp (fun ω ↦ (WithLp.toLp 2 fun i ↦ F i ω : EuclideanSpace ℝ (Fin d))) 2 P :=
    memLp_piLp_iff.2 fun i ↦ Lp.memLp (F i)
  refine hX.abs_integral_sub_multivariateGaussian_le_of_stein_identity hC
    (τ := fun i j ω ↦ ⟪malliavinDeriv W P (F j) ω,
      -malliavinDeriv W P (ouPseudoInverse W P (F i)) ω⟫) ?_ ?_ hh hK
  · intro i j
    simp only [inner_neg_right]
    exact (L2.integrable_inner (𝕜 := ℝ) _ _).neg
  · intro i φ hφ hφ'
    simpa only [hF0, zero_mul, zero_add, WithLp.ofLp_toLp] using
      hW.integral_mul_comp_euclidean (G := F i) hF hφ hφ'

end TauCeti.IsIsonormal
