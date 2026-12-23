/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Distributions.Gaussian.QuadraticForm.Basic

/-!
# Normalizing a quadratic exponential

When recovering a joint density from Gaussian full conditionals, the log density is determined
up to an additive constant before the candidate precision matrix is known to be positive
definite. For a real symmetric matrix `Q`, `Matrix.IsHermitian.integrable_exp_neg_inner_div_two_iff`
shows that integrability forces precisely this condition. We apply
`TauCeti.Probability.mem_integrableExpSet_inner_toEuclideanLin_multivariateGaussian_iff`
to the quadratic form of `1 - Q` under the standard Gaussian, whose density supplies the
missing factor `exp (-‖x‖² / 2)` up to a constant.

`Matrix.IsHermitian.lintegral_ofReal_mul_exp_neg_dotProduct_mulVec_div_two_eq_one_iff` gives the
corresponding criterion in coordinates, including the unique normalizing constant. It uses
the lower integral so that divergence is distinguished from zero mass.

## References

* H. Rue and L. Held, *Gaussian Markov Random Fields: Theory and Applications*, Chapman &
  Hall/CRC, 2005, Theorem 2.6, pp. 28–29.
-/

public section

open MeasureTheory ProbabilityTheory Real TauCeti.Probability
open scoped ENNReal Matrix MatrixOrder RealInnerProductSpace

namespace Matrix.IsHermitian

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Q : Matrix ι ι ℝ}

/-- The quadratic exponential with symmetric precision candidate `Q` is Lebesgue integrable
if and only if `Q` is positive definite, for any choice of centre `m`. -/
theorem integrable_exp_neg_inner_div_two_iff (hQ : Q.IsHermitian) (m : EuclideanSpace ℝ ι) :
    Integrable (fun x ↦ exp (-⟪x - m, Q.toEuclideanLin (x - m)⟫ / 2)) ↔ Q.PosDef := by
  have h := mem_integrableExpSet_inner_toEuclideanLin_multivariateGaussian_iff 1
    (Matrix.isHermitian_one.sub hQ) (1 / 2)
  simp only [integrableExpSet, Set.mem_ofPred_eq, CFC.sqrt_one, one_mul, mul_one,
    mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0), one_smul, sub_sub_cancel] at h
  rw [multivariateGaussian_eq_tilted Matrix.PosDef.one,
    integrable_tilted_iff (integrable_exp_neg_inner_div_two Matrix.PosDef.one 0)] at h
  have hcancel (x : EuclideanSpace ℝ ι) :
      -⟪x, (1 : Matrix ι ι ℝ).toEuclideanLin x⟫ / 2 +
          1 / 2 * ⟪x, (1 - Q).toEuclideanLin x⟫ = -⟪x, Q.toEuclideanLin x⟫ / 2 := by
    rw [map_sub, LinearMap.sub_apply, inner_sub_right]
    ring
  simp only [sub_zero, inv_one, smul_eq_mul, ← exp_add, hcancel] at h
  exact ((measurePreserving_sub_right volume m).integrable_comp
    (g := fun x ↦ exp (-⟪x, Q.toEuclideanLin x⟫ / 2)) (by fun_prop)).trans h

/-- A constant times a quadratic exponential in coordinates has unit mass exactly when the
symmetric matrix `Q` is positive definite and the constant is the Gaussian prefactor for
covariance `Q⁻¹`. No sign assumption on the constant is needed. -/
theorem lintegral_ofReal_mul_exp_neg_dotProduct_mulVec_div_two_eq_one_iff
    (hQ : Q.IsHermitian) (μ : ι → ℝ) (c : ℝ) :
    (∫⁻ x, ENNReal.ofReal (c * exp (-((x - μ) ⬝ᵥ Q *ᵥ (x - μ)) / 2))) = 1 ↔
      Q.PosDef ∧ c = (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * Q⁻¹.det ^ (-(1 : ℝ) / 2) := by
  let m : EuclideanSpace ℝ ι := WithLp.toLp 2 μ
  let f := fun x ↦ exp (-⟪x - m, Q.toEuclideanLin (x - m)⟫ / 2)
  have hf (x) : 0 ≤ f x := (exp_pos _).le
  have hmass : (∫⁻ x, ENNReal.ofReal (c * exp (-((x - μ) ⬝ᵥ Q *ᵥ (x - μ)) / 2))) =
      ENNReal.ofReal c * ∫⁻ x, ENNReal.ofReal (f x) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← (PiLp.volume_preserving_toLp ι).lintegral_comp (by unfold f; fun_prop)]
    refine lintegral_congr fun x ↦ ?_
    rw [ENNReal.ofReal_mul' (exp_pos _).le]
    dsimp only [f, m]
    rw [← WithLp.toLp_sub, real_inner_comm, Matrix.inner_toEuclideanLin_toLp_eq_dotProduct_mulVec]
  rw [hmass]
  by_cases hp : Q.PosDef
  · have hint : Integrable f := (integrable_exp_neg_inner_div_two_iff hQ m).2 hp
    have hval := integral_exp_neg_inner_div_two hp.inv m
    rw [Matrix.nonsing_inv_nonsing_inv Q hp.det_pos.ne'.isUnit] at hval
    have := hp.inv.det_pos
    rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall hf),
      ← ENNReal.ofReal_mul' (integral_nonneg hf), ENNReal.ofReal_eq_one, hval,
      mul_inv_eq_one₀ (by positivity), and_iff_right hp]
  · have hn : ¬Integrable f := (integrable_exp_neg_inner_div_two_iff hQ m).not.mpr hp
    simp only [hp, false_and, iff_false]
    intro heq
    apply_fun ENNReal.toReal at heq
    rw [ENNReal.toReal_mul, ← integral_eq_lintegral_of_nonneg_ae (.of_forall hf)
      (by unfold f; fun_prop), integral_undef hn] at heq
    simp at heq

end Matrix.IsHermitian
