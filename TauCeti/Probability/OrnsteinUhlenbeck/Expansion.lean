/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.OrnsteinUhlenbeck.Hermite
public import TauCeti.Probability.OrnsteinUhlenbeck.Mehler
import TauCeti.Analysis.Normed.Ring.InfiniteSum
import TauCeti.Analysis.SpecialFunctions.Exp.Half
import TauCeti.Analysis.SpecialFunctions.Hermite.Mehler

/-!
# The Hermite expansion of Mehler's kernel

`TauCeti.Probability.hasSum_mehlerKernel` expands the transition density of the
Ornstein–Uhlenbeck semigroup relative to the standard Gaussian in its Hermite eigenfunctions.
The expansion holds pointwise, not just almost everywhere. The sum is unconditional over
all multi-indices, so it can also be grouped by total degree.

The one-dimensional input is Mehler's formula (DLMF 18.18.28), restated for the
probabilists' Hermite polynomials in
`TauCeti.hasSum_aeval_hermite_mul_aeval_hermite_mul_pow_div_factorial_of_abs_lt_one`.
`TauCeti.hasSum_prod_of_summable_norm` multiplies these absolutely convergent series.
-/

public section

namespace TauCeti.Probability

/-- **Mehler's formula**: at positive time `t`, the Hermite series with terms
`exp (-|α| t) H_α(x) H_α(y) / α!` sums absolutely to `mehlerKernel t x y`.
Here `|α|` is the total degree and `α!` is the product of the coordinate factorials. -/
theorem hasSum_mehlerKernel {ι : Type*} [Fintype ι] {t : ℝ} (ht : 0 < t)
    (x y : EuclideanSpace ℝ ι) :
    HasSum (fun α : ι → ℕ ↦ Real.exp (-((∑ i, α i : ℕ) : ℝ) * t) * hermiteProd α x *
      hermiteProd α y / ∏ i, ((α i).factorial : ℝ)) (mehlerKernel t x y) := by
  have hρ : |Real.exp (-t)| < 1 := by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
    exact neg_neg_of_pos ht
  have h (i : ι) :=
    hasSum_aeval_hermite_mul_aeval_hermite_mul_pow_div_factorial_of_abs_lt_one (x i) (y i) hρ
  convert hasSum_prod_of_summable_norm h (fun i ↦ (h i).summable.norm) using 1
  · -- The powers of the correlation multiply to the eigenvalue for the total degree.
    funext α
    simp only [hermiteProd_def, Finset.prod_div_distrib, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum]
    rw [← Real.exp_natCast_mul, mul_neg, neg_mul, mul_assoc, mul_comm (Real.exp _)]
  · -- Collect the normalizations and the quadratic forms in the exponents separately.
    simp only [mehlerKernel_def, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      ← Real.exp_sum, Real.exp_neg_sq]
    rw [← Real.rpow_mul_natCast (Real.one_sub_exp_neg_two_mul_pos ht).le]
    congr 2
    · ring
    · rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
      simp only [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib, Finset.sum_div, mul_assoc]

end TauCeti.Probability
