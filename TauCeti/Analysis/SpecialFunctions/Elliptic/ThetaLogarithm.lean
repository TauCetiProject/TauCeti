/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Log
public import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice
import TauCeti.RingTheory.PowerSeries.Exp.LeadingCoefficient
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# The quadratic term of a CM theta logarithm

For a normalized even theta series, integral isogeny quotients at the two conjugate
trace-one quadratic generators imply that the discriminant square root times the
second logarithmic derivative at zero is integral. This argument works at primes
above `2`: it only takes a difference and then doubles an integral coefficient.

The comparison is that of `New.CMLattice.norm_sqrt_mul_coeff_two_negLogTheta_le_one`
in `Lib/CM/Integrality/LogTheta.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead1/grh/src).
-/

public section

open PowerSeries

namespace TauCeti

/-- Let `g = −log θ` for a theta series read through `ι`, normalized by `θ(0) = 1` and
`θ′(0) = 0`. If the isogeny quotients for the two generators `(1 ± i√d)/2` are integral
series in `T = z + O(z²)`, then `ι(i√d) · g''(0)` is integral. The hypotheses express the
quotients by their formal exponentials `exp(a b · g(z) − g(a z))` and
`exp(b a · g(z) − g(b z))`, where `a, b` are the images of the two generators. -/
theorem sqrtDiscr_mul_constantCoeff_second_derivative_negLogTheta_mem
    {K : Type*} [CommRing K] [Algebra ℚ K] {ι : ℂ →+* K} {O : Subring K} {d : ℕ}
    {θ T : K⟦X⟧} (hθ₀ : constantCoeff θ = 1) (hθ₁ : coeff 1 θ = 0)
    (hT₀ : constantCoeff T = 0) (hT₁ : coeff 1 T = 1)
    (ha : let a := ι (cmOmega d); let b := ι (star (cmOmega d)); let g := -logOf θ
      ∃ G : O⟦X⟧, G.subst T = (exp K).subst ((a * b) • g - g.rescale a))
    (hb : let a := ι (cmOmega d); let b := ι (star (cmOmega d)); let g := -logOf θ
      ∃ G : O⟦X⟧, G.subst T = (exp K).subst ((b * a) • g - g.rescale b)) :
    ι ((√(d : ℝ) : ℂ) * Complex.I) * constantCoeff (d⁄dX (d⁄dX (-logOf θ))) ∈ O := by
  have hg : 2 ≤ order (-logOf θ) := by
    have hθsub : constantCoeff (θ - 1) = 0 := by simp [hθ₀]
    have hlog₁ : coeff 1 (logOf θ) = 0 := by
      rw [logOf_eq, coeff_one_subst hθsub]
      simp [coeff_one, hθ₁]
    apply nat_le_order
    intro n hn
    interval_cases n <;> simp [coeff_zero_eq_constantCoeff_apply, constantCoeff_logOf hθ₀, hlog₁]
  have hab : ι (cmOmega d) + ι (star (cmOmega d)) = 1 := by
    simpa only [map_add, map_one, starRingEnd_apply] using congrArg ι (cmOmega_add_conj (d := d))
  have h := sub_mul_coeff_two_mem_of_subst_exp_rescale hg hT₀ hT₁ hab ha hb
  have hdiff : cmOmega d - star (cmOmega d) = (√(d : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  rw [← map_sub, hdiff] at h
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_derivative, coeff_derivative]
  convert O.add_mem h h using 1
  norm_num
  ring

end TauCeti
