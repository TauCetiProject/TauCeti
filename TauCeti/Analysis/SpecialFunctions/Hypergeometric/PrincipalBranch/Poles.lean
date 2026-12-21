/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.PrincipalBranch.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Order
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Gauss
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# The Gauss function at poles of the lower Gamma factor

At a nonpositive integer lower parameter the first terms of the regularized series vanish.
`Complex.regularizedGaussHypergeometric_neg_natCast_lower` expresses the remaining tail
on the cut plane as a power times an ordinary Gauss function. This gives the proportionality factor
for solutions of the Gauss equation when the exponents at zero differ by a positive integer.
`Complex.regularizedGaussHypergeometric_zero_lower` gives the formula at `c = 0`.

`Complex.tendsto_gaussHypergeometric_div_Gamma` recovers the regularized value at every lower
parameter as a punctured limit of the quotient by Gamma.
For `m, ℓ : ℕ`, `Complex.tendsto_gaussHypergeometric_sub_natCast_lower` gives the finite limit
of the ordinary Gauss function as `a → -m` along `c = a - ℓ` in terms of the derivative
of the regularized function along this line.

## References

* NIST Digital Library of Mathematical Functions, §15.2, equations 15.2.3_5 and 15.2.6.
* F. W. J. Olver, *Asymptotics and Special Functions*, Ch. 5, §9.1, p. 159.
-/

public section

open Filter Topology Nat

namespace Complex

/-- DLMF 15.2.3_5. At lower parameter `-n`, the regularized Gauss function equals
`(a)_{n+1} (b)_{n+1} z^{n+1} / (n+1)!` times the ordinary Gauss function with upper
parameters shifted by `n + 1` and lower parameter `n + 2`. Both sides vanish off the
cut plane by the principal branch convention. -/
theorem regularizedGaussHypergeometric_neg_natCast_lower (a b : ℂ) (n : ℕ) (z : ℂ) :
    regularizedGaussHypergeometric a b (-n) z =
      (ascPochhammer ℂ (n + 1)).eval a * (ascPochhammer ℂ (n + 1)).eval b / (n + 1)! *
        z ^ (n + 1) * gaussHypergeometric (a + n + 1) (b + n + 1) (n + 2) z := by
  by_cases hz : 1 - z ∈ slitPlane
  · refine eqOn_setOf_one_sub_mem_slitPlane_of_eqOn_ball
      (analyticOnNhd_regularizedGaussHypergeometric a b (-n))
      ((analyticOnNhd_const.mul (analyticOnNhd_id.pow _)).mul
        (analyticOnNhd_gaussHypergeometric _ _ _)) (fun w hw => ?_) hz
    have hw' := mem_ball_zero_iff.mp hw
    dsimp only
    rw [regularizedGaussHypergeometric_eq_regularizedGaussHGFun _ _ _ hw',
      gaussHypergeometric_def, regularizedGaussHypergeometric_eq_regularizedGaussHGFun _ _ _ hw']
    -- Skip the vanishing coefficients and compare the two tails term by term.
    have h := (hasSum_nat_add_iff' (n + 1)).2 (hasSum_regularizedGaussHGFun a b (-n) hw')
    rw [Finset.sum_eq_zero, sub_zero] at h
    · refine h.unique ?_
      refine HasSum.congr_fun (((hasSum_regularizedGaussHGFun (a + n + 1) (b + n + 1)
        (n + 2) hw').mul_left (Gamma (n + 2))).mul_left _) fun i => ?_
      rw [Nat.add_comm i, pow_add, coeff_regularizedGaussHGFunSeries,
        coeff_regularizedGaussHGFunSeries, TauCeti.ascPochhammer_add_eval a (n + 1) i,
        TauCeti.ascPochhammer_add_eval b (n + 1) i, Pi.pow_apply]
      have h₁ : -(n : ℂ) + ↑(n + 1 + i) = i + 1 := by push_cast; ring
      have h₂ : (n : ℂ) + 2 + i = ↑(n + 1 + i) + (1 : ℂ) := by push_cast; ring
      have h₃ : (n : ℂ) + 2 = ↑(n + 1) + (1 : ℂ) := by push_cast; ring
      rw [h₁, h₂, h₃]
      simp only [Gamma_nat_eq_factorial]
      simp only [Nat.cast_add, Nat.cast_one, ← add_assoc]
      field_simp [Nat.factorial_ne_zero]
    · intro i hi
      have hin := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have he : -(n : ℂ) + i = -↑(n - i) := by rw [Nat.cast_sub hin]; ring
      simp [coeff_regularizedGaussHGFunSeries, he, Gamma_neg_nat_eq_zero]
  · simp [hz]

/-- At lower parameter zero, the regularized Gauss function is `a b z` times the
ordinary Gauss function with upper parameters increased by one and lower parameter two. -/
theorem regularizedGaussHypergeometric_zero_lower (a b z : ℂ) :
    regularizedGaussHypergeometric a b 0 z =
      a * b * z * gaussHypergeometric (a + 1) (b + 1) 2 z := by
  simpa using regularizedGaussHypergeometric_neg_natCast_lower a b 0 z

/-- The punctured limit of `F / Γ` at any lower parameter is the regularized Gauss function.
This includes the poles of Gamma, where the quotient itself is zero (DLMF 15.2.3_5). -/
theorem tendsto_gaussHypergeometric_div_Gamma (a b c₀ z : ℂ) :
    Tendsto (fun c => gaussHypergeometric a b c z / Gamma c) (𝓝[≠] c₀)
      (𝓝 (regularizedGaussHypergeometric a b c₀ z)) := by
  by_cases hz : 1 - z ∈ slitPlane
  · have hc := (isEulerContinuation_iff _ |>.mp
      isEulerContinuation_regularizedGaussHypergeometric).2.1 a b z hz
    refine ((hc.continuous.tendsto _).mono_left nhdsWithin_le_nhds).congr' ?_
    have hne := (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (Meromorphic.Gamma c₀)).mp
      (ne_top_of_le_ne_top WithTop.zero_ne_top (meromorphicOrderAt_Gamma_nonpos c₀))
    filter_upwards [hne] with c hc'
    rw [gaussHypergeometric_def, mul_div_cancel_left₀ _ hc']
  · simp [hz]

/-- DLMF 15.2.6. Along `c = a - ℓ` the zero of the regularized function cancels the
Gamma pole at `a = -m`. The limit involves the derivative along this line, so it need
not agree with the value obtained by terminating the series before varying `c`. -/
theorem tendsto_gaussHypergeometric_sub_natCast_lower (b : ℂ) (m ℓ : ℕ) (z : ℂ) :
    Tendsto (fun a : ℂ => gaussHypergeometric a b (a - ℓ) z) (𝓝[≠] (-(m : ℂ)))
      (𝓝 ((-1) ^ (m + ℓ) / ((m + ℓ)! : ℂ) *
        deriv (fun a : ℂ => regularizedGaussHypergeometric a b (a - ℓ) z) (-m))) := by
  let f := fun a : ℂ => regularizedGaussHypergeometric a b (a - ℓ) z
  have hd : DifferentiableAt ℂ f (-m) := by
    by_cases hz : 1 - z ∈ slitPlane
    · exact ((analyticAt_regularizedGaussHypergeometric
        (x := (-(m : ℂ), b, -m - ℓ, z)) hz).comp
          (f := fun a : ℂ => (a, b, a - ℓ, z)) (by fun_prop)).differentiableAt
    · simp [f, hz, differentiableAt_const]
  have he : -↑(m + ℓ) = -(m : ℂ) - ℓ := by push_cast; ring
  have hf : f (-m) = 0 := by
    dsimp only [f]
    rw [← he, regularizedGaussHypergeometric_neg_natCast_lower,
      ascPochhammer_eval_neg_natCast_of_lt (by omega : m < m + ℓ + 1)]
    simp
  have ht : Tendsto (fun a : ℂ => a - ℓ) (𝓝[≠] (-(m : ℂ))) (𝓝[≠] (-↑(m + ℓ))) := by
    rw [he]
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_nhdsWithin_of_tendsto_nhds
      (tendsto_id.sub_const _), ?_⟩
    filter_upwards [self_mem_nhdsWithin] with a ha using sub_left_injective.ne ha
  refine (((tendsto_add_natCast_mul_Gamma (m + ℓ)).comp ht).mul
    hd.hasDerivAt.tendsto_slope).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  have hne : a - -(m : ℂ) ≠ 0 := sub_ne_zero.mpr ha
  have hshift : a - ℓ + ↑(m + ℓ) = a - -(m : ℂ) := by push_cast; ring
  rw [Function.comp_apply, slope_def_field, hf, sub_zero, hshift, gaussHypergeometric_def]
  dsimp only [f]
  field_simp

end Complex
