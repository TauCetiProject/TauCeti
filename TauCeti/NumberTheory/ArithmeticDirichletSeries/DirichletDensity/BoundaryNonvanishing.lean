/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Order
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.DirichletDensity.PrimeDensity
import TauCeti.NumberTheory.LSeries.ThreeFourOne

/-!
# Density and nonvanishing at the boundary of an Euler product

A real-analytic continuation at `1` of a prime Euler product with coefficients of modulus at
most one has finite order of vanishing. Its negative is the density of the coefficients at
primes of degree one, with a bounded error in the prime sum. The classical `3-4-1` inequality
then forces nonvanishing at `1` if the squared coefficients also give an analytic continuation.
This applies to partial Euler products (omitted primes have coefficient zero) and does not
require a cancellation estimate for the ideal coefficients.

The vanishing-order comparison and density proof of nonvanishing follow
`New.IsHeckeOfType.exists_hasPrimeDensity_neg_natCast` and `New.IsHeckeOfType.eulerProd_ne_zero` in
[grh-lean, `Lib/ClassField/HeckeL/ContinuationAtOne.lean`][source], using the classical
`3-4-1` inequality (see Davenport, *Multiplicative Number Theory*, Chapter 4).

[source]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/ClassField/HeckeL/ContinuationAtOne.lean
-/

public section

open Complex Filter IsDedekindDomain NumberField Topology

namespace TauCeti

variable {K : Type*} [Field K] [NumberField K]
variable {a : HeightOneSpectrum (𝓞 K) → ℂ}

/-- An extension of the prime Euler product from the right cannot vanish on a neighborhood
of `1`, since the convergent Euler product is nonzero there. -/
private theorem analyticOrderAt_ne_top_of_primeEulerProduct (ha : ∀ 𝔭, ‖a 𝔭‖ ≤ 1)
    {F : ℝ → ℂ} (hEq : (fun s : ℝ ↦ primeEulerProduct a s) =ᶠ[𝓝[>] 1] F) :
    analyticOrderAt F 1 ≠ ⊤ := by
  intro htop
  obtain ⟨s, hs, hEq', hzero⟩ := (eventually_mem_nhdsWithin.and (hEq.and
    ((analyticOrderAt_eq_top.mp htop).filter_mono nhdsWithin_le_nhds))).exists
  exact primeEulerProduct_ne_zero ha (by simpa using hs) (hEq'.trans hzero)

/-- The coefficients of a prime Euler product have prime density equal to minus the vanishing
order of a real-analytic continuation of the product at `1`. -/
theorem hasPrimeDensity_of_analyticAt_primeEulerProduct (ha : ∀ 𝔭, ‖a 𝔭‖ ≤ 1)
    {F : ℝ → ℂ} (hF : AnalyticAt ℝ F 1)
    (hEq : (fun s : ℝ ↦ primeEulerProduct a s) =ᶠ[𝓝[>] 1] F) :
    HasPrimeDensity a (-(analyticOrderNatAt F 1 : ℂ)) := by
  obtain ⟨g, hg, hg₀, hgF⟩ := hF.analyticOrderAt_ne_top.mp
    (analyticOrderAt_ne_top_of_primeEulerProduct ha hEq)
  refine hasPrimeDensity_of_tendsto (l := (analyticOrderNatAt F 1 : ℝ)) ha hg₀ ?_
  apply (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [eventually_mem_nhdsWithin, hEq, hgF.filter_mono nhdsWithin_le_nhds]
    with s (hs : 1 < s) hFs hgs
  have hpow : (((s - 1) ^ analyticOrderNatAt F 1 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast pow_ne_zero (analyticOrderNatAt F 1) (sub_pos.mpr hs).ne'
  rw [hFs, hgs, Real.rpow_neg (sub_nonneg.mpr hs.le)]
  simp only [Real.rpow_natCast, Complex.real_smul, ofReal_inv]
  rw [mul_right_comm, mul_inv_cancel₀ hpow, one_mul]

/-- The densities of the coefficients and of their pointwise squares satisfy the `3-4-1`
inequality if almost all degree-one coefficients lie in the closed unit disk. -/
theorem HasPrimeDensity.threeFourOne_nonneg {l l₂ : ℂ} (h : HasPrimeDensity a l)
    (h₂ : HasPrimeDensity (a ^ 2) l₂)
    (ha : ∀ᶠ 𝔭 in cofinite, (Ideal.absNorm 𝔭.asIdeal).Prime → ‖a 𝔭‖ ≤ 1) :
    0 ≤ 3 + 4 * l.re + l₂.re := by
  have hc := (((hasPrimeDensity_const (K := K) 1).const_mul 3).add (h.const_mul 4)).add h₂
  have hle := (hasPrimeDensity_const (K := K) 0).re_le_re hc
    (ha.mono fun _ hnorm hp ↦ by
      simpa [LSeries.threeFourOneCombination_def] using LSeries.threeFourOneCombination_nonneg
        (hnorm hp))
  simpa using hle

/-- If the Euler products of `a` and of its pointwise square continue real-analytically at `1`,
the boundary value of the first product is nonzero. -/
theorem primeEulerProduct_boundary_ne_zero (ha : ∀ 𝔭, ‖a 𝔭‖ ≤ 1)
    {F G : ℝ → ℂ} (hF : AnalyticAt ℝ F 1) (hG : AnalyticAt ℝ G 1)
    (hEqF : (fun s : ℝ ↦ primeEulerProduct a s) =ᶠ[𝓝[>] 1] F)
    (hEqG : (fun s : ℝ ↦ primeEulerProduct (a ^ 2) s) =ᶠ[𝓝[>] 1] G) : F 1 ≠ 0 := by
  have hsq : ∀ 𝔭, ‖(a ^ 2) 𝔭‖ ≤ 1 := fun 𝔭 ↦ by
    simpa [Pi.pow_apply, norm_pow] using pow_le_one₀ (norm_nonneg (a 𝔭)) (ha 𝔭) (n := 2)
  have h := hasPrimeDensity_of_analyticAt_primeEulerProduct ha hF hEqF
  have h₂ := hasPrimeDensity_of_analyticAt_primeEulerProduct hsq hG hEqG
  have hn := h.threeFourOne_nonneg h₂ (.of_forall fun 𝔭 _ ↦ ha 𝔭)
  -- A positive first order would contribute at most `-4`, and the square contributes at most `0`.
  simp only [neg_re, natCast_re] at hn
  have hm : analyticOrderNatAt F 1 = 0 := by
    by_contra hm
    have hpos : (1 : ℝ) ≤ analyticOrderNatAt F 1 := by exact_mod_cast Nat.pos_of_ne_zero hm
    linarith [Nat.cast_nonneg (α := ℝ) (analyticOrderNatAt G 1)]
  have hfin := analyticOrderAt_ne_top_of_primeEulerProduct ha hEqF
  exact hF.analyticOrderAt_eq_zero.mp (by simpa [hm] using (Nat.cast_analyticOrderNatAt hfin).symm)

end TauCeti
