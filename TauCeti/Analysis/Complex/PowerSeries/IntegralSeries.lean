/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Analytic.Uniformizes
public import TauCeti.Analysis.Complex.Taylor.CauchyEstimate
public import TauCeti.RingTheory.PowerSeries.ScaledIntegral
import TauCeti.RingTheory.PowerSeries.Trunc

/-!
# Integral series beyond the unit disc

An integral complex power series uniformized along the identity by a function holomorphic on a
disc of radius greater than one is the image of an integer polynomial.
-/

public section

open Filter Metric PowerSeries

namespace TauCeti

/-- An `IntegralSeries ℤ f` uniformized along the identity by a function `g` differentiable on
`ball 0 R`, with `1 < R`, is the image of an integer polynomial (Calegari–Dimitrov–Tang,
Lemma 1.1.2). -/
theorem exists_intPolynomial_map_coe_eq_of_integralSeries_of_differentiableOn
    {f : ℂ⟦X⟧} {g : ℂ → ℂ} {R : ℝ} (hf : IntegralSeries ℤ f)
    (hg : Uniformizes id f g) (hR : 1 < R) (hhol : DifferentiableOn ℂ g (ball 0 R)) :
    ∃ P : Polynomial ℤ, ((P.map (algebraMap ℤ ℂ) : Polynomial ℂ) : ℂ⟦X⟧) = f := by
  obtain ⟨r, hr, hrR⟩ := exists_between hR
  have hr₀ : 0 < r := zero_lt_one.trans hr
  obtain ⟨M, hM⟩ := hhol.exists_norm_iteratedDeriv_div_factorial_le hr₀ hrR
  have hTaylor : taylorSeries g 0 = f := by
    simpa only [Algebra.algebraMap_self, PowerSeries.map_id, id_eq] using hg.taylorSeries_eq_of_id
  have hg₀ : AnalyticAt ℂ g 0 := hg.analyticAt analyticAt_id rfl
  obtain ⟨a, ha⟩ := integralSeries_iff_mem_range_map.mp hf
  have hcoeff (n : ℕ) : ((coeff n a : ℤ) : ℂ) = coeff n f := by
    rw [← ha, PowerSeries.coeff_map, algebraMap_int_eq, Int.coe_castRingHom]
  have hbound (n : ℕ) : ‖((coeff n a : ℤ) : ℂ)‖ ≤ M / r ^ n := by
    rw [hcoeff n, ← hTaylor, hg₀.coeff_taylorSeries_eq_iteratedDeriv_div, norm_div]
    simpa only [Complex.norm_natCast] using hM n
  have hlarge : ∀ᶠ n : ℕ in atTop, M < r ^ n :=
    (tendsto_pow_atTop_atTop_of_one_lt hr).eventually_gt_atTop M
  obtain ⟨N, hN⟩ := eventually_atTop.mp hlarge
  have hzero (n : ℕ) (hn : N ≤ n) : coeff n a = 0 := by
    have hratio : M / r ^ n < 1 := by
      simpa only [div_lt_iff₀ (pow_pos hr₀ n), one_mul] using hN n hn
    have hsmall : ‖((coeff n a : ℤ) : ℂ)‖ < 1 := (hbound n).trans_lt hratio
    rw [Complex.norm_intCast] at hsmall
    exact Int.abs_lt_one_iff.mp (by exact_mod_cast hsmall)
  refine ⟨trunc N a, ?_⟩
  rw [Polynomial.polynomial_map_coe, coe_trunc_eq_self_of_coeff_eq_zero hzero, ha]

end TauCeti
