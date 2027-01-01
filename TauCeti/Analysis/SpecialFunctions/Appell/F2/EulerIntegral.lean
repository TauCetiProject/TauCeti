/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Appell.Continuation
public import TauCeti.Analysis.SpecialFunctions.Appell.Series
public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.PrincipalBranch.Basic
import TauCeti.Analysis.SpecialFunctions.Appell.GaussExpansion
import TauCeti.Analysis.SpecialFunctions.Beta.Holomorphy
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.SpecialFunctions.Pow.Complex.MulPreconnected
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Gauss
import TauCeti.MeasureTheory.Integral.Bochner.Convergence

/-!
# Euler's integral for Appell's `F₂`

Euler's integral for Appell's second function (DLMF 16.15.2; Matsumoto, Thm. 3.4.1), normalized so
that it represents the regularized function `𝐅₂ = F₂ / (Γ(γ) Γ(γ′))`, is the double integral

```text
E₂(α; β, β′; γ, γ′; x, y) = (Γ(β) Γ(β′) Γ(γ − β) Γ(γ′ − β′))⁻¹
    ∫₀¹ ∫₀¹ u^{β−1} v^{β′−1} (1 − u)^{γ−β−1} (1 − v)^{γ′−β′−1} (1 − ux − vy)^{−α} dv du
```

with principal powers. It converges for `(x, y) ∈ appellDomain2` when `0 < re β < re γ` and
`0 < re β′ < re γ′`. On that domain `(1 − ux − vy)^{−α}` is the product of the powers of `1 − xu`
and of `1 − v y / (1 − xu)`, so that the integral over `v` is Euler's integral of a Gauss function
and `E₂` is the single integral

```text
(Γ(β) Γ(γ − β))⁻¹ ∫₀¹ u^{β−1} (1 − u)^{γ−β−1} (1 − xu)^{−α} 𝐅(α, β′; γ′; y / (1 − xu)) du
```

with the principal branch of the regularized Gauss function. The single integral converges in the
larger region `0 < re β < re γ`, with no condition on `β′` and `γ′`. This file shows that there it
is analytic jointly in the five parameters and in `(x, y) ∈ appellDomain2`, and that on the simplex
`‖x‖ + ‖y‖ < 1` it is the sum of the regularized Appell series `𝐅₂`.

Both integrals are defined at all parameters and variables, but they represent `𝐅₂` only in the
regions given here.

## Main definitions

* `Complex.appellF2EulerIntegral`: the normalized double integral `E₂`.
* `Complex.appellF2GaussIntegral`: the normalized single integral with a Gauss function.

## Main results

* `Complex.analyticOnNhd_appellF2GaussIntegral_joint`: the single integral is analytic on
  `0 < re β < re γ`, `(x, y) ∈ appellDomain2`, jointly in the parameters and variables.
* `Complex.appellF2GaussIntegral_eq_series`: on the simplex, for `0 < re β < re γ`, the single
  integral is the sum of the regularized series `𝐅₂`.
* `Complex.isAppellContinuation_appellF2GaussIntegral`: for `0 < re β < re γ`, the single integral
  continues the regularized series `𝐅₂` analytically to `appellDomain2`.
* `Complex.integrableOn_appellF2EulerIntegrand`: the integrand of `E₂` is integrable on the unit
  square when `0 < re β < re γ`, `0 < re β′ < re γ′` and `(x, y) ∈ appellDomain2`.
* `Complex.appellF2EulerIntegral_eq_gaussIntegral`: `E₂` is the single integral when
  `0 < re β′ < re γ′` and `(x, y) ∈ appellDomain2`.
* `Complex.analyticOnNhd_appellF2EulerIntegral_joint`, `Complex.appellF2EulerIntegral_eq_series`:
  joint analyticity of `E₂` in the region where it converges, and its agreement with the series on
  the simplex.

## Implementation notes

The double integral, its analyticity for fixed parameters and its agreement with the series near
the origin are also formalized in B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>),
file `DLMF/GeneralizedHypergeometric/Appell/EulerIntegrability.lean`. The proofs here go through the
single integral instead, which gives the joint analyticity from
`Complex.analyticOnNhd_integral_betaIntegrand_mul`.

## References

* NIST *Digital Library of Mathematical Functions*, 16.15.2, <https://dlmf.nist.gov/16.15.E2>.
* K. Matsumoto, *Appell and Lauricella hypergeometric functions*, Chapter 3 of T. H. Koornwinder
  and J. V. Stokman (eds.), *Encyclopedia of Special Functions: The Askey–Bateman Project*,
  Vol. II, Cambridge University Press, 2020, Thm. 3.4.1, p. 82.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Nat Topology

namespace Complex

/-! ### Definitions -/

/-- Euler's double integral for Appell's `F₂`, `(Γ(β) Γ(β′) Γ(γ − β) Γ(γ′ − β′))⁻¹ ∫₀¹ ∫₀¹ u^{β−1}
v^{β′−1} (1 − u)^{γ−β−1} (1 − v)^{γ′−β′−1} (1 − ux − vy)^{−α} dv du`, with principal powers. For
`0 < re β < re γ` and `0 < re β′ < re γ′` it represents `𝐅₂(α; β, β′; γ, γ′; x, y)` on
`appellDomain2`; elsewhere it is only the totalized integral. -/
def appellF2EulerIntegral (a b b' c c' x y : ℂ) : ℂ :=
  (Gamma b * Gamma b' * Gamma (c - b) * Gamma (c' - b'))⁻¹ * ∫ u : ℝ in 0..1, ∫ v : ℝ in 0..1,
    (u : ℂ) ^ (b - 1) * (v : ℂ) ^ (b' - 1) * (1 - (u : ℂ)) ^ (c - b - 1) *
      (1 - (v : ℂ)) ^ (c' - b' - 1) * (1 - u * x - v * y) ^ (-a)

theorem appellF2EulerIntegral_def (a b b' c c' x y : ℂ) :
    appellF2EulerIntegral a b b' c c' x y =
      (Gamma b * Gamma b' * Gamma (c - b) * Gamma (c' - b'))⁻¹ *
        ∫ u : ℝ in 0..1, ∫ v : ℝ in 0..1,
          (u : ℂ) ^ (b - 1) * (v : ℂ) ^ (b' - 1) * (1 - (u : ℂ)) ^ (c - b - 1) *
            (1 - (v : ℂ)) ^ (c' - b' - 1) * (1 - u * x - v * y) ^ (-a) := (rfl)

/-- The integral
`(Γ(β) Γ(γ − β))⁻¹ ∫₀¹ u^{β−1} (1 − u)^{γ−β−1} (1 − xu)^{−α} 𝐅(α, β′; γ′; y / (1 − xu)) du`, with
principal powers and the principal branch of the regularized Gauss function. For `0 < re β < re γ`
it represents `𝐅₂(α; β, β′; γ, γ′; x, y)` on `appellDomain2`; elsewhere it is only the totalized
integral. -/
def appellF2GaussIntegral (a b b' c c' x y : ℂ) : ℂ :=
  (Gamma b * Gamma (c - b))⁻¹ *
    ∫ u : ℝ in 0..1, (u : ℂ) ^ (b - 1) * (1 - (u : ℂ)) ^ (c - b - 1) *
      ((1 - x * u) ^ (-a) * regularizedGaussHypergeometric a b' c' (y / (1 - x * u)))

theorem appellF2GaussIntegral_def (a b b' c c' x y : ℂ) :
    appellF2GaussIntegral a b b' c c' x y =
      (Gamma b * Gamma (c - b))⁻¹ *
        ∫ u : ℝ in 0..1, (u : ℂ) ^ (b - 1) * (1 - (u : ℂ)) ^ (c - b - 1) *
          ((1 - x * u) ^ (-a) * regularizedGaussHypergeometric a b' c' (y / (1 - x * u))) := (rfl)

/-! ### The single integral -/

/-- **Joint holomorphy of the single integral.** The map
`(α, β, β′, γ, γ′, x, y) ↦ appellF2GaussIntegral α β β′ γ γ′ x y`, with the parameters `q.1 0`, …,
`q.1 4` and the variables `q.2`, is analytic on `0 < re β < re γ`, `(x, y) ∈ appellDomain2`. -/
theorem analyticOnNhd_appellF2GaussIntegral_joint :
    AnalyticOnNhd ℂ (fun q : (Fin 5 → ℂ) × (ℂ × ℂ) =>
        appellF2GaussIntegral (q.1 0) (q.1 1) (q.1 2) (q.1 3) (q.1 4) q.2.1 q.2.2)
      {q | 0 < (q.1 1).re ∧ (q.1 1).re < (q.1 3).re ∧ q.2 ∈ appellDomain2} := by
  have hG : Differentiable ℂ fun q : (Fin 5 → ℂ) × (ℂ × ℂ) =>
      (Gamma (q.1 1) * Gamma (q.1 3 - q.1 1))⁻¹ := by
    simp only [mul_inv]
    exact (differentiable_one_div_Gamma.comp (by fun_prop)).mul
      (differentiable_one_div_Gamma.comp (by fun_prop))
  simp only [appellF2GaussIntegral_def]
  refine ((hG.differentiableOn.analyticOnNhd_of_finiteDimensional isOpen_univ).mono
    (subset_univ _)).mul ?_
  refine analyticOnNhd_integral_betaIntegrand_mul
    (b := fun q : (Fin 5 → ℂ) × (ℂ × ℂ) => q.1 1) (c := fun q => q.1 3)
    (K := fun q u => (1 - q.2.1 * u) ^ (-q.1 0) *
      regularizedGaussHypergeometric (q.1 0) (q.1 2) (q.1 4) (q.2.2 / (1 - q.2.1 * u)))
    (U := Prod.snd ⁻¹' appellDomain2) (by fun_prop) (by fun_prop)
    (isOpen_appellDomain2.preimage continuous_snd) ?_ ?_
  · refine continuousOn_of_forall_continuousAt fun p hp => ?_
    have hx := one_sub_mul_ofReal_mem_slitPlane_of_mem_appellDomain2 hp.2 hp.1
    have hy := one_sub_div_one_sub_mul_ofReal_mem_slitPlane hp.2 hp.1
    refine ContinuousAt.mul (ContinuousAt.cpow (by fun_prop) (by fun_prop) hx) ?_
    exact ContinuousAt.regularizedGaussHypergeometric (by fun_prop) (by fun_prop) (by fun_prop)
      (ContinuousAt.div (by fun_prop) (by fun_prop) (slitPlane_ne_zero hx)) hy
  · intro u hu q hq
    have hu := Ioo_subset_Icc_self hu
    have hx := one_sub_mul_ofReal_mem_slitPlane_of_mem_appellDomain2 hq hu
    refine DifferentiableAt.differentiableWithinAt (DifferentiableAt.mul
      (DifferentiableAt.cpow (by fun_prop) (by fun_prop) hx) ?_)
    have hd : DifferentiableAt ℂ (fun q : (Fin 5 → ℂ) × (ℂ × ℂ) =>
        q.2.2 / (1 - q.2.1 * (u : ℂ))) q := by
      fun_prop (disch := exact slitPlane_ne_zero hx)
    exact (analyticAt_regularizedGaussHypergeometric
      (x := (q.1 0, q.1 2, q.1 4, q.2.2 / (1 - q.2.1 * (u : ℂ))))
      (one_sub_div_one_sub_mul_ofReal_mem_slitPlane hq hu)).differentiableAt.comp
        (f := fun q : (Fin 5 → ℂ) × (ℂ × ℂ) =>
          (q.1 0, q.1 2, q.1 4, q.2.2 / (1 - q.2.1 * (u : ℂ)))) q (by fun_prop)

/-- For `‖x‖ + ‖y‖ < 1`, the regularized Gauss series at `‖y‖ / (1 - ‖x‖)` converges absolutely. -/
private theorem summable_norm_coeff_mul_pow_mul_inv_pow (a b c : ℂ) {x y : ℂ}
    (h : ‖x‖ + ‖y‖ < 1) :
    Summable fun n => ‖(regularizedGaussHGFunSeries a b c).coeff n * y ^ n‖ *
      ((1 - ‖x‖)⁻¹) ^ n := by
  have hr : 0 < 1 - ‖x‖ := by linarith [norm_nonneg y]
  have hr' : ‖((1 - ‖x‖)⁻¹ : ℝ)‖ = (1 - ‖x‖)⁻¹ := Real.norm_of_nonneg (inv_pos.2 hr).le
  have hz : ‖y * ((1 - ‖x‖)⁻¹ : ℝ)‖ < 1 := by
    rw [norm_mul, norm_real, hr', ← div_eq_mul_inv, div_lt_one hr]
    linarith
  refine (summable_norm_regularizedGaussHGFun a b c hz).congr fun n => ?_
  rw [mul_pow, ← mul_assoc, norm_mul, norm_pow (ofReal _), norm_real, hr']

/-- **The single integral is the Appell series.** For `0 < re β < re γ`, on the simplex
`‖x‖ + ‖y‖ < 1`, the integral `appellF2GaussIntegral α β β′ γ γ′ x y` is the sum of the
regularized series `𝐅₂(α; β, β′; γ, γ′; x, y)`. -/
theorem appellF2GaussIntegral_eq_series (a b' c' : ℂ) {b c x y : ℂ} (hb : 0 < b.re)
    (hbc : b.re < c.re) (hxy : (x, y) ∈ appellSimplex) :
    appellF2GaussIntegral a b b' c c' x y = regularizedAppellF2Series a b b' c c' x y := by
  have hxy' : ‖x‖ + ‖y‖ < 1 := mem_appellSimplex.1 hxy
  have hx : ‖x‖ < 1 := by linarith [norm_nonneg y]
  have hr : 0 < 1 - ‖x‖ := sub_pos.2 hx
  have hw (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1) : 1 - ‖x‖ ≤ ‖1 - x * u‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (x * u)
    rw [norm_one, norm_mul, Complex.norm_of_nonneg hu.1.le] at h
    linarith [mul_le_of_le_one_right (norm_nonneg x) hu.2.le]
  -- the terms of the series of the Gauss function in the integrand, and their bounds
  let e : ℕ → ℂ := fun n => (regularizedGaussHGFunSeries a b' c').coeff n * y ^ n
  have he : Summable fun n => ‖e n‖ * ((1 - ‖x‖)⁻¹) ^ n :=
    summable_norm_coeff_mul_pow_mul_inv_pow a b' c' hxy'
  have hle (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1) (n : ℕ) :
      ‖e n * ((1 - x * u)⁻¹) ^ n‖ ≤ ‖e n‖ * ((1 - ‖x‖)⁻¹) ^ n := by
    rw [norm_mul, norm_pow, norm_inv]
    have := hw u hu
    gcongr
  have hs (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1) : Summable fun n => ‖e n * ((1 - x * u)⁻¹) ^ n‖ :=
    he.of_nonneg_of_le (fun _ => norm_nonneg _) (hle u hu)
  -- integrate that series term by term
  have key := TauCeti.MeasureTheory.hasSum_integral_smul_of_tsum_norm_le
    (W := fun n (u : ℝ) => e n * ((1 - x * u)⁻¹) ^ n) (C := ∑' n, ‖e n‖ * ((1 - ‖x‖)⁻¹) ^ n)
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
      (intervalIntegrable_eulerIntegrand a hb hbc (one_sub_mem_slitPlane_of_norm_lt_one hx)))
    (fun n => (by fun_prop : Measurable _).aestronglyMeasurable)
    (ae_restrict_of_forall_mem measurableSet_Ioo hs)
    (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu => (hs u hu).tsum_le_tsum (hle u hu) he)
  simp only [smul_eq_mul, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (zero_le_one' ℝ)] at key
  have hsum : appellF2GaussIntegral a b b' c c' x y = (Gamma b * Gamma (c - b))⁻¹ *
      ∫ u : ℝ in 0..1, (u : ℂ) ^ (b - 1) * (1 - (u : ℂ)) ^ (c - b - 1) * (1 - x * u) ^ (-a) *
        ∑' n, e n * ((1 - x * u)⁻¹) ^ n := by
    rw [appellF2GaussIntegral_def]
    congr 1
    refine intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun u hu => ?_
    have hyu : ‖y / (1 - x * u)‖ < 1 := by
      rw [norm_div, div_lt_one (hr.trans_le (hw u hu))]
      linarith [hw u hu]
    rw [regularizedGaussHypergeometric_eq_regularizedGaussHGFun _ _ _ hyu,
      ← (hasSum_regularizedGaussHGFun a b' c' hyu).tsum_eq, mul_assoc _ _ (tsum _)]
    simp only [e, div_eq_mul_inv, mul_pow, mul_assoc]
  rw [hsum]
  refine (key.mul_left (Gamma b * Gamma (c - b))⁻¹).unique
    ((hasSum_regularizedAppellF2Series_fiber a b b' c c' hxy).congr_fun fun n => ?_)
  simp only [mul_left_comm _ (e n), intervalIntegral.integral_const_mul]
  rw [← eulerIntegral_add_natCast_left, ← regularizedGaussHGFun_eq_eulerIntegral _ hb hbc hx]
  simp only [e, coeff_regularizedGaussHGFunSeries]
  ring

/-- For fixed parameters with `0 < re β < re γ`, the single integral continues the regularized
series `𝐅₂` analytically to the principal domain `appellDomain2`. -/
theorem isAppellContinuation_appellF2GaussIntegral (a b' c' : ℂ) {b c : ℂ} (hb : 0 < b.re)
    (hbc : b.re < c.re) :
    IsAppellContinuation appellDomain2 (fun p => regularizedAppellF2Series a b b' c c' p.1 p.2)
      (fun p => appellF2GaussIntegral a b b' c c' p.1 p.2) where
  analyticOnNhd := by
    have h := analyticOnNhd_appellF2GaussIntegral_joint.comp
      (f := fun p : ℂ × ℂ => (![a, b, b', c, c'], p)) (analyticOnNhd_const.prod analyticOnNhd_id)
      fun p hp => ⟨hb, hbc, hp⟩
    simpa [Function.comp_def] using h
  eqOn_appellSimplex _ hp := appellF2GaussIntegral_eq_series a b' c' hb hbc hp

/-! ### The double integral -/

/-- On `appellDomain2`, the principal power of `1 - u x - v y` splits as the product of the powers
of `1 - x u` and `1 - v y / (1 - x u)`, for `u, v ∈ [0, 1]`. -/
theorem one_sub_mul_sub_mul_cpow_of_mem_appellDomain2 {x y : ℂ} (h : (x, y) ∈ appellDomain2)
    {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) (s : ℂ) :
    (1 - u * x - v * y) ^ s = (1 - x * u) ^ s * (1 - y / (1 - x * u) * v) ^ s := by
  have hw := one_sub_mul_ofReal_mem_slitPlane_of_mem_appellDomain2 h hu
  have hprod (v : ℝ) : (1 - x * u) * (1 - y / (1 - x * u) * v) = 1 - u * x - v * y := by
    field_simp [slitPlane_ne_zero hw]
  rw [← hprod]
  -- the arguments add up without crossing the cut, by continuity in `v` from `v = 0`
  refine mul_cpow_of_isPreconnected (S := Icc (0 : ℝ) 1) (f := fun _ => 1 - x * u)
    (g := fun v : ℝ => 1 - y / (1 - x * u) * v) (x₀ := 0) isPreconnected_Icc (by fun_prop)
    (by fun_prop) (fun _ _ => hw) (fun v hv => one_sub_mul_ofReal_mem_slitPlane
      (one_sub_div_one_sub_mul_ofReal_mem_slitPlane h hu) hv) (fun v hv => ?_)
    ⟨le_rfl, zero_le_one⟩ ?_ hv s
  · rw [hprod]
    exact mem_appellDomain2.1 h u hu v hv
  · simpa [← abs_lt] using abs_arg_lt_pi_of_mem_slitPlane hw

/-- The integrand of Euler's integral for `F₂` is integrable on the unit square when
`0 < re β < re γ`, `0 < re β′ < re γ′` and `(x, y) ∈ appellDomain2`. -/
theorem integrableOn_appellF2EulerIntegrand (a : ℂ) {b b' c c' x y : ℂ} (hb : 0 < b.re)
    (hbc : b.re < c.re) (hb' : 0 < b'.re) (hbc' : b'.re < c'.re) (hxy : (x, y) ∈ appellDomain2) :
    IntegrableOn (fun p : ℝ × ℝ => (p.1 : ℂ) ^ (b - 1) * (p.2 : ℂ) ^ (b' - 1) *
      (1 - (p.1 : ℂ)) ^ (c - b - 1) * (1 - (p.2 : ℂ)) ^ (c' - b' - 1) *
        (1 - p.1 * x - p.2 * y) ^ (-a)) (Icc 0 1 ×ˢ Icc 0 1) := by
  have h1 := (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).1
    (betaIntegral_convergent hb (v := c - b) (by simpa using hbc))
  have h2 := (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).1
    (betaIntegral_convergent hb' (v := c' - b') (by simpa using hbc'))
  have h := Integrable.mul_prod h1 h2
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at h
  have hk : ContinuousOn (fun p : ℝ × ℝ => (1 - p.1 * x - p.2 * y) ^ (-a))
      (Icc 0 1 ×ˢ Icc 0 1) := continuousOn_of_forall_continuousAt fun p hp =>
    ContinuousAt.cpow (by fun_prop) (by fun_prop) (mem_appellDomain2.1 hxy p.1 hp.1 p.2 hp.2)
  refine (IntegrableOn.mul_continuousOn h hk (isCompact_Icc.prod isCompact_Icc)).congr_fun
    (fun p _ => ?_) (measurableSet_Icc.prod measurableSet_Icc)
  dsimp only
  ring

/-- Euler's integral for `F₂` is symmetric under the exchange `(β, γ, x) ↔ (β′, γ′, y)` in the
region where it converges. -/
theorem appellF2EulerIntegral_swap (a : ℂ) {b b' c c' x y : ℂ} (hb : 0 < b.re)
    (hbc : b.re < c.re) (hb' : 0 < b'.re) (hbc' : b'.re < c'.re) (hxy : (x, y) ∈ appellDomain2) :
    appellF2EulerIntegral a b' b c' c y x = appellF2EulerIntegral a b b' c c' x y := by
  have h := (integrableOn_appellF2EulerIntegrand a hb hbc hb' hbc' hxy).mono_set
    (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h
  simp only [appellF2EulerIntegral_def, intervalIntegral.integral_of_le (zero_le_one' ℝ)]
  rw [integral_integral_swap (f := fun u v : ℝ => (u : ℂ) ^ (b - 1) * (v : ℂ) ^ (b' - 1) *
    (1 - (u : ℂ)) ^ (c - b - 1) * (1 - (v : ℂ)) ^ (c' - b' - 1) *
      (1 - u * x - v * y) ^ (-a)) h]
  congr 1
  · ring
  · refine integral_congr_ae (Eventually.of_forall fun v => integral_congr_ae
      (Eventually.of_forall fun u => ?_))
    dsimp only
    rw [sub_right_comm (1 : ℂ) (v * y)]
    ring

/-- **Euler's integral for `F₂` as a single integral**: when `0 < re β′ < re γ′` and
`(x, y) ∈ appellDomain2`, `E₂(α; β, β′; γ, γ′; x, y)` is
`(Γ(β) Γ(γ − β))⁻¹ ∫₀¹ u^{β−1} (1 − u)^{γ−β−1} (1 − xu)^{−α} 𝐅(α, β′; γ′; y / (1 − xu)) du`. -/
theorem appellF2EulerIntegral_eq_gaussIntegral (a b c : ℂ) {b' c' x y : ℂ} (hb' : 0 < b'.re)
    (hbc' : b'.re < c'.re) (hxy : (x, y) ∈ appellDomain2) :
    appellF2EulerIntegral a b b' c c' x y = appellF2GaussIntegral a b b' c c' x y := by
  have norm_eq : (Gamma b * Gamma b' * Gamma (c - b) * Gamma (c' - b'))⁻¹ =
      (Gamma b * Gamma (c - b))⁻¹ * (Gamma b' * Gamma (c' - b'))⁻¹ := by
    rw [← mul_inv]
    congr 1
    ring
  rw [appellF2EulerIntegral_def, appellF2GaussIntegral_def, norm_eq,
    mul_assoc (Gamma b * Gamma (c - b))⁻¹,
    ← intervalIntegral.integral_const_mul (Gamma b' * Gamma (c' - b'))⁻¹]
  congr 1
  refine intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun u hu => ?_
  have hu := Ioo_subset_Icc_self hu
  rw [regularizedGaussHypergeometric_eq_eulerIntegral
    (one_sub_div_one_sub_mul_ofReal_mem_slitPlane hxy hu) hb' hbc', eulerIntegral_def]
  -- Factor the weight in u out of the inner integral.
  trans (Gamma b' * Gamma (c' - b'))⁻¹ * ∫ v : ℝ in 0..1,
    ((u : ℂ) ^ (b - 1) * (1 - (u : ℂ)) ^ (c - b - 1) * (1 - x * u) ^ (-a)) *
    ((v : ℂ) ^ (b' - 1) * (1 - (v : ℂ)) ^ (c' - b' - 1) *
      (1 - y / (1 - x * u) * v) ^ (-a))
  · congr 1
    refine intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun v hv => ?_
    rw [one_sub_mul_sub_mul_cpow_of_mem_appellDomain2 hxy hu (Ioo_subset_Icc_self hv)]
    ring
  rw [intervalIntegral.integral_const_mul]
  ring

/-- **Joint holomorphy of Euler's integral for `F₂`.** The map
`(α, β, β′, γ, γ′, x, y) ↦ E₂(α; β, β′; γ, γ′; x, y)`, with the parameters `q.1 0`, …, `q.1 4` and
the variables `q.2`, is analytic on the region `0 < re β < re γ`, `0 < re β′ < re γ′`,
`(x, y) ∈ appellDomain2`. -/
theorem analyticOnNhd_appellF2EulerIntegral_joint :
    AnalyticOnNhd ℂ (fun q : (Fin 5 → ℂ) × (ℂ × ℂ) =>
        appellF2EulerIntegral (q.1 0) (q.1 1) (q.1 2) (q.1 3) (q.1 4) q.2.1 q.2.2)
      {q | (0 < (q.1 1).re ∧ (q.1 1).re < (q.1 3).re) ∧
        (0 < (q.1 2).re ∧ (q.1 2).re < (q.1 4).re) ∧ q.2 ∈ appellDomain2} := by
  refine (analyticOnNhd_appellF2GaussIntegral_joint.mono fun q hq => ?_).congr ?_ fun q hq =>
      (appellF2EulerIntegral_eq_gaussIntegral _ _ _ hq.2.1.1 hq.2.1.2 hq.2.2).symm
  · exact ⟨hq.1.1, hq.1.2, hq.2.2⟩
  have hlt {f g : (Fin 5 → ℂ) × (ℂ × ℂ) → ℝ} (hf : Continuous f) (hg : Continuous g) :
      IsOpen {q | f q < g q} := isOpen_lt hf hg
  exact ((hlt (by fun_prop) (by fun_prop)).inter (hlt (by fun_prop) (by fun_prop))).inter
    (((hlt (by fun_prop) (by fun_prop)).inter (hlt (by fun_prop) (by fun_prop))).inter
      (isOpen_appellDomain2.preimage continuous_snd))

/-- **Euler's integral for `F₂` is the Appell series.** When `0 < re β < re γ` and
`0 < re β′ < re γ′`, `E₂(α; β, β′; γ, γ′; x, y)` is the sum of the regularized series `𝐅₂` on the
simplex `‖x‖ + ‖y‖ < 1` (DLMF 16.15.2). -/
theorem appellF2EulerIntegral_eq_series (a : ℂ) {b b' c c' x y : ℂ} (hb : 0 < b.re)
    (hbc : b.re < c.re) (hb' : 0 < b'.re) (hbc' : b'.re < c'.re) (hxy : (x, y) ∈ appellSimplex) :
    appellF2EulerIntegral a b b' c c' x y = regularizedAppellF2Series a b b' c c' x y := by
  rw [appellF2EulerIntegral_eq_gaussIntegral a b c hb' hbc'
    (appellSimplex_subset_appellDomain2 hxy)]
  exact appellF2GaussIntegral_eq_series a b' c' hb hbc hxy

end Complex
