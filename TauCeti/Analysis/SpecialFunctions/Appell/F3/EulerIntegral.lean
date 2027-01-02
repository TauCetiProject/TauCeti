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
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Gauss
import TauCeti.MeasureTheory.Integral.Bochner.Convergence
import TauCeti.MeasureTheory.Integral.UnitTriangle

/-!
# Euler's integral for Appell's `F₃`

Euler's integral for Appell's third function (DLMF 16.15.3; Matsumoto, Thm. 3.4.1), normalized so
that it represents the regularized function `𝐅₃ = F₃ / Γ(γ)`, is the integral

```text
E₃(α, α′; β, β′; γ; x, y) = (Γ(β) Γ(β′) Γ(γ − β − β′))⁻¹
    ∫∫ u^{β−1} v^{β′−1} (1 − u − v)^{γ−β−β′−1} (1 − ux)^{−α} (1 − vy)^{−α′} du dv
```

with principal powers over the triangle `u ≥ 0`, `v ≥ 0`, `u + v ≤ 1`. It converges for
`(x, y) ∈ appellDomain1` when `re β`, `re β′` and `re (γ − β − β′)` are positive. The substitution
`v = (1 − u) t` turns the integral over `t` into Euler's integral of a Gauss function, so that `E₃`
is the single integral

```text
(Γ(β))⁻¹ ∫₀¹ u^{β−1} (1 − u)^{γ−β−1} (1 − xu)^{−α} 𝐅(α′, β′; γ − β; y(1 − u)) du
```

with the principal branch of the regularized Gauss function. The single integral converges in the
larger region `0 < re β < re γ`, with no condition on `β′`. This file shows that there it is
analytic jointly in the five parameters and in `(x, y) ∈ appellDomain1`, and that on the bidisc
`max(‖x‖, ‖y‖) < 1` it is the sum of the regularized Appell series `𝐅₃`.

Both integrals are defined at all parameters and variables, but they represent `𝐅₃` only in the
regions given here.

## Main definitions

* `Complex.appellTriangle`: the triangle `u ≥ 0`, `v ≥ 0`, `u + v ≤ 1`.
* `Complex.appellF3EulerIntegral`: the normalized double integral `E₃`.
* `Complex.appellF3GaussIntegral`: the normalized single integral with a Gauss function.

## Main results

* `Complex.analyticOnNhd_appellF3GaussIntegral_joint`: the single integral is analytic on
  `0 < re β < re γ`, `(x, y) ∈ appellDomain1`, jointly in the parameters and variables.
* `Complex.appellF3GaussIntegral_eq_series`: on the bidisc, for `0 < re β < re γ`, the single
  integral is the sum of the regularized series `𝐅₃`.
* `Complex.isAppellContinuation_appellF3GaussIntegral`: for `0 < re β < re γ`, the single integral
  continues the regularized series `𝐅₃` analytically to `appellDomain1`.
* `Complex.integrableOn_appellF3EulerIntegrand`: the integrand of `E₃` is integrable on the
  triangle when `re β`, `re β′` and `re (γ − β − β′)` are positive and `(x, y) ∈ appellDomain1`.
* `Complex.appellF3EulerIntegral_eq_gaussIntegral`: under the same conditions, `E₃` is the single
  integral.
* `Complex.analyticOnNhd_appellF3EulerIntegral_joint`, `Complex.appellF3EulerIntegral_eq_series`:
  joint analyticity of `E₃` in the region of these conditions, and its agreement with the series
  on the bidisc.
* `Complex.appellF3EulerIntegral_swap`: `E₃` is symmetric under `(α, β, x) ↔ (α′, β′, y)`.

## Implementation notes

The integral over the triangle, its analyticity and its agreement with the series are also
formalized in B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>), files
`DLMF/GeneralizedHypergeometric/Appell/EulerIntegrability.lean` and
`DLMF/GeneralizedHypergeometric/Appell/TriangleDirichlet.lean`, for fixed parameters and through
Dirichlet's integral. The proofs here go through the single integral instead, which gives the joint
analyticity from `Complex.analyticOnNhd_integral_betaIntegrand_mul`.

## References

* NIST *Digital Library of Mathematical Functions*, 16.15.3, <https://dlmf.nist.gov/16.15.E3>.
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

/-- The triangle `u ≥ 0`, `v ≥ 0`, `u + v ≤ 1`, the domain of Euler's integral for `F₃`. -/
def appellTriangle : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}

theorem appellTriangle_def : appellTriangle = {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1} := (rfl)

@[simp] theorem mem_appellTriangle {p : ℝ × ℝ} :
    p ∈ appellTriangle ↔ 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1 := (Iff.rfl)

/-- The triangle `appellTriangle` is measurable. -/
theorem measurableSet_appellTriangle : MeasurableSet appellTriangle :=
  (measurableSet_le measurable_const measurable_fst).inter
    ((measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_le (measurable_fst.add measurable_snd) measurable_const))

/-- Euler's integral for Appell's `F₃` over the triangle `u ≥ 0`, `v ≥ 0`, `u + v ≤ 1`,
`(Γ(β) Γ(β′) Γ(γ − β − β′))⁻¹ ∫∫ u^{β−1} v^{β′−1} (1 − u − v)^{γ−β−β′−1} (1 − ux)^{−α}
(1 − vy)^{−α′} du dv`, with principal powers. When `re β`, `re β′` and `re (γ − β − β′)` are
positive it represents `𝐅₃(α, α′; β, β′; γ; x, y)` on `appellDomain1`; elsewhere it is only the
totalized integral. -/
def appellF3EulerIntegral (a a' b b' c x y : ℂ) : ℂ :=
  (Gamma b * Gamma b' * Gamma (c - b - b'))⁻¹ * ∫ p in appellTriangle,
    (p.1 : ℂ) ^ (b - 1) * (p.2 : ℂ) ^ (b' - 1) * (1 - (p.1 : ℂ) - p.2) ^ (c - b - b' - 1) *
      (1 - p.1 * x) ^ (-a) * (1 - p.2 * y) ^ (-a')

theorem appellF3EulerIntegral_def (a a' b b' c x y : ℂ) :
    appellF3EulerIntegral a a' b b' c x y =
      (Gamma b * Gamma b' * Gamma (c - b - b'))⁻¹ * ∫ p in appellTriangle,
        (p.1 : ℂ) ^ (b - 1) * (p.2 : ℂ) ^ (b' - 1) * (1 - (p.1 : ℂ) - p.2) ^ (c - b - b' - 1) *
          (1 - p.1 * x) ^ (-a) * (1 - p.2 * y) ^ (-a') := (rfl)

/-- The integral `(Γ(β))⁻¹ ∫₀¹ u^{β−1} (1 − u)^{γ−β−1} (1 − xu)^{−α} 𝐅(α′, β′; γ − β; y(1 − u)) du`,
with principal powers and the principal branch of the regularized Gauss function. For
`0 < re β < re γ` it represents `𝐅₃(α, α′; β, β′; γ; x, y)` on `appellDomain1`; elsewhere it is only
the totalized integral. -/
def appellF3GaussIntegral (a a' b b' c x y : ℂ) : ℂ :=
  (Gamma b)⁻¹ * ∫ u : ℝ in 0..1, (u : ℂ) ^ (b - 1) * (1 - (u : ℂ)) ^ (c - b - 1) *
    ((1 - x * u) ^ (-a) * regularizedGaussHypergeometric a' b' (c - b) (y * (1 - u)))

theorem appellF3GaussIntegral_def (a a' b b' c x y : ℂ) :
    appellF3GaussIntegral a a' b b' c x y =
      (Gamma b)⁻¹ * ∫ u : ℝ in 0..1, (u : ℂ) ^ (b - 1) * (1 - (u : ℂ)) ^ (c - b - 1) *
        ((1 - x * u) ^ (-a) * regularizedGaussHypergeometric a' b' (c - b) (y * (1 - u))) := (rfl)

/-- Euler's integral for `F₃` is symmetric under the exchange `(α, β, x) ↔ (α′, β′, y)`. -/
theorem appellF3EulerIntegral_swap (a a' b b' c x y : ℂ) :
    appellF3EulerIntegral a' a b' b c y x = appellF3EulerIntegral a a' b b' c x y := by
  have hT : Prod.swap ⁻¹' appellTriangle = appellTriangle := by
    ext p
    simp only [mem_preimage, mem_appellTriangle, Prod.fst_swap, Prod.snd_swap, add_comm p.2]
    tauto
  have hs : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) := Measure.measurePreserving_swap
  simp only [appellF3EulerIntegral_def]
  rw [← hs.setIntegral_preimage_emb MeasurableEquiv.prodComm.measurableEmbedding, hT,
    sub_right_comm c b' b, mul_comm (Gamma b')]
  congr 2 with p
  simp only [Prod.fst_swap, Prod.snd_swap, sub_right_comm (1 : ℂ) (p.2 : ℂ)]
  ring

/-! ### The single integral -/

/-- On `appellDomain1`, the number `1 - y (1 - u)` lies in the cut plane for `u ∈ [0, 1]`. -/
private theorem one_sub_snd_mul_one_sub_mem_slitPlane {p : ℂ × ℂ} (hp : p ∈ appellDomain1) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) : 1 - p.2 * (1 - u) ∈ slitPlane := by
  simpa using one_sub_mul_ofReal_mem_slitPlane (mem_appellDomain1.1 hp).2
    (Icc.mem_iff_one_sub_mem.1 hu)

/-- **Joint holomorphy of the single integral.** The map
`(α, α′, β, β′, γ, x, y) ↦ appellF3GaussIntegral α α′ β β′ γ x y`, with the parameters `q.1 0`, …,
`q.1 4` and the variables `q.2`, is analytic on `0 < re β < re γ`, `(x, y) ∈ appellDomain1`. -/
theorem analyticOnNhd_appellF3GaussIntegral_joint :
    AnalyticOnNhd ℂ (fun q : (Fin 5 → ℂ) × (ℂ × ℂ) =>
        appellF3GaussIntegral (q.1 0) (q.1 1) (q.1 2) (q.1 3) (q.1 4) q.2.1 q.2.2)
      {q | 0 < (q.1 2).re ∧ (q.1 2).re < (q.1 4).re ∧ q.2 ∈ appellDomain1} := by
  have hG : Differentiable ℂ fun q : (Fin 5 → ℂ) × (ℂ × ℂ) => (Gamma (q.1 2))⁻¹ :=
    differentiable_one_div_Gamma.comp (by fun_prop)
  simp only [appellF3GaussIntegral_def]
  refine ((hG.differentiableOn.analyticOnNhd_of_finiteDimensional isOpen_univ).mono
    (subset_univ _)).mul ?_
  refine analyticOnNhd_integral_betaIntegrand_mul
    (b := fun q : (Fin 5 → ℂ) × (ℂ × ℂ) => q.1 2) (c := fun q => q.1 4)
    (K := fun q u => (1 - q.2.1 * u) ^ (-q.1 0) *
      regularizedGaussHypergeometric (q.1 1) (q.1 3) (q.1 4 - q.1 2) (q.2.2 * (1 - u)))
    (U := Prod.snd ⁻¹' appellDomain1) (by fun_prop) (by fun_prop)
    (isOpen_appellDomain1.preimage continuous_snd) ?_ ?_
  · refine continuousOn_of_forall_continuousAt fun p hp => ?_
    have hx' := one_sub_mul_ofReal_mem_slitPlane (mem_appellDomain1.1 hp.2).1 hp.1
    have hy' := one_sub_snd_mul_one_sub_mem_slitPlane hp.2 hp.1
    refine ContinuousAt.mul ?_ ?_
    · exact ContinuousAt.cpow (by fun_prop) (by fun_prop) hx'
    · exact ContinuousAt.regularizedGaussHypergeometric (by fun_prop) (by fun_prop) (by fun_prop)
        (by fun_prop) hy'
  · intro u hu q hq
    have hu := Ioo_subset_Icc_self hu
    refine DifferentiableAt.differentiableWithinAt (DifferentiableAt.mul ?_ ?_)
    · exact DifferentiableAt.cpow (by fun_prop) (by fun_prop)
        (one_sub_mul_ofReal_mem_slitPlane (mem_appellDomain1.1 hq).1 hu)
    · exact (analyticAt_regularizedGaussHypergeometric
        (x := (q.1 1, q.1 3, q.1 4 - q.1 2, q.2.2 * (1 - (u : ℂ))))
        (one_sub_snd_mul_one_sub_mem_slitPlane hq hu)).differentiableAt.comp
          (f := fun q : (Fin 5 → ℂ) × (ℂ × ℂ) =>
            (q.1 1, q.1 3, q.1 4 - q.1 2, q.2.2 * (1 - (u : ℂ)))) q (by fun_prop)

/-- **The single integral is the Appell series.** For `0 < re β < re γ`, on the bidisc
`max(‖x‖, ‖y‖) < 1`, the integral `appellF3GaussIntegral α α′ β β′ γ x y` is the sum of the
regularized series `𝐅₃(α, α′; β, β′; γ; x, y)`. -/
theorem appellF3GaussIntegral_eq_series (a a' b' : ℂ) {b c x y : ℂ} (hb : 0 < b.re)
    (hbc : b.re < c.re) (hxy : (x, y) ∈ appellBidisc) :
    appellF3GaussIntegral a a' b b' c x y = regularizedAppellF3Series a a' b b' c x y := by
  obtain ⟨hx, hy⟩ := mem_appellBidisc.1 hxy
  -- the terms of the series of the Gauss function in the integrand
  let e : ℕ → ℂ := fun n => (regularizedGaussHGFunSeries a' b' (c - b)).coeff n * y ^ n
  have he : Summable fun n => ‖e n‖ := summable_norm_regularizedGaussHGFun a' b' (c - b) hy
  have hpow (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1) : ‖1 - (u : ℂ)‖ ≤ 1 := by
    rw [← ofReal_one, ← ofReal_sub, norm_real, Real.norm_of_nonneg (sub_pos.2 hu.2).le]
    linarith [hu.1]
  have hle (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1) (n : ℕ) : ‖e n * (1 - (u : ℂ)) ^ n‖ ≤ ‖e n‖ := by
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (hpow u hu))
  have hs (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1) : Summable fun n => ‖e n * (1 - (u : ℂ)) ^ n‖ :=
    he.of_nonneg_of_le (fun _ => norm_nonneg _) (hle u hu)
  -- integrate that series term by term
  have key := TauCeti.MeasureTheory.hasSum_integral_smul_of_tsum_norm_le
    (W := fun n (u : ℝ) => e n * (1 - (u : ℂ)) ^ n) (C := ∑' n, ‖e n‖)
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
      (intervalIntegrable_eulerIntegrand a hb hbc (one_sub_mem_slitPlane_of_norm_lt_one hx)))
    (fun n => (by fun_prop : Continuous _).aestronglyMeasurable)
    (ae_restrict_of_forall_mem measurableSet_Ioo hs)
    (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu => (hs u hu).tsum_le_tsum (hle u hu) he)
  simp only [smul_eq_mul, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (zero_le_one' ℝ)] at key
  have hsum : appellF3GaussIntegral a a' b b' c x y = (Gamma b)⁻¹ *
      ∫ u : ℝ in 0..1, (u : ℂ) ^ (b - 1) * (1 - (u : ℂ)) ^ (c - b - 1) * (1 - x * u) ^ (-a) *
        ∑' n, e n * (1 - (u : ℂ)) ^ n := by
    rw [appellF3GaussIntegral_def]
    congr 1
    refine intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun u hu => ?_
    have hyu : ‖y * (1 - u)‖ < 1 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg y) (hpow u hu)).trans_lt hy
    rw [regularizedGaussHypergeometric_eq_regularizedGaussHGFun _ _ _ hyu,
      ← (hasSum_regularizedGaussHGFun a' b' (c - b) hyu).tsum_eq, mul_assoc _ _ (tsum _)]
    simp only [e, mul_pow, mul_assoc]
  rw [hsum]
  refine (key.mul_left (Gamma b)⁻¹).unique
    ((hasSum_regularizedAppellF3Series_fiber a a' b b' c hxy).congr_fun fun n => ?_)
  have : (0 : ℝ) ≤ n := n.cast_nonneg
  have hΓb := Gamma_ne_zero_of_re_pos hb
  have hΓ : Gamma (c - b + n) ≠ 0 := Gamma_ne_zero_of_re_pos (by
    simp only [sub_re, add_re, natCast_re]
    linarith)
  have hE := regularizedGaussHGFun_eq_eulerIntegral a hb (c := c + n)
    (by simp only [add_re, natCast_re]; linarith) hx
  rw [eulerIntegral_add_natCast_right, eq_inv_mul_iff_mul_eq₀ (mul_ne_zero hΓb hΓ)] at hE
  simp only [mul_left_comm _ (e n), intervalIntegral.integral_const_mul]
  rw [← hE]
  simp only [e, coeff_regularizedGaussHGFunSeries]
  field_simp

/-- For fixed parameters with `0 < re β < re γ`, the single integral continues the regularized
series `𝐅₃` analytically to the principal domain `appellDomain1`. -/
theorem isAppellContinuation_appellF3GaussIntegral (a a' b' : ℂ) {b c : ℂ} (hb : 0 < b.re)
    (hbc : b.re < c.re) :
    IsAppellContinuation appellDomain1 (fun p => regularizedAppellF3Series a a' b b' c p.1 p.2)
      (fun p => appellF3GaussIntegral a a' b b' c p.1 p.2) where
  analyticOnNhd := by
    have h := analyticOnNhd_appellF3GaussIntegral_joint.comp
      (f := fun p : ℂ × ℂ => (![a, a', b, b', c], p)) (analyticOnNhd_const.prod analyticOnNhd_id)
      fun p hp => ⟨hb, hbc, hp⟩
    simpa [Function.comp_def] using h
  eqOn_appellSimplex _ hp :=
    appellF3GaussIntegral_eq_series a a' b' hb hbc (appellSimplex_subset_appellBidisc hp)

/-! ### The integral over the triangle -/

/-- The substitution `v = (1 - u) t` in the integrand of `E₃`, for `u < 1`: the powers of
`1 - u` combine to `(1 - u) ^ (c - b - 1)`. -/
private theorem eulerIntegrand_comp (a a' b b' c x y : ℂ) {u : ℝ} (hu : u < 1) (t : ℝ) :
    (1 - u) • ((u : ℂ) ^ (b - 1) * (((1 - u) * t : ℝ) : ℂ) ^ (b' - 1) *
        (1 - (u : ℂ) - ((1 - u) * t : ℝ)) ^ (c - b - b' - 1) *
        (1 - u * x) ^ (-a) * (1 - ((1 - u) * t : ℝ) * y) ^ (-a')) =
      (u : ℂ) ^ (b - 1) * (1 - (u : ℂ)) ^ (c - b - 1) * (1 - x * u) ^ (-a) *
        ((t : ℂ) ^ (b' - 1) * (1 - (t : ℂ)) ^ (c - b - b' - 1) *
          (1 - y * (1 - u) * t) ^ (-a')) := by
  have hu1 : 0 < 1 - u := sub_pos.2 hu
  have hu0 : ((1 - u : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hu1.ne'
  have h1 : 1 - (u : ℂ) - ((1 - u) * t : ℝ) = ((1 - u : ℝ) : ℂ) * ((1 - t : ℝ) : ℂ) := by
    push_cast; ring
  have h2 : c - b - 1 = 1 + (b' - 1) + (c - b - b' - 1) := by ring
  have h3 : 1 - (u : ℂ) = ((1 - u : ℝ) : ℂ) := by push_cast; ring
  have h4 : 1 - (t : ℂ) = ((1 - t : ℝ) : ℂ) := by push_cast; ring
  have h5 : 1 - ((1 - u) * t : ℝ) * y = 1 - y * ((1 - u : ℝ) : ℂ) * t := by push_cast; ring
  rw [h1, h5, h3, h4, ofReal_mul, ofReal_mul_cpow hu1.le, ofReal_mul_cpow hu1.le, h2,
    cpow_add _ _ hu0, cpow_add _ _ hu0, cpow_one, real_smul, mul_comm (u : ℂ) x]
  ring

/-- After the substitution `v = (1 - u) t`, the integrand of `E₃` is integrable on the unit
square. -/
private theorem integrableOn_comp (a a' : ℂ) {b b' c x y : ℂ} (hb : 0 < b.re) (hb' : 0 < b'.re)
    (hc : 0 < (c - b - b').re) (hxy : (x, y) ∈ appellDomain1) :
    IntegrableOn (fun p : ℝ × ℝ => (p.1 : ℂ) ^ (b - 1) * (1 - (p.1 : ℂ)) ^ (c - b - 1) *
        (1 - x * p.1) ^ (-a) * ((p.2 : ℂ) ^ (b' - 1) * (1 - (p.2 : ℂ)) ^ (c - b - b' - 1) *
          (1 - y * (1 - p.1) * p.2) ^ (-a'))) (Ioo 0 1 ×ˢ Ioo 0 1) := by
  have hcb : 0 < (c - b).re := by simp only [sub_re] at hc ⊢; linarith
  have h1 := (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).1
    (betaIntegral_convergent hb hcb)
  have h2 := (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).1
    (betaIntegral_convergent hb' hc)
  have h := Integrable.mul_prod h1 h2
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at h
  have hk : ContinuousOn (fun p : ℝ × ℝ => (1 - x * p.1) ^ (-a) * (1 - y * (1 - p.1) * p.2) ^ (-a'))
      (Icc 0 1 ×ˢ Icc 0 1) := by
    refine continuousOn_of_forall_continuousAt fun p hp => ?_
    have hx' := one_sub_mul_ofReal_mem_slitPlane (mem_appellDomain1.1 hxy).1 hp.1
    have hy' := one_sub_mul_ofReal_mem_slitPlane
      (one_sub_snd_mul_one_sub_mem_slitPlane hxy hp.1) hp.2
    exact ContinuousAt.mul (ContinuousAt.cpow (by fun_prop) (by fun_prop) hx')
      (ContinuousAt.cpow (by fun_prop) (by fun_prop) hy')
  refine ((IntegrableOn.mul_continuousOn h hk (isCompact_Icc.prod isCompact_Icc)).mono_set
    (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)).congr_fun (fun p _ => ?_)
      (measurableSet_Ioo.prod measurableSet_Ioo)
  dsimp only
  ring

/-- The integrand of Euler's integral for `F₃` is integrable on the triangle when `re β`, `re β′`
and `re (γ − β − β′)` are positive and `(x, y) ∈ appellDomain1`. -/
theorem integrableOn_appellF3EulerIntegrand (a a' : ℂ) {b b' c x y : ℂ} (hb : 0 < b.re)
    (hb' : 0 < b'.re) (hc : 0 < (c - b - b').re) (hxy : (x, y) ∈ appellDomain1) :
    IntegrableOn (fun p : ℝ × ℝ => (p.1 : ℂ) ^ (b - 1) * (p.2 : ℂ) ^ (b' - 1) *
      (1 - (p.1 : ℂ) - p.2) ^ (c - b - b' - 1) * (1 - p.1 * x) ^ (-a) * (1 - p.2 * y) ^ (-a'))
      appellTriangle := by
  rw [appellTriangle_def, integrableOn_unitTriangle_iff]
  exact (integrableOn_comp a a' hb hb' hc hxy).congr_fun
    (fun p hp => (eulerIntegrand_comp a a' b b' c x y hp.1.2 _).symm)
    (measurableSet_Ioo.prod measurableSet_Ioo)

/-- **Euler's integral for `F₃` as a single integral**: when `re β`, `re β′` and `re (γ − β − β′)`
are positive and `(x, y) ∈ appellDomain1`, `E₃(α, α′; β, β′; γ; x, y)` is
`(Γ(β))⁻¹ ∫₀¹ u^{β−1} (1 − u)^{γ−β−1} (1 − xu)^{−α} 𝐅(α′, β′; γ − β; y(1 − u)) du`. -/
theorem appellF3EulerIntegral_eq_gaussIntegral (a a' : ℂ) {b b' c x y : ℂ} (hb : 0 < b.re)
    (hb' : 0 < b'.re) (hc : 0 < (c - b - b').re) (hxy : (x, y) ∈ appellDomain1) :
    appellF3EulerIntegral a a' b b' c x y = appellF3GaussIntegral a a' b b' c x y := by
  rw [appellF3EulerIntegral_def, appellTriangle_def, setIntegral_unitTriangle,
    setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo)
      (fun p hp => eulerIntegrand_comp a a' b b' c x y hp.1.2 _),
    Measure.volume_eq_prod, setIntegral_prod _ (integrableOn_comp a a' hb hb' hc hxy),
    appellF3GaussIntegral_def, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, mul_assoc (Gamma b), mul_inv, mul_assoc,
    ← integral_const_mul (Gamma b' * Gamma (c - b - b'))⁻¹]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
  dsimp only
  -- the inner integral is Euler's integral for the Gauss function
  rw [regularizedGaussHypergeometric_eq_eulerIntegral (one_sub_snd_mul_one_sub_mem_slitPlane
      hxy (Ioo_subset_Icc_self hu)) hb'
      (by simpa only [sub_re, sub_pos] using hc), eulerIntegral_def,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, integral_const_mul]
  ring

/-- **Joint holomorphy of Euler's integral for `F₃`.** The map
`(α, α′, β, β′, γ, x, y) ↦ E₃(α, α′; β, β′; γ; x, y)`, with the parameters `q.1 0`, …, `q.1 4` and
the variables `q.2`, is analytic on the region where `re β`, `re β′` and `re (γ − β − β′)` are
positive and `(x, y) ∈ appellDomain1`. -/
theorem analyticOnNhd_appellF3EulerIntegral_joint :
    AnalyticOnNhd ℂ (fun q : (Fin 5 → ℂ) × (ℂ × ℂ) =>
        appellF3EulerIntegral (q.1 0) (q.1 1) (q.1 2) (q.1 3) (q.1 4) q.2.1 q.2.2)
      {q | 0 < (q.1 2).re ∧ 0 < (q.1 3).re ∧ 0 < (q.1 4 - q.1 2 - q.1 3).re ∧
        q.2 ∈ appellDomain1} := by
  refine (analyticOnNhd_appellF3GaussIntegral_joint.mono fun q hq => ?_).congr ?_ fun q hq =>
    (appellF3EulerIntegral_eq_gaussIntegral _ _ hq.1 hq.2.1 hq.2.2.1 hq.2.2.2).symm
  · obtain ⟨h1, h2, h3, h4⟩ := hq
    simp only [sub_re] at h3
    exact ⟨h1, by linarith, h4⟩
  · have hre {f : (Fin 5 → ℂ) × (ℂ × ℂ) → ℂ} (hf : Continuous f) : IsOpen {q | 0 < (f q).re} :=
      isOpen_lt continuous_const (continuous_re.comp hf)
    exact (hre (by fun_prop)).inter ((hre (by fun_prop)).inter ((hre (by fun_prop)).inter
      (isOpen_appellDomain1.preimage continuous_snd)))

/-- **Euler's integral for `F₃` is the Appell series.** When `re β`, `re β′` and `re (γ − β − β′)`
are positive, `E₃(α, α′; β, β′; γ; x, y)` is the sum of the regularized series `𝐅₃` on the bidisc
`max(‖x‖, ‖y‖) < 1` (DLMF 16.15.3). -/
theorem appellF3EulerIntegral_eq_series (a a' : ℂ) {b b' c x y : ℂ} (hb : 0 < b.re)
    (hb' : 0 < b'.re) (hc : 0 < (c - b - b').re) (hxy : (x, y) ∈ appellBidisc) :
    appellF3EulerIntegral a a' b b' c x y = regularizedAppellF3Series a a' b b' c x y := by
  rw [appellF3EulerIntegral_eq_gaussIntegral a a' hb hb' hc
    (appellBidisc_subset_appellDomain1 hxy)]
  refine appellF3GaussIntegral_eq_series a a' b' hb ?_ hxy
  simp only [sub_re] at hc
  linarith

end Complex
