/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Theta.CubicSection
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Degree
import TauCeti.AlgebraicGeometry.EllipticCurve.OrderTwoForm
import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.WeierstrassModel

/-!
# Theta functions as polynomials in the translated coordinates

Let `(Λ, t, a₁)` be a normalised pointed lattice (`PeriodPair.IsNormalizedPointed`), with
`θ = L.translatedTheta t`, `x = L.translatedX t` and `y = L.translatedY t a₁`. Every theta
function `f` of degree `m` of `θ` has the normal form

`f = θ ^ m (P₀(x) + y P₁(x))` off `-t + Λ`, where `2 i ≤ m` for every nonzero coefficient of
`X ^ i` in `P₀` and `2 i + 3 ≤ m` for every nonzero coefficient of `X ^ i` in `P₁` (so `P₁ = 0`
if `m < 3`)

(`PeriodPair.IsNormalizedPointed.exists_eq_translatedTheta_pow_mul_eval`), obtained by rewriting
the spanning monomial sections `θ^a (σ²)^b G^c`, `c ≤ 1` (`PeriodPair.monomialSection`, with
`σ = L.reducedSigma` and `G = L.cubicSection t a₁`), as `θ^m x^b y^c`. The two cosets `-t + Λ` and
`t + Λ` agree, as `2 t ∈ Λ`. The polynomials `P₀`, `P₁` are what the integrality principle studies:
for sections with integral torsion values their coefficients are integral. If `f` is even, then
`P₁ = 0` (`PeriodPair.IsNormalizedPointed.exists_eq_translatedTheta_pow_mul_eval_of_even`): `θ`
and `x` are even and `y(z) - y(-z) = x'(z)`, so `x' P₁(x) = 0`; as `x'² = Ψ₂Sq(x)` with
`Ψ₂Sq = 4X³ + a₁²X² + 4X ≠ 0` the 2-division polynomial of `y² + a₁xy = x³ + x`
(`WeierstrassCurve.orderTwoForm`), and `x` takes every value off `-t + Λ`
(`PeriodPair.exists_translatedX_eq`), `P₁ = 0`. The Taylor series of `f` at `0` is
`θ ^ m (P₀(x) + y P₁(x))` in the Taylor series of `θ`, `x` and `y`
(`PeriodPair.taylorSeries_eq_translatedTheta_pow_mul_aeval_add`); this only needs `t ∉ Λ`.

## References

* The statements and proofs follow `New.CMLattice.exists_eq_theta_pow_mul_eval`,
  `New.CMLattice.eq_zero_of_even_of_eq_theta_pow_mul_eval`,
  `New.CMLattice.exists_eq_theta_pow_mul_eval_of_even`, `New.CMLattice.exists_translatedX_eq` and
  `New.CMLattice.taylorVia_eq_of_eq_theta_pow_mul_eval`
  in `grh/src/Lib/CM/Integrality/IntegralSections.lean` of
  https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207
  (Apache 2.0, Copyright 2026 Anthropic, PBC), generalized from `CMLattice d` to normalised
  pointed lattices.
-/

public section

open Polynomial

namespace PeriodPair

namespace IsNormalizedPointed

variable {L : PeriodPair} {t a₁ : ℂ}

/-- **Normal form of theta functions.** A theta function `f` of degree `m` of `θ` is
`θ ^ m (P₀(x) + y P₁(x))` off `-t + Λ`, where `x = L.translatedX t`, `y = L.translatedY t a₁`, and
every term `x ^ i` of `P₀` and `y x ^ i` of `P₁` has `2 i ≤ m`, resp. `2 i + 3 ≤ m`. -/
theorem exists_eq_translatedTheta_pow_mul_eval (h : L.IsNormalizedPointed t a₁) {m : ℕ}
    {f : ℂ → ℂ} (hf : f ∈ (m • (ZLattice.sigmaSignData L.lattice +
      TauCeti.AppellHumbertData.ofAddChar
        ((ZLattice.sigmaSignData L.lattice).riemannChar t))).thetaSpace) :
    ∃ P₀ P₁ : ℂ[X], (∀ i, P₀.coeff i ≠ 0 → 2 * i ≤ m) ∧ (∀ i, P₁.coeff i ≠ 0 → 2 * i + 3 ≤ m) ∧
      ∀ z, z + t ∉ L.lattice → f z = L.translatedTheta t z ^ m *
        (P₀.eval (L.translatedX t z) + L.translatedY t a₁ z * P₁.eval (L.translatedX t z)) := by
  rw [L.thetaSpace_eq_span_monomialSection h.notMem h.two_mul_mem a₁] at hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨a, b, c, hc, hm, rfl⟩ := hf
    subst hm
    -- The monomial `θ^m x^b y^c` contributes `x ^ b` to `P₀` if `c = 0`, and to `P₁` if `c = 1`.
    obtain rfl | rfl : c = 0 ∨ c = 1 := by omega
    · refine ⟨.monomial b 1, 0, by grind [coeff_monomial], by simp, fun z hz ↦ ?_⟩
      rw [h.monomialSection_eq_mul_translatedTheta_pow _ _ _ hz]
      simp
    · refine ⟨0, .monomial b 1, by simp, by grind [coeff_monomial], fun z hz ↦ ?_⟩
      rw [h.monomialSection_eq_mul_translatedTheta_pow _ _ _ hz]
      simp [mul_comm]
  | zero => exact ⟨0, 0, by simp, by simp, fun z _ ↦ by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨P₀, P₁, hP₀, hP₁, hF⟩ := hf
    obtain ⟨Q₀, Q₁, hQ₀, hQ₁, hG⟩ := hg
    refine ⟨P₀ + Q₀, P₁ + Q₁, by grind [coeff_add], by grind [coeff_add], fun z hz ↦ ?_⟩
    simp only [Pi.add_apply, hF z hz, hG z hz, eval_add]
    ring
  | smul r f _ hf =>
    obtain ⟨P₀, P₁, hP₀, hP₁, hF⟩ := hf
    refine ⟨r • P₀, r • P₁, fun i hi ↦ hP₀ i fun h0 ↦ hi (by simp [h0]),
      fun i hi ↦ hP₁ i fun h0 ↦ hi (by simp [h0]), fun z hz ↦ ?_⟩
    simp only [Pi.smul_apply, hF z hz, eval_smul, smul_eq_mul]
    ring

/-- If an even function `f` is `θ ^ m (P₀(x) + y P₁(x))` off `-t + Λ`, where
`x = L.translatedX t` and `y = L.translatedY t a₁`, then `P₁ = 0`. -/
theorem eq_zero_of_even_of_eq_translatedTheta_pow_mul_eval (h : L.IsNormalizedPointed t a₁)
    {m : ℕ} {f : ℂ → ℂ} (hfe : f.Even) {P₀ P₁ : ℂ[X]}
    (hF : ∀ z, z + t ∉ L.lattice → f z = L.translatedTheta t z ^ m *
      (P₀.eval (L.translatedX t z) + L.translatedY t a₁ z * P₁.eval (L.translatedX t z))) :
    P₁ = 0 := by
  have hθ (z : ℂ) : L.translatedTheta t (-z) = L.translatedTheta t z :=
    L.translatedTheta_even h.two_mul_mem z
  -- As `θ` and `x` are even, the odd part `x' P₁(x)` of the bracket vanishes.
  have hodd (z : ℂ) (hz : z + t ∉ L.lattice) :
      deriv (L.translatedX t) z * P₁.eval (L.translatedX t z) = 0 := by
    have hz' : -z + t ∉ L.lattice := by
      rwa [← L.translatedTheta_eq_zero_iff h.notMem, hθ, L.translatedTheta_eq_zero_iff h.notMem]
    have hneg := hF (-z) hz'
    rw [hfe z, hθ, L.translatedX_neg h.two_mul_mem] at hneg
    refine mul_left_cancel₀ (pow_ne_zero m ((L.translatedTheta_eq_zero_iff h.notMem).not.2 hz)) ?_
    rw [← L.translatedY_sub_translatedY_neg a₁ h.two_mul_mem hz]
    linear_combination hneg - hF z hz
  -- Multiply by `x'`, whose square is `Ψ₂Sq(x)` for the 2-division polynomial `Ψ₂Sq` of
  -- `y² + a₁ x y = x³ + x`; as `x` takes every value, `Ψ₂Sq P₁ = 0`.
  let W := WeierstrassCurve.orderTwoForm a₁
  have hΨ (z : ℂ) (hz : z + t ∉ L.lattice) :
      W.Ψ₂Sq.eval (L.translatedX t z) = deriv (L.translatedX t) z ^ 2 := by
    simp only [W, h.deriv_translatedX_sq hz, WeierstrassCurve.Ψ₂Sq,
      WeierstrassCurve.orderTwoForm_b₂, WeierstrassCurve.orderTwoForm_b₄,
      WeierstrassCurve.orderTwoForm_b₆, eval_add, eval_mul, eval_C, eval_pow, eval_X]
    ring
  have hprod : W.Ψ₂Sq * P₁ = 0 := by
    refine Polynomial.funext fun c ↦ ?_
    obtain ⟨z, hz, rfl⟩ := L.exists_translatedX_eq t c
    rw [eval_mul, hΨ z hz, eval_zero, sq, mul_assoc, hodd z hz, mul_zero]
  exact (mul_eq_zero_iff_left (W.Ψ₂Sq_ne_zero (by norm_num))).1 hprod

/-- **Normal form of even theta functions.** An even theta function `f` of degree `m` of `θ` is
`θ ^ m P(x)` off `-t + Λ`, where `x = L.translatedX t` and every term `x ^ i` of `P` has
`2 i ≤ m`. -/
theorem exists_eq_translatedTheta_pow_mul_eval_of_even (h : L.IsNormalizedPointed t a₁) {m : ℕ}
    {f : ℂ → ℂ} (hf : f ∈ (m • (ZLattice.sigmaSignData L.lattice +
      TauCeti.AppellHumbertData.ofAddChar
        ((ZLattice.sigmaSignData L.lattice).riemannChar t))).thetaSpace) (hfe : f.Even) :
    ∃ P : ℂ[X], (∀ i, P.coeff i ≠ 0 → 2 * i ≤ m) ∧
      ∀ z, z + t ∉ L.lattice → f z = L.translatedTheta t z ^ m * P.eval (L.translatedX t z) := by
  obtain ⟨P₀, P₁, hP₀, -, hF⟩ := h.exists_eq_translatedTheta_pow_mul_eval hf
  obtain rfl : P₁ = 0 := h.eq_zero_of_even_of_eq_translatedTheta_pow_mul_eval hfe hF
  exact ⟨P₀, hP₀, fun z hz ↦ by simpa using hF z hz⟩

end IsNormalizedPointed

/-- **Taylor series of the normal form.** Let `t ∉ Λ`. If `f = θ ^ m (P₀(x) + y P₁(x))` off
`-t + Λ`, where `θ = L.translatedTheta t`, `x = L.translatedX t` and `y = L.translatedY t a₁`, then
the Taylor series of `f` at `0` is `θ ^ m (P₀(x) + y P₁(x))`, computed from the Taylor series of
`θ`, `x` and `y` at `0`. -/
theorem taylorSeries_eq_translatedTheta_pow_mul_aeval_add (L : PeriodPair) {t : ℂ} (a₁ : ℂ)
    (ht : t ∉ L.lattice) {m : ℕ} {f : ℂ → ℂ} {P₀ P₁ : ℂ[X]}
    (h_eq : ∀ z, z + t ∉ L.lattice → f z = L.translatedTheta t z ^ m *
      (P₀.eval (L.translatedX t z) + L.translatedY t a₁ z * P₁.eval (L.translatedX t z))) :
    TauCeti.taylorSeries f 0 = TauCeti.taylorSeries (L.translatedTheta t) 0 ^ m *
      (Polynomial.aeval (TauCeti.taylorSeries (L.translatedX t) 0) P₀ +
        TauCeti.taylorSeries (L.translatedY t a₁) 0 *
          Polynomial.aeval (TauCeti.taylorSeries (L.translatedX t) 0) P₁) := by
  have h0 : (0 : ℂ) + t ∉ L.lattice := by simpa using ht
  have hθ := (L.differentiable_translatedTheta t).analyticAt (0 : ℂ)
  have hx := L.analyticAt_translatedX h0
  have hy := L.analyticAt_translatedY a₁ h0
  have hP (P : ℂ[X]) : AnalyticAt ℂ (fun z ↦ P.eval (L.translatedX t z)) 0 := by
    simpa only [Polynomial.coe_aeval_eq_eval] using hx.aeval_polynomial P
  have heq : f =ᶠ[nhds 0] L.translatedTheta t ^ m * ((fun z ↦ P₀.eval (L.translatedX t z)) +
      L.translatedY t a₁ * fun z ↦ P₁.eval (L.translatedX t z)) :=
    Filter.Eventually.mono ((L.isOpen_setOf_add_notMem_lattice t).mem_nhds h0) h_eq
  rw [TauCeti.taylorSeries_congr heq,
    TauCeti.taylorSeries_mul (hθ.pow m) ((hP P₀).add (hy.mul (hP P₁))),
    TauCeti.taylorSeries_add (hP P₀) (hy.mul (hP P₁)), TauCeti.taylorSeries_mul hy (hP P₁),
    TauCeti.taylorSeries_pow hθ, hx.taylorSeries_eval, hx.taylorSeries_eval]

end PeriodPair
