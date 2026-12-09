/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Theta.CubicSection
import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.WeierstrassModel
import TauCeti.Analysis.SpecialFunctions.Elliptic.Uniformization

/-!
# Theta functions as polynomials in the translated coordinates

Let `(Λ, t, a₁)` be a normalised pointed lattice (`PeriodPair.IsNormalizedPointed`), with
`θ = L.translatedTheta t`, `x = L.translatedX t` and `y = L.translatedY t a₁`. Every theta
function `f` of degree `m` of `θ` has the normal form

`f = θ ^ m (P₀(x) + y P₁(x))` off `-t + Λ`, with `2 deg P₀ ≤ m` and `2 deg P₁ + 3 ≤ m`

(`PeriodPair.IsNormalizedPointed.exists_eq_translatedTheta_pow_mul_eval`), obtained by rewriting
the spanning monomial sections `θ^a (σ²)^b G^c`, `c ≤ 1`, as `θ^m x^b y^c`. If `f` is even, then
`P₁ = 0` (`PeriodPair.IsNormalizedPointed.exists_eq_translatedTheta_pow_mul_eval_of_even`): `θ`
and `x` are even and `y(z) - y(-z) = x'(z)`, so `x' P₁(x) = 0`; as `x'² = x (4x² + a₁² x + 4)`
and `x` takes every value off `-t + Λ` (`PeriodPair.exists_translatedX_eq`), `P₁ = 0`.

## References

* The statements follow `New.CMLattice.exists_eq_theta_pow_mul_eval`,
  `New.CMLattice.eq_zero_of_even_of_eq_theta_pow_mul_eval`,
  `New.CMLattice.exists_eq_theta_pow_mul_eval_of_even` and `New.CMLattice.exists_translatedX_eq`
  in `Lib/CM/Integrality/IntegralSections.lean` of the folder `grh` of
  https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207
  (Apache 2.0, Copyright 2026 Anthropic, PBC), generalized from `CMLattice d` to normalised
  pointed lattices.
-/

public section

open Polynomial

namespace PeriodPair

/-- The translated coordinate `x = L.translatedX t` takes every value at a point `z` with
`z + t ∉ Λ`. -/
theorem exists_translatedX_eq (L : PeriodPair) (t c : ℂ) :
    ∃ z, z + t ∉ L.lattice ∧ L.translatedX t z = c := by
  obtain ⟨w, hw, hw_eq⟩ := L.exists_weierstrassP_eq (c + ℘[L] t)
  exact ⟨w - t, by simpa using hw, by simp [hw_eq]⟩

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
  rw [h.thetaSpace_eq_span_monomialSection] at hf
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
    rw [Pi.add_apply, hF z hz, hG z hz, eval_add, eval_add]
    ring
  | smul r f _ hf =>
    obtain ⟨P₀, P₁, hP₀, hP₁, hF⟩ := hf
    refine ⟨r • P₀, r • P₁, fun i hi ↦ hP₀ i fun h0 ↦ hi (by simp [h0]),
      fun i hi ↦ hP₁ i fun h0 ↦ hi (by simp [h0]), fun z hz ↦ ?_⟩
    rw [Pi.smul_apply, hF z hz, eval_smul, eval_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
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
  -- Multiply by `x'`, whose square is `x Q(x)`; as `x` takes every value, `X Q P₁ = 0`.
  let Q : ℂ[X] := 4 * X ^ 2 + C (a₁ ^ 2) * X + 4
  have hQ (c : ℂ) : Q.eval c = 4 * c ^ 2 + a₁ ^ 2 * c + 4 := by simp [Q]
  have hQ_ne : Q ≠ 0 := fun h ↦ by simpa [h] using hQ 0
  have hprod : X * Q * P₁ = 0 := by
    refine Polynomial.funext fun c ↦ ?_
    obtain ⟨z, hz, rfl⟩ := L.exists_translatedX_eq t c
    rw [eval_mul, eval_mul, eval_X, hQ, eval_zero, ← h.deriv_translatedX_sq hz, sq, mul_assoc,
      hodd z hz, mul_zero]
  exact (mul_eq_zero_iff_left (mul_ne_zero X_ne_zero hQ_ne)).1 hprod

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

end PeriodPair
