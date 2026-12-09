/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PowerSeries.ComplexPower
import TauCeti.RingTheory.PowerSeries.LagrangeBurmann

/-!
# The coefficients of Laplace's method

Let `p(t) - p(a) = (t - a) ^ μ * P(t - a)` and `q(t) = (t - a) ^ (λ - 1) * Q(t - a)` near the
left endpoint `a` of a Laplace integral `∫ e^{-x p(t)} q(t) dt`, with power series
`P = ∑ pₛ Xˢ`, `Q = ∑ qₛ Xˢ` and `p₀ ≠ 0`. When the hypotheses of Laplace's method hold (in the
usual setting `μ > 0`, with the analytic conditions of DLMF 2.3(iii) on `p` and `q`), the
asymptotic expansion has the coefficients (DLMF 2.3.15–2.3.17)

`bₛ = μ⁻¹ * [Xˢ] (Q * P ^ (-(λ + s) / μ))`.

This file defines and computes these formal coefficients from `μ`, `λ`, `P` and `Q`; it does not
state the analytic expansion. It also identifies them with the coefficients of the composite
series that the analytic expansion produces (DLMF 2.3.16): with `w = v ^ (1/μ)`, where
`v = p(t) - p(a)`, the variable `t - a` is a power series `U` in `w` with
`U = w P(U) ^ (-1/μ)`, and `q / p′ = v ^ ((λ - μ)/μ) K(U)` with
`K = P ^ (-(λ - μ)/μ) Q (μ P + X P′)⁻¹`. By the Lagrange–Bürmann formula the coefficients of
`K(U)` are exactly the `bₛ`. The definition is total: it is a formal expression for every
real `μ` (for `μ = 0` it is the junk value `0`) and every pair of series.

The power of `P` is the formal complex power `PowerSeries.formalCpow` on the branch fixed by a
logarithm `ℓ` of `p₀`, so that `p₀ ^ r` means `Complex.exp (r * ℓ)`. At a real endpoint with
`p₀ > 0` the convention is `ℓ = Real.log p₀`; for contour integrals the branch is part of the
data.

## Main definitions

* `Asymptotics.laplaceCoeff μ lam ℓ P Q s`: the coefficient `bₛ`.

## Main results

* `Asymptotics.laplaceCoeff_eq_sum`: `bₛ` as a finite convolution of the coefficients of `Q`
  and of the formal power of `P`.
* `Asymptotics.laplaceCoeff_zero`, `Asymptotics.laplaceCoeff_one`, `Asymptotics.laplaceCoeff_two`:
  the explicit `b₀`, `b₁`, `b₂` of DLMF 2.3.17.
* `Asymptotics.laplaceCoeff_add`, `Asymptotics.laplaceCoeff_smul`,
  `Asymptotics.laplaceCoeff_amplitude_zero`: `bₛ` is linear in the amplitude `Q`.
* `Asymptotics.coeff_subst_eq_laplaceCoeff`: `bₛ` is the coefficient of `Xˢ` in `K(U)`, where
  `U = X P(U) ^ (-1/μ)` and `K = P ^ (-(λ - μ)/μ) Q (μ P + X P′)⁻¹`.
* `Asymptotics.laplaceCoeff_C_cexp`, `Asymptotics.laplaceCoeff_phase_one`,
  `Asymptotics.laplaceCoeff_phase_one_amplitude_one`: the case of a constant phase series `P`;
  for `P = 1` and `ℓ = 0`, `bₛ = μ⁻¹ qₛ`, and for `P = Q = 1` and `ℓ = 0`, `b₀ = μ⁻¹` and all
  other `bₛ` vanish.

## Implementation notes

The definition and the computation of `b₀`, `b₁`, `b₂` are adapted from lean-DLMF
(`DLMF/AsymptoticApproximations/Integrals/Basic.lean`, `laplaceCoeff` and `binomSeriesCoeff`, and
`DLMF/AsymptoticApproximations/Integrals/Laplace.lean`, `laplaceCoeff_zero`, `laplaceCoeff_one`,
`laplaceCoeff_two`, `binomSeriesCoeff_one` and `binomSeriesCoeff_two`), restated with the formal
complex power `PowerSeries.formalCpow`. There `binomSeriesCoeff p β n` is the coefficient
`[τⁿ] (P/p₀) ^ β` of the binomial series, and `binomSeriesCoeff_one`, `binomSeriesCoeff_two` give
its linear and quadratic values `β p₁/p₀` and `β p₂/p₀ + β (β - 1)/2 (p₁/p₀)²`. Here the same
values are `PowerSeries.coeff_one_formalCpow` and `PowerSeries.coeff_two_formalCpow`, which also
carry the factor `p₀ ^ β`; the quadratic one rests on `PowerSeries.coeff_two_binomialPow`, the
quadratic coefficient of a binomial power of a series with constant coefficient `1`.

The identification with `K(U)` follows the residue computation of Olver, Chapter 3, §8: the
`Xˢ`-coefficient of `K(U)` is `μ⁻¹ [Xˢ] G(U) U′` for `G = Q P ^ ((1 - λ)/μ)`, which the
Lagrange–Bürmann formula `PowerSeries.coeff_subst_mul_derivative_of_eq_X_mul_subst` turns into
`μ⁻¹ [Xˢ] G P ^ (-(s + 1)/μ)`.

## References

* [DLMF] *NIST Digital Library of Mathematical Functions*, §2.3(iii),
  <https://dlmf.nist.gov/2.3#iii>.
* F. W. J. Olver, *Asymptotics and Special Functions*, Academic Press, 1974, Chapter 3, §8.
-/

public section

open Finset PowerSeries

namespace Asymptotics

/-- The formal coefficient `bₛ = μ⁻¹ * [Xˢ] (Q * P ^ (-(λ + s) / μ))` of Laplace's method
(DLMF 2.3.15–2.3.17), where `p(t) - p(a) = (t - a) ^ μ * P(t - a)`,
`q(t) = (t - a) ^ (λ - 1) * Q(t - a)`, and the power of `P` is taken on the branch fixed by the
logarithm `ℓ` of its constant coefficient. It is the coefficient of the asymptotic expansion when
the hypotheses of Laplace's method hold, in the usual setting `μ > 0`; as a definition it is
total in `μ`, `λ`, `ℓ`, `P` and `Q`. -/
noncomputable def laplaceCoeff (μ : ℝ) (lam ℓ : ℂ) (P Q : ℂ⟦X⟧) (s : ℕ) : ℂ :=
  (μ : ℂ)⁻¹ * coeff s (Q * P.formalCpow ℓ (-(lam + s) / μ))

/-- Definitional equation for `laplaceCoeff`. -/
theorem laplaceCoeff_def (μ : ℝ) (lam ℓ : ℂ) (P Q : ℂ⟦X⟧) (s : ℕ) :
    laplaceCoeff μ lam ℓ P Q s = (μ : ℂ)⁻¹ * coeff s (Q * P.formalCpow ℓ (-(lam + s) / μ)) :=
  (rfl)

/-- The Laplace coefficient `bₛ` as the finite convolution
`μ⁻¹ * ∑_{j ≤ s} q_j * [X^{s - j}] P ^ (-(λ + s) / μ)`. -/
theorem laplaceCoeff_eq_sum (μ : ℝ) (lam ℓ : ℂ) (P Q : ℂ⟦X⟧) (s : ℕ) :
    laplaceCoeff μ lam ℓ P Q s = (μ : ℂ)⁻¹ * ∑ j ∈ range (s + 1),
      coeff j Q * coeff (s - j) (P.formalCpow ℓ (-(lam + s) / μ)) := by
  rw [laplaceCoeff_def, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

/-- The Laplace coefficients are additive in the amplitude `Q`. -/
theorem laplaceCoeff_add (μ : ℝ) (lam ℓ : ℂ) (P Q₁ Q₂ : ℂ⟦X⟧) (s : ℕ) :
    laplaceCoeff μ lam ℓ P (Q₁ + Q₂) s =
      laplaceCoeff μ lam ℓ P Q₁ s + laplaceCoeff μ lam ℓ P Q₂ s := by
  simp only [laplaceCoeff_def, add_mul, map_add, mul_add]

/-- The Laplace coefficients are homogeneous in the amplitude `Q`. -/
theorem laplaceCoeff_smul (μ : ℝ) (lam ℓ : ℂ) (P Q : ℂ⟦X⟧) (c : ℂ) (s : ℕ) :
    laplaceCoeff μ lam ℓ P (c • Q) s = c * laplaceCoeff μ lam ℓ P Q s := by
  simp only [laplaceCoeff_def, smul_mul_assoc, LinearMap.map_smul_of_tower, smul_eq_mul]
  ring

/-- The Laplace coefficients of the zero amplitude vanish. -/
@[simp]
theorem laplaceCoeff_amplitude_zero (μ : ℝ) (lam ℓ : ℂ) (P : ℂ⟦X⟧) (s : ℕ) :
    laplaceCoeff μ lam ℓ P 0 s = 0 := by
  simp [laplaceCoeff_def]

/-- For a constant series `P = Complex.exp ℓ` on the branch `ℓ`, the Laplace coefficient is
`bₛ = μ⁻¹ * Complex.exp (-(λ + s) / μ * ℓ) * qₛ`. -/
@[simp]
theorem laplaceCoeff_C_cexp (μ : ℝ) (lam ℓ : ℂ) (Q : ℂ⟦X⟧) (s : ℕ) :
    laplaceCoeff μ lam ℓ (C (Complex.exp ℓ)) Q s =
      (μ : ℂ)⁻¹ * Complex.exp (-(lam + s) / μ * ℓ) * coeff s Q := by
  rw [laplaceCoeff_def, formalCpow_C_cexp, coeff_mul_C]
  ring

/-- For the phase series `P = 1` on the branch `ℓ = 0`, the Laplace coefficients are
`bₛ = μ⁻¹ qₛ`. -/
@[simp]
theorem laplaceCoeff_phase_one (μ : ℝ) (lam : ℂ) (Q : ℂ⟦X⟧) (s : ℕ) :
    laplaceCoeff μ lam 0 1 Q s = (μ : ℂ)⁻¹ * coeff s Q := by
  simpa using laplaceCoeff_C_cexp μ lam 0 Q s

/-- For the phase series `P = 1` on the branch `ℓ = 0` and the amplitude `Q = 1`, the Laplace
coefficients are `b₀ = μ⁻¹` and `bₛ = 0` for `s ≥ 1`. -/
theorem laplaceCoeff_phase_one_amplitude_one (μ : ℝ) (lam : ℂ) (s : ℕ) :
    laplaceCoeff μ lam 0 1 1 s = if s = 0 then (μ : ℂ)⁻¹ else 0 := by
  rw [laplaceCoeff_phase_one, coeff_one]
  split_ifs <;> simp

/-- **DLMF 2.3.17** for `b₀`: if `constantCoeff P = Complex.exp ℓ`, then
`b₀ = q₀ * p₀ ^ (-λ / μ) / μ`, where the
branch-dependent power `p₀ ^ (-λ / μ)` means `Complex.exp (-λ / μ * ℓ)`. -/
theorem laplaceCoeff_zero {μ : ℝ} {lam ℓ : ℂ} {P : ℂ⟦X⟧} (hP : constantCoeff P = Complex.exp ℓ)
    (Q : ℂ⟦X⟧) :
    laplaceCoeff μ lam ℓ P Q 0 = constantCoeff Q * Complex.exp (-lam / μ * ℓ) / μ := by
  rw [laplaceCoeff_def, coeff_zero_eq_constantCoeff_apply, map_mul,
    constantCoeff_formalCpow hP, Nat.cast_zero, add_zero]
  ring

/-- **DLMF 2.3.17** for `b₁`: if `constantCoeff P = Complex.exp ℓ`, then
`b₁ = p₀ ^ (-(λ + 1) / μ) * (q₁ / μ - (λ + 1) * p₁ * q₀ / (μ ^ 2 * p₀))`, where the
branch-dependent power `p₀ ^ (-(λ + 1) / μ)` means `Complex.exp (-(λ + 1) / μ * ℓ)`. -/
theorem laplaceCoeff_one {μ : ℝ} {lam ℓ : ℂ} {P : ℂ⟦X⟧} (hP : constantCoeff P = Complex.exp ℓ)
    (Q : ℂ⟦X⟧) :
    laplaceCoeff μ lam ℓ P Q 1 = Complex.exp (-(lam + 1) / μ * ℓ) *
      (coeff 1 Q / μ - (lam + 1) * coeff 1 P * constantCoeff Q / (μ ^ 2 * constantCoeff P)) := by
  have hE : Complex.exp ℓ ≠ 0 := Complex.exp_ne_zero ℓ
  have h1 (r : ℂ) : Complex.exp ((r - 1) * ℓ) = Complex.exp (r * ℓ) / Complex.exp ℓ := by
    simpa using Complex.exp_sub_natCast_mul r ℓ 1
  rw [laplaceCoeff_eq_sum]
  rcases eq_or_ne (μ : ℂ) 0 with hμ | hμ
  · simp [hμ]
  -- Expand the convolution `q₀ [X¹] P ^ r + q₁ [X⁰] P ^ r`, then insert the coefficients of the
  -- formal power.
  simp [sum_range_succ, constantCoeff_formalCpow hP, coeff_one_formalCpow hP, hP, h1]
  field_simp
  ring

/-- **DLMF 2.3.17** for `b₂`: if `constantCoeff P = Complex.exp ℓ`, then
`b₂ = p₀ ^ (-(λ + 2) / μ) * (q₂ / μ - (λ + 2) * (p₁ * q₁ + p₂ * q₀) / (μ ^ 2 * p₀) +
(λ + 2) * (λ + μ + 2) * p₁ ^ 2 * q₀ / (2 * μ ^ 3 * p₀ ^ 2))`, where the
branch-dependent power `p₀ ^ (-(λ + 2) / μ)` means `Complex.exp (-(λ + 2) / μ * ℓ)`. -/
theorem laplaceCoeff_two {μ : ℝ} {lam ℓ : ℂ} {P : ℂ⟦X⟧} (hP : constantCoeff P = Complex.exp ℓ)
    (Q : ℂ⟦X⟧) :
    laplaceCoeff μ lam ℓ P Q 2 = Complex.exp (-(lam + 2) / μ * ℓ) *
      (coeff 2 Q / μ -
        (lam + 2) * (coeff 1 P * coeff 1 Q + coeff 2 P * constantCoeff Q) /
          (μ ^ 2 * constantCoeff P) +
        (lam + 2) * (lam + μ + 2) * coeff 1 P ^ 2 * constantCoeff Q /
          (2 * μ ^ 3 * constantCoeff P ^ 2)) := by
  have hE : Complex.exp ℓ ≠ 0 := Complex.exp_ne_zero ℓ
  have h1 (r : ℂ) : Complex.exp ((r - 1) * ℓ) = Complex.exp (r * ℓ) / Complex.exp ℓ := by
    simpa using Complex.exp_sub_natCast_mul r ℓ 1
  have h2 (r : ℂ) : Complex.exp ((r - 2) * ℓ) = Complex.exp (r * ℓ) / Complex.exp ℓ ^ 2 := by
    simpa using Complex.exp_sub_natCast_mul r ℓ 2
  rw [laplaceCoeff_eq_sum]
  rcases eq_or_ne (μ : ℂ) 0 with hμ | hμ
  · simp [hμ]
  -- Expand the convolution `q₀ [X²] P ^ r + q₁ [X¹] P ^ r + q₂ [X⁰] P ^ r`, then insert the
  -- coefficients of the formal power.
  simp [sum_range_succ, constantCoeff_formalCpow hP, coeff_one_formalCpow hP,
    coeff_two_formalCpow hP, hP, h1, h2]
  field_simp
  ring

/-! ### The coefficients as those of a composite series -/

/-- If `U = X P(U) ^ (-1/μ)`, then `D(U) U′ = μ P(U) P(U) ^ (-1/μ)` for `D = μ P + X P′`: the formal
counterpart of `dv/dt = p′(t)` in the variable `w = v ^ (1/μ)`. -/
private lemma subst_mul_derivative_of_eq_X_mul_subst_formalCpow {μ : ℝ} (hμ : μ ≠ 0) {ℓ : ℂ}
    {P U : ℂ⟦X⟧} (hP : constantCoeff P = Complex.exp ℓ)
    (hU : U = X * (P.formalCpow ℓ (-1 / μ)).subst U) :
    (C (μ : ℂ) * P + X * d⁄dX P).subst U * d⁄dX U =
      C (μ : ℂ) * P.subst U * (P.formalCpow ℓ (-1 / μ)).subst U := by
  set Φ := P.formalCpow ℓ (-1 / μ)
  have hS := hasSubst_of_eq_X_mul_subst hU
  have hμc : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hμ
  -- `μ P Φ′ = -Φ P′`, hence `D Φ = μ P (Φ - X Φ′)`.
  have hPΦ : P * d⁄dX Φ = (-1 / μ : ℂ) • (Φ * d⁄dX P) := mul_derivative_formalCpow hP _
  have hDΦ : (C (μ : ℂ) * P + X * d⁄dX P) * Φ = C (μ : ℂ) * P * (Φ - X * d⁄dX Φ) := by
    rw [smul_eq_C_mul] at hPΦ
    have hc : C (μ : ℂ) * C (-1 / μ : ℂ) = -1 := by
      rw [← map_mul, mul_div_assoc', mul_neg_one, neg_div, div_self hμc, map_neg, map_one]
    linear_combination (C (μ : ℂ) * X) * hPΦ + X * Φ * d⁄dX P * hc
  -- Differentiating `U = X Φ(U)` gives `U′ = Φ(U) + X Φ′(U) U′`.
  have hU' : d⁄dX U = Φ.subst U + X * ((d⁄dX Φ).subst U * d⁄dX U) := by
    have h := congrArg (derivative (R := ℂ)) hU
    rwa [Derivation.leibniz, derivative_X, derivative_subst hS, smul_eq_mul, smul_eq_mul,
      mul_one, add_comm] at h
  have hsub := congrArg (fun F => F.subst U) hDΦ
  simp only [← smul_eq_C_mul, smul_mul_assoc, subst_smul hS, subst_mul hS, subst_add hS,
    subst_sub hS, subst_X hS] at hsub ⊢
  have hΦ0 : Φ.subst U ≠ 0 := by
    intro h
    have := congrArg constantCoeff h
    rw [constantCoeff_subst_of_constantCoeff_zero' (constantCoeff_eq_zero_of_eq_X_mul_subst hU),
      constantCoeff_formalCpow hP, map_zero] at this
    exact Complex.exp_ne_zero _ this
  refine mul_right_cancel₀ hΦ0 ?_
  simp only [smul_eq_C_mul] at hsub ⊢
  linear_combination d⁄dX U * hsub + C (μ : ℂ) * P.subst U * Φ.subst U * hU' -
    C (μ : ℂ) * P.subst U * (d⁄dX Φ).subst U * d⁄dX U * hU

/-- **The Laplace coefficients as coefficients of a composite series** (DLMF 2.3.15–2.3.16). Let
`U` solve `U = X P(U) ^ (-1/μ)`, the formal inverse of `t ↦ t P(t) ^ (1/μ)`. Then `bₛ` is the
coefficient of `Xˢ` in `K(U)`, where `K = P ^ (-(λ - μ)/μ) Q (μ P + X P′)⁻¹`. -/
theorem coeff_subst_eq_laplaceCoeff {μ : ℝ} (hμ : μ ≠ 0) {lam ℓ : ℂ} {P Q U : ℂ⟦X⟧}
    (hP : constantCoeff P = Complex.exp ℓ) (hU : U = X * (P.formalCpow ℓ (-1 / μ)).subst U)
    (s : ℕ) :
    coeff s ((P.formalCpow ℓ (-(lam - μ) / μ) * Q * (C (μ : ℂ) * P + X * d⁄dX P)⁻¹).subst U) =
      laplaceCoeff μ lam ℓ P Q s := by
  set Φ := P.formalCpow ℓ (-1 / μ)
  set D := C (μ : ℂ) * P + X * d⁄dX P
  set G := Q * P.formalCpow ℓ ((1 - lam) / μ)
  have hS := hasSubst_of_eq_X_mul_subst hU
  have hμc : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hμ
  have hD0 : constantCoeff D ≠ 0 := by
    simpa [D, hP] using hμc
  have hDU0 : D.subst U ≠ 0 := by
    intro h
    have := congrArg constantCoeff h
    rw [constantCoeff_subst_of_constantCoeff_zero' (constantCoeff_eq_zero_of_eq_X_mul_subst hU),
      map_zero] at this
    exact hD0 this
  -- The exponents: `P ^ (-(λ - μ)/μ) = P ^ ((1 - λ)/μ) P Φ` and
  -- `G Φ ^ (s + 1) = Q P ^ (-(λ + s)/μ)`.
  have hA : P.formalCpow ℓ (-(lam - μ) / μ) = P.formalCpow ℓ ((1 - lam) / μ) * P * Φ := by
    rw [show -(lam - μ) / μ = (1 - lam) / μ + 1 + -1 / μ by field_simp; ring,
      formalCpow_add hP, formalCpow_add hP, formalCpow_one hP]
  have hG : G * Φ ^ (s + 1) = Q * P.formalCpow ℓ (-(lam + s) / μ) := by
    rw [formalCpow_pow hP, mul_assoc, ← formalCpow_add hP]
    congr 2
    push_cast
    field_simp
    ring
  -- `μ K(U) = G(U) U′`, checked after multiplication by `D(U)`.
  have hK : C (μ : ℂ) * (P.formalCpow ℓ (-(lam - μ) / μ) * Q * D⁻¹).subst U =
      G.subst U * d⁄dX U := by
    refine mul_right_cancel₀ hDU0 ?_
    have hDD : D⁻¹.subst U * D.subst U = 1 := by
      rw [← subst_mul hS, PowerSeries.inv_mul_cancel _ hD0, subst_one]
    rw [mul_assoc (G.subst U), mul_comm (d⁄dX U),
      subst_mul_derivative_of_eq_X_mul_subst_formalCpow hμ hP hU]
    simp only [G, subst_mul hS, hA]
    linear_combination C (μ : ℂ) * (P.formalCpow ℓ ((1 - lam) / μ)).subst U * P.subst U *
      Φ.subst U * Q.subst U * hDD
  have hc := congrArg (coeff s) hK
  rw [coeff_C_mul, coeff_subst_mul_derivative_of_eq_X_mul_subst hU, hG] at hc
  rw [laplaceCoeff_def, ← hc, inv_mul_cancel_left₀ hμc]

end Asymptotics
