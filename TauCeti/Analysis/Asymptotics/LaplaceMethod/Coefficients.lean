/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PowerSeries.ComplexPower

/-!
# The coefficients of Laplace's method

Let `p(t) - p(a) = (t - a) ^ μ * P(t - a)` and `q(t) = (t - a) ^ (λ - 1) * Q(t - a)` near the
left endpoint `a` of a Laplace integral `∫ e^{-x p(t)} q(t) dt`, with power series
`P = ∑ pₛ Xˢ`, `Q = ∑ qₛ Xˢ` and `p₀ ≠ 0`. The coefficients of the asymptotic expansion given by
Laplace's method are (DLMF 2.3.15–2.3.17)

`bₛ = μ⁻¹ * [Xˢ] (Q * P ^ (-(λ + s) / μ))`,

where the power of `P` is the formal complex power `PowerSeries.formalCpow` on the branch fixed
by a logarithm `ℓ` of `p₀`. For `p₀ > 0` this is the real logarithm; for contour integrals the
branch is part of the data.

## Main definitions

* `Asymptotics.laplaceCoeff μ lam ℓ P Q s`: the coefficient `bₛ`.

## Main results

* `Asymptotics.laplaceCoeff_eq_sum`: `bₛ` as a finite convolution of the coefficients of `Q`
  and of the formal power of `P`.
* `Asymptotics.laplaceCoeff_zero`, `Asymptotics.laplaceCoeff_one`, `Asymptotics.laplaceCoeff_two`:
  the explicit `b₀`, `b₁`, `b₂` of DLMF 2.3.17.
* `Asymptotics.laplaceCoeff_C_cexp`, `Asymptotics.laplaceCoeff_one_one`: the case of a constant
  `P`; for `P = Q = 1` and `ℓ = 0`, `b₀ = μ⁻¹` and all other `bₛ` vanish.

## Implementation notes

The definition and the computation of `b₀`, `b₁`, `b₂` are adapted from lean-DLMF
(`DLMF/AsymptoticApproximations/Integrals/Basic.lean`, `laplaceCoeff`, and
`DLMF/AsymptoticApproximations/Integrals/Laplace.lean`, `laplaceCoeff_zero`, `laplaceCoeff_one`,
`laplaceCoeff_two`), restated with the formal complex power `PowerSeries.formalCpow`.

## References

* [DLMF] *NIST Digital Library of Mathematical Functions*, §2.3(iii),
  <https://dlmf.nist.gov/2.3#iii>.
* F. W. J. Olver, *Asymptotics and Special Functions*, Academic Press, 1974, Chapter 3, §8.
-/

public section

open Finset PowerSeries

namespace Asymptotics

/-- The coefficient `bₛ = μ⁻¹ * [Xˢ] (Q * P ^ (-(λ + s) / μ))` of Laplace's method
(DLMF 2.3.15–2.3.17), where `p(t) - p(a) = (t - a) ^ μ * P(t - a)`,
`q(t) = (t - a) ^ (λ - 1) * Q(t - a)`, and the power of `P` is taken on the branch fixed by the
logarithm `ℓ` of its constant coefficient. -/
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

/-- For a constant series `P = Complex.exp ℓ` on the branch `ℓ`, the Laplace coefficient is
`bₛ = μ⁻¹ * Complex.exp (-(λ + s) / μ * ℓ) * qₛ`. -/
theorem laplaceCoeff_C_cexp (μ : ℝ) (lam ℓ : ℂ) (Q : ℂ⟦X⟧) (s : ℕ) :
    laplaceCoeff μ lam ℓ (C (Complex.exp ℓ)) Q s =
      (μ : ℂ)⁻¹ * Complex.exp (-(lam + s) / μ * ℓ) * coeff s Q := by
  rw [laplaceCoeff_def, formalCpow_C_cexp, coeff_mul_C]
  ring

/-- For `P = Q = 1` and `ℓ = 0`, the Laplace coefficients are `b₀ = μ⁻¹` and `bₛ = 0` for
`s ≥ 1`. -/
@[simp]
theorem laplaceCoeff_one_one (μ : ℝ) (lam : ℂ) (s : ℕ) :
    laplaceCoeff μ lam 0 1 1 s = if s = 0 then (μ : ℂ)⁻¹ else 0 := by
  have h := laplaceCoeff_C_cexp μ lam 0 1 s
  rw [Complex.exp_zero, map_one, mul_zero, Complex.exp_zero, mul_one] at h
  rw [h, coeff_one]
  split_ifs <;> simp

/-- **DLMF 2.3.17** for `b₀`: if `constantCoeff P = Complex.exp ℓ`, then
`b₀ = q₀ * p₀ ^ (-λ / μ) / μ`, with `p₀ ^ (-λ / μ) = Complex.exp (-λ / μ * ℓ)`. -/
theorem laplaceCoeff_zero {μ : ℝ} {lam ℓ : ℂ} {P : ℂ⟦X⟧} (hP : constantCoeff P = Complex.exp ℓ)
    (Q : ℂ⟦X⟧) :
    laplaceCoeff μ lam ℓ P Q 0 = constantCoeff Q * Complex.exp (-lam / μ * ℓ) / μ := by
  rw [laplaceCoeff_def, coeff_zero_eq_constantCoeff_apply, map_mul,
    constantCoeff_formalCpow hP, Nat.cast_zero, add_zero]
  ring

/-- **DLMF 2.3.17** for `b₁`: if `constantCoeff P = Complex.exp ℓ`, then
`b₁ = p₀ ^ (-(λ + 1) / μ) * (q₁ / μ - (λ + 1) * p₁ * q₀ / (μ ^ 2 * p₀))`, with
`p₀ ^ (-(λ + 1) / μ) = Complex.exp (-(λ + 1) / μ * ℓ)`. -/
theorem laplaceCoeff_one {μ : ℝ} {lam ℓ : ℂ} {P : ℂ⟦X⟧} (hP : constantCoeff P = Complex.exp ℓ)
    (Q : ℂ⟦X⟧) :
    laplaceCoeff μ lam ℓ P Q 1 = Complex.exp (-(lam + 1) / μ * ℓ) *
      (coeff 1 Q / μ - (lam + 1) * coeff 1 P * constantCoeff Q / (μ ^ 2 * constantCoeff P)) := by
  have hE : Complex.exp ℓ ≠ 0 := Complex.exp_ne_zero ℓ
  rw [laplaceCoeff_eq_sum]
  simp only [sum_range_succ, range_zero, sum_empty, zero_add, Nat.cast_one, Nat.sub_zero,
    Nat.sub_self, coeff_zero_eq_constantCoeff_apply, constantCoeff_formalCpow hP,
    coeff_one_formalCpow hP, hP, sub_one_mul, Complex.exp_sub]
  rcases eq_or_ne (μ : ℂ) 0 with hμ | hμ
  · simp [hμ]
  · field_simp
    ring

/-- **DLMF 2.3.17** for `b₂`: if `constantCoeff P = Complex.exp ℓ`, then
`b₂ = p₀ ^ (-(λ + 2) / μ) * (q₂ / μ - (λ + 2) * (p₁ * q₁ + p₂ * q₀) / (μ ^ 2 * p₀) +
(λ + 2) * (λ + μ + 2) * p₁ ^ 2 * q₀ / (2 * μ ^ 3 * p₀ ^ 2))`, with
`p₀ ^ (-(λ + 2) / μ) = Complex.exp (-(λ + 2) / μ * ℓ)`. -/
theorem laplaceCoeff_two {μ : ℝ} {lam ℓ : ℂ} {P : ℂ⟦X⟧} (hP : constantCoeff P = Complex.exp ℓ)
    (Q : ℂ⟦X⟧) :
    laplaceCoeff μ lam ℓ P Q 2 = Complex.exp (-(lam + 2) / μ * ℓ) *
      (coeff 2 Q / μ -
        (lam + 2) * (coeff 1 P * coeff 1 Q + coeff 2 P * constantCoeff Q) /
          (μ ^ 2 * constantCoeff P) +
        (lam + 2) * (lam + μ + 2) * coeff 1 P ^ 2 * constantCoeff Q /
          (2 * μ ^ 3 * constantCoeff P ^ 2)) := by
  have hE : Complex.exp ℓ ≠ 0 := Complex.exp_ne_zero ℓ
  have h2 : ∀ r : ℂ, Complex.exp ((r - 2) * ℓ) = Complex.exp (r * ℓ) / Complex.exp ℓ ^ 2 := by
    intro r
    rw [← Complex.exp_natCast_mul, ← Complex.exp_sub]
    congr 1
    push_cast
    ring
  rw [laplaceCoeff_eq_sum]
  simp only [sum_range_succ, range_zero, sum_empty, zero_add, Nat.cast_ofNat, Nat.sub_zero,
    Nat.sub_self, Nat.add_one_sub_one, coeff_zero_eq_constantCoeff_apply,
    constantCoeff_formalCpow hP, coeff_one_formalCpow hP, coeff_two_formalCpow hP, hP,
    sub_one_mul, Complex.exp_sub, h2]
  rcases eq_or_ne (μ : ℂ) 0 with hμ | hμ
  · simp [hμ]
  · field_simp
    ring

end Asymptotics
