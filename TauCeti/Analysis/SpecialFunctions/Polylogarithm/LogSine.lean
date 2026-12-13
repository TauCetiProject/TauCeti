/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Lobachevsky
public import TauCeti.NumberTheory.DirichletCharacter.LFunction.CatalanConstant
import TauCeti.Analysis.SpecialFunctions.Polylogarithm.BlochWigner

/-!
# Log-sine integrals at `π/6`, `π/4` and `π/3`

This file evaluates Lobachevsky's function `Λ(θ) = -∫₀^θ log |2 sin u| du` at three angles in
terms of Catalan's constant `G = TauCeti.catalanConstant` and `L(2, χ₋₃) = TauCeti.lchi3`:

* `Λ(π/4) = G / 2`,
* `Λ(π/3) = √3 L(2, χ₋₃) / 4`,
* `Λ(π/6) = 3 √3 L(2, χ₋₃) / 8`,

and the integral `∫₀^a log (1 - 1 / (4 cos² θ)) dθ` for every `a` as a combination of values of
`Λ`. At `a = π/4` and `a = π/6` it equals `-G / 3` and `-√3 L(2, χ₋₃) / 8`.

These are the one-variable integrals behind the hyperbolic volumes of the Bianchi orbifolds of
`ℤ[i]` and `ℤ[ω]`. Above the unit hemisphere, the volume of hyperbolic 3-space over a planar
region `P` in the unit disc is `∫_P dA / (2 (1 - |w|²))`. Over the right triangle with a vertex
at `0`, angle `a` there and adjacent side `1/2`, that is `0 ≤ θ ≤ a` and `r ≤ 1 / (2 cos θ)` in
polar coordinates, integrating out the radius leaves `-(1/4) ∫₀^a log (1 - 1 / (4 cos² θ)) dθ`.
The floors of the Bianchi domains of `ℤ[i]` and `ℤ[ω]` are made of four such triangles, with
`a = π/4` and `a = π/6`, which gives the volumes `G / 3` and `√3 L(2, χ₋₃) / 8`; this file proves
only the one-variable integrals.

The value at `π/4` comes from the Bloch–Wigner dilogarithm, `D(i) = G = 2 Λ(π/4)`. The value at
`π/3` reads the Fourier series `Λ(θ) = 1/2 ∑_{m ≥ 1} sin (2mθ) / m²` against the Dirichlet series
of the Legendre symbol `(· / 3)`, using `sin (2πm / 3) = (√3 / 2) (m / 3)`, and the value at `π/6`
follows by the duplication formula. The integral of `log (1 - 1 / (4 cos² θ))` splits through
`4 cos² θ - 1 = sin 3θ / sin θ` into three log-sine integrals.

## Main results

* `TauCeti.Polylog.lobachevsky_pi_div_four`, `TauCeti.Polylog.lobachevsky_pi_div_three`,
  `TauCeti.Polylog.lobachevsky_pi_div_six`: the three values of `Λ`.
* `TauCeti.Polylog.sin_two_mul_natCast_mul_pi_div_three_eq_quadraticChar`:
  `sin (2πm / 3) = (√3 / 2) (m / 3)` for natural `m`.
* `TauCeti.Polylog.integral_log_two_mul_sin_zero_pi_div_four`,
  `TauCeti.Polylog.integral_log_two_mul_sin_zero_pi_div_three`,
  `TauCeti.Polylog.integral_log_two_mul_sin_zero_pi_div_six`: the same values as integrals.
* `TauCeti.Polylog.integral_log_one_sub_inv_four_mul_cos_sq`:
  `∫₀^a log (1 - 1 / (4 cos² θ)) dθ = Λ(2a) - Λ(a) - Λ(3a) / 3`.
* `TauCeti.Polylog.integral_log_one_sub_inv_four_mul_cos_sq_zero_pi_div_four`,
  `TauCeti.Polylog.integral_log_one_sub_inv_four_mul_cos_sq_zero_pi_div_six`: its values
  `-G / 3` and `-√3 L(2, χ₋₃) / 8`.

## References

* John W. Milnor, *Hyperbolic geometry: the first 150 years*, Bull. Amer. Math. Soc. 6 (1982),
  9–24.
* John W. Milnor, *Computation of volume*, Chapter 7 of W. P. Thurston, *The Geometry and
  Topology of Three-Manifolds* (1980 notes), §7.1.
* J. Elstrodt, F. Grunewald, J. Mennicke, *Groups Acting on Hyperbolic Space*, Springer 1998,
  Chapter 7.
-/

public section

open Filter Real Set

namespace TauCeti.Polylog

/-! ### Three values of Lobachevsky's function -/

/-- `Λ(π/4) = G / 2`, half of Catalan's constant. -/
@[simp] theorem lobachevsky_pi_div_four : lobachevsky (π / 4) = catalanConstant / 2 := by
  have h := blochWigner_exp_two_mul_I (π / 4)
  rw [show (2 : ℂ) * ((π / 4 : ℝ) : ℂ) * Complex.I = π / 2 * Complex.I by push_cast; ring,
    Complex.exp_pi_div_two_mul_I, blochWigner_I] at h
  linarith

/-- On the natural numbers, `sin (2πm / 3)` is `√3 / 2` times the Legendre symbol `(m / 3)`,
the character `χ₋₃`. -/
theorem sin_two_mul_natCast_mul_pi_div_three_eq_quadraticChar (m : ℕ) :
    sin (2 * m * (π / 3)) = √3 / 2 * (quadraticChar (ZMod 3) m : ℝ) := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 3 ∧ m = r + 3 * q :=
    ⟨m / 3, m % 3, m.mod_lt (by norm_num), (Nat.mod_add_div m 3).symm⟩
  have hcast : ((r + 3 * q : ℕ) : ZMod 3) = r := by
    rw [ZMod.natCast_eq_natCast_iff']
    simp
  rw [hcast, show 2 * ((r + 3 * q : ℕ) : ℝ) * (π / 3) = 2 * r * (π / 3) + q * (2 * π) by
    push_cast; ring, sin_add_nat_mul_two_pi]
  interval_cases r
  · simp [show quadraticChar (ZMod 3) 0 = 0 by decide]
  · rw [show 2 * ((1 : ℕ) : ℝ) * (π / 3) = π - π / 3 by push_cast; ring, sin_pi_sub,
      sin_pi_div_three, show quadraticChar (ZMod 3) ((1 : ℕ) : ZMod 3) = 1 by decide]
    simp
  · rw [show 2 * ((2 : ℕ) : ℝ) * (π / 3) = π / 3 + π by push_cast; ring, sin_add_pi,
      sin_pi_div_three, show quadraticChar (ZMod 3) ((2 : ℕ) : ZMod 3) = -1 by decide]
    simp

/-- `Λ(π/3) = √3 L(2, χ₋₃) / 4`. -/
@[simp] theorem lobachevsky_pi_div_three : lobachevsky (π / 3) = √3 * lchi3 / 4 := by
  have h := (hasSum_nat_add_iff' 1).mpr hasSum_quadraticChar_zmod_three_div_sq
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, div_zero, sub_zero] at h
  rw [show √3 * lchi3 / 4 = √3 / 4 * lchi3 by ring]
  refine (hasSum_lobachevsky (π / 3)).unique ((h.mul_left (√3 / 4)).congr_fun fun k ↦ ?_)
  rw [show 2 * ((k : ℝ) + 1) * (π / 3) = 2 * ((k + 1 : ℕ) : ℝ) * (π / 3) by push_cast; ring,
    sin_two_mul_natCast_mul_pi_div_three_eq_quadraticChar]
  push_cast
  field_simp
  ring

/-- `Λ(π/6) = 3 √3 L(2, χ₋₃) / 8`, which is `3/2` times `Λ(π/3)`. -/
@[simp] theorem lobachevsky_pi_div_six : lobachevsky (π / 6) = 3 * √3 * lchi3 / 8 := by
  have h := lobachevsky_two_mul (π / 6)
  rw [show 2 * (π / 6) = π / 3 by ring, show π / 6 + π / 2 = π - π / 3 by ring,
    lobachevsky_pi_sub, lobachevsky_pi_div_three] at h
  linarith

/-- `∫₀^{π/4} log |2 sin u| du = -G / 2`. -/
theorem integral_log_two_mul_sin_zero_pi_div_four :
    ∫ u in 0..π / 4, log (2 * sin u) = -(catalanConstant / 2) := by
  rw [← lobachevsky_pi_div_four, lobachevsky_def, neg_neg]

/-- `∫₀^{π/3} log |2 sin u| du = -√3 L(2, χ₋₃) / 4`. -/
theorem integral_log_two_mul_sin_zero_pi_div_three :
    ∫ u in 0..π / 3, log (2 * sin u) = -(√3 * lchi3 / 4) := by
  rw [← lobachevsky_pi_div_three, lobachevsky_def, neg_neg]

/-- `∫₀^{π/6} log |2 sin u| du = -3 √3 L(2, χ₋₃) / 8`. -/
theorem integral_log_two_mul_sin_zero_pi_div_six :
    ∫ u in 0..π / 6, log (2 * sin u) = -(3 * √3 * lchi3 / 8) := by
  rw [← lobachevsky_pi_div_six, lobachevsky_def, neg_neg]

/-! ### The integral of `log (1 - 1 / (4 cos² θ))` -/

/-- The function `θ ↦ sin 3θ` is analytic on `ℝ`. -/
private lemma analyticOnNhd_sin_three_mul {s : Set ℝ} :
    AnalyticOnNhd ℝ (fun θ : ℝ ↦ sin (3 * θ)) s :=
  analyticOnNhd_sin.comp (analyticOnNhd_const.mul analyticOnNhd_id) (mapsTo_univ _ _)

/-- Off a discrete set,
`log (1 - 1 / (4 cos² θ)) = log |2 sin 3θ| - log |2 sin θ| - 2 log |2 cos θ|`, from
`4 cos² θ - 1 = sin 3θ / sin θ`. -/
private lemma log_one_sub_inv_four_mul_cos_sq_eventuallyEq :
    (fun θ ↦ log (1 - (4 * cos θ ^ 2)⁻¹)) =ᶠ[codiscrete ℝ]
      fun θ ↦ log (2 * sin (3 * θ)) - log (2 * sin θ) - 2 * log (2 * cos θ) := by
  have hs : sin ⁻¹' {0}ᶜ ∈ codiscrete ℝ :=
    analyticOnNhd_sin.preimage_zero_mem_codiscrete (x := π / 2) (by simp)
  have hc : cos ⁻¹' {0}ᶜ ∈ codiscrete ℝ :=
    analyticOnNhd_cos.preimage_zero_mem_codiscrete (x := 0) (by simp)
  have hs3 : (fun θ : ℝ ↦ sin (3 * θ)) ⁻¹' {0}ᶜ ∈ codiscrete ℝ :=
    analyticOnNhd_sin_three_mul.preimage_zero_mem_codiscrete (x := π / 6)
      (by norm_num [show 3 * (π / 6) = π / 2 by ring])
  filter_upwards [hs, hc, hs3] with θ hsθ hcθ hs3θ
  simp only [mem_preimage, mem_compl_iff, mem_singleton_iff] at hsθ hcθ hs3θ
  have hkey : 1 - (4 * cos θ ^ 2)⁻¹ = 2 * sin (3 * θ) / (2 * sin θ * (2 * cos θ) ^ 2) := by
    rw [sin_three_mul]
    field_simp
    linear_combination 16 * sin_sq_add_cos_sq θ
  rw [hkey, log_div (by positivity) (by positivity),
    log_mul (x := 2 * sin θ) (by positivity) (by positivity), log_pow]
  push_cast
  ring

/-- The integral `∫₀^a log (1 - 1 / (4 cos² θ)) dθ = Λ(2a) - Λ(a) - Λ(3a) / 3`, for every real
`a`. -/
theorem integral_log_one_sub_inv_four_mul_cos_sq (a : ℝ) :
    ∫ θ in 0..a, log (1 - (4 * cos θ ^ 2)⁻¹) =
      lobachevsky (2 * a) - lobachevsky a - lobachevsky (3 * a) / 3 := by
  have hs3 : IntervalIntegrable (fun θ ↦ log (2 * sin (3 * θ))) MeasureTheory.volume 0 a :=
    (analyticOnNhd_const.mul analyticOnNhd_sin_three_mul).meromorphicOn.intervalIntegrable_log
  have hc : IntervalIntegrable (fun θ ↦ log (2 * cos θ)) MeasureTheory.volume 0 a :=
    (analyticOnNhd_const.mul analyticOnNhd_cos).meromorphicOn.intervalIntegrable_log
  have hdil : ∫ θ in 0..a, log (2 * sin (3 * θ)) = -(lobachevsky (3 * a) / 3) := by
    rw [intervalIntegral.integral_comp_mul_left (fun u ↦ log (2 * sin u)) three_ne_zero,
      mul_zero, smul_eq_mul, lobachevsky_def]
    ring
  rw [intervalIntegral.integral_congr_codiscreteWithin
      (log_one_sub_inv_four_mul_cos_sq_eventuallyEq.filter_mono
        (codiscreteWithin_mono (subset_univ _))),
    intervalIntegral.integral_sub (hs3.sub (intervalIntegrable_log_two_mul_sin 0 a))
      (hc.const_mul 2),
    intervalIntegral.integral_sub hs3 (intervalIntegrable_log_two_mul_sin 0 a),
    intervalIntegral.integral_const_mul, hdil, integral_log_two_mul_cos,
    show π / 2 - a = π - (a + π / 2) by ring, lobachevsky_pi_sub]
  -- The duplication formula gives `2 Λ(a + π/2) = Λ(2a) - 2 Λ(a)`.
  have hdup := lobachevsky_two_mul a
  have hΛ := lobachevsky_def a
  linarith

/-- `∫₀^{π/4} log (1 - 1 / (4 cos² θ)) dθ = -G / 3`. -/
theorem integral_log_one_sub_inv_four_mul_cos_sq_zero_pi_div_four :
    ∫ θ in 0..π / 4, log (1 - (4 * cos θ ^ 2)⁻¹) = -(catalanConstant / 3) := by
  rw [integral_log_one_sub_inv_four_mul_cos_sq, show 2 * (π / 4) = π / 2 by ring,
    show 3 * (π / 4) = π - π / 4 by ring, lobachevsky_pi_sub, lobachevsky_pi_div_two,
    lobachevsky_pi_div_four]
  ring

/-- `∫₀^{π/6} log (1 - 1 / (4 cos² θ)) dθ = -√3 L(2, χ₋₃) / 8`. -/
theorem integral_log_one_sub_inv_four_mul_cos_sq_zero_pi_div_six :
    ∫ θ in 0..π / 6, log (1 - (4 * cos θ ^ 2)⁻¹) = -(√3 * lchi3 / 8) := by
  rw [integral_log_one_sub_inv_four_mul_cos_sq, show 2 * (π / 6) = π / 3 by ring,
    show 3 * (π / 6) = π / 2 by ring, lobachevsky_pi_div_two, lobachevsky_pi_div_three,
    lobachevsky_pi_div_six]
  ring

end TauCeti.Polylog
