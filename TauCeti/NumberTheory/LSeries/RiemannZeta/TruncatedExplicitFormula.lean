/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Chebyshev
public import TauCeti.NumberTheory.LSeries.RiemannZeta.Perron
import TauCeti.Analysis.SpecialFunctions.Log.Bounds
import TauCeti.Analysis.SpecialFunctions.Log.TwoAdd
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Perron.Horizontal
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Perron.Increment
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Perron.RealCutoff
import TauCeti.NumberTheory.LSeries.RiemannZeta.ContourShift
import TauCeti.NumberTheory.LSeries.RiemannZeta.LogDeriv.NearOne

/-!
# The truncated explicit formula for Chebyshev's ψ

`TauCeti.LFunctions.chebyshevPsi_explicitFormula` estimates the inclusive prime-power sum
by the residues of the zeta Perron integral. The error is uniform for `2 ≤ T ≤ x`, even
when `x` is a prime power or `T` is a zero ordinate.

`TauCeti.LFunctions.exists_norm_psi_sub_self_add_sum_zetaZeroMult_mul_cpow_div_le`
absorbs the constant and trivial-zero correction in the same range. At full height
`T = x` the resulting error is `O(log² x)`.

In this range the error absorbs a full endpoint weight. We use the midpoint estimate
transferred to the real cutoff in
`TauCeti.exists_norm_truncatedPerron_LSeries_sub_sum_Ioc_floor_le` to handle the jump
directly, avoiding a distance to the nearest prime power and a half-weight convention.

`TauCeti.exists_norm_riemannZetaPerronIntegral_sub_residue_le` keeps the zeros
through height `T` but integrates up to a safe height `H ∈ [T, T + 1]`. Since `H` may
exceed `x`, we apply Perron inversion at `T`. The bound
`TauCeti.norm_riemannZetaPerronIntegral_sub_le` controls the two short vertical segments
between these heights.

## Comparing the two errors

The line of integration is fixed by the prime sum. If `y = ⌊x⌋ + 1/2` and
`A = 1 + log (2y)`, Perron inversion takes `c = 1 + 1/A`. On this line we have

* `x^c ≤ e x` by `TauCeti.perron_midpoint_bounds`, so the power costs only a constant factor,
* `-Re (ζ′/ζ)(c) = O(log x)`, so the two extra segments together cost `O(x log x / T)`.

The second bound comes from the pole estimate near `1`. Absolute convergence then
bounds `|ζ′/ζ|` on the whole right edge by its value at the real point `c`. This step
works even when the horizontal edges at height `T` would meet zeros.

## References

* H. Davenport, *Multiplicative Number Theory*, 3rd ed., revised by H. L. Montgomery,
  §17, for the truncated explicit formula and the choice of height.
-/

public section

open Complex Set
open scoped Real ArithmeticFunction

namespace TauCeti

-- One abscissa works for every truncation height. Keep the bound on the real-axis
-- logarithmic derivative for the two short segments beyond the truncation.
private theorem exists_perron_line_psi_le :
    ∃ B C : ℝ, 0 ≤ B ∧ ∀ {x : ℝ}, 2 ≤ x → ∃ c > (1 : ℝ),
      x ^ c ≤ x * Real.exp 1 ∧ -(logDeriv riemannZeta c).re ≤ B * Real.log x ∧
      ∀ {T : ℝ}, 0 < T → T ≤ x →
        ‖riemannZetaPerronIntegral x c T - (Chebyshev.psi x : ℂ)‖ ≤
          C * x * Real.log x ^ 2 / T := by
  obtain ⟨C, hC, h⟩ := exists_norm_truncatedPerron_LSeries_sub_sum_Ioc_floor_le
  obtain ⟨B, hB, hζ⟩ := exists_neg_re_logDeriv_riemannZeta_one_add_le_inv_add_mul
    (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨5 + B, 25 * C, by positivity, ?_⟩
  intro x hx
  let A := 1 + Real.log (2 * ((⌊x⌋₊ : ℝ) + 1 / 2))
  let c := 1 + A⁻¹
  obtain ⟨hA, hlog, hpow⟩ := perron_midpoint_bounds hx
  have hA₀ : 0 < A := zero_lt_one.trans_le hA
  have hc : 1 < c := lt_add_of_pos_right _ (inv_pos.mpr hA₀)
  refine ⟨c, hc, hpow, ?_, ?_⟩
  · have hz := hζ (inv_pos.mpr hA₀) (inv_le_one_of_one_le₀ hA)
      (Real.one_half_le_log_of_two_le hx)
    rw [inv_inv, ← ofReal_one, ← ofReal_add] at hz
    rw [add_mul]
    exact hz.trans (add_le_add_left hlog _)
  intro T hT hTx
  have hx₁ : 1 ≤ x := by linarith
  calc
    _ ≤ C * x * A ^ 2 / T := by
      rw [riemannZetaPerronIntegral_eq_integral_LSeries hc]
      simpa only [Chebyshev.psi, ofReal_sum] using
        h (fun n ↦ (Λ n : ℂ)) (fun _ _ ↦
          (Complex.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg).le) hx₁ hT hTx
    _ ≤ C * x * (5 * Real.log x) ^ 2 / T := by gcongr
    _ = _ := by ring

-- The prime side can now be evaluated at the very same height as the contour.
private theorem exists_norm_riemannZetaPerronIntegral_sub_psi_le :
    ∃ C : ℝ, ∀ {x : ℝ}, 2 ≤ x → ∃ c > (1 : ℝ), x ^ c ≤ x * Real.exp 1 ∧
      ∀ {T H : ℝ}, 0 < T → T ≤ x → H ∈ Icc T (T + 1) →
        ‖riemannZetaPerronIntegral x c H - (Chebyshev.psi x : ℂ)‖ ≤
          C * x * Real.log x ^ 2 / T := by
  obtain ⟨B, C, hB, hline⟩ := exists_perron_line_psi_le
  refine ⟨2 * B * Real.exp 1 / π + C, ?_⟩
  intro x hx
  obtain ⟨c, hc, hpow, hζ, hψ⟩ := hline hx
  refine ⟨c, hc, hpow, ?_⟩
  intro T H hT hTx hH
  have hx₀ : 0 < x := hT.trans_le hTx
  have hlog := Real.one_half_le_log_of_two_le hx
  have hlen : H - T ≤ 1 := by linarith [hH.2]
  have hlen₀ := sub_nonneg.mpr hH.1
  have htail := norm_riemannZetaPerronIntegral_sub_le hx₀.le hc hT hH.1
  refine (norm_sub_le_norm_sub_add_norm_sub ..).trans ((add_le_add htail (hψ hT hTx)).trans ?_)
  calc
    _ ≤ B * Real.log x * (x * Real.exp 1 / T) * 1 / π +
        C * x * Real.log x ^ 2 / T := by gcongr
    _ ≤ B * (2 * Real.log x ^ 2) * (x * Real.exp 1 / T) * 1 / π +
        C * x * Real.log x ^ 2 / T := by
      gcongr
      nlinarith
    _ = _ := by ring

namespace LFunctions

private theorem sum_zetaZeroMult_mul_cpow_div_eq_finsum (x T : ℝ) :
    (∑ z ∈ zetaZerosWithinHeight T, (zetaZeroMult z : ℂ) * ((x : ℂ) ^ z / z)) =
      ∑ᶠ ρ ∈ Icc (0 : ℝ) 1 ×ℂ Icc (-T) T,
        ((MeromorphicOn.divisor completedRiemannZeta univ ρ).toNat : ℂ) * (x : ℂ) ^ ρ / ρ := by
  simpa only [nsmul_eq_mul, zetaZeroMult_def, mul_div_assoc] using
    sum_zetaZerosWithinHeight_eq_finsum T (fun z ↦ (x : ℂ) ^ z / z)

/-- **Truncated explicit formula for Chebyshev's ψ** (Davenport, §17).
Uniformly for `2 ≤ T ≤ x`, the inclusive sum up to `x` differs by at most a constant
times `x log² x / T` from `x - ∑ m_ρ x^ρ/ρ - log(2π) - log(1 - x⁻²)/2`.
The sum includes zeros with `|Im ρ| = T`. Taking the positive part of the divisor
counts multiplicities and gives weight zero to the poles at `0` and `1`. -/
theorem chebyshevPsi_explicitFormula :
    ∃ C : ℝ, ∀ x T : ℝ, 2 ≤ T → T ≤ x →
      ‖((Chebyshev.psi x : ℝ) : ℂ) -
          ((x : ℂ) - (∑ᶠ ρ ∈ Icc (0 : ℝ) 1 ×ℂ Icc (-T) T,
              ((MeromorphicOn.divisor completedRiemannZeta univ ρ).toNat : ℂ) * (x : ℂ) ^ ρ / ρ) -
            ((Real.log (2 * π) : ℝ) : ℂ) - ((Real.log (1 - x ^ (-2 : ℤ)) / 2 : ℝ) : ℂ))‖ ≤
        C * x * Real.log x ^ 2 / T := by
  obtain ⟨C, hprime⟩ := exists_norm_riemannZetaPerronIntegral_sub_psi_le
  obtain ⟨D, hD, hcontour⟩ := exists_norm_riemannZetaPerronIntegral_sub_residue_le
  refine ⟨C + (24 * Real.exp 1 + 4) * D, ?_⟩
  intro x T hT hTx
  have hT₀ : 0 < T := by linarith
  have hx : 1 < x := by linarith
  obtain ⟨c, hc, hpow, hψ⟩ := hprime (hT.trans hTx)
  obtain ⟨H, hH, hres⟩ := hcontour T hT
  -- Both estimates now use exactly the same vertical segment.
  have hp := hψ hT₀ hTx hH
  have hr := (hres hx hc).trans
    (perron_contour_error_le hD.le (hT.trans hTx) hT₀ hTx hpow)
  -- The contour uses a finset of distinct zeros. Move the multiplicities inside
  -- the finite-support sum before writing them as the positive part of the divisor.
  have htriv : ((Real.log (1 - x ^ (-2 : ℤ)) / 2 : ℝ) : ℂ) =
      (1 / 2 : ℂ) * (Real.log (1 - x⁻¹ ^ 2) : ℂ) := by
    rw [zpow_neg, zpow_ofNat, ← inv_pow, ofReal_div, ofReal_ofNat]
    ring
  rw [← sum_zetaZeroMult_mul_cpow_div_eq_finsum, sub_right_comm (x : ℂ), htriv]
  rw [norm_sub_rev] at hp
  refine (norm_sub_le_norm_sub_add_norm_sub ..).trans ((add_le_add hp hr).trans_eq ?_)
  ring

private theorem abs_log_trivial_term_le {x : ℝ} (hx : 2 ≤ x) :
    |Real.log (1 - x ^ (-2 : ℤ)) / 2| ≤ 1 := by
  have hx₀ : 0 < x := by linarith
  have hx₂ : 2 ≤ x ^ 2 := by nlinarith
  have hm : x ^ (-2 : ℤ) ≤ (2 : ℝ)⁻¹ := by
    rw [zpow_neg, zpow_ofNat]
    exact inv_anti₀ two_pos hx₂
  have h := Real.abs_log_le_two_mul_one_sub (x := 1 - x ^ (-2 : ℤ)) (by linarith)
    (sub_le_self _ (zpow_nonneg hx₀.le _))
  rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
  linarith

/-- Uniformly for `2 ≤ T ≤ x`, the error after subtracting the main term and the
zero contribution is `O(x log² x / T)`, including at prime powers and zero ordinates. -/
theorem exists_norm_psi_sub_self_add_sum_zetaZeroMult_mul_cpow_div_le :
    ∃ C > (0 : ℝ), ∀ {x T : ℝ}, 2 ≤ T → T ≤ x →
      ‖↑(Chebyshev.psi x - x) +
        ∑ ρ ∈ zetaZerosWithinHeight T, (zetaZeroMult ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)‖ ≤
        C * x * Real.log x ^ 2 / T := by
  obtain ⟨C, hC⟩ := chebyshevPsi_explicitFormula
  let A := Real.log (2 * π)
  refine ⟨|C| + 4 * (|A| + 1), by positivity, fun {x T} hT hTx ↦ ?_⟩
  have hx := hT.trans hTx
  have hT₀ : 0 < T := by linarith
  have hx₀ := hT₀.trans_le hTx
  let S := ∑ ρ ∈ zetaZerosWithinHeight T, (zetaZeroMult ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)
  let B := Real.log (1 - x ^ (-2 : ℤ)) / 2
  have herr : ‖(Chebyshev.psi x : ℂ) - (x - S - A - B)‖ ≤ C * x * Real.log x ^ 2 / T := by
    dsimp only [S]
    rw [sum_zetaZeroMult_mul_cpow_div_eq_finsum]
    exact hC x T hT hTx
  have hB : ‖(B : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_log_trivial_term_le hx
  have hscale : 1 ≤ 4 * (x * Real.log x ^ 2 / T) := by
    rw [← mul_div_assoc, le_div_iff₀ hT₀, one_mul, mul_left_comm]
    exact hTx.trans (le_mul_of_one_le_right hx₀.le
      (by nlinarith [Real.one_half_le_log_of_two_le hx]))
  calc
    _ = ‖((Chebyshev.psi x : ℂ) - (x - S - A - B)) - A - B‖ := by
      rw [ofReal_sub]
      dsimp only [S]
      congr 1
      ring
    _ ≤ C * x * Real.log x ^ 2 / T + |A| + 1 :=
      norm_sub_le_of_le (norm_sub_le_of_le herr (by simp)) hB
    _ ≤ |C| * x * Real.log x ^ 2 / T + (|A| + 1) * (4 * (x * Real.log x ^ 2 / T)) := by
      rw [add_assoc]
      refine add_le_add ?_ (le_mul_of_one_le_right (by positivity) hscale)
      gcongr
      exact le_abs_self _
    _ = _ := by ring

end LFunctions

end TauCeti
