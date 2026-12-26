/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Chebyshev
public import TauCeti.NumberTheory.LSeries.RiemannZeta.RiemannHypothesis
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.SpecialFunctions.Log.TwoAdd
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.OneSided
import TauCeti.NumberTheory.LFunctions.Zeros.RiemannHypotheses.HalfPlane
import TauCeti.NumberTheory.LSeries.RiemannZeta.TruncatedExplicitFormula
import TauCeti.NumberTheory.LSeries.RiemannZeta.ZeroSum.Bounds

/-!
# The von Koch criterion for the Riemann hypothesis

For each nonnegative `θ`, the Riemann zeta function has no zeros in `θ < Re s` exactly when
the error in the prime-power counting function `ψ(x)` is `O(x ^ θ * log x ^ 2)`.
At `θ = 1/2` this gives the classical square-root bound with two logarithms.

Use the truncated explicit formula at the full height `T = x`. The zero-free half-plane
bounds each power of `x`, while the reciprocal norms of the zeros, with multiplicity,
cost a logarithmic square. For the converse it suffices to use the lower bound at each
slightly larger exponent, by the one-sided form of Landau's argument.
-/

public section

open Asymptotics Complex Filter Set
open scoped Real

namespace TauCeti

open LFunctions

private theorem abs_log_trivial_term_le {x : ℝ} (hx : 2 ≤ x) :
    |Real.log (1 - x ^ (-2 : ℤ)) / 2| ≤ 1 := by
  have hx₀ : 0 < x := by linarith
  have hx₂ : 2 ≤ x ^ 2 := by nlinarith
  have hm : x ^ (-2 : ℤ) ≤ (2 : ℝ)⁻¹ := by
    rw [zpow_neg, zpow_ofNat]
    exact inv_anti₀ two_pos hx₂
  have hp : 0 < 1 - x ^ (-2 : ℤ) := by linarith
  have hl : (1 - x ^ (-2 : ℤ))⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hp two_pos]
    linarith
  have hu := Real.log_nonpos hp.le (sub_le_self 1 (zpow_nonneg hx₀.le (-2 : ℤ)))
  exact abs_le.mpr ⟨by linarith [Real.one_sub_inv_le_log_of_pos hp], by linarith⟩

-- On the line Re ρ = θ we must retain the factor 1 / ‖ρ‖ as well.
private theorem exists_norm_zero_sum_le_of_zeroFreeRightOf :
    ∃ C > (0 : ℝ), ∀ {θ : ℝ}, ZeroFreeRightOf θ riemannZeta → ∀ {x : ℝ}, 1 ≤ x → ∀ T : ℝ,
      ‖∑ ρ ∈ zetaZerosWithinHeight T, (zetaZeroMult ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)‖ ≤
        C * x ^ θ * Real.log (T + 2) ^ 2 := by
  obtain ⟨C, hC, hsum⟩ := exists_sum_zetaZeroMult_mul_inv_norm_le
  refine ⟨C, hC, fun {θ} hθ {x} hx T ↦ ?_⟩
  have hx₀ := zero_lt_one.trans_le hx
  calc
    _ ≤ ∑ ρ ∈ zetaZerosWithinHeight T, x ^ θ * ((zetaZeroMult ρ : ℝ) * ‖ρ‖⁻¹) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ρ hρ ↦ ?_)
      have hz := (zetaZeroMult_ne_zero_iff_riemannZeta_eq_zero.mp
        (mem_zetaZerosWithinHeight.mp hρ).1).1
      have hre : ρ.re ≤ θ :=
        le_of_not_gt fun h ↦ zeroFreeRightOf_riemannZeta_iff.mp hθ ρ h hz
      rw [norm_mul, Complex.norm_natCast, norm_div, norm_cpow_eq_rpow_re_of_pos hx₀,
        div_eq_mul_inv, mul_left_comm (x ^ θ)]
      gcongr
    _ ≤ x ^ θ * (C * Real.log (T + 2) ^ 2) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hsum T) (by positivity)
    _ = _ := by ring

-- With T = x the Perron error and both terms from the trivial zeros and the origin
-- are absorbed in a logarithmic square, uniformly up to prime powers.
private theorem exists_norm_psi_sub_add_zero_sum_le :
    ∃ C > (0 : ℝ), ∀ {x : ℝ}, 2 ≤ x →
      ‖↑(Chebyshev.psi x - x) +
        ∑ ρ ∈ zetaZerosWithinHeight x, (zetaZeroMult ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)‖ ≤
        C * Real.log x ^ 2 := by
  obtain ⟨C, hC⟩ := chebyshevPsi_explicitFormula
  let A := Real.log (2 * π)
  refine ⟨|C| + 4 * (|A| + 1), by positivity, fun {x} hx ↦ ?_⟩
  have hx₀ : 0 < x := by linarith
  let S := ∑ ρ ∈ zetaZerosWithinHeight x, (zetaZeroMult ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)
  let B := Real.log (1 - x ^ (-2 : ℤ)) / 2
  have hsum : S = ∑ᶠ ρ ∈ Icc (0 : ℝ) 1 ×ℂ Icc (-x) x,
      ((MeromorphicOn.divisor completedRiemannZeta univ ρ).toNat : ℂ) * (x : ℂ) ^ ρ / ρ := by
    simpa only [S, nsmul_eq_mul, zetaZeroMult_def, mul_div_assoc] using
      sum_zetaZerosWithinHeight_eq_finsum x (fun ρ ↦ (x : ℂ) ^ ρ / ρ)
  have herr : ‖(Chebyshev.psi x : ℂ) - (x - S - A - B)‖ ≤ |C| * Real.log x ^ 2 := by
    rw [hsum]
    refine (hC x x hx le_rfl).trans ?_
    rw [mul_right_comm C, mul_div_cancel_right₀ _ hx₀.ne']
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
  have hB : ‖(B : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_log_trivial_term_le hx
  calc
    _ = ‖((Chebyshev.psi x : ℂ) - (x - S - A - B)) - A - B‖ := by
      rw [ofReal_sub]
      change ‖(Chebyshev.psi x : ℂ) - x + S‖ = _
      congr 1
      ring
    _ ≤ |C| * Real.log x ^ 2 + |A| + 1 :=
      norm_sub_le_of_le (norm_sub_le_of_le herr (by simp)) hB
    _ ≤ _ := by
      have hlog : 1 ≤ 4 * Real.log x ^ 2 := by
        nlinarith [Real.one_half_le_log_of_two_le hx]
      linarith [mul_le_mul_of_nonneg_left hlog (show 0 ≤ |A| + 1 by positivity)]

/-- A zero-free half-plane gives the prime-power counting error with two logarithms.
The constant is independent of the nonnegative boundary exponent. -/
theorem exists_abs_psi_sub_self_le_of_zeroFreeRightOf :
    ∃ C > (0 : ℝ), ∀ {θ : ℝ}, 0 ≤ θ → ZeroFreeRightOf θ riemannZeta →
      ∀ {x : ℝ}, 2 ≤ x → |Chebyshev.psi x - x| ≤ C * x ^ θ * Real.log x ^ 2 := by
  obtain ⟨A, hA, hform⟩ := exists_norm_psi_sub_add_zero_sum_le
  obtain ⟨B, hB, hsum⟩ := exists_norm_zero_sum_le_of_zeroFreeRightOf
  refine ⟨A + 4 * B, by positivity, fun {θ} hθ hz {x} hx ↦ ?_⟩
  have hx₁ : 1 ≤ x := by linarith
  have hx₀ := zero_le_one.trans hx₁
  have hlog : Real.log (x + 2) ≤ 2 * Real.log x := by
    simpa only [sub_add_cancel] using Real.log_add_two_le_two_mul_log_add_two
      (sub_nonneg.mpr hx) hx₀ (by linarith)
  let S := ∑ ρ ∈ zetaZerosWithinHeight x, (zetaZeroMult ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)
  calc
    _ = ‖(↑(Chebyshev.psi x - x) + S) - S‖ := by
      rw [add_sub_cancel_right, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ A * Real.log x ^ 2 + B * x ^ θ * Real.log (x + 2) ^ 2 :=
      norm_sub_le_of_le (hform hx) (hsum hz hx₁ x)
    _ ≤ A * x ^ θ * Real.log x ^ 2 + B * x ^ θ * (2 * Real.log x) ^ 2 := by
      have : 0 ≤ Real.log (x + 2) := Real.log_nonneg (by linarith)
      have : A ≤ A * x ^ θ := le_mul_of_one_le_right hA.le (Real.one_le_rpow hx₁ hθ)
      gcongr
    _ = _ := by ring

private theorem rpow_mul_log_sq_isBigO_rpow {θ σ : ℝ} (h : θ < σ) :
    (fun x : ℝ ↦ x ^ θ * Real.log x ^ 2) =O[atTop] (fun x ↦ x ^ σ) := by
  have hlog := (isLittleO_log_rpow_rpow_atTop 2 (sub_pos.mpr h)).isBigO
  refine ((isBigO_refl (fun x : ℝ ↦ x ^ θ) atTop).mul hlog).congr' ?_ ?_
  · filter_upwards with x
    rw [Real.rpow_two]
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [← Real.rpow_add hx, add_sub_cancel]

/-- The zero-free half-plane criterion at any nonnegative exponent. A bound at the
boundary implies a one-sided bound at every larger exponent, which suffices for the
converse since the half-plane is open. -/
theorem zeroFreeRightOf_riemannZeta_iff_psi_sub_self_isBigO {θ : ℝ} (hθ : 0 ≤ θ) :
    ZeroFreeRightOf θ riemannZeta ↔ (fun x ↦ Chebyshev.psi x - x) =O[atTop]
      (fun x : ℝ ↦ x ^ θ * Real.log x ^ 2) := by
  constructor
  · intro hz
    obtain ⟨C, _, h⟩ := exists_abs_psi_sub_self_le_of_zeroFreeRightOf
    refine IsBigO.of_bound C ?_
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ x ^ θ * Real.log x ^ 2 by
      have : 0 ≤ x := by linarith
      positivity), ← mul_assoc]
    exact h hθ hz hx
  · intro h
    rw [← zeroFreeRightOf_dedekindZetaC_rat_iff, zeroFreeRightOf_iff_forall_gt]
    intro σ hσ
    obtain ⟨C, hC⟩ := isBigO_iff.mp (h.trans (rpow_mul_log_sq_isBigO_rpow hσ))
    apply zeroFreeRightOf_dedekindZetaC_of_eventually_neg_rpow_le_primePsi_sub ℚ
      (C := C) (hθ.trans hσ.le)
    filter_upwards [hC, eventually_ge_atTop (0 : ℝ)] with x hx hx₀
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx₀ σ)] at hx
    rw [primePsi_rat_univ]
    exact (abs_le.mp hx).1

/-- **Von Koch's criterion.** The Riemann hypothesis is equivalent to a square-root error
with two logarithms for the inclusive Chebyshev function. -/
theorem riemannHypothesis_iff_psi_sub_self_isBigO :
    RiemannHypothesis ↔ (fun x ↦ Chebyshev.psi x - x) =O[atTop]
      (fun x : ℝ ↦ √x * Real.log x ^ 2) := by
  simp only [Real.sqrt_eq_rpow, riemannHypothesis_iff_zeroFreeRightOf,
    zeroFreeRightOf_riemannZeta_iff_psi_sub_self_isBigO (show (0 : ℝ) ≤ 1 / 2 by norm_num)]

/-- Under RH the error in `ψ(x)` is of order at most `x ^ (1/2 + ε)` for every
positive `ε`, by absorbing the logarithms into the extra power of `x`. -/
theorem psi_sub_self_isBigO_of_riemannHypothesis (h : RiemannHypothesis) {ε : ℝ} (hε : 0 < ε) :
    (fun x ↦ Chebyshev.psi x - x) =O[atTop] (fun x : ℝ ↦ x ^ (1 / 2 + ε)) := by
  have hψ := riemannHypothesis_iff_psi_sub_self_isBigO.mp h
  simp only [Real.sqrt_eq_rpow] at hψ
  exact hψ.trans (rpow_mul_log_sq_isBigO_rpow (lt_add_of_pos_right _ hε))

end TauCeti
