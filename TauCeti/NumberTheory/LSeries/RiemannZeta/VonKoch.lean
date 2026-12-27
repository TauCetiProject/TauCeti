/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Chebyshev
public import TauCeti.NumberTheory.LSeries.RiemannZeta.RiemannHypothesis
import TauCeti.Analysis.SpecialFunctions.Log.Asymptotics
import TauCeti.Analysis.SpecialFunctions.Log.TwoAdd
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.OneSided
import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.InfinitelyManyZeros
import TauCeti.NumberTheory.LFunctions.Zeros.RiemannHypotheses.HalfPlane
import TauCeti.NumberTheory.LSeries.RiemannZeta.FunctionalEquation
import TauCeti.NumberTheory.LSeries.RiemannZeta.TruncatedExplicitFormula
import TauCeti.NumberTheory.LSeries.RiemannZeta.ZeroSum.Bounds

/-!
# The von Koch criterion for the Riemann hypothesis

For each real `θ`, the Riemann zeta function has no zeros in `θ < Re s` exactly when
the error in the prime-power counting function `ψ(x)` is `O(x ^ θ * log x ^ 2)`.
At `θ = 1/2` this gives the classical square-root bound with two logarithms.

Use the truncated explicit formula at the full height `T = x`. The zero-free half-plane
bounds each power of `x`, while the reciprocal norms of the zeros, with multiplicity,
cost a logarithmic square. For the converse it suffices to use the lower bound at each
slightly larger exponent, by the one-sided form of Landau's argument.

## References

* H. Davenport, *Multiplicative Number Theory*, 3rd ed., revised by H. L. Montgomery, §17,
  for the truncated explicit formula and its use under the Riemann hypothesis.
* `TauCeti.LFunctions.chebyshevPsi_explicitFormula` and
  `TauCeti.LFunctions.exists_sum_zetaZeroMult_mul_inv_norm_le` supply the full-height
  estimate and the reciprocal zero sum.
* `TauCeti.zeroFreeRightOf_dedekindZetaC_of_eventually_neg_rpow_le_primePsi_sub`
  gives the one-sided converse.
-/

public section

open Asymptotics Complex Filter Set
open scoped Real

namespace TauCeti

open LFunctions

/-- A zero-free right half-plane for zeta cannot extend past the critical line.
A nontrivial zero and its reflection have real parts adding to one. -/
theorem one_half_le_of_zeroFreeRightOf_riemannZeta {θ : ℝ}
    (h : ZeroFreeRightOf θ riemannZeta) : 1 / 2 ≤ θ := by
  obtain ⟨ρ, hρ⟩ := infinite_support_zetaZeroMult.nonempty
  obtain ⟨hz, ht, _⟩ := zetaZeroMult_ne_zero_iff_riemannZeta_eq_zero.mp hρ
  have hb (s : ℂ) (hs : riemannZeta s = 0) : s.re ≤ θ :=
    le_of_not_gt fun hlt ↦ zeroFreeRightOf_riemannZeta_iff.mp h s hlt hs
  have hr := hb _ (riemannZeta_one_sub_eq_zero hz ht)
  rw [sub_re, one_re] at hr
  linarith [hb ρ hz]

/-- A zero-free half-plane gives the prime-power counting error with two logarithms.
The constant is independent of the boundary exponent. -/
theorem exists_abs_psi_sub_self_le_of_zeroFreeRightOf :
    ∃ C > (0 : ℝ), ∀ {θ : ℝ}, ZeroFreeRightOf θ riemannZeta →
      ∀ {x : ℝ}, 2 ≤ x → |Chebyshev.psi x - x| ≤ C * x ^ θ * Real.log x ^ 2 := by
  obtain ⟨A, hA, hform⟩ := exists_norm_psi_sub_self_add_sum_zetaZeroMult_mul_cpow_div_le
  obtain ⟨B, hB, hsum⟩ := exists_sum_zetaZeroMult_mul_rpow_div_norm_le
  refine ⟨A + 4 * B, by positivity, fun {θ} hz {x} hx ↦ ?_⟩
  have hθ : 0 ≤ θ := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans
    (one_half_le_of_zeroFreeRightOf_riemannZeta hz)
  have hx₁ : 1 ≤ x := by linarith
  have hx₀ := zero_le_one.trans hx₁
  have hlog : Real.log (x + 2) ≤ 2 * Real.log x := by
    simpa only [sub_add_cancel] using Real.log_add_two_le_two_mul_log_add_two
      (sub_nonneg.mpr hx) hx₀ (by linarith)
  let S := ∑ ρ ∈ zetaZerosWithinHeight x, (zetaZeroMult ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)
  have hS : ‖S‖ ≤ B * x ^ θ * Real.log (x + 2) ^ 2 := by
    refine (norm_sum_le ..).trans ?_
    simp only [norm_mul, Complex.norm_natCast, norm_div,
      norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans_le hx₁)]
    refine hsum hx₁ _ (Finset.Subset.refl _) fun ρ hρ ↦ ?_
    exact le_of_not_gt fun h ↦ zeroFreeRightOf_riemannZeta_iff.mp hz ρ h
      (zetaZeroMult_ne_zero_iff_riemannZeta_eq_zero.mp (mem_zetaZerosWithinHeight.mp hρ).1).1
  calc
    _ = ‖(↑(Chebyshev.psi x - x) + S) - S‖ := by
      rw [add_sub_cancel_right, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ A * Real.log x ^ 2 + B * x ^ θ * Real.log (x + 2) ^ 2 :=
      norm_sub_le_of_le (hform hx) hS
    _ ≤ A * x ^ θ * Real.log x ^ 2 + B * x ^ θ * (2 * Real.log x) ^ 2 := by
      have : 0 ≤ Real.log (x + 2) := Real.log_nonneg (by linarith)
      have : A ≤ A * x ^ θ := le_mul_of_one_le_right hA.le (Real.one_le_rpow hx₁ hθ)
      gcongr
    _ = _ := by ring

/-- For any real `θ`, zeta has no zeros in `Re s > θ` if and only if the Chebyshev
error `ψ(x) - x` is `O(x ^ θ * log x ^ 2)`. -/
theorem zeroFreeRightOf_riemannZeta_iff_psi_sub_self_isBigO {θ : ℝ} :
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
    exact h hz hx
  · intro h
    -- Landau's argument uses nonnegative exponents. The resulting half-plane
    -- already forces θ ≥ 1/2, so the maximum does not weaken the conclusion.
    suffices hz : ZeroFreeRightOf (max θ 0) riemannZeta by
      have hθ : 0 ≤ θ := by
        have := one_half_le_of_zeroFreeRightOf_riemannZeta hz
        rcases le_max_iff.mp this with h | h <;> linarith
      rwa [max_eq_left hθ] at hz
    rw [← zeroFreeRightOf_dedekindZetaC_rat_iff, zeroFreeRightOf_iff_forall_gt]
    intro σ hσ
    obtain ⟨hθ, hσ₀⟩ := max_lt_iff.mp hσ
    obtain ⟨C, hC⟩ := isBigO_iff.mp
      (h.trans (Real.isLittleO_rpow_mul_log_pow_rpow_atTop hθ 2).isBigO)
    apply zeroFreeRightOf_dedekindZetaC_of_eventually_neg_rpow_le_primePsi_sub ℚ
      (C := C) hσ₀.le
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
    zeroFreeRightOf_riemannZeta_iff_psi_sub_self_isBigO]

/-- Under RH the error in `ψ(x)` is of order at most `x ^ (1/2 + ε)` for every
positive `ε`, by absorbing the logarithms into the extra power of `x`. -/
theorem psi_sub_self_isBigO_of_riemannHypothesis (h : RiemannHypothesis) {ε : ℝ} (hε : 0 < ε) :
    (fun x ↦ Chebyshev.psi x - x) =O[atTop] (fun x : ℝ ↦ x ^ (1 / 2 + ε)) := by
  have hψ := riemannHypothesis_iff_psi_sub_self_isBigO.mp h
  simp only [Real.sqrt_eq_rpow] at hψ
  exact hψ.trans (Real.isLittleO_rpow_mul_log_pow_rpow_atTop (lt_add_of_pos_right _ hε) 2).isBigO

end TauCeti
