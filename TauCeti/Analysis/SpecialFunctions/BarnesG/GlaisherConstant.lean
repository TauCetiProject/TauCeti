/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import TauCeti.Analysis.SpecialFunctions.BarnesG.Asymptotic
import TauCeti.Analysis.Asymptotics.Sum.EulerMaclaurin
import TauCeti.Analysis.Asymptotics.Sum.PowerSum
import TauCeti.NumberTheory.LSeries.RiemannZeta.FunctionalEquation
import TauCeti.RingTheory.Binomial

/-!
# The Glaisher–Kinkelin constant and the derivative of the Riemann zeta function

The Glaisher–Kinkelin constant `A = TauCeti.glaisherConstant` is defined by the asymptotics of the
hyperfactorial `∏_{k=1}^n k^k`. Its logarithm is `1/12 - ζ′(-1)`, and by the functional equation
it is also `(γ + log 2π)/12 - ζ′(2)/(2π²)`, where `γ` is the Euler–Mascheroni constant.

For the proof, the Euler–Maclaurin formula of order `3` for the power sums,
`∑_{j<n} j^α = ζ(-α) + n^(α+1)/(α+1) - n^α/2 + α n^(α-1)/12 - C(α, 3) ∫_n^∞ B₃({x}) x^(α-3) dx`,
is differentiated with respect to `α` at `α = 1`. There `C(α, 3) = 0`, so only the value of the
integral enters, and it tends to `0` as `n → ∞`.

## Main results

* `TauCeti.deriv_riemannZeta_neg_one_eq_sub_log_glaisherConstant`: `ζ′(-1) = 1/12 - log A`, as an
  identity in `ℂ`; in particular `ζ′(-1)` is real.
* `TauCeti.log_glaisherConstant_eq_sub_deriv_riemannZeta_neg_one`: `log A = 1/12 - Re ζ′(-1)`.
* `TauCeti.log_glaisherConstant_eq_sub_deriv_riemannZeta_two`:
  `log A = (γ + log 2π)/12 - Re ζ′(2)/(2π²)`.

## References

* NIST *Digital Library of Mathematical Functions*, formulas 2.10.6 and 5.17.7.

The two closed forms are also in B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>), file `DLMF/Gamma/BarnesG/WeierstrassProduct.lean`
(`glaisherKinkelin_eq_zeta_neg_one`), with a different proof.
-/

public section

open Complex Filter Finset MeasureTheory Topology

namespace TauCeti

/-- The Euler–Maclaurin formula of order `3` for the power sums, with explicit coefficients. -/
private theorem sum_Ico_cpow_eq_order_three {α : ℂ} (hα : α ≠ -1) (hα2 : α.re < 2) {n : ℕ}
    (hn : 1 ≤ n) :
    ∑ j ∈ Ico 1 n, (j : ℂ) ^ α = riemannZeta (-α) + (n : ℂ) ^ (α + 1) / (α + 1) -
      (n : ℂ) ^ α / 2 + (n : ℂ) ^ (α - 1) * α / 12 -
      α * (α - 1) * (α - 2) / 6 *
        ∫ x in Set.Ioi (n : ℝ), (bernoulliFun 3 (Int.fract x) : ℂ) * (x : ℂ) ^ (α - (3 : ℕ)) := by
  have hα' : α + 1 ≠ 0 := fun h => hα (by linear_combination h)
  have hB3 : bernoulli 3 = 0 := bernoulli_eq_zero_of_odd (by decide) (by norm_num)
  have h3 (r : ℂ) : Ring.choose r 3 = r * (r - 1) * (r - 2) / 6 := by
    rw [TauCeti.Ring.choose_eq_inv_factorial_mul_eval_descPochhammer]
    simp [descPochhammer_succ_right, Nat.factorial]
    ring
  rw [sum_Ico_cpow_eq_riemannZeta_add hα (k := 3) (by norm_num) (by norm_num; linarith) hn, h3]
  simp only [sum_range_succ, range_zero, sum_empty, hB3, TauCeti.Ring.choose_two_right,
    bernoulli_zero, bernoulli_one, bernoulli_two, Ring.choose_zero_right, Ring.choose_one_right]
  push_cast
  rw [show α + 1 - 1 = α by ring, show α + 1 - 2 = α - 1 by ring, sub_zero]
  field_simp
  ring

/-- The derivative at `α = 1` of the Euler–Maclaurin formula of order `3` for the power sums. -/
private theorem sum_Ico_mul_log_eq {n : ℕ} (hn : 1 ≤ n) :
    ∑ j ∈ Ico 1 n, (j : ℂ) * Complex.log j = -deriv riemannZeta (-1) +
      (n ^ 2 * Complex.log n / 2 - n ^ 2 / 4) - n * Complex.log n / 2 +
      (Complex.log n + 1) / 12 +
      (∫ x in Set.Ioi (n : ℝ), (bernoulliFun 3 (Int.fract x) : ℂ) * (x : ℂ) ^ ((1 : ℂ) - (3 : ℕ))) /
        6 := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hL : HasDerivAt (fun α : ℂ => ∑ j ∈ Ico 1 n, (j : ℂ) ^ α)
      (∑ j ∈ Ico 1 n, (j : ℂ) * Complex.log j) 1 := by
    refine HasDerivAt.fun_sum fun j hj => ?_
    have hj0 : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by simp at hj; omega)
    simpa using (hasDerivAt_id (1 : ℂ)).const_cpow (.inl hj0)
  have hζ : HasDerivAt (fun α : ℂ => riemannZeta (-α)) (-deriv riemannZeta (-1)) 1 := by
    simpa [Function.comp_def] using (differentiableAt_riemannZeta (s := -1)
      (by norm_num)).hasDerivAt.scomp_of_eq (1 : ℂ) (hasDerivAt_neg (1 : ℂ)) rfl
  have hpow (c : ℂ) : HasDerivAt (fun α : ℂ => (n : ℂ) ^ (α + c))
      ((n : ℂ) ^ (1 + c) * Complex.log n) 1 := by
    simpa using ((hasDerivAt_id (1 : ℂ)).add_const c).const_cpow (.inl hn0)
  set I : ℂ → ℂ := fun α =>
    ∫ x in Set.Ioi (n : ℝ), (bernoulliFun 3 (Int.fract x) : ℂ) * (x : ℂ) ^ (α - (3 : ℕ))
  have hI : DifferentiableAt ℂ I 1 :=
    (differentiableOn_integral_bernoulliFun_fract_mul_cpow 3
      (by exact_mod_cast hn : (0 : ℝ) < n)).differentiableAt
      ((isOpen_lt continuous_re continuous_const).mem_nhds (by norm_num))
  have hid := hasDerivAt_id (1 : ℂ)
  have hR := (((hζ.add ((hpow 1).div (hid.add_const 1) (by norm_num))).sub
    ((hpow 0).div_const 2)).add (((hpow (-1)).mul hid).div_const 12)).sub
    ((((hid.mul (hid.sub_const 1)).mul (hid.sub_const 2)).div_const 6).mul hI.hasDerivAt)
  have h := hL.unique (hR.congr_of_eventuallyEq ?_)
  · rw [h]
    norm_num [I]
    ring
  filter_upwards [(isOpen_lt continuous_re continuous_const).mem_nhds
    (by norm_num : (1 : ℂ).re < 2), isOpen_ne.mem_nhds (by norm_num : (1 : ℂ) ≠ -1)] with α hα2 hα
  simpa only [id, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.div_apply, add_zero,
    ← sub_eq_add_neg] using sum_Ico_cpow_eq_order_three hα hα2 hn

/-- **`ζ′(-1) = 1/12 - log A`**, where `A` is the Glaisher–Kinkelin constant. -/
theorem deriv_riemannZeta_neg_one_eq_sub_log_glaisherConstant :
    deriv riemannZeta (-1) = 1 / 12 - Real.log glaisherConstant := by
  -- The remainder integral in `sum_Ico_mul_log_eq` is `O(1/n)`.
  obtain ⟨M, hM⟩ := exists_norm_bernoulliFun_fract_le 3
  have hI : Tendsto (fun n : ℕ => ∫ x in Set.Ioi (n : ℝ),
      (bernoulliFun 3 (Int.fract x) : ℂ) * (x : ℂ) ^ ((1 : ℂ) - (3 : ℕ))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun n : ℕ => M * (n : ℝ)⁻¹) ?_
      (by simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul M)
    filter_upwards [eventually_ge_atTop 1] with n hn
    refine (norm_integral_bernoulliFun_fract_mul_cpow_le (by norm_num) hM
      (by exact_mod_cast hn)).trans_eq ?_
    norm_num [Real.rpow_neg_one]
  have hlim := ((continuous_ofReal.tendsto _).comp tendsto_log_glaisherConstant).sub
    (hI.div_const 6)
  rw [zero_div, sub_zero] at hlim
  have h := tendsto_nhds_unique_of_eventuallyEq hlim
    (tendsto_const_nhds (x := 1 / 12 - deriv riemannZeta (-1))) ?_
  · rw [h]
    ring
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [Function.comp_apply, range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega), zero_add,
    sum_Ico_succ_top hn]
  have h := sum_Ico_mul_log_eq hn
  simp only [Nat.cast_ofNat] at h
  push_cast
  linear_combination h

/-- **`log A = 1/12 - ζ′(-1)`** for the Glaisher–Kinkelin constant `A` (DLMF 5.17.7). -/
theorem log_glaisherConstant_eq_sub_deriv_riemannZeta_neg_one :
    Real.log glaisherConstant = 1 / 12 - (deriv riemannZeta (-1)).re := by
  have h := congrArg re deriv_riemannZeta_neg_one_eq_sub_log_glaisherConstant
  norm_num at h
  linarith

/-- **`log A = (γ + log 2π)/12 - ζ′(2)/(2π²)`** for the Glaisher–Kinkelin constant `A`, with `γ`
the Euler–Mascheroni constant (DLMF 2.10.6). -/
theorem log_glaisherConstant_eq_sub_deriv_riemannZeta_two :
    Real.log glaisherConstant =
      (Real.eulerMascheroniConstant + Real.log (2 * Real.pi)) / 12 -
        (deriv riemannZeta 2).re / (2 * Real.pi ^ 2) := by
  have h : deriv riemannZeta (-1) =
      ((1 - Real.eulerMascheroniConstant - Real.log (2 * Real.pi)) / 12 : ℝ) +
        deriv riemannZeta 2 / (2 * Real.pi ^ 2 : ℝ) := by
    rw [deriv_riemannZeta_neg_one_eq_add_deriv_riemannZeta_two]
    push_cast
    ring
  rw [log_glaisherConstant_eq_sub_deriv_riemannZeta_neg_one, h, add_re, ofReal_re, div_ofReal_re]
  ring

end TauCeti
