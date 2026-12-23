/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import TauCeti.Analysis.SpecialFunctions.Gamma.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.Complex.Taylor.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Digamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Taylor.Series

/-!
# The series of `Γ(1 + z)` and `ψ(1 + z)` in powers of `z` with coefficients `ζ(k) − 1`

The Taylor series of `logGamma (1 + z)` and `ψ(1 + z)` at `0` have the coefficients
`± ζ(k) / k` and `± ζ(k)` and converge for `‖z‖ < 1`, because of the pole at `z = -1`. Splitting off
this pole, that is passing to `logGamma (2 + z) = logGamma (1 + z) + log (1 + z)` and
`ψ(2 + z) = ψ(1 + z) + 1 / (1 + z)`, replaces `ζ(k)` by `ζ(k) − 1`. Since `logGamma (2 + z)` and
`ψ(2 + z)` are holomorphic on the disc `‖z‖ < 2`, their Taylor series represent them there, and the
coefficients can be read off on the smaller disc `‖z‖ < 1`:

`logGamma (2 + z) = (1 − γ) z + ∑_{k ≥ 2} (−1)ᵏ (ζ(k) − 1) zᵏ / k`,
`ψ(2 + z) = 1 − γ + ∑_{k ≥ 2} (−1)ᵏ (ζ(k) − 1) z^{k−1}`    for `‖z‖ < 2`.

Exponentiating the first gives
`Γ(1 + z) = (1 + z)⁻¹ exp(z(1 − γ) + ∑_{k ≥ 2} (−1)ᵏ (ζ(k) − 1) zᵏ / k)`.
The even part of the second involves only the odd zeta values, and the reflection formula of `ψ`
turns it into a series for `ψ(1 + z)` alone. The sums below run over `k : ℕ` with `k + 2` or
`2 * k + 3` in place of the index of `ζ`.

## Main results

* `TauCeti.hasSum_logGamma_two_add_sub_one_sub_eulerMascheroniConstant_mul`: the series of
  `logGamma (2 + z) − (1 − γ) z` for `‖z‖ < 2`;
* `Complex.Gamma_one_add_eq_exp`: the exponential form of `Γ(1 + z)` for `‖z‖ < 2` (DLMF 5.7.3);
* `Complex.hasSum_digamma_two_add_sub_one_sub_eulerMascheroniConstant`: the series of
  `ψ(2 + z) − (1 − γ)` for `‖z‖ < 2`;
* `Complex.hasSum_one_sub_eulerMascheroniConstant_sub_digamma_two_add_add_digamma_two_sub_div_two`:
  the series of `1 − γ − (ψ(2 + z) + ψ(2 − z)) / 2`, the negated even part of the previous one,
  in the odd zeta values;
* `Complex.digamma_one_add_eq_tsum_odd`: the series of `ψ(1 + z)` in the odd zeta values for
  `‖z‖ < 2` and `z ≠ ±1` (DLMF 5.7.5).

## References

* *NIST Digital Library of Mathematical Functions*, 5.7.3 and 5.7.5, <https://dlmf.nist.gov/5.7>.

The deduction of the odd series from the reflection formula follows B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>), file `DLMF/Gamma/SeriesExpansions.lean`
(`digamma_one_add_odd_zeta`), where it is carried out for `‖z‖ < 1`.
-/

public section

open Complex Metric
open scoped Real

/-- For `‖z‖ < 2`, the point `2 + z` has positive real part. -/
private theorem re_two_add_pos {z : ℂ} (hz : ‖z‖ < 2) : 0 < (2 + z).re := by
  have := (abs_le.1 (Complex.abs_re_le_norm z)).1
  simp only [add_re, re_ofNat]
  linarith

namespace TauCeti

/-- For `‖z‖ < 2`,
`logGamma (2 + z) − (1 − γ) z = ∑_{k ≥ 0} (−1)ᵏ (ζ(k + 2) − 1) z^{k+2} / (k + 2)`. -/
theorem hasSum_logGamma_two_add_sub_one_sub_eulerMascheroniConstant_mul {z : ℂ}
    (hz : ‖z‖ < 2) :
    HasSum (fun k : ℕ ↦ (-1) ^ k * (riemannZeta (k + 2) - 1) * z ^ (k + 2) / (k + 2))
      (logGamma (2 + z) - (1 - Real.eulerMascheroniConstant) * z) := by
  have hd : DifferentiableOn ℂ
      (fun w ↦ logGamma (2 + w) - (1 - Real.eulerMascheroniConstant) * w) (ball 0 2) :=
    (differentiableOn_logGamma.comp (by fun_prop) fun w hw ↦
      mem_slitPlane_iff.2 (.inl (re_two_add_pos (mem_ball_zero_iff.1 hw)))).sub (by fun_prop)
  have h := hd.hasSum_mul_pow_add_of_hasSum (m := 2)
    (c := fun k ↦ (-1) ^ k * (riemannZeta (k + 2) - 1) / (k + 2)) one_pos (fun w hw ↦ ?_)
    (mem_ball_zero_iff.2 hz)
  · exact h.congr_fun fun k ↦ by ring
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.1 hw
  -- the series of `log (1 + w)` without its terms of degree `0` and `1`
  have hlog := (hasSum_nat_add_iff' 2).2 (hasSum_taylorSeries_log hw1)
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hlog
  have hs := (hasSum_logGamma_one_add_add_eulerMascheroniConstant_mul hw1).add hlog
  rw [show (2 : ℂ) + w = 1 + w + 1 by ring, logGamma_add_one (mem_slitPlane_of_norm_lt_one hw1)]
  convert hs using 1
  · ext k
    push_cast
    ring
  · push_cast
    ring

end TauCeti

namespace Complex

/-- The exponential form of the Gamma function at `1` (DLMF 5.7.3): for `‖z‖ < 2`,
`Γ(1 + z) = (1 + z)⁻¹ exp (z (1 − γ) + ∑_{k ≥ 0} (−1)ᵏ (ζ(k + 2) − 1) z^{k+2} / (k + 2))`.
At the pole `z = -1` both sides take the value `0`. -/
theorem Gamma_one_add_eq_exp {z : ℂ} (hz : ‖z‖ < 2) :
    Gamma (1 + z) = (1 + z)⁻¹ * cexp (z * (1 - Real.eulerMascheroniConstant) +
      ∑' k : ℕ, (-1) ^ k * (riemannZeta (k + 2) - 1) * z ^ (k + 2) / (k + 2)) := by
  rcases eq_or_ne (1 + z) 0 with h0 | h0
  · simp [h0]
  rw [(TauCeti.hasSum_logGamma_two_add_sub_one_sub_eulerMascheroniConstant_mul hz).tsum_eq,
    show z * (1 - Real.eulerMascheroniConstant) + (TauCeti.logGamma (2 + z) -
      (1 - Real.eulerMascheroniConstant) * z) = TauCeti.logGamma (2 + z) by ring,
    TauCeti.exp_logGamma (mem_slitPlane_iff.2 (.inl (re_two_add_pos hz))),
    show (2 : ℂ) + z = 1 + z + 1 by ring, Gamma_add_one _ h0, inv_mul_cancel_left₀ h0]

/-- For `‖z‖ < 2`, `ψ(2 + z) − (1 − γ) = ∑_{k ≥ 0} (−1)ᵏ (ζ(k + 2) − 1) z^{k+1}`. -/
theorem hasSum_digamma_two_add_sub_one_sub_eulerMascheroniConstant {z : ℂ} (hz : ‖z‖ < 2) :
    HasSum (fun k : ℕ ↦ (-1) ^ k * (riemannZeta (k + 2) - 1) * z ^ (k + 1))
      (digamma (2 + z) - (1 - Real.eulerMascheroniConstant)) := by
  have hd : DifferentiableOn ℂ
      (fun w ↦ digamma (2 + w) - (1 - Real.eulerMascheroniConstant)) (ball 0 2) := fun w hw ↦
    (((analyticAt_digamma (ne_neg_natCast_of_re_pos
      (re_two_add_pos (mem_ball_zero_iff.1 hw)))).differentiableAt.comp w
        (by fun_prop)).sub_const _).differentiableWithinAt
  refine hd.hasSum_mul_pow_add_of_hasSum one_pos (fun w hw ↦ ?_) (mem_ball_zero_iff.2 hz)
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.1 hw
  have h1 : 1 + w ≠ 0 := slitPlane_ne_zero (mem_slitPlane_of_norm_lt_one hw1)
  -- the geometric series of `w / (1 + w) = 1 - 1 / (1 + w)`
  have hgeom := (hasSum_geometric_of_norm_lt_one (ξ := -w) (by rwa [norm_neg])).mul_left w
  rw [sub_neg_eq_add] at hgeom
  have hs := (hasSum_digamma_one_add_add_eulerMascheroniConstant hw1).sub hgeom
  rw [show (2 : ℂ) + w = 1 + w + 1 by ring, digamma_apply_add_one _ (ne_neg_natCast_of_re_pos
    (TauCeti.re_pos_of_norm_sub_one_lt_one (by simpa using hw1)))]
  convert hs using 1
  · ext k
    rw [neg_pow w]
    ring
  · field_simp
    ring

/-- The even part of the series of `ψ(2 + z)`, in which only the odd zeta values occur: for
`‖z‖ < 2`, `1 − γ − (ψ(2 + z) + ψ(2 − z)) / 2 = ∑_{k ≥ 0} (ζ(2k + 3) − 1) z^{2k+2}`. -/
theorem hasSum_one_sub_eulerMascheroniConstant_sub_digamma_two_add_add_digamma_two_sub_div_two
    {z : ℂ} (hz : ‖z‖ < 2) :
    HasSum (fun k : ℕ ↦ (riemannZeta (2 * k + 3) - 1) * z ^ (2 * k + 2))
      (1 - Real.eulerMascheroniConstant - (digamma (2 + z) + digamma (2 - z)) / 2) := by
  have h := ((hasSum_digamma_two_add_sub_one_sub_eulerMascheroniConstant hz).add
    (hasSum_digamma_two_add_sub_one_sub_eulerMascheroniConstant (z := -z)
      (by rwa [norm_neg]))).mul_left (-1 / 2)
  rw [← sub_eq_add_neg 2 z] at h
  -- the terms of even index `k` cancel, so the sum runs over `k = 2j + 1`
  have hinj : Function.Injective fun j : ℕ ↦ 2 * j + 1 := fun a b h ↦ by simpa using h
  rw [← hinj.hasSum_iff fun k hk ↦ ?_] at h
  · convert h using 1
    · ext j
      have hj : (-1 : ℂ) ^ (2 * j + 1) = -1 := (odd_two_mul_add_one j).neg_one_pow
      simp only [Function.comp_apply, hj, neg_pow z, show 2 * j + 1 + 1 = 2 * (j + 1) by ring,
        (even_two_mul (j + 1)).neg_one_pow]
      rw [show (((2 * j + 1 : ℕ) : ℂ) + 2) = 2 * j + 3 by push_cast; ring]
      ring
    · ring
  · have hk' : Even k := by
      rw [← Nat.not_odd_iff_even]
      rintro ⟨j, rfl⟩
      exact hk ⟨j, rfl⟩
    rw [neg_pow z, pow_succ (-1 : ℂ), hk'.neg_one_pow]
    ring

/-- The series of `ψ(1 + z)` in the odd zeta values (DLMF 5.7.5): for `‖z‖ < 2` and `z ≠ ±1`,
`ψ(1 + z) = 1/(2z) − (π/2) cot(πz) + 1/(z² − 1) + 1 − γ − ∑_{k ≥ 0} (ζ(2k + 3) − 1) z^{2k+2}`.
At `z = 0` this is `ψ(1) = −γ`, with the conventions `1/0 = 0` and `cot 0 = 0`. -/
theorem digamma_one_add_eq_tsum_odd {z : ℂ} (hz : ‖z‖ < 2) (hz₁ : z ≠ 1) (hz₂ : z ≠ -1) :
    digamma (1 + z) =
      1 / (2 * z) - π / 2 * cot (π * z) + 1 / (z ^ 2 - 1) + 1 - Real.eulerMascheroniConstant -
        ∑' k : ℕ, (riemannZeta (2 * k + 3) - 1) * z ^ (2 * k + 2) := by
  rcases eq_or_ne z 0 with rfl | hz₀
  · simp [digamma_one, cot]
  have hint (n : ℤ) : z ≠ n := by
    rintro rfl
    have hn : |n| < 2 := by rw [norm_intCast] at hz; exact_mod_cast hz
    obtain rfl | rfl | rfl : n = -1 ∨ n = 0 ∨ n = 1 := by rw [abs_lt] at hn; omega
    all_goals simp_all
  have hnat (m : ℕ) : z ≠ -m := by simpa using hint (-m)
  have h₁ (m : ℕ) : 1 + z ≠ -m := fun h ↦ hint (-m - 1) (by push_cast; linear_combination h)
  have h₂ (m : ℕ) : 1 - z ≠ -m := fun h ↦ hint (m + 1) (by push_cast; linear_combination -h)
  have hp : 1 + z ≠ 0 := by simpa using h₁ 0
  have hm : 1 - z ≠ 0 := by simpa using h₂ 0
  rw [(hasSum_one_sub_eulerMascheroniConstant_sub_digamma_two_add_add_digamma_two_sub_div_two
      hz).tsum_eq,
    show (2 : ℂ) + z = 1 + z + 1 by ring, show (2 : ℂ) - z = 1 - z + 1 by ring,
    digamma_apply_add_one _ h₁, digamma_apply_add_one _ h₂, digamma_one_sub hint, add_comm 1 z,
    digamma_apply_add_one _ hnat]
  have hq : 1 / (z ^ 2 - 1) = -((z + 1)⁻¹ + (1 - z)⁻¹) / 2 := by
    rw [show z ^ 2 - 1 = -((z + 1) * (1 - z)) by ring, add_comm z 1]
    field_simp
    ring
  rw [hq, one_div, mul_inv]
  ring

end Complex
