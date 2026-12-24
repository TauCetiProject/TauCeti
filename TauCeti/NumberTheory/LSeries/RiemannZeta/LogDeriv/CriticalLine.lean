/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import TauCeti.Analysis.SpecialFunctions.Gamma.Conjugation
import TauCeti.Analysis.SpecialFunctions.Gamma.SectorialDigamma
import TauCeti.NumberTheory.LSeries.RiemannZeta.FunctionalEquation

/-!
# The real part of the logarithmic derivative of zeta on the critical line

At `s = 1/2 + iT` the reflection `1 - s` is complex conjugation. Away from zeros,
the symmetric functional equation therefore determines `Re (ζ′/ζ)(s)` in terms of
the digamma function at `s / 2`. For each `c < 1/2` this real part is at most `-c log (T + 2)`
for all sufficiently large positive `T`, uniformly even as `s` approaches a zero along the line.

## Main results

* `TauCeti.re_logDeriv_riemannZeta_one_half_add_mul_I_eq` gives the exact identity.
* `TauCeti.eventually_re_logDeriv_riemannZeta_one_half_add_mul_I_le` gives the upper bound.

## References

* E. C. Titchmarsh, *The Theory of the Riemann Zeta-function*, 2nd ed., §2.1,
  for the functional equation. The bound follows here by applying
  `Complex.log_abs_im_sub_le_re_digamma` to the resulting identity.
-/

public section

open Complex Filter Set
open scoped ComplexConjugate

namespace TauCeti

/-- On the critical line away from the zeros of zeta, the real part of `ζ′/ζ` is
`(log π - Re ψ(1/4 + iT/2)) / 2`, where `ψ` is the digamma function. -/
theorem re_logDeriv_riemannZeta_one_half_add_mul_I_eq {T : ℝ}
    (hζ : riemannZeta (1 / 2 + T * I) ≠ 0) :
    (logDeriv riemannZeta (1 / 2 + T * I)).re =
      (Real.log Real.pi - (digamma (1 / 4 + T / 2 * I)).re) / 2 := by
  let s : ℂ := 1 / 2 + T * I
  have hc : 1 - s = conj s := by apply Complex.ext <;> norm_num [s]
  have hζ' : riemannZeta (1 - s) ≠ 0 := by
    rw [hc, riemannZeta_conj]
    exact (map_ne_zero _).mpr hζ
  have h₀ : s ≠ 0 := ne_of_apply_ne re (by norm_num [s])
  have h₁ : s ≠ 1 := ne_of_apply_ne re (by norm_num [s])
  have h := congrArg Complex.re
    (logDeriv_riemannZeta_add_one_sub_eq_digamma h₀ h₁ hζ hζ')
  have hdiv : s / 2 = 1 / 4 + T / 2 * I := by dsimp [s]; ring
  have hconj : conj s / 2 = conj (s / 2) := by rw [map_div₀, map_ofNat]
  rw [hc, logDeriv_conj_eq_conj_logDeriv_of_ne_zero one_ne_zero isOpen_univ
    (fun w _ ↦ by rw [one_mul, riemannZeta_conj]) (mem_univ s),
    hconj, digamma_conj, hdiv] at h
  simp only [add_re, conj_re, sub_re, ofReal_re, div_ofNat_re] at h
  linarith

/-- For each `c < 1/2`, at sufficiently large positive heights off the zeros, the negative
real part of `ζ′/ζ` on the critical line is at least `c log (T + 2)`. -/
theorem eventually_re_logDeriv_riemannZeta_one_half_add_mul_I_le {c : ℝ} (hc : c < 1 / 2) :
    ∀ᶠ T : ℝ in atTop, riemannZeta (1 / 2 + T * I) ≠ 0 →
      (logDeriv riemannZeta (1 / 2 + T * I)).re ≤ -(c * Real.log (T + 2)) := by
  have ht : Tendsto (fun T : ℝ ↦ Real.log (T + 2)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ 2 tendsto_id)
  filter_upwards [eventually_ge_atTop (2 : ℝ), ht.eventually (eventually_ge_atTop
    ((Real.log Real.pi + 20 + 2 * Real.log 2) / (1 - 2 * c)))] with T hT hlarge hζ
  rw [div_le_iff₀ (by linarith : 0 < 1 - 2 * c)] at hlarge
  rw [re_logDeriv_riemannZeta_one_half_add_mul_I_eq hζ]
  have hT₀ : 0 < T := by linarith
  have hψ : Real.log (T / 2) - 5 / (1 / 4) ≤ (digamma (1 / 4 + T / 2 * I)).re := by
    simpa [abs_of_pos (half_pos hT₀)] using
      log_abs_im_sub_le_re_digamma (z := 1 / 4 + T / 2 * I) (by norm_num) (by simp [hT₀.ne'])
  rw [Real.log_div hT₀.ne' two_ne_zero] at hψ
  have hlog := Real.log_le_log (by positivity : 0 < T + 2) (by linarith : T + 2 ≤ T * 2)
  rw [Real.log_mul hT₀.ne' two_ne_zero] at hlog
  linarith

end TauCeti
