/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Sector
import Mathlib.Analysis.SpecificLimits.RCLike
import TauCeti.Analysis.Asymptotics.Lemmas
import TauCeti.Analysis.SpecialFunctions.Complex.Log.Bounds

/-!
# Sector bounds, asymptotics, and positive-axis sign alternation for the Stirling remainder

This file collects downstream corollaries for `TauCeti.stirlingRemainder` from the exact integral
representations in `TauCeti/Analysis/SpecialFunctions/Gamma/Stirling/Series.lean` and the sharp
`1 / 12` half-angle bounds in `TauCeti/Analysis/SpecialFunctions/Gamma/Stirling/Sector.lean`:

* the `j = 1` derivative bound `‖deriv stirlingRemainder z‖ < 1 / (12 * cos (arg z / 2)^3 * ‖z‖^2)`,
  existential closed-sector bounds, and the asymptotic `O(‖z‖^{-(j+1)})` estimate on every closed
  sector `|arg z| ≤ π - δ` (`0 < δ`);
* strict sign alternation and sharp `1 / 12` upper bounds along `(0, ∞)`:
  `0 < (-1) ^ j * (iteratedDeriv j stirlingRemainder x).re < j! / (12 * x ^ (j + 1))`; in
  particular `(stirlingRemainder x).re > 0` and `(deriv stirlingRemainder x).re < 0` for `x > 0`.

## Main declarations

* `TauCeti.norm_deriv_stirlingRemainder_lt`,
  `TauCeti.exists_norm_iteratedDeriv_stirlingRemainder_le`,
  `TauCeti.isBigO_iteratedDeriv_stirlingRemainder`: `j = 1` specialization of
  `TauCeti.norm_iteratedDeriv_stirlingRemainder_lt`, existential sector bound, and asymptotic
  `O(‖z‖ ^ (-(j + 1)))` bound for all `j : ℕ`.
* `TauCeti.neg_one_pow_mul_iteratedDeriv_stirlingRemainder_ofReal_re_pos`,
  `TauCeti.neg_one_pow_mul_iteratedDeriv_stirlingRemainder_ofReal_re_lt`,
  `TauCeti.stirlingRemainder_ofReal_re_pos`, `TauCeti.stirlingRemainder_ofReal_re_lt`,
  `TauCeti.deriv_stirlingRemainder_ofReal_re_neg`: strict sign alternation and sharp `1 / 12`
  upper bounds on `(0, ∞)`.

* `TauCeti.tendsto_stirlingRemainder_cobounded_sector`: the remainder tends to zero on every
  closed sector avoiding the negative real axis.
* `Complex.isEquivalent_Gamma_add_cobounded_sector`: Stirling asymptotics for `Γ(z + a)` with
  any fixed complex shift `a`, on those sectors.
* `Real.isEquivalent_Gamma_add_atTop`: its restriction to the positive real axis,
  `Γ(x + a) ∼ √(2π) x ^ (x + a - 1/2) e^{-x}` as `x → ∞`, for every real shift `a`.
* `Real.tendsto_log_Gamma_div_sub_log_atTop`: the leading term `log Γ(x) = x log x - x + o(x)`
  as `x → ∞`, from the sharp bounds `0 < stirlingRemainder x < 1 / (12 x)`.

## References

* F. W. J. Olver, *Asymptotics and Special Functions*, Chapter 8, §4, eq. (8.4.06).
* [F. W. J. Olver et al., *NIST Digital Library of Mathematical Functions*, §5.11](https://dlmf.nist.gov/5.11).
* T. J. Stieltjes, *Sur le développement de `log Γ(a)`*, J. Math. Pures Appl. (4) 5 (1889),
  425–444.
* E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*, 4th ed., §12.33.
-/

public section

open Complex Real Filter Set Topology MeasureTheory Asymptotics Bornology

namespace TauCeti

/-! ### Sector bounds and asymptotics for `stirlingRemainder` and its derivatives -/

/-- Sharp `1 / 12` slit-plane bound for `deriv stirlingRemainder` (`j = 1`):
`‖deriv stirlingRemainder z‖ < 1 / (12 * cos (arg z / 2) ^ 3 * ‖z‖ ^ 2)` for `z ∈ slitPlane`. -/
theorem norm_deriv_stirlingRemainder_lt {z : ℂ} (hz : z ∈ slitPlane) :
    ‖deriv stirlingRemainder z‖ < 1 / (12 * Real.cos (z.arg / 2) ^ 3 * ‖z‖ ^ 2) := by
  simpa [iteratedDeriv_one] using norm_iteratedDeriv_stirlingRemainder_lt 1 hz

/-- Existential sector bound for higher derivatives of `stirlingRemainder`: for every `j : ℕ` and
`0 < δ`, there exists `C > 0` with `‖iteratedDeriv j stirlingRemainder z‖ ≤ C / ‖z‖ ^ (j + 1)`
whenever `|arg z| ≤ π - δ` and `z ≠ 0`. -/
theorem exists_norm_iteratedDeriv_stirlingRemainder_le (j : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > 0, ∀ z : ℂ, |z.arg| ≤ π - δ → z ≠ 0 →
      ‖iteratedDeriv j stirlingRemainder z‖ ≤ C / ‖z‖ ^ (j + 1) := by
  rcases le_or_gt δ π with hδπ | hπδ
  · have hsin : 0 < Real.sin (δ / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (half_pos hδ) (by linarith [Real.pi_pos])
    refine ⟨(j.factorial : ℝ) / (12 * Real.sin (δ / 2) ^ (j + 2)),
      div_pos (Nat.cast_pos.mpr (Nat.factorial_pos j)) (by positivity),
      fun z hz hz0 ↦ ?_⟩
    rw [div_div]
    exact (norm_iteratedDeriv_stirlingRemainder_lt_of_abs_arg_le j hδ hz hz0).le
  · exact ⟨1, one_pos, fun z hz _ ↦ False.elim (by linarith [abs_nonneg z.arg])⟩

/-- Asymptotic `O(‖z‖ ^ (-(j + 1)))` bound for the `j`-th derivative of `stirlingRemainder` as
`z → ∞` in any closed sector `|arg z| ≤ π - δ` (`0 < δ`). -/
theorem isBigO_iteratedDeriv_stirlingRemainder (j : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    iteratedDeriv j stirlingRemainder
      =O[cobounded ℂ ⊓ 𝓟 {z : ℂ | |z.arg| ≤ π - δ}] fun z : ℂ ↦ (‖z‖ ^ (j + 1))⁻¹ := by
  obtain ⟨C, -, hC⟩ := exists_norm_iteratedDeriv_stirlingRemainder_le j hδ
  refine IsBigO.of_bound C ?_
  rw [eventually_inf_principal]
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop 0] with z hz0 hz
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg (norm_nonneg z) _)), ← div_eq_mul_inv]
  exact hC z hz (norm_pos_iff.mp hz0)

/-- The Stirling remainder tends to zero as `z → ∞` in a closed sector `|arg z| ≤ π - δ`,
for every `δ > 0`. -/
theorem tendsto_stirlingRemainder_cobounded_sector {δ : ℝ} (hδ : 0 < δ) :
    Tendsto stirlingRemainder (cobounded ℂ ⊓ 𝓟 {z : ℂ | |arg z| ≤ π - δ}) (𝓝 0) := by
  have hbound := isBigO_iteratedDeriv_stirlingRemainder 0 hδ
  simp only [iteratedDeriv_zero, zero_add, pow_one] at hbound
  exact hbound.trans_tendsto
    (tendsto_norm_cobounded_atTop.inv_tendsto_atTop.mono_left inf_le_left)

/-! ### Positive real axis: strict sign alternation and sharp upper bounds -/

/-- Strict sign alternation of the Stirling remainder and its derivatives on `(0, ∞)`:
for every `j : ℕ` and `0 < x`, `0 < (-1) ^ j * (iteratedDeriv j stirlingRemainder x).re`. -/
theorem neg_one_pow_mul_iteratedDeriv_stirlingRemainder_ofReal_re_pos (j : ℕ) {x : ℝ}
    (hx : 0 < x) :
    0 < (-1 : ℝ) ^ j * (iteratedDeriv j stirlingRemainder x).re := by
  rw [← stirlingSeriesRemainder_one, iteratedDeriv_stirlingSeriesRemainder_ofReal 1 j hx, ofReal_re]
  exact neg_one_pow_mul_iteratedDeriv_realStirlingSeriesRemainder_odd_pos 0 j hx

/-- Sharp upper bound on `(-1) ^ j * (iteratedDeriv j stirlingRemainder x).re` for `0 < x`:
`(-1) ^ j * (iteratedDeriv j stirlingRemainder x).re < j! / (12 * x ^ (j + 1))`. -/
theorem neg_one_pow_mul_iteratedDeriv_stirlingRemainder_ofReal_re_lt (j : ℕ) {x : ℝ} (hx : 0 < x) :
    (-1 : ℝ) ^ j * (iteratedDeriv j stirlingRemainder x).re <
      (j.factorial : ℝ) / (12 * x ^ (j + 1)) := by
  have hb : ‖iteratedDeriv j stirlingRemainder x‖ < (j.factorial : ℝ) / (12 * x ^ (j + 1)) := by
    simpa [arg_ofReal_of_nonneg hx.le, abs_of_pos hx] using
      norm_iteratedDeriv_stirlingRemainder_lt j (ofReal_mem_slitPlane.mpr hx)
  calc
    (-1 : ℝ) ^ j * (iteratedDeriv j stirlingRemainder x).re
        ≤ |(-1 : ℝ) ^ j * (iteratedDeriv j stirlingRemainder x).re| := le_abs_self _
    _ = |(iteratedDeriv j stirlingRemainder x).re| := by simp
    _ ≤ ‖iteratedDeriv j stirlingRemainder x‖ := abs_re_le_norm _
    _ < (j.factorial : ℝ) / (12 * x ^ (j + 1)) := hb

/-- On `(0, ∞)` the Stirling remainder has strictly positive real part. -/
theorem stirlingRemainder_ofReal_re_pos {x : ℝ} (hx : 0 < x) :
    0 < (stirlingRemainder x).re := by
  simpa [iteratedDeriv_zero] using
    neg_one_pow_mul_iteratedDeriv_stirlingRemainder_ofReal_re_pos 0 hx

/-- On `(0, ∞)` the Stirling remainder satisfies `(stirlingRemainder x).re < 1 / (12 * x)`. -/
theorem stirlingRemainder_ofReal_re_lt {x : ℝ} (hx : 0 < x) :
    (stirlingRemainder x).re < 1 / (12 * x) := by
  simpa [iteratedDeriv_zero] using
    neg_one_pow_mul_iteratedDeriv_stirlingRemainder_ofReal_re_lt 0 hx

/-- On `(0, ∞)`, `deriv stirlingRemainder` has strictly negative real part:
`(deriv stirlingRemainder x).re < 0` for `0 < x`. -/
theorem deriv_stirlingRemainder_ofReal_re_neg {x : ℝ} (hx : 0 < x) :
    (deriv stirlingRemainder x).re < 0 := by
  have h := neg_one_pow_mul_iteratedDeriv_stirlingRemainder_ofReal_re_pos 1 hx
  rw [pow_one, iteratedDeriv_one, neg_one_mul, neg_pos] at h
  exact h

end TauCeti

namespace Complex

open TauCeti

/-- Stirling's formula with any fixed complex shift: `Γ(z + a)` is asymptotic to
`√(2π) exp ((z + a - 1/2) log z - z)` as `z → ∞` in `|arg z| ≤ π - δ`, for `δ > 0`,
with the principal logarithm. -/
theorem isEquivalent_Gamma_add_cobounded_sector (a : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    (fun z => Gamma (z + a)) ~[cobounded ℂ ⊓ 𝓟 {z : ℂ | |arg z| ≤ π - δ}]
      fun z => (√(2 * π) : ℂ) * exp ((z + a - 1 / 2) * log z - z) := by
  set l := cobounded ℂ ⊓ 𝓟 {z : ℂ | |arg z| ≤ π - δ}
  have hL := Complex.tendsto_mul_log_add_sub_log a hδ
  have hdiff := Complex.tendsto_log_add_sub_log a hδ
  have hangle : π - δ < π - δ / 2 := by linarith
  have hshift := tendsto_add_const_cobounded_sector a hangle
  have hR := (tendsto_stirlingRemainder_cobounded_sector (half_pos hδ)).comp hshift
  have hmain : Tendsto (fun z : ℂ => (z + a - 1 / 2) * (log (z + a) - log z)) l (𝓝 a) := by
    have h := hL.add (hdiff.const_mul (a - 1 / 2))
    simp only [mul_zero, add_zero] at h
    convert h using 1
    ext z
    ring
  have hcor := (hmain.sub_const a).add hR
  simp only [sub_self, add_zero] at hcor
  have he := (Complex.continuous_exp.tendsto 0).comp hcor
  simp only [Complex.exp_zero] at he
  refine ((IsEquivalent.refl (u := fun z : ℂ =>
    (√(2 * π) : ℂ) * exp ((z + a - 1 / 2) * log z - z))).mul_of_tendsto_one he).congr_left ?_
  filter_upwards [eventually_add_mem_slitPlane_cobounded_sector a hδ] with z hz
  simp only [Pi.mul_apply, Function.comp_apply]
  rw [Gamma_eq_sqrt_two_pi_mul_exp hz,
    mul_assoc, ← Complex.exp_add]
  congr 2
  ring

end Complex

namespace Real

/-- **Stirling's formula** for the real Gamma function with any fixed real shift `a`:
`Γ(x + a) ∼ √(2π) x ^ (x + a - 1/2) e^{-x}` as `x → ∞`. -/
theorem isEquivalent_Gamma_add_atTop (a : ℝ) :
    (fun x : ℝ => Gamma (x + a)) ~[atTop]
      fun x => √(2 * π) * x ^ (x + a - 1 / 2) * exp (-x) := by
  have hδ : (0 : ℝ) < π / 2 := by positivity
  -- the positive real axis tends to infinity inside the sector `|arg z| ≤ π / 2`
  have ht : Tendsto (fun x : ℝ => (x : ℂ)) atTop
      (cobounded ℂ ⊓ 𝓟 {z : ℂ | |Complex.arg z| ≤ π - π / 2}) := by
    refine tendsto_inf.2 ⟨RCLike.tendsto_ofReal_atTop_cobounded ℂ, tendsto_principal.2 ?_⟩
    filter_upwards [eventually_ge_atTop 0] with x hx
    simp [Complex.arg_ofReal_of_nonneg hx, pi_nonneg]
  have hC := (Complex.isEquivalent_Gamma_add_cobounded_sector (a : ℂ) hδ).comp_tendsto ht
  have hC' : (fun x : ℝ => ((Gamma (x + a) : ℝ) : ℂ)) ~[atTop]
      fun x => ((√(2 * π) * x ^ (x + a - 1 / 2) * exp (-x) : ℝ) : ℂ) := by
    refine (hC.congr_left (.of_forall fun x => ?_)).congr_right ?_
    · simp [Function.comp_apply, ← Complex.Gamma_ofReal]
    · filter_upwards [eventually_gt_atTop 0] with x hx
      simp only [Function.comp_apply]
      rw [rpow_def_of_pos hx, mul_assoc, ← exp_add]
      push_cast
      rw [← Complex.ofReal_log hx.le]
      congr 2
      ring
  -- both sides are real, so the complex equivalence is the real one
  refine IsLittleO.of_norm_norm (hC'.isLittleO.norm_norm.congr (fun x => ?_) fun x => ?_) <;>
    simp only [Pi.sub_apply, ← Complex.ofReal_sub, Complex.norm_real]


/-- Stirling's formula to leading order: `log Γ(x) = x log x - x + o(x)` as `x → ∞`, in the
form `log Γ(x) / x - log x → -1`. -/
theorem tendsto_log_Gamma_div_sub_log_atTop :
    Tendsto (fun x ↦ Real.log (Gamma x) / x - Real.log x) atTop (𝓝 (-1)) := by
  -- The real Stirling remainder `R x` lies in `(0, 1 / (12 x))`, so it tends to zero.
  set R : ℝ → ℝ := fun x ↦
    Real.log (Gamma x) - ((x - 1 / 2) * Real.log x - x + Real.log (2 * π) / 2) with hR
  have hR0 : Tendsto R atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 12)))
      ?_ ?_ <;> filter_upwards [eventually_gt_atTop 0] with x hx
    · have h := (TauCeti.stirlingRemainder_ofReal_re_pos hx).le
      rwa [TauCeti.stirlingRemainder_ofReal hx, Complex.ofReal_re] at h
    · have h := (TauCeti.stirlingRemainder_ofReal_re_lt hx).le
      rwa [TauCeti.stirlingRemainder_ofReal hx, Complex.ofReal_re] at h
  have hlog : Tendsto (fun x ↦ Real.log x / x) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have h := ((tendsto_const_nhds (x := (-1 : ℝ))).sub (hlog.div_const 2)).add
    (((tendsto_const_nhds (x := Real.log (2 * π) / 2)).add hR0).mul tendsto_inv_atTop_zero)
  simp only [zero_div, sub_zero, mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  simp only [hR]
  field_simp
  ring

end Real
