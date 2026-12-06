/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import TauCeti.Analysis.SpecialFunctions.Struve.Basic
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.SpecialFunctions.Complex.Log.Bounds
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Sector
import TauCeti.Analysis.SpecialFunctions.Pow.Sector
import TauCeti.Analysis.SpecialFunctions.Struve.RelativeBound

/-!
# Growth of the Struve functions in the order

For fixed `z` and `δ > 0`, as `ν → ∞` in the closed sector `|ph ν| ≤ π − δ`,

`𝐇_ν(z) ∼ 𝐋_ν(z) ∼ (z / (π ν √2)) exp(ν (1 + ln z − ln 2 − ln ν))`,

with principal logarithms (DLMF 11.6.5, where the exponential is written as `(e z / (2ν))^ν`).
The filter is `cobounded ℂ ⊓ 𝓟 {ν | |arg ν| ≤ π − δ}`. For `z = 0` both sides vanish for large
`ν`; for `z ≠ 0` this is the leading behaviour of the series.

The proof has two steps. Write `𝐅₁₂(b₁, b₂; x) = Complex.regularizedHGFun {1} {b₁, b₂} x`. The
relative bound for the Struve series
(`Complex.norm_Gamma_mul_Gamma_mul_regularizedHGFun_sub_one_lt`) shows that
`Γ(3/2) Γ(ν + 3/2) 𝐅₁₂(3/2, ν + 3/2; x) → 1` in the sector, since every factor `ν + 3/2 + n` has
modulus at least `|ν| sin δ`. So both functions are asymptotic to the first
term `(z/2)^{ν+1} / (Γ(3/2) Γ(ν + 3/2))` of their series, and complex Stirling
(`TauCeti.Gamma_eq_sqrt_two_pi_mul_exp` with the sector bound
`TauCeti.norm_stirlingRemainder_lt_of_abs_arg_le`), together with
`(ν + 1)(ln(ν + 3/2) − ln ν) → 3/2` (`Complex.tendsto_mul_log_add_sub_log`), turns that term into
the right-hand side.

## Main results

* `Complex.isEquivalent_struveH_large_order`: DLMF 11.6.5 for `𝐇_ν`.
* `Complex.isEquivalent_struveL_large_order`: DLMF 11.6.5 for `𝐋_ν`.

## References

* *NIST Digital Library of Mathematical Functions*, §11.6(ii), Eq. 11.6.5,
  <https://dlmf.nist.gov/11.6.E5>.

The statement and the strategy (Stirling for the leading term of the series, the rest of the
series being negligible) follow B. Braams, `lean-DLMF`, <https://github.com/bjbraams/lean-DLMF>,
file `DLMF/Struve/Asymptotics/LargeOrder.lean` (`struveH_large_order`, `struveL_large_order`,
`struve_lead_eq`, `struve_lead_isEquivalent`); the tail estimate is replaced by the relative bound
and Binet's function by the Stirling remainder.
-/

public section

open Filter Asymptotics Bornology Topology
open scoped Real

namespace Complex

/-- Shrinking `δ` to `min δ (π / 2)` enlarges the sector `|arg ν| ≤ π − δ`. -/
private theorem sector_le_sector_min (δ : ℝ) :
    cobounded ℂ ⊓ 𝓟 {ν | |arg ν| ≤ π - δ} ≤
      cobounded ℂ ⊓ 𝓟 {ν | |arg ν| ≤ π - min δ (π / 2)} :=
  inf_le_inf_left _ (principal_mono.mpr fun _ (hν : |arg _| ≤ π - δ) =>
    hν.trans (by linarith [min_le_left δ (π / 2)]))

/-- Eventually in the sector `|arg ν| ≤ π − δ` with `δ > 0`, `ν ≠ 0` and `ν + 3/2` lies in the
slit plane. -/
private theorem eventually_ne_zero_and_add_mem_slitPlane {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ ν in cobounded ℂ ⊓ 𝓟 {ν | |arg ν| ≤ π - δ}, ν ≠ 0 ∧ ν + 3 / 2 ∈ slitPlane := by
  rw [eventually_inf_principal]
  filter_upwards [eventually_ne_cobounded 0] with ν hν0 hν
  refine ⟨hν0, ?_⟩
  have h := TauCeti.add_ofReal_mem_slitPlane (mem_slitPlane_iff_arg.mpr
    ⟨fun h => by rw [h, abs_of_pos Real.pi_pos] at hν; linarith, hν0⟩) (t := 3 / 2) (by norm_num)
  rwa [ofReal_div, ofReal_ofNat, ofReal_ofNat] at h

/-- In the sector `|arg ν| ≤ π − δ` with `δ > 0`, the normalized entire factor
`Γ(3/2) Γ(ν + 3/2) 𝐅₁₂(3/2, ν + 3/2; x)` tends to `1` for every fixed `x`. -/
private theorem tendsto_Gamma_mul_Gamma_mul_regularizedHGFun (x : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun ν => Gamma (3 / 2) * Gamma (ν + 3 / 2) * regularizedHGFun {1} {3 / 2, ν + 3 / 2} x)
      (cobounded ℂ ⊓ 𝓟 {ν | |arg ν| ≤ π - δ}) (𝓝 1) := by
  rcases eq_or_ne x 0 with rfl | hx
  · -- at `x = 0` the factor is `1` as soon as `Γ(ν + 3/2) ≠ 0`
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ne_zero_and_add_mem_slitPlane hδ] with ν hν
    have hΓ := Gamma_ne_zero (TauCeti.ne_neg_natCast_of_mem_slitPlane hν.2)
    have hΓ₀ : Gamma (3 / 2 : ℂ) ≠ 0 := Gamma_ne_zero_of_re_pos (by norm_num)
    simp only [regularizedHGFun_zero, regularizedHGFunCoeff, Multiset.map_singleton,
      Multiset.prod_singleton, ascPochhammer_zero, Polynomial.eval_one, Nat.factorial_zero,
      Nat.cast_one, one_mul, Nat.cast_zero, add_zero, Multiset.insert_eq_cons, Multiset.map_cons,
      Multiset.prod_cons]
    generalize Gamma (ν + 3 / 2) = g at hΓ ⊢
    field_simp
  -- for `x ≠ 0`, the relative bound with `d = |ν| sin δ'`, `δ' = min δ (π / 2)`
  refine Tendsto.mono_left ?_ (sector_le_sector_min δ)
  set δ' := min δ (π / 2)
  have hsin : 0 < Real.sin δ' := Real.sin_pos_of_pos_of_lt_pi (lt_min hδ (half_pos Real.pi_pos))
    ((min_le_right _ _).trans_lt (half_lt_self Real.pi_pos))
  have hnorm : Tendsto (fun ν : ℂ => ‖ν‖ * Real.sin δ') (cobounded ℂ ⊓ 𝓟 {ν | |arg ν| ≤ π - δ'})
      atTop := (tendsto_norm_cobounded_atTop.mono_left inf_le_left).atTop_mul_const hsin
  have hb : Tendsto (fun ν : ℂ => 2 / 3 * (Real.exp (‖x‖ / (‖ν‖ * Real.sin δ')) - 1))
      (cobounded ℂ ⊓ 𝓟 {ν | |arg ν| ≤ π - δ'}) (𝓝 0) := by
    have h := ((Real.continuous_exp.tendsto 0).comp
      ((tendsto_const_nhds (x := ‖x‖)).div_atTop hnorm)).sub_const 1 |>.const_mul (2 / 3)
    simpa [Function.comp_def] using h
  refine tendsto_sub_nhds_zero_iff.mp (squeeze_zero_norm' ?_ hb)
  rw [eventually_inf_principal]
  filter_upwards [eventually_ne_cobounded 0] with ν hν0 hν
  refine (norm_Gamma_mul_Gamma_mul_regularizedHGFun_sub_one_lt hx (by positivity) fun n => ?_).le
  have h := TauCeti.norm_mul_sin_le_norm_add_ofReal (lt_min hδ (half_pos Real.pi_pos)).le hν
    (s := 3 / 2 + n) (by positivity)
  rwa [ofReal_add, ofReal_natCast, ← add_assoc, ofReal_div, ofReal_ofNat, ofReal_ofNat] at h

/-- The first term of the Struve series through Stirling's formula: for `z ≠ 0`, `ν ≠ 0` and
`ν + 3/2` in the slit plane, `(z/2)^{ν+1} / (Γ(3/2) Γ(ν + 3/2))` is the right-hand side of
DLMF 11.6.5 times `exp(3/2 − (ν + 1)(ln(ν + 3/2) − ln ν) − μ(ν + 3/2))`, with `μ` the Stirling
remainder. -/
private theorem cpow_div_Gamma_mul_Gamma_eq_mul_exp {z ν : ℂ} (hz : z ≠ 0) (hν : ν ≠ 0)
    (hw : ν + 3 / 2 ∈ slitPlane) :
    (z / 2) ^ (ν + 1) / (Gamma (3 / 2) * Gamma (ν + 3 / 2)) =
      z / (π * ν * √2) * exp (ν * (1 + log z - log 2 - log ν)) *
        exp (3 / 2 - (ν + 1) * (log (ν + 3 / 2) - log ν) -
          TauCeti.stirlingRemainder (ν + 3 / 2)) := by
  have hΓ : Gamma (3 / 2 : ℂ) = (√π : ℂ) / 2 := by
    rw [show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by push_cast; ring, Gamma_ofReal,
      Real.Gamma_three_halves]
    push_cast
    ring
  have hlog2 : log (z / 2) = log z - log 2 := by
    rw [div_eq_mul_inv, show (2 : ℂ)⁻¹ = ((2⁻¹ : ℝ) : ℂ) by push_cast; ring,
      log_mul_ofReal _ (by norm_num) _ hz, Real.log_inv, ofReal_neg, ← ofReal_ofNat,
      ofReal_log zero_le_two]
    ring
  have hsqrt : (√(2 * π) : ℂ) = √2 * √π := by
    rw [Real.sqrt_mul zero_le_two]
    push_cast
    ring
  have hπ : (√π : ℂ) * √π = π := by
    rw [← ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]
  have h2 : (√2 : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  have hπ0 : (√π : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  rw [hΓ, TauCeti.Gamma_eq_sqrt_two_pi_mul_exp hw, hsqrt, cpow_def_of_ne_zero
    (div_ne_zero hz two_ne_zero), hlog2]
  have e1 : z / (π * ν * √2) = exp (log z - log ν) / (√π * √π * √2) := by
    rw [exp_sub, exp_log hz, exp_log hν, hπ]
    field_simp
  have e2 (X Y : ℂ) :
      exp X / (√π / 2 * (√2 * √π * exp Y)) = exp (X - Y + log 2) / (√π * √π * √2) := by
    rw [exp_add, exp_sub, exp_log two_ne_zero]
    field_simp
  rw [e1, e2, div_mul_eq_mul_div, div_mul_eq_mul_div, ← exp_add, ← exp_add]
  congr 2
  ring

/-- The correction factor `exp(3/2 − (ν + 1)(ln(ν + 3/2) − ln ν) − μ(ν + 3/2))` tends to `1` in
the sector `|arg ν| ≤ π − δ`. -/
private theorem tendsto_exp_stirling_correction {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun ν : ℂ => exp (3 / 2 - (ν + 1) * (log (ν + 3 / 2) - log ν) -
      TauCeti.stirlingRemainder (ν + 3 / 2))) (cobounded ℂ ⊓ 𝓟 {ν | |arg ν| ≤ π - δ}) (𝓝 1) := by
  refine Tendsto.mono_left ?_ (sector_le_sector_min δ)
  have hδ' : 0 < min δ (π / 2) := lt_min hδ (half_pos Real.pi_pos)
  have hδπ : min δ (π / 2) < π := (min_le_right _ _).trans_lt (half_lt_self Real.pi_pos)
  set l := cobounded ℂ ⊓ 𝓟 {ν : ℂ | |arg ν| ≤ π - min δ (π / 2)}
  have hL := tendsto_mul_log_add_sub_log (3 / 2) hδ'
  have hinv : Tendsto (fun ν : ℂ => ν⁻¹) l (𝓝 0) := tendsto_inv₀_cobounded.mono_left inf_le_left
  have hlog : Tendsto (fun ν : ℂ => (ν + 1) * (log (ν + 3 / 2) - log ν)) l (𝓝 (3 / 2)) := by
    have h := hL.add (hL.mul hinv)
    rw [mul_zero, add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ne_cobounded 0 |>.filter_mono inf_le_left] with ν hν
    field_simp
  -- the Stirling remainder at `ν + 3/2` tends to `0`
  have hsin : 0 < Real.sin (min δ (π / 2) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (half_pos hδ') (by linarith [Real.pi_pos])
  have hw : Tendsto (fun ν : ℂ => ‖ν + 3 / 2‖) l atTop :=
    tendsto_norm_cobounded_atTop.comp ((tendsto_add_const_cobounded _).mono_left inf_le_left)
  have hR : Tendsto (fun ν : ℂ => TauCeti.stirlingRemainder (ν + 3 / 2)) l (𝓝 0) := by
    refine squeeze_zero_norm' ?_ ((hw.const_mul_atTop (by positivity :
      (0 : ℝ) < 12 * Real.sin (min δ (π / 2) / 2) ^ 2)).inv_tendsto_atTop)
    rw [eventually_inf_principal]
    filter_upwards [(tendsto_add_const_cobounded (3 / 2 : ℂ)).eventually_ne_cobounded 0]
      with ν hν0 hν
    have harg := TauCeti.abs_arg_add_ofReal_le hν (s := 3 / 2) (by norm_num)
    push_cast at harg
    have h := TauCeti.norm_stirlingRemainder_lt_of_abs_arg_le hδ' harg hν0
    simpa [one_div, mul_assoc] using h.le
  have h := (continuous_exp.tendsto _).comp ((hlog.const_sub (3 / 2)).sub hR)
  rwa [sub_self, sub_self, exp_zero] at h

/-- The common form of DLMF 11.6.5 for `𝐇_ν` and `𝐋_ν`: for every `z`, `x` and `δ > 0`,
`(z/2)^{ν+1} 𝐅₁₂(3/2, ν + 3/2; x)` is asymptotic to the right-hand side of DLMF 11.6.5 as
`ν → ∞` in `|arg ν| ≤ π − δ`; for `z = 0` both sides vanish once `ν ≠ −1`. -/
private theorem isEquivalent_cpow_mul_regularizedHGFun (z x : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    (fun ν => (z / 2) ^ (ν + 1) * regularizedHGFun {1} {3 / 2, ν + 3 / 2} x)
      ~[cobounded ℂ ⊓ 𝓟 {ν | |arg ν| ≤ π - δ}]
      fun ν => z / (π * ν * √2) * exp (ν * (1 + log z - log 2 - log ν)) := by
  rcases eq_or_ne z 0 with rfl | hz
  · refine IsEquivalent.refl.congr_left ?_
    filter_upwards [(eventually_ne_cobounded (-1)).filter_mono inf_le_left] with ν hν
    rw [zero_div, zero_div, zero_mul, zero_cpow fun h => hν (eq_neg_of_add_eq_zero_left h),
      zero_mul]
  have hk := (tendsto_exp_stirling_correction hδ).mul
    (tendsto_Gamma_mul_Gamma_mul_regularizedHGFun x hδ)
  rw [mul_one] at hk
  have h := (IsEquivalent.refl (u := fun ν : ℂ => z / (π * ν * √2) *
    exp (ν * (1 + log z - log 2 - log ν)))).mul ((isEquivalent_const_iff_tendsto one_ne_zero).2 hk)
  simp only [Pi.mul_def, Function.const_apply, mul_one] at h
  refine h.congr_left ?_
  filter_upwards [eventually_ne_zero_and_add_mem_slitPlane hδ] with ν hν
  obtain ⟨hν0, hw⟩ := hν
  have hΓ : Gamma (3 / 2) * Gamma (ν + 3 / 2) ≠ 0 := mul_ne_zero
    (Gamma_ne_zero_of_re_pos (by norm_num))
    (Gamma_ne_zero (TauCeti.ne_neg_natCast_of_mem_slitPlane hw))
  rw [← mul_assoc, ← cpow_div_Gamma_mul_Gamma_eq_mul_exp hz hν0 hw, ← mul_assoc]
  generalize Gamma (3 / 2) * Gamma (ν + 3 / 2) = g at hΓ ⊢
  field_simp

/-- **Growth of `𝐇_ν` in the order** (DLMF 11.6.5). For every `z` and `δ > 0`, as `ν → ∞` in the
sector `|arg ν| ≤ π − δ`,
`𝐇_ν(z) ∼ (z / (π ν √2)) exp(ν (1 + ln z − ln 2 − ln ν))`, with principal logarithms. For
`z = 0` both sides vanish once `ν ≠ −1`. -/
theorem isEquivalent_struveH_large_order (z : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    (fun ν => struveH ν z) ~[cobounded ℂ ⊓ 𝓟 {ν | |arg ν| ≤ π - δ}]
      fun ν => z / (π * ν * √2) * exp (ν * (1 + log z - log 2 - log ν)) :=
  (isEquivalent_cpow_mul_regularizedHGFun z _ hδ).congr_left
    (.of_forall fun ν => (struveH_def ν z).symm)

/-- **Growth of `𝐋_ν` in the order** (DLMF 11.6.5). For every `z` and `δ > 0`, as `ν → ∞` in the
sector `|arg ν| ≤ π − δ`,
`𝐋_ν(z) ∼ (z / (π ν √2)) exp(ν (1 + ln z − ln 2 − ln ν))`, with principal logarithms. For
`z = 0` both sides vanish once `ν ≠ −1`. -/
theorem isEquivalent_struveL_large_order (z : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    (fun ν => struveL ν z) ~[cobounded ℂ ⊓ 𝓟 {ν | |arg ν| ≤ π - δ}]
      fun ν => z / (π * ν * √2) * exp (ν * (1 + log z - log 2 - log ν)) :=
  (isEquivalent_cpow_mul_regularizedHGFun z _ hδ).congr_left
    (.of_forall fun ν => (struveL_def ν z).symm)

end Complex
