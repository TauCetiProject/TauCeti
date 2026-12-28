/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.ExpIntegral.SinCosIntegral.Basic
public import TauCeti.Analysis.SpecialFunctions.Gamma.Real
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Fourier.ReflectedCosineSeries
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Raabe

/-!
# Sums of the sine and cosine integrals at multiples of `π`

The sums of `Ci(πn)`, `si(πn)/n`, `(−1)ⁿ Ci(2πn)` and `(−1)ⁿ si(2πn)/n` over `n ≥ 1` (DLMF §6.15).

They are the cases `b = 1/2` and `b = 1` of two general expansions for `b > 0`. Integrating the
digamma function `ψ` and `ln Γ` over `[b, b + 1]` against `cos(2πn(v − b))` gives, with
`x = 2πnb`,

`∫ ψ(v) cos(2πn(v − b)) dv = cos x Ci(x) + sin x si(x)`,
`∫ ln Γ(v) cos(2πn(v − b)) dv = (sin x Ci(x) − cos x si(x))/(2πn)`.

The first holds because both sides have the same derivative in `b` for a fixed phase, by
`ψ(b + 1) − ψ(b) = 1/b`, and vanish as `b → ∞`; the second follows by parts. The cosine series at
the midpoint `b + 1/2` then expresses `ψ(b + 1/2)` and `ln Γ(b + 1/2)` through these values and the
integrals of `ψ` and `ln Γ` over `[b, b + 1]`, the second of which is Raabe's formula.

## Main results

* `TauCeti.hasSum_cosIntegral_add_sinIntegralTail_digamma`: the expansion of `ψ(b + 1/2)`.
* `TauCeti.hasSum_cosIntegral_sub_sinIntegralTail_log_Gamma`: the expansion of `ln Γ(b + 1/2)`.
* `TauCeti.hasSum_cosIntegral_pi_mul`: `∑ Ci(πn) = (ln 2 − γ)/2` (DLMF 6.15.1).
* `TauCeti.hasSum_sinIntegralTail_pi_mul_div`: `∑ si(πn)/n = (π/2)(ln π − 1)` (DLMF 6.15.2).
* `TauCeti.hasSum_neg_one_pow_mul_cosIntegral_two_pi_mul`:
  `∑ (−1)ⁿ Ci(2πn) = 1 − ln 2 − γ/2` (DLMF 6.15.3).
* `TauCeti.hasSum_neg_one_pow_mul_sinIntegralTail_two_pi_mul_div`:
  `∑ (−1)ⁿ si(2πn)/n = π((3/2) ln 2 − 1)` (DLMF 6.15.4).

All sums run over `n ≥ 1`, written `n = k + 1`, and converge absolutely.

## References

* NIST *Digital Library of Mathematical Functions*, §6.15, <https://dlmf.nist.gov/6.15>.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Real Topology

namespace TauCeti

/-! ### Decay of the combinations of `Ci` and `si`

For a phase `φ`, the function `cos φ Ci(x) + sin φ si(x)` is an antiderivative of `cos(x − φ)/x`
that vanishes at infinity. -/

/-- `cos φ Ci(x) + sin φ si(x)`, as a real function of `x > 0`. -/
private def ciPhase (φ x : ℝ) : ℝ :=
  Real.cos φ * (cosIntegral x).re + Real.sin φ * (sinIntegralTail x).re

private theorem hasDerivAt_ciPhase (φ : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (ciPhase φ) (Real.cos (x - φ) / x) x := by
  refine (((hasDerivAt_re_cosIntegral hx).const_mul (Real.cos φ)).add
    ((hasDerivAt_re_sinIntegralTail hx.ne').const_mul (Real.sin φ))).congr_deriv ?_
  rw [Real.cos_sub]
  ring

private theorem tendsto_ciPhase (φ : ℝ) : Tendsto (ciPhase φ) atTop (𝓝 0) := by
  have hc := (Complex.continuous_re.tendsto _).comp tendsto_cosIntegral_ofReal_atTop
  have hs := (Complex.continuous_re.tendsto _).comp tendsto_sinIntegralTail_ofReal_atTop
  have h := (hc.const_mul (Real.cos φ)).add (hs.const_mul (Real.sin φ))
  rw [Complex.zero_re, mul_zero, mul_zero, add_zero] at h
  exact h.congr fun x ↦ by simp only [ciPhase, Function.comp_apply]

private theorem ciPhase_add_pi (φ x : ℝ) : ciPhase (φ + π) x = -ciPhase φ x := by
  simp only [ciPhase, Real.cos_add_pi, Real.sin_add_pi]
  ring

/-- `|cos φ Ci(x) + sin φ si(x)| ≤ 2/x`. -/
private theorem abs_ciPhase_le (φ : ℝ) {x : ℝ} (hx : 0 < x) : |ciPhase φ x| ≤ 2 / x := by
  have hc : |(cosIntegral x).re| ≤ 1 / x := by
    simpa using (Complex.abs_re_le_norm _).trans (norm_cosIntegral_le (z := x) hx)
  have hs : |(sinIntegralTail x).re| ≤ 1 / x := by
    simpa using (Complex.abs_re_le_norm _).trans (norm_sinIntegralTail_le (z := x) hx)
  calc |ciPhase φ x|
      ≤ |Real.cos φ| * |(cosIntegral x).re| + |Real.sin φ| * |(sinIntegralTail x).re| := by
        rw [ciPhase, ← abs_mul, ← abs_mul]
        exact abs_add_le _ _
    _ ≤ 1 * (1 / x) + 1 * (1 / x) := by
        gcongr
        exacts [Real.abs_cos_le_one φ, Real.abs_sin_le_one φ]
    _ = 2 / x := by ring

/-- One integration by parts more: `cos φ Ci(x) + sin φ si(x)` differs from
`sin(x − φ)/x − cos(x − φ)/x²` by at most `1/x²`. -/
private theorem ciPhase_sub_le (φ : ℝ) {x : ℝ} (hx : 0 < x) :
    ciPhase φ x - Real.sin (x - φ) / x + Real.cos (x - φ) / x ^ 2 ≤ 1 / x ^ 2 := by
  let R : ℝ → ℝ := fun x ↦
    ciPhase φ x - Real.sin (x - φ) / x + Real.cos (x - φ) / x ^ 2 - 1 / x ^ 2
  have hderiv (y : ℝ) (hy : 0 < y) : HasDerivAt R (2 * (1 - Real.cos (y - φ)) / y ^ 3) y := by
    have hid := (hasDerivAt_id y).sub_const φ
    refine (((hasDerivAt_ciPhase φ hy).sub (hid.sin.div (hasDerivAt_id y) hy.ne')).add
      (hid.cos.div (hasDerivAt_pow 2 y) (by positivity)) |>.sub
      ((hasDerivAt_const y (1 : ℝ)).div (hasDerivAt_pow 2 y) (by positivity))).congr_deriv ?_
    simp only [id]
    field_simp
    ring
  have hmono : MonotoneOn R (Ioi 0) := monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    (fun y hy ↦ (hderiv y hy).continuousAt.continuousWithinAt)
    (fun y hy ↦ (hderiv y (interior_subset hy)).differentiableAt.differentiableWithinAt)
    fun y hy ↦ by
      have hy : 0 < y := interior_subset hy
      rw [(hderiv y hy).deriv]
      have := Real.cos_le_one (y - φ)
      exact div_nonneg (by linarith) (by positivity)
  have hlim : Tendsto R atTop (𝓝 0) := by
    have hpow : Tendsto (fun x : ℝ ↦ x ^ 2) atTop atTop := tendsto_pow_atTop two_ne_zero
    have h₁ : Tendsto (fun x ↦ Real.sin (x - φ) / x) atTop (𝓝 0) :=
      tendsto_bdd_div_atTop_nhds_zero (.of_forall fun _ ↦ Real.neg_one_le_sin _)
        (.of_forall fun _ ↦ Real.sin_le_one _) tendsto_id
    have h₂ : Tendsto (fun x ↦ Real.cos (x - φ) / x ^ 2) atTop (𝓝 0) :=
      tendsto_bdd_div_atTop_nhds_zero (.of_forall fun _ ↦ Real.neg_one_le_cos _)
        (.of_forall fun _ ↦ Real.cos_le_one _) hpow
    simpa using (((tendsto_ciPhase φ).sub h₁).add h₂).sub (tendsto_const_nhds.div_atTop hpow)
  have h : R x ≤ 0 := ge_of_tendsto hlim <| by
    filter_upwards [eventually_ge_atTop x] with y hy
    exact hmono hx (hx.trans_le hy) hy
  exact sub_nonpos.1 h

/-- `|cos x Ci(x) + sin x si(x)| ≤ 2/x²`. -/
private theorem abs_ciPhase_self_le {x : ℝ} (hx : 0 < x) : |ciPhase x x| ≤ 2 / x ^ 2 := by
  have h₁ := ciPhase_sub_le x hx
  have h₂ := ciPhase_sub_le (x + π) hx
  have hp : (0 : ℝ) < 1 / x ^ 2 := by positivity
  rw [ciPhase_add_pi, show x - (x + π) = -π by ring, Real.sin_neg, Real.cos_neg, Real.sin_pi,
    Real.cos_pi, neg_div, neg_div] at h₂
  rw [sub_self, Real.sin_zero, Real.cos_zero] at h₁
  rw [abs_le, show 2 / x ^ 2 = 2 * (1 / x ^ 2) by ring]
  constructor <;> simp only [neg_zero, zero_div, sub_zero] at h₁ h₂ <;> linarith

/-! ### Fourier coefficients of `ψ` and `ln Γ` -/

private theorem continuousOn_digamma : ContinuousOn Real.digamma (Ioi 0) := fun _ hx ↦
  (Real.differentiableAt_digamma (Real.ne_neg_natCast_of_pos hx)).continuousAt.continuousWithinAt

private theorem integral_cos_phase {n : ℕ} (hn : n ≠ 0) (b φ : ℝ) :
    ∫ v in b..b + 1, Real.cos (2 * π * n * v - φ) = 0 := by
  have hn' : 2 * π * n ≠ 0 := by positivity
  rw [intervalIntegral.integral_comp_mul_sub (fun x ↦ Real.cos x) hn', integral_cos,
    show 2 * π * n * (b + 1) - φ = 2 * π * n * b - φ + n * (2 * π) by ring,
    Real.sin_add_nat_mul_two_pi, sub_self, smul_zero]

/-- `∫_b^{b+1} ψ(v) cos(2πnv − φ) dv → 0` as `b → ∞`. -/
private theorem tendsto_integral_digamma_mul_cos {n : ℕ} (hn : n ≠ 0) (φ : ℝ) :
    Tendsto (fun b ↦ ∫ v in b..b + 1, Real.digamma v * Real.cos (2 * π * n * v - φ)) atTop
      (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (tendsto_const_nhds (x := (1 : ℝ)).div_atTop tendsto_id)
  filter_upwards [eventually_gt_atTop 0] with b hb
  have hb1 : 0 < b + 1 := by positivity
  have hcos : Continuous fun v ↦ Real.cos (2 * π * n * v - φ) := by fun_prop
  have heq : ∫ v in b..b + 1, Real.digamma v * Real.cos (2 * π * n * v - φ) =
      ∫ v in b..b + 1, (Real.digamma v - Real.digamma b) * Real.cos (2 * π * n * v - φ) := by
    have hint : IntervalIntegrable (fun v ↦ Real.digamma v * Real.cos (2 * π * n * v - φ)) volume
        b (b + 1) := ((continuousOn_digamma.mono
      (ordConnected_Ioi.uIcc_subset (mem_Ioi.2 hb) (mem_Ioi.2 hb1))).mul
        hcos.continuousOn).intervalIntegrable
    simp only [sub_mul]
    rw [intervalIntegral.integral_sub hint ((hcos.const_mul _).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, integral_cos_phase hn, mul_zero, sub_zero]
  rw [heq]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1 / b) fun v hv ↦ ?_).trans
    (by simp)
  rw [uIoc_of_le (by linarith)] at hv
  have hv0 : 0 < v := hb.trans hv.1
  have h₁ := Real.monotoneOn_digamma hb hv0 hv.1.le
  have h₂ := Real.monotoneOn_digamma hv0 hb1 hv.2
  rw [Real.digamma_apply_add_one (Real.ne_neg_natCast_of_pos hb)] at h₂
  rw [norm_mul, Real.norm_of_nonneg (sub_nonneg.2 h₁)]
  exact (mul_le_of_le_one_right (sub_nonneg.2 h₁) (Real.abs_cos_le_one _)).trans (by linarith)

/-- `∫_b^{b+1} ψ(v) cos(2πnv − φ) dv = cos φ Ci(2πnb) + sin φ si(2πnb)`. -/
private theorem integral_digamma_mul_cos {n : ℕ} (hn : n ≠ 0) (φ : ℝ) {b : ℝ} (hb : 0 < b) :
    ∫ v in b..b + 1, Real.digamma v * Real.cos (2 * π * n * v - φ) =
      ciPhase φ (2 * π * n * b) := by
  have hc : 0 < 2 * π * n := by positivity
  let g : ℝ → ℝ := fun v ↦ Real.digamma v * Real.cos (2 * π * n * v - φ)
  have hg : ContinuousOn g (Ioi 0) := continuousOn_digamma.mul (by fun_prop)
  have hint {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : IntervalIntegrable g volume x y :=
    (hg.mono (ordConnected_Ioi.uIcc_subset (mem_Ioi.2 hx) (mem_Ioi.2 hy))).intervalIntegrable
  let P : ℝ → ℝ := fun x ↦ ∫ v in (1 : ℝ)..x, g v
  have hP {x : ℝ} (hx : 0 < x) : HasDerivAt P (g x) x :=
    intervalIntegral.integral_hasDerivAt_right (hint one_pos hx)
      (hg.stronglyMeasurableAtFilter isOpen_Ioi x hx) (hg.continuousAt (Ioi_mem_nhds hx))
  let D : ℝ → ℝ := fun x ↦ P (x + 1) - P x - ciPhase φ (2 * π * n * x)
  have hD (x : ℝ) (hx : 0 < x) : HasDerivAt D 0 x := by
    refine (((hP (by positivity : 0 < x + 1)).comp_add_const x 1).sub (hP hx) |>.sub
      ((hasDerivAt_ciPhase φ (mul_pos hc hx)).comp x
        ((hasDerivAt_id x).const_mul (2 * π * n)))).congr_deriv ?_
    simp only [g]
    rw [Real.digamma_apply_add_one (Real.ne_neg_natCast_of_pos hx),
      show 2 * π * n * (x + 1) - φ = 2 * π * n * x - φ + n * (2 * π) by ring,
      Real.cos_add_nat_mul_two_pi]
    field_simp
    ring
  have hPeq {x : ℝ} (hx : 0 < x) : P (x + 1) - P x = ∫ v in x..x + 1, g v :=
    intervalIntegral.integral_interval_sub_left (hint one_pos (by positivity)) (hint one_pos hx)
  have hDlim : Tendsto D atTop (𝓝 0) := by
    have h := (tendsto_integral_digamma_mul_cos hn φ).sub
      ((tendsto_ciPhase φ).comp (tendsto_id.const_mul_atTop hc))
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    simp only [D, hPeq hx, Function.comp_apply, id, g]
  have hconst {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : D x = D y :=
    isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun z hz ↦ (hD z hz).differentiableAt.differentiableWithinAt)
      (fun z hz ↦ (hD z hz).deriv) hx hy
  have hD0 : D b = 0 := tendsto_nhds_unique (tendsto_const_nhds.congr' <| by
    filter_upwards [eventually_gt_atTop 0] with x hx using hconst hb hx) hDlim
  exact hPeq hb ▸ sub_eq_zero.1 hD0

/-- `∫_b^{b+1} ln Γ(v) cos(2πn(v − b)) dv = (sin x Ci(x) − cos x si(x))/(2πn)` at `x = 2πnb`. -/
private theorem integral_log_Gamma_mul_cos {n : ℕ} (hn : n ≠ 0) {b : ℝ} (hb : 0 < b) :
    ∫ v in b..b + 1, Real.log (Real.Gamma v) * Real.cos (2 * π * n * (v - b)) =
      -ciPhase (2 * π * n * b + π / 2) (2 * π * n * b) / (2 * π * n) := by
  have hsub : uIcc b (b + 1) ⊆ Ioi 0 :=
    ordConnected_Ioi.uIcc_subset (mem_Ioi.2 hb) (mem_Ioi.2 (by positivity))
  have hsin (v : ℝ) : HasDerivAt (fun v ↦ Real.sin (2 * π * n * (v - b)) / (2 * π * n))
      (Real.cos (2 * π * n * (v - b))) v := by
    refine ((((hasDerivAt_id v).sub_const b).const_mul (2 * π * n)).sin.div_const _).congr_deriv ?_
    simp only [id]
    field_simp
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul (u := fun v ↦ Real.log (Real.Gamma v))
    (fun v hv ↦ Real.hasDerivAt_log_Gamma (Real.ne_neg_natCast_of_pos (hsub hv)))
    (fun v _ ↦ hsin v) (continuousOn_digamma.mono hsub).intervalIntegrable
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    ← integral_digamma_mul_cos hn _ hb, neg_div, ← intervalIntegral.integral_div]
  have h₁ : Real.sin (2 * π * n * (b + 1 - b)) = 0 := by
    rw [show 2 * π * n * (b + 1 - b) = (2 * n : ℕ) * π by push_cast; ring, Real.sin_nat_mul_pi]
  rw [h₁, sub_self, mul_zero, Real.sin_zero, zero_div, mul_zero, mul_zero, sub_zero, zero_sub]
  congr 1
  refine intervalIntegral.integral_congr fun v _ ↦ ?_
  rw [show 2 * π * n * v - (2 * π * n * b + π / 2) = 2 * π * n * (v - b) - π / 2 by ring,
    Real.cos_sub_pi_div_two]
  ring

/-! ### Expansions of `ψ(b + 1/2)` and `ln Γ(b + 1/2)` -/

private theorem summable_const_div_succ_sq (c : ℝ) :
    Summable fun k : ℕ ↦ c / ((k : ℝ) + 1) ^ 2 := by
  have h := (summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.2 one_lt_two)
  simpa [div_eq_mul_inv] using h.mul_left c

/-- The real form of the expansion of `ψ(b + 1/2)`. -/
private theorem hasSum_ciPhase_digamma {b : ℝ} (hb : 0 < b) :
    HasSum (fun k : ℕ ↦ (-1) ^ (k + 1) *
        ciPhase (2 * π * (k + 1) * b) (2 * π * (k + 1) * b))
      ((Real.digamma (b + 1 / 2) - Real.log b) / 2) := by
  have hsub : uIcc b (b + 1) ⊆ Ioi 0 :=
    ordConnected_Ioi.uIcc_subset (mem_Ioi.2 hb) (mem_Ioi.2 (by positivity))
  have hcoeff (k : ℕ) : ∫ v in b..b + 1, Real.digamma v *
      Real.cos (2 * π * (k + 1) * (v - b) / (b + 1 - b)) =
        ciPhase (2 * π * (k + 1) * b) (2 * π * (k + 1) * b) := by
    have h := integral_digamma_mul_cos k.succ_ne_zero (2 * π * (k + 1) * b) hb
    push_cast at h
    rw [← h]
    refine intervalIntegral.integral_congr fun v _ ↦ ?_
    simp only [add_sub_cancel_left, div_one, mul_sub]
  have hs : Summable fun k : ℕ ↦ ciPhase (2 * π * (k + 1) * b) (2 * π * (k + 1) * b) := by
    refine (summable_const_div_succ_sq (2 / (2 * π * b) ^ 2)).of_norm_bounded fun k ↦ ?_
    refine (abs_ciPhase_self_le (by positivity)).trans_eq ?_
    field_simp
  have hcont : ContinuousOn Real.digamma (Icc b (b + 1)) :=
    continuousOn_digamma.mono fun v hv ↦ hb.trans_le hv.1
  have h := hasSum_neg_one_pow_mul_integral_mul_cos (lt_add_one b) hcont (by simpa only [hcoeff])
  have hmean : ∫ v in b..b + 1, Real.digamma v = Real.log b := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun v hv ↦ Real.hasDerivAt_log_Gamma (Real.ne_neg_natCast_of_pos (hsub hv)))
      (continuousOn_digamma.mono hsub).intervalIntegrable]
    simp only [Function.comp_apply]
    rw [Real.Gamma_add_one hb.ne', Real.log_mul hb.ne' (Real.Gamma_pos_of_pos hb).ne',
      add_sub_cancel_right]
  simp only [hcoeff] at h
  rwa [hmean, add_sub_cancel_left, one_mul, show (b + (b + 1)) / 2 = b + 1 / 2 by ring] at h

/-- The real form of the expansion of `ln Γ(b + 1/2)`. -/
private theorem hasSum_ciPhase_log_Gamma {b : ℝ} (hb : 0 < b) :
    HasSum (fun k : ℕ ↦ (-1) ^ (k + 1) *
        (-ciPhase (2 * π * (k + 1) * b + π / 2) (2 * π * (k + 1) * b) / (k + 1)))
      (π * (Real.log (Real.Gamma (b + 1 / 2)) - (b * Real.log b - b + Real.log (2 * π) / 2))) := by
  have hcoeff (k : ℕ) : ∫ v in b..b + 1, Real.log (Real.Gamma v) *
      Real.cos (2 * π * (k + 1) * (v - b) / (b + 1 - b)) =
        -ciPhase (2 * π * (k + 1) * b + π / 2) (2 * π * (k + 1) * b) / (2 * π * (k + 1)) := by
    have h := integral_log_Gamma_mul_cos k.succ_ne_zero hb
    push_cast at h
    simp only [← h, add_sub_cancel_left, div_one]
  have hs : Summable fun k : ℕ ↦
      -ciPhase (2 * π * (k + 1) * b + π / 2) (2 * π * (k + 1) * b) / (2 * π * (k + 1)) := by
    refine (summable_const_div_succ_sq (2 / ((2 * π) ^ 2 * b))).of_norm_bounded fun k ↦ ?_
    have hk : (0 : ℝ) < 2 * π * (k + 1) := by positivity
    rw [norm_div, norm_neg, Real.norm_of_nonneg hk.le, div_le_iff₀ hk]
    refine (abs_ciPhase_le _ (by positivity)).trans_eq ?_
    field_simp
  have hcont : ContinuousOn (fun v ↦ Real.log (Real.Gamma v)) (Icc b (b + 1)) := fun v hv ↦
    (Real.differentiableAt_log_Gamma (Real.ne_neg_natCast_of_pos
      (hb.trans_le hv.1))).continuousAt.continuousWithinAt
  have h := (hasSum_neg_one_pow_mul_integral_mul_cos (lt_add_one b) hcont
    (by simpa only [hcoeff])).mul_left (2 * π)
  simp only [hcoeff, Real.integral_log_Gamma_add_one hb.le] at h
  convert h using 1
  · ext k
    field_simp
  · rw [add_sub_cancel_left, show (b + (b + 1)) / 2 = b + 1 / 2 by ring]
    ring

private theorem ofReal_ciPhase (φ : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    (ciPhase φ x : ℂ) = Complex.cos φ * cosIntegral x + Complex.sin φ * sinIntegralTail x := by
  have hs : ((sinIntegralTail x).re : ℂ) = sinIntegralTail x := by
    rw [sinIntegralTail_ofReal, Complex.ofReal_re]
  rw [ciPhase, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_cos,
    Complex.ofReal_sin, ofReal_re_cosIntegral hx, hs]

/-- **The expansion of `ψ(b + 1/2)` in values of `Ci` and `si`.** For `b > 0`, with
`xₙ = 2πnb`, `∑_{n ≥ 1} (−1)ⁿ (cos xₙ Ci(xₙ) + sin xₙ si(xₙ)) = (ψ(b + 1/2) − ln b)/2`. -/
theorem hasSum_cosIntegral_add_sinIntegralTail_digamma {b : ℝ} (hb : 0 < b) :
    HasSum (fun k : ℕ ↦ (-1 : ℂ) ^ (k + 1) *
        (Complex.cos (2 * π * (k + 1) * b) * cosIntegral (2 * π * (k + 1) * b) +
          Complex.sin (2 * π * (k + 1) * b) * sinIntegralTail (2 * π * (k + 1) * b)))
      ((Real.digamma (b + 1 / 2) - Real.log b) / 2) := by
  have h := Complex.hasSum_ofReal.2 (hasSum_ciPhase_digamma hb)
  convert h using 1
  · ext k
    rw [Complex.ofReal_mul, ofReal_ciPhase _ (by positivity)]
    push_cast
    rfl
  · push_cast
    rfl

/-- **The expansion of `ln Γ(b + 1/2)` in values of `Ci` and `si`.** For `b > 0`, with
`xₙ = 2πnb`, `∑_{n ≥ 1} (−1)ⁿ (sin xₙ Ci(xₙ) − cos xₙ si(xₙ))/n` is `π` times the difference between
`ln Γ(b + 1/2)` and `b ln b − b + (1/2) ln(2π)`. -/
theorem hasSum_cosIntegral_sub_sinIntegralTail_log_Gamma {b : ℝ} (hb : 0 < b) :
    HasSum (fun k : ℕ ↦ (-1 : ℂ) ^ (k + 1) *
        ((Complex.sin (2 * π * (k + 1) * b) * cosIntegral (2 * π * (k + 1) * b) -
          Complex.cos (2 * π * (k + 1) * b) * sinIntegralTail (2 * π * (k + 1) * b)) / (k + 1)))
      (π * (Real.log (Real.Gamma (b + 1 / 2)) -
        (b * Real.log b - b + Real.log (2 * π) / 2))) := by
  have h := Complex.hasSum_ofReal.2 (hasSum_ciPhase_log_Gamma hb)
  convert h using 1
  · ext k
    rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_neg,
      ofReal_ciPhase _ (by positivity)]
    push_cast
    rw [Complex.cos_add_pi_div_two, Complex.sin_add_pi_div_two]
    ring
  · push_cast
    rfl

/-! ### The sums of DLMF §6.15 -/

private theorem complex_cos_nat_mul_pi (n : ℕ) : Complex.cos (n * π) = (-1) ^ n := by
  exact_mod_cast congrArg Complex.ofReal (Real.cos_nat_mul_pi n)

private theorem complex_sin_nat_mul_two_pi (n : ℕ) : Complex.sin (n * (2 * π)) = 0 := by
  simpa [mul_assoc, mul_left_comm] using Complex.sin_nat_mul_pi (2 * n)

/-- **DLMF 6.15.1**: `∑_{n ≥ 1} Ci(πn) = (ln 2 − γ)/2`. -/
theorem hasSum_cosIntegral_pi_mul :
    HasSum (fun k : ℕ ↦ cosIntegral (π * (k + 1)))
      ((Real.log 2 - Real.eulerMascheroniConstant) / 2) := by
  convert hasSum_cosIntegral_add_sinIntegralTail_digamma one_half_pos using 1
  · ext k
    rw [show (2 * π * (k + 1) * ((1 / 2 : ℝ) : ℂ) : ℂ) = (k + 1 : ℕ) * π by push_cast; ring,
      complex_cos_nat_mul_pi, Complex.sin_nat_mul_pi, zero_mul, add_zero, ← mul_assoc, ← mul_pow]
    push_cast
    norm_num
    ring_nf
  · rw [add_halves, Real.digamma_one, one_div, Real.log_inv]
    push_cast
    ring

/-- **DLMF 6.15.2**: `∑_{n ≥ 1} si(πn)/n = (π/2)(ln π − 1)`. -/
theorem hasSum_sinIntegralTail_pi_mul_div :
    HasSum (fun k : ℕ ↦ sinIntegralTail (π * (k + 1)) / (k + 1)) (π / 2 * (Real.log π - 1)) := by
  convert (hasSum_cosIntegral_sub_sinIntegralTail_log_Gamma one_half_pos).neg using 1
  · ext k
    have h1 : (-1 : ℂ) ^ (k + 1) * (-1) ^ (k + 1) = 1 := by rw [← mul_pow]; norm_num
    rw [show (2 * π * (k + 1) * ((1 / 2 : ℝ) : ℂ) : ℂ) = (k + 1 : ℕ) * π by push_cast; ring,
      complex_cos_nat_mul_pi, Complex.sin_nat_mul_pi]
    rw [show (π * (k + 1) : ℂ) = (k + 1 : ℕ) * π by push_cast; ring]
    linear_combination (-sinIntegralTail ((k + 1 : ℕ) * π) / (k + 1)) * h1
  · rw [add_halves, Real.Gamma_one, Real.log_one, one_div, Real.log_inv,
      Real.log_mul two_ne_zero Real.pi_ne_zero]
    push_cast
    ring

/-- **DLMF 6.15.3**: `∑_{n ≥ 1} (−1)ⁿ Ci(2πn) = 1 − ln 2 − γ/2`. -/
theorem hasSum_neg_one_pow_mul_cosIntegral_two_pi_mul :
    HasSum (fun k : ℕ ↦ (-1 : ℂ) ^ (k + 1) * cosIntegral (2 * π * (k + 1)))
      (1 - Real.log 2 - Real.eulerMascheroniConstant / 2) := by
  convert hasSum_cosIntegral_add_sinIntegralTail_digamma one_pos using 1
  · ext k
    rw [Complex.ofReal_one, mul_one,
      show (2 * π * (k + 1) : ℂ) = (k + 1 : ℕ) * (2 * π) by push_cast; ring,
      Complex.cos_nat_mul_two_pi, complex_sin_nat_mul_two_pi, one_mul, zero_mul, add_zero]
  · rw [show (1 + 1 / 2 : ℝ) = 3 / 2 by norm_num, Real.digamma_three_halves, Real.log_one]
    push_cast
    ring

/-- **DLMF 6.15.4**: `∑_{n ≥ 1} (−1)ⁿ si(2πn)/n = π((3/2) ln 2 − 1)`. -/
theorem hasSum_neg_one_pow_mul_sinIntegralTail_two_pi_mul_div :
    HasSum (fun k : ℕ ↦ (-1 : ℂ) ^ (k + 1) * (sinIntegralTail (2 * π * (k + 1)) / (k + 1)))
      (π * (3 / 2 * Real.log 2 - 1)) := by
  convert (hasSum_cosIntegral_sub_sinIntegralTail_log_Gamma one_pos).neg using 1
  · ext k
    rw [Complex.ofReal_one, mul_one,
      show (2 * π * (k + 1) : ℂ) = (k + 1 : ℕ) * (2 * π) by push_cast; ring,
      Complex.cos_nat_mul_two_pi, complex_sin_nat_mul_two_pi]
    ring
  · rw [show (1 + 1 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one one_half_pos.ne',
      Real.Gamma_one_half_eq, Real.log_mul one_half_pos.ne' (by positivity),
      Real.log_sqrt Real.pi_nonneg, one_div, Real.log_inv, Real.log_one,
      Real.log_mul two_ne_zero Real.pi_ne_zero]
    push_cast
    ring

end TauCeti
