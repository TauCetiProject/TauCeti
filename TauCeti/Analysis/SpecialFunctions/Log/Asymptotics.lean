/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Asymptotics of the scale `x / log x`

The Chebyshev scale `x / log x` (and more generally `x / log x ^ n`) diverges, and it can be
inverted asymptotically: if `u → ∞` and `u / log u ∼ v`, then taking logarithms gives
`log u - log log u ∼ log v`, and `log log u = o(log u)`, so `log u ∼ log v`; multiplying,
`u = (u / log u) · log u ∼ v log v`.

The file also records how a scale separation `log Y * (log m + log Y) ≤ log U` controls
`log m` and `log Y` by `log U` once `Y` is large.

## Main declarations

* `TauCeti.Real.eventually_const_mul_log_pow_le` — a fixed multiple of a power of a scaled
  logarithm is eventually at most `x`.
* `TauCeti.Real.tendsto_div_log_pow_atTop` — `x / log x ^ n → +∞` as `x → +∞` for every `n : ℕ`.
* `TauCeti.Real.isLittleO_const_div_log_pow`, `TauCeti.Real.isLittleO_const_div_log` — a constant
  is `o(x / log x ^ n)` and `o(x / log x)` as `x → ∞`.
* `TauCeti.Real.tendsto_div_log_atTop` — `x / log x → ∞` as `x → ∞`.
* `TauCeti.Real.div_log_log_le_div_log_log` — monotonicity of `v / log (log v)` on
  `[exp (exp 1), ∞)`.
* `TauCeti.Real.tendsto_div_log_log_atTop` — `v / log (log v) → ∞` as `v → ∞`.
* `TauCeti.Real.tendsto_log_log_div_log_of_tendsto_div_pow` — if `f k / r ^ k → c` with `r > 1`
  and `c > 0`, then `log (log (f k)) / log k → 1`.
* `TauCeti.Real.eventually_log_bounds_of_log_mul_log_add_log_le_log` — the scale separation
  `log Y * (log m + log Y) ≤ log U` eventually bounds `log m` by `δ * log U` and
  `max 1 D * log Y` by `log U`.
* `Asymptotics.IsEquivalent.log_of_div_log`, `Asymptotics.IsEquivalent.of_div_log` — inversion of
  the scale `x / log x`: if `u → ∞` and `u / log u ∼ v`, then `log u ∼ log v` and
  `u ∼ v log v`.
-/

public section

open Asymptotics Filter Topology

namespace TauCeti.Real

/-- For any real constants `C` and `c` and any natural exponent `n`,
`C * (c * log x) ^ n` is eventually at most `x` as `x → +∞`. -/
theorem eventually_const_mul_log_pow_le (C c : ℝ) (n : ℕ) :
    ∀ᶠ x : ℝ in atTop, C * (c * Real.log x) ^ n ≤ x := by
  have h := (Real.isLittleO_pow_log_id_atTop (n := n)).const_mul_left (C * c ^ n)
  filter_upwards [h.eventuallyLE, eventually_ge_atTop (0 : ℝ)] with x hx hx₀
  calc
    C * (c * Real.log x) ^ n = (C * c ^ n) * Real.log x ^ n := by rw [mul_pow, mul_assoc]
    _ ≤ ‖(C * c ^ n) * Real.log x ^ n‖ := le_abs_self _
    _ ≤ x := hx.trans_eq (Real.norm_of_nonneg hx₀)

/-- For every `n : ℕ`, `x / log x ^ n → +∞` as `x → +∞`. -/
theorem tendsto_div_log_pow_atTop (n : ℕ) :
    Tendsto (fun x : ℝ ↦ x / Real.log x ^ n) atTop atTop := by
  have hlog : Tendsto (fun x : ℝ ↦ Real.log x ^ n / x) atTop (𝓝 0) :=
    Real.isLittleO_pow_log_id_atTop.tendsto_div_nhds_zero
  have hpos : Tendsto (fun x : ℝ ↦ Real.log x ^ n / x) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlog <| by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      exact div_pos (pow_pos (Real.log_pos hx) n) (zero_lt_one.trans hx)
  exact hpos.inv_tendsto_nhdsGT_zero.congr fun x ↦ inv_div _ _

/-- **The Chebyshev scale `x / log x` diverges.**  Equivalently, a constant is `o (x / log x)`. -/
theorem tendsto_div_log_atTop : Tendsto (fun x : ℝ ↦ x / Real.log x) atTop atTop := by
  simpa only [pow_one] using tendsto_div_log_pow_atTop 1

/-- For `exp (exp 1) ≤ u ≤ v`, the growth ratio `u / log (log u)` is monotone. -/
theorem div_log_log_le_div_log_log {u v : ℝ} (hu : Real.exp (Real.exp 1) ≤ u)
    (huv : u ≤ v) :
    u / Real.log (Real.log u) ≤ v / Real.log (Real.log v) := by
  have hu0 : 0 < u := (Real.exp_pos _).trans_le hu
  have hv0 : 0 < v := hu0.trans_le huv
  have hlogu : Real.exp 1 ≤ Real.log u := by
    simpa using Real.log_le_log (Real.exp_pos _) hu
  have hlog2u : 1 ≤ Real.log (Real.log u) := by
    simpa using Real.log_le_log (Real.exp_pos 1) hlogu
  have hlogv : Real.log u ≤ Real.log v := Real.log_le_log hu0 huv
  have hlog2v : 1 ≤ Real.log (Real.log v) :=
    hlog2u.trans (Real.log_le_log ((Real.exp_pos 1).trans_le hlogu) hlogv)
  have hr : 1 ≤ v / u := (one_le_div hu0).2 huv
  -- First, `log v ≤ log u * (v / u)` since `log (v / u) ≤ v / u - 1` and `1 ≤ log u`.
  have h1 : Real.log (v / u) ≤ v / u - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hv0 hu0)
  have hlog1 : 1 ≤ Real.log u := (Real.one_le_exp zero_le_one).trans hlogu
  have h2 : Real.log v ≤ Real.log u * (v / u) := by
    have heq : Real.log v = Real.log u + Real.log (v / u) := by
      rw [Real.log_div hv0.ne' hu0.ne']; ring
    nlinarith [mul_le_mul_of_nonneg_left hlog1 (sub_nonneg.2 hr)]
  -- Repeating once more gives `log (log v) ≤ log (log u) * (v / u)`.
  have h3 : Real.log (Real.log v) ≤
      Real.log (Real.log u) + Real.log (v / u) := by
    have hle := Real.log_le_log (by linarith) h2
    rwa [Real.log_mul (by linarith) (div_pos hv0 hu0).ne'] at hle
  have h4 : Real.log (Real.log v) ≤
      Real.log (Real.log u) * (v / u) := by
    nlinarith [mul_le_mul_of_nonneg_left hlog2u (sub_nonneg.2 hr)]
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  calc u * Real.log (Real.log v) ≤
        u * (Real.log (Real.log u) * (v / u)) :=
      mul_le_mul_of_nonneg_left h4 hu0.le
    _ = v * Real.log (Real.log u) := by field_simp

/-- As `v → ∞`, `v / log (log v) → ∞`. -/
theorem tendsto_div_log_log_atTop :
    Tendsto (fun v : ℝ ↦ v / Real.log (Real.log v)) atTop atTop := by
  have h1 : Tendsto (fun v : ℝ ↦ Real.log (Real.log v) / v) atTop (𝓝 0) := by
    have hlog : Tendsto (fun v : ℝ ↦ Real.log v / v) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlog ?_ ?_
    · filter_upwards [eventually_ge_atTop (Real.exp (Real.exp 1))] with v hv
      have hv0 : 0 < v := (Real.exp_pos _).trans_le hv
      have hlogv : Real.exp 1 ≤ Real.log v := by
        simpa using Real.log_le_log (Real.exp_pos _) hv
      have hlog1 : 1 ≤ Real.log v := (Real.one_le_exp zero_le_one).trans hlogv
      exact div_nonneg (Real.log_nonneg hlog1) hv0.le
    · filter_upwards [eventually_ge_atTop (Real.exp (Real.exp 1))] with v hv
      have hv0 : 0 < v := (Real.exp_pos _).trans_le hv
      have hlogv : Real.exp 1 ≤ Real.log v := by
        simpa using Real.log_le_log (Real.exp_pos _) hv
      have hlog0 : 0 < Real.log v := (Real.exp_pos 1).trans_le hlogv
      have hle : Real.log (Real.log v) ≤ Real.log v :=
        (Real.log_le_sub_one_of_pos hlog0).trans (by linarith)
      exact div_le_div_of_nonneg_right hle hv0.le
  have hpos : ∀ᶠ v : ℝ in atTop, 0 < Real.log (Real.log v) / v := by
    filter_upwards [eventually_gt_atTop (Real.exp (Real.exp 1))] with v hv
    have hv0 : 0 < v := (Real.exp_pos _).trans hv
    have hlogv : Real.exp 1 < Real.log v := by
      simpa using Real.log_lt_log (Real.exp_pos _) hv
    have hlog2v : 1 < Real.log (Real.log v) := by
      simpa using Real.log_lt_log (Real.exp_pos 1) hlogv
    positivity
  have hinv := Tendsto.inv_tendsto_nhdsGT_zero
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h1 hpos)
  refine hinv.congr' ?_
  filter_upwards with v
  simp [inv_div]

/-- If `f k / r ^ k → c` with `r > 1` and `c > 0`, then `log (log (f k)) / log k → 1`. -/
theorem tendsto_log_log_div_log_of_tendsto_div_pow {f : ℕ → ℝ} {r c : ℝ}
    (hr : 1 < r) (hc : 0 < c) (hf : Tendsto (fun k ↦ f k / r ^ k) atTop (𝓝 c)) :
    Tendsto (fun k ↦ Real.log (Real.log (f k)) / Real.log (k : ℝ))
      atTop (𝓝 1) := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hlogr : 0 < Real.log r := Real.log_pos hr
  have hlogf_div : Tendsto (fun k ↦ Real.log (f k) / (k * Real.log r)) atTop (𝓝 1) := by
    have hlogc : Tendsto (fun k ↦ Real.log (f k / r ^ k)) atTop (𝓝 (Real.log c)) :=
      (Real.continuousAt_log hc.ne').tendsto.comp hf
    have hdiv0 : Tendsto (fun k : ℕ ↦ Real.log (f k / r ^ k) / (k * Real.log r))
        atTop (𝓝 0) :=
      hlogc.div_atTop ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hlogr)
    have h1 : Tendsto (fun k : ℕ ↦ Real.log (f k / r ^ k) / (k * Real.log r) + 1)
        atTop (𝓝 (0 + 1)) :=
      hdiv0.add tendsto_const_nhds
    rw [zero_add] at h1
    refine h1.congr' ?_
    filter_upwards [hf.eventually (Ioi_mem_nhds (half_lt_self hc)),
      eventually_ge_atTop 1] with k hfk hk1
    have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
    have hfk_pos : 0 < f k := (div_pos_iff_of_pos_right (pow_pos hr0 k)).1
      (lt_trans (by positivity) hfk)
    rw [Real.log_div hfk_pos.ne' (pow_pos hr0 k).ne', Real.log_pow]
    field_simp [hk0.ne', hlogr.ne']
    ring
  have hlog_k_top : Tendsto (fun k : ℕ ↦ Real.log (k : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog_err : Tendsto (fun k ↦
      Real.log (Real.log (f k) / (k * Real.log r)) / Real.log (k : ℝ))
      atTop (𝓝 0) := by
    have hlog1 : Tendsto (fun k ↦
        Real.log (Real.log (f k) / (k * Real.log r))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.log_one] using
        (Real.continuousAt_log one_ne_zero).tendsto.comp hlogf_div
    exact hlog1.div_atTop hlog_k_top
  have hlogr_err : Tendsto (fun k : ℕ ↦ Real.log (Real.log r) / Real.log (k : ℝ))
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog_k_top
  have hsum : Tendsto (fun k ↦
      Real.log (Real.log (f k) / (k * Real.log r)) / Real.log (k : ℝ) +
        1 + Real.log (Real.log r) / Real.log (k : ℝ))
      atTop (𝓝 (0 + 1 + 0)) :=
    (hlog_err.add tendsto_const_nhds).add hlogr_err
  simp only [zero_add, add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [hlogf_div.eventually (Ioi_mem_nhds zero_lt_one),
    eventually_ge_atTop 2] with k hratio hk2
  have hk_gt1 : (1 : ℝ) < k := by exact_mod_cast hk2
  have hk0 : (0 : ℝ) < k := zero_lt_one.trans hk_gt1
  have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos hk_gt1
  have hlogf_pos : 0 < Real.log (f k) := (div_pos_iff_of_pos_right (by positivity)).1 hratio
  rw [Real.log_div hlogf_pos.ne' (by positivity), Real.log_mul hk0.ne' hlogr.ne']
  field_simp [hlogk_pos.ne']
  ring

/-- A constant is `o(x / log x ^ n)` as `x → ∞` for every `n : ℕ`. -/
theorem isLittleO_const_div_log_pow (c : ℝ) (n : ℕ) :
    (fun _ : ℝ ↦ c) =o[atTop] fun x : ℝ ↦ x / Real.log x ^ n :=
  isLittleO_const_left.mpr <| Or.inr <|
    (tendsto_abs_atTop_atTop.comp (tendsto_div_log_pow_atTop n)).congr fun _ ↦
      (Real.norm_eq_abs _).symm

/-- A constant is `o(x / log x)` as `x → ∞`, because that scale diverges. -/
theorem isLittleO_const_div_log (c : ℝ) :
    (fun _ : ℝ ↦ c) =o[atTop] fun x : ℝ ↦ x / Real.log x := by
  simpa only [pow_one] using isLittleO_const_div_log_pow c 1

/-- Under the scale separation `log Y * (log m + log Y) ≤ log U`, eventually in `Y` and uniformly
in `m` and `U`, the base `m` is at most any fixed positive power `U ^ δ` on the logarithmic scale,
and `U` is at least any fixed power `Y ^ D` with `1 ≤ D` on the logarithmic scale. -/
theorem eventually_log_bounds_of_log_mul_log_add_log_le_log {δ : ℝ} (hδ : 0 < δ) (D : ℝ) :
    ∀ᶠ Y : ℝ in atTop, ∀ (m : ℕ) (U : ℝ),
      Real.log Y * (Real.log m + Real.log Y) ≤ Real.log U →
      Real.log m ≤ δ * Real.log U ∧ max 1 D * Real.log Y ≤ Real.log U := by
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (max δ⁻¹ (max 1 D))] with Y hY m U hU
  have hm₀ : 0 ≤ Real.log (m : ℝ) := Real.log_natCast_nonneg _
  have hDY : max 1 D ≤ Real.log Y := (le_max_right ..).trans hY
  have hY₀ : 0 ≤ Real.log Y := zero_le_one.trans ((le_max_left ..).trans hDY)
  have hδY : δ⁻¹ ≤ Real.log Y := (le_max_left ..).trans hY
  constructor
  · have hsmall : δ⁻¹ * Real.log m ≤ Real.log U := calc
      _ ≤ Real.log Y * Real.log m := by gcongr
      _ ≤ Real.log Y * (Real.log m + Real.log Y) := by gcongr; linarith
      _ ≤ Real.log U := hU
    exact (inv_mul_le_iff₀ hδ).mp hsmall
  · calc
      _ ≤ Real.log Y * Real.log Y := by gcongr
      _ ≤ Real.log Y * (Real.log m + Real.log Y) := by gcongr; linarith
      _ ≤ Real.log U := hU

end TauCeti.Real

namespace Asymptotics.IsEquivalent

variable {α : Type*} {l : Filter α} {u v : α → ℝ}

/-- If `u → ∞` and `u / log u ∼ v`, then `log u ∼ log v`. -/
theorem log_of_div_log (hu : Tendsto u l atTop)
    (h : (fun x ↦ u x / Real.log (u x)) ~[l] v) :
    (fun x ↦ Real.log (u x)) ~[l] fun x ↦ Real.log (v x) := by
  have hlogu := Real.tendsto_log_atTop.comp hu
  have hv := h.tendsto_atTop (TauCeti.Real.tendsto_div_log_atTop.comp hu)
  refine IsEquivalent.trans ?_ (h.log hv)
  have hsub : (fun x ↦ Real.log (u x) - Real.log (Real.log (u x))) ~[l]
      fun x ↦ Real.log (u x) :=
    IsEquivalent.refl.sub_isLittleO (Real.isLittleO_log_id_atTop.comp_tendsto hlogu)
  refine (hsub.congr_left ?_).symm
  filter_upwards [hu.eventually_gt_atTop 1] with x hx
  rw [Real.log_div (by linarith) (Real.log_pos hx).ne']

/-- **Asymptotic inversion of `x / log x`.** If `u → ∞` and `u / log u ∼ v`, then
`u ∼ v log v`. -/
theorem of_div_log (hu : Tendsto u l atTop) (h : (fun x ↦ u x / Real.log (u x)) ~[l] v) :
    u ~[l] fun x ↦ v x * Real.log (v x) := by
  refine (h.mul (h.log_of_div_log hu)).congr_left ?_
  filter_upwards [hu.eventually_gt_atTop 1] with x hx
  exact div_mul_cancel₀ _ (Real.log_pos hx).ne'

end Asymptotics.IsEquivalent
