/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.SpecialFunctions.Log.Asymptotics
import TauCeti.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.SpecialFunctions.Log.Bounds

/-!
# The iterated logarithm and the scale `√(k * log (log k))`

This file records elementary facts about the iterated logarithm `log ∘ log` and the scale
`√(k * log (log k))` of the law of the iterated logarithm:

* `TauCeti.log_log_add_one_sub_log_log_le`: for `x > 1`, the increment of `log ∘ log` over
  `[x, x + 1]` is at most `1 / (x * log x)`, the discrete form of
  `d/dx log (log x) = 1 / (x log x)`;
* `TauCeti.strictMonoOn_mul_log_log`: `x ↦ x * log (log x)` is strictly increasing on `(1, ∞)`;
* `TauCeti.iteratedLogScale`: the normalising function `v ↦ √(2 * v * log (log v))` of the law of
  the iterated logarithm, with the points where it vanishes (`TauCeti.iteratedLogScale_eq_zero_iff`)
  and is positive (`TauCeti.iteratedLogScale_pos_iff`), its monotonicity on `[exp (-1), ∞)` and
  strict monotonicity on `[exp 1, ∞)`, and its limit `TauCeti.tendsto_iteratedLogScale_atTop`;
* `TauCeti.monotone_sqrt_mul_log_log`: the scale `k ↦ √(k * log (log k))` is monotone on `ℕ`;
* `TauCeti.iteratedLogScale_le_mul_of_le`: `1 ≤ x ≤ p ^ 2 * y` with `0 ≤ p ≤ 1` gives
  `iteratedLogScale x ≤ p * iteratedLogScale y`;
* `TauCeti.tendsto_sqrt_mul_log_log`: the scale `k ↦ √(k * log (log k))` tends to infinity;
* `TauCeti.tendsto_sqrt_two_mul_log_log_div_sqrt_two_mul_log_log_of_tendsto_div`: if `f / g` tends
  to a constant `c > 0` and `g → ∞`, then the ratio of the scales `√(2 * f * log (log f))` and
  `√(2 * g * log (log g))` tends to `√c`;
* `TauCeti.tendsto_sqrt_two_mul_log_log_div_add_one`: consecutive terms of
  `√(2 * n * log (log n))` have ratio tending to `1`;
* `TauCeti.tendsto_sqrt_two_mul_log_log_div_rpow`: `√(2 * n * log (log n))` is negligible against
  `n ^ r` for `r > 1 / 2`;
* `TauCeti.tendsto_div_rpow_of_isBoundedUnder_div_sqrt_two_mul_log_log`: hence so is every sequence
  that is bounded on the scale `√(2 * n * log (log n))`;
* `TauCeti.limsup_div_sqrt_eq_top_of_limsup_div_sqrt_two_mul_log_log_pos` and
  `TauCeti.liminf_div_sqrt_eq_bot_of_liminf_div_sqrt_two_mul_log_log_neg`: a sequence with positive
  upper limit on the scale `√(2 * n * log (log n))` has upper limit `⊤` on the scale `√n`, and one
  with negative lower limit on the first scale has lower limit `⊥` on the second;
* `TauCeti.monotoneOn_div_log_log` and `TauCeti.tendsto_div_log_log_atTop`: the function
  `x ↦ x / log (log x)`, whose square root is the scale of the bounds on the summands in the law
  of the iterated logarithm, is monotone on `[exp (exp 1), ∞)` and tends to infinity;
* `TauCeti.eventually_forall_lt_div_log_log_le`: eventually, `k / log (log k) ≤ n / log (log n)`
  for every `k < n`;
* `TauCeti.eventually_forall_le_mul_sqrt_div_log_log`: if `b n → ∞` and
  `m n = o(√(b n / log (log (b n))))`, then for every `ε > 0` and every large `t`, each `m n`
  with `b n ≤ t` is at most `ε * √(t / log (log t))`. This is the form in which Kolmogorov's
  condition on the bounds of the summands enters the law of the iterated logarithm;
* `TauCeti.tendsto_div_sqrt_of_tendsto_div_sqrt_div_log_log`: if `b n → ∞` and
  `m n = o(√(b n / log (log (b n))))`, then `m n = o(√(b n))`;
* `TauCeti.eventually_inv_sqrt_mul_log_log_le`: eventually, `(√((k + 1) * log (log (k + 1))))⁻¹`
  is at most four times the increment of the level `√(k / log (log k))` from `k` to `k + 1`.
  These are the truncation levels of the Hartman–Wintner law.
-/

public section

open Filter Real
open scoped Topology

namespace TauCeti

/-- The increment of `log ∘ log` over `[x, x + 1]` is at most `1 / (x * log x)`. -/
theorem log_log_add_one_sub_log_log_le {x : ℝ} (hx : 1 < x) :
    log (log (x + 1)) - log (log x) ≤ 1 / (x * log x) := by
  have hx0 : 0 < x := by linarith
  have hl : 0 < log x := log_pos hx
  have hl1 : 0 < log (x + 1) := log_pos (by linarith)
  have h1 : log (x + 1) - log x ≤ 1 / x := by
    linarith [log_sub_one_div_le_log (a := x + 1) (m := x) (by linarith) hx0.le le_rfl]
  rw [← log_div hl1.ne' hl.ne']
  refine (log_le_sub_one_of_pos (div_pos hl1 hl)).trans ?_
  rw [div_sub_one hl.ne', ← div_div]
  exact div_le_div_of_nonneg_right h1 hl.le

/-- The function `x ↦ x * log (log x)` is strictly increasing on `(1, ∞)`, where its derivative
`log (log x) + 1 / log x` is positive. -/
theorem strictMonoOn_mul_log_log : StrictMonoOn (fun x : ℝ ↦ x * log (log x)) (Set.Ioi 1) := by
  have hderiv {x : ℝ} (hx : 1 < x) :
      HasDerivAt (fun y : ℝ ↦ y * log (log y)) (log (log x) + 1 / log x) x := by
    have hx0 : x ≠ 0 := by positivity
    have hl : 0 < log x := log_pos hx
    convert (hasDerivAt_id' x).fun_mul ((hasDerivAt_log hx0).log hl.ne') using 1
    field_simp
  refine strictMonoOn_of_deriv_pos (convex_Ioi 1)
    (fun x hx ↦ (hderiv hx).continuousAt.continuousWithinAt) fun x hx ↦ ?_
  rw [interior_Ioi] at hx
  have hl : 0 < log x := log_pos hx
  rw [(hderiv hx).deriv]
  have h := one_sub_inv_le_log_of_pos hl
  rw [one_div]
  linarith

/-! ### The normalising function of the law of the iterated logarithm -/

/-- The normalising function `iteratedLogScale v = √(2 * v * log (log v))` of the law of the
iterated logarithm, with Mathlib's conventions `log 0 = 0`, `log v = log |v|` and `√v = 0` for
`v ≤ 0`. On `v ≥ 0` it is positive for `v > exp 1`, it vanishes at `0` and on
`[exp (-1), exp 1]`, and on `(0, exp (-1))` it takes positive junk values, since there
`log (log v) = log |log v| > 0`. It tends to infinity, so along a sequence `v n → ∞` these junk
values occur at finitely many indices only. -/
noncomputable def iteratedLogScale (v : ℝ) : ℝ :=
  √(2 * v * log (log v))

theorem iteratedLogScale_def (v : ℝ) : iteratedLogScale v = √(2 * v * log (log v)) := (rfl)

@[simp]
theorem iteratedLogScale_nonneg (v : ℝ) : 0 ≤ iteratedLogScale v :=
  sqrt_nonneg _

@[simp]
theorem iteratedLogScale_zero : iteratedLogScale 0 = 0 := by
  simp [iteratedLogScale_def]

/-- Where `v * log (log v) ≥ 0`, the square of the normalising function is
`2 * v * log (log v)`. -/
theorem iteratedLogScale_sq {v : ℝ} (hv : 0 ≤ v * log (log v)) :
    iteratedLogScale v ^ 2 = 2 * v * log (log v) := by
  rw [iteratedLogScale_def, sq_sqrt (by rw [mul_assoc]; exact mul_nonneg zero_le_two hv)]

/-- On `v ≥ 0`, the normalising function vanishes exactly at `0` and on `[exp (-1), exp 1]`. -/
theorem iteratedLogScale_eq_zero_iff {v : ℝ} (hv : 0 ≤ v) :
    iteratedLogScale v = 0 ↔ v = 0 ∨ v ∈ Set.Icc (exp (-1)) (exp 1) := by
  rcases hv.eq_or_lt with rfl | hv
  · simp
  have h2v : 0 < 2 * v := by positivity
  rw [iteratedLogScale_def, sqrt_eq_zero',
    show 2 * v * log (log v) ≤ 0 ↔ log (log v) ≤ 0 from
      ⟨fun h ↦ by nlinarith, fun h ↦ mul_nonpos_of_nonneg_of_nonpos h2v.le h⟩,
    ← log_abs (log v), log_nonpos_iff (abs_nonneg _), abs_le, le_log_iff_exp_le hv,
    log_le_iff_le_exp hv]
  simp [hv.ne', Set.mem_Icc]

/-- On `v ≥ 0`, the normalising function is positive exactly on `(0, exp (-1))`, where its values
are junk, and on `(exp 1, ∞)`. -/
theorem iteratedLogScale_pos_iff {v : ℝ} (hv : 0 ≤ v) :
    0 < iteratedLogScale v ↔ v ∈ Set.Ioo 0 (exp (-1)) ∨ exp 1 < v := by
  rw [(iteratedLogScale_nonneg v).lt_iff_ne', Ne, iteratedLogScale_eq_zero_iff hv, Set.mem_Icc,
    Set.mem_Ioo]
  constructor
  · intro h
    push Not at h
    rcases lt_or_ge v (exp (-1)) with h1 | h1
    · exact Or.inl ⟨hv.lt_of_ne (Ne.symm h.1), h1⟩
    · exact Or.inr (h.2 h1)
  · have h := exp_lt_exp.2 (show (-1 : ℝ) < 1 by norm_num)
    have hpos := exp_pos (-1)
    rintro (⟨h0, h1⟩ | h1) (h2 | ⟨h2, h3⟩) <;> linarith

/-- The normalising function is positive on `(exp 1, ∞)`. -/
theorem iteratedLogScale_pos {v : ℝ} (hv : exp 1 < v) : 0 < iteratedLogScale v :=
  (iteratedLogScale_pos_iff ((exp_pos 1).le.trans hv.le)).2 (Or.inr hv)

/-- The normalising function is monotone on `[exp (-1), ∞)`: it is `0` on `[exp (-1), exp 1]`
and increasing from there on. -/
theorem monotoneOn_iteratedLogScale : MonotoneOn iteratedLogScale (Set.Ici (exp (-1))) := by
  intro x hx y _ hxy
  rcases (iteratedLogScale_nonneg x).eq_or_lt with h | h
  · rw [← h]
    exact iteratedLogScale_nonneg y
  have hx1 : exp 1 < x := by
    rcases (iteratedLogScale_pos_iff ((exp_pos _).le.trans hx)).1 h with h' | h'
    · exact absurd (Set.mem_Ici.1 hx) (not_le.2 h'.2)
    · exact h'
  have h1 : (1 : ℝ) < x := (one_lt_exp_iff.2 one_pos).trans hx1
  rw [iteratedLogScale_def, iteratedLogScale_def]
  refine sqrt_le_sqrt ?_
  have := strictMonoOn_mul_log_log.monotoneOn (Set.mem_Ioi.2 h1)
    (Set.mem_Ioi.2 (h1.trans_le hxy)) hxy
  linarith

/-- The normalising function is strictly increasing on `[exp 1, ∞)`. -/
theorem strictMonoOn_iteratedLogScale : StrictMonoOn iteratedLogScale (Set.Ici (exp 1)) := by
  intro x hx y _ hxy
  have h1 : (1 : ℝ) < x := (one_lt_exp_iff.2 one_pos).trans_le hx
  have hL : 0 ≤ log (log x) :=
    log_nonneg ((le_log_iff_exp_le (one_pos.trans h1)).2 (Set.mem_Ici.1 hx))
  rw [iteratedLogScale_def, iteratedLogScale_def]
  refine sqrt_lt_sqrt (by positivity) ?_
  have := strictMonoOn_mul_log_log (Set.mem_Ioi.2 h1) (Set.mem_Ioi.2 (h1.trans hxy)) hxy
  linarith

/-- The normalising function tends to infinity. -/
theorem tendsto_iteratedLogScale_atTop : Tendsto iteratedLogScale atTop atTop := by
  rw [show iteratedLogScale = fun x ↦ √(2 * x * log (log x)) from funext iteratedLogScale_def]
  exact tendsto_sqrt_atTop.comp ((tendsto_id.const_mul_atTop two_pos).atTop_mul_atTop₀
    (tendsto_log_atTop.comp tendsto_log_atTop))

/-- The scale `√(k * log (log k))` is monotone on `ℕ`: it is `0` for `k ≤ 2`, where
`k * log (log k) ≤ 0`, and increasing from there on. -/
theorem monotone_sqrt_mul_log_log : Monotone fun k : ℕ ↦ √(k * log (log k)) := by
  intro m n hmn
  dsimp only
  rcases le_or_gt ((m : ℝ) * log (log m)) 0 with h | h
  · rw [sqrt_eq_zero'.mpr h]
    exact sqrt_nonneg _
  have hm : (m : ℝ) ≠ 0 := by
    rintro hm
    rw [hm, zero_mul] at h
    exact lt_irrefl _ h
  have hLm : 0 < log (log (m : ℝ)) := pos_of_mul_pos_right h (Nat.cast_nonneg m)
  have hlm : 0 < log (m : ℝ) := by
    have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr
      (Nat.cast_ne_zero.mp hm))
    refine lt_of_le_of_ne (log_nonneg hm1) fun h0 ↦ ?_
    rw [← h0, log_zero] at hLm
    exact lt_irrefl _ hLm
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  refine sqrt_le_sqrt (mul_le_mul hmn' ?_ hLm.le (Nat.cast_nonneg n))
  exact log_le_log hlm (log_le_log (lt_of_le_of_ne (Nat.cast_nonneg m) (Ne.symm hm)) hmn')

/-- If `1 ≤ x ≤ p ^ 2 * y` with `0 ≤ p ≤ 1`, then
`iteratedLogScale x ≤ p * iteratedLogScale y`: shrinking the argument by a factor `p ^ 2`
shrinks the normalising function of the law of the iterated logarithm by at least the factor
`p`. -/
theorem iteratedLogScale_le_mul_of_le {p x y : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hx : 1 ≤ x)
    (hxy : x ≤ p ^ 2 * y) :
    iteratedLogScale x ≤ p * iteratedLogScale y := by
  rw [iteratedLogScale_def, iteratedLogScale_def]
  have hx0 : 0 < x := one_pos.trans_le hx
  rcases le_or_gt (log (log x)) 0 with hL | hL
  · rw [sqrt_eq_zero'.2 (mul_nonpos_of_nonneg_of_nonpos (by positivity) hL)]
    positivity
  have hlx : 0 < log x := one_pos.trans ((log_pos_iff (log_nonneg hx)).1 hL)
  have hy : 0 < y := pos_of_mul_pos_right (hx0.trans_le hxy) (sq_nonneg p)
  have hxy' : x ≤ y := hxy.trans (mul_le_of_le_one_left hy.le (pow_le_one₀ hp hp1))
  have hLxy : log (log x) ≤ log (log y) := log_le_log hlx (log_le_log hx0 hxy')
  calc √(2 * x * log (log x)) ≤ √(p ^ 2 * (2 * y * log (log y))) :=
        sqrt_le_sqrt (by nlinarith [mul_le_mul_of_nonneg_left hLxy hx0.le])
    _ = p * √(2 * y * log (log y)) := by
        rw [sqrt_mul (by positivity), sqrt_sq hp]

/-- The scale `√(k * log (log k))` tends to infinity. -/
theorem tendsto_sqrt_mul_log_log :
    Tendsto (fun k : ℕ ↦ √(k * log (log k))) atTop atTop := by
  have hlog : Tendsto (fun k : ℕ ↦ log (k : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  exact tendsto_sqrt_atTop.comp
    (tendsto_natCast_atTop_atTop.atTop_mul_atTop₀ (tendsto_log_atTop.comp hlog))

/-- If `f / g → c` with `c > 0` and `g → ∞`, then
`√(2 * f * log (log f)) / √(2 * g * log (log g)) → √c`. -/
theorem tendsto_sqrt_two_mul_log_log_div_sqrt_two_mul_log_log_of_tendsto_div {α : Type*}
    {l : Filter α} {f g : α → ℝ} {c : ℝ} (hc : 0 < c)
    (hfg : Tendsto (fun x ↦ f x / g x) l (𝓝 c)) (hg : Tendsto g l atTop) :
    Tendsto (fun x ↦ √(2 * f x * log (log (f x))) / √(2 * g x * log (log (g x)))) l (𝓝 √c) := by
  refine (TauCeti.Real.tendsto_mul_log_log_div_mul_log_log_of_tendsto_div hc hfg hg).sqrt.congr' ?_
  filter_upwards [hg.eventually_ge_atTop 0,
    (tendsto_log_atTop.comp (tendsto_log_atTop.comp hg)).eventually_ge_atTop 0] with x hx hL
  simp only [Function.comp_apply] at hL
  rw [mul_assoc, mul_assoc, ← sqrt_div' _ (mul_nonneg two_pos.le (mul_nonneg hx hL)),
    mul_div_mul_left _ _ two_ne_zero]

/-- Consecutive terms of the scale `√(2 * n * log (log n))` of the law of the iterated logarithm
have ratio tending to `1`. -/
theorem tendsto_sqrt_two_mul_log_log_div_add_one :
    Tendsto (fun n : ℕ ↦ √(2 * n * log (log n)) /
      √(2 * (n + 1 : ℕ) * log (log (n + 1 : ℕ)))) atTop (𝓝 1) := by
  simpa only [sqrt_one] using
    tendsto_sqrt_two_mul_log_log_div_sqrt_two_mul_log_log_of_tendsto_div one_pos
      (f := fun n : ℕ ↦ (n : ℝ)) (g := fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ))
      (by simpa using tendsto_natCast_div_add_atTop (1 : ℝ))
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))

/-- The scale `√(2 * n * log (log n))` of the law of the iterated logarithm is negligible against
every power `n ^ r` with `r > 1 / 2`. -/
theorem tendsto_sqrt_two_mul_log_log_div_rpow {r : ℝ} (hr : 1 / 2 < r) :
    Tendsto (fun n : ℕ ↦ √(2 * n * log (log n)) / (n : ℝ) ^ r) atTop (𝓝 0) := by
  have hL : Tendsto (fun x : ℝ ↦ log (log x) / x ^ (2 * r - 1)) atTop (𝓝 0) :=
    ((isLittleO_log_id_atTop.comp_tendsto tendsto_log_atTop).trans
      (isLittleO_log_rpow_atTop (by linarith))).tendsto_div_nhds_zero
  have h := ((hL.const_mul 2).sqrt).comp tendsto_natCast_atTop_atTop
  rw [mul_zero, sqrt_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  rw [Function.comp_apply, ← sqrt_sq (rpow_nonneg hn'.le r), ← sqrt_div' _ (sq_nonneg _),
    ← rpow_mul_natCast hn'.le, rpow_sub_one hn'.ne']
  congr 1
  push_cast
  rw [mul_comm r 2]
  field_simp

/-- A real sequence that is bounded on the scale `√(2 * n * log (log n))` is negligible against
every power `n ^ r` with `r > 1 / 2`. -/
theorem tendsto_div_rpow_of_isBoundedUnder_div_sqrt_two_mul_log_log {S : ℕ → ℝ} {r : ℝ}
    (hr : 1 / 2 < r)
    (hS : IsBoundedUnder (· ≤ ·) atTop fun n : ℕ ↦ |S n / √(2 * n * log (log n))|) :
    Tendsto (fun n : ℕ ↦ S n / (n : ℝ) ^ r) atTop (𝓝 0) := by
  have h := isBoundedUnder_le_mul_tendsto_zero (f := fun n : ℕ ↦ S n / √(2 * n * log (log n))) hS
    (tendsto_sqrt_two_mul_log_log_div_rpow hr)
  refine h.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (tendsto_iteratedLogScale_atTop.eventually_ne_atTop 0)] with n hn
  rw [iteratedLogScale_def] at hn
  exact div_mul_div_cancel₀ hn

/-- A real sequence whose upper limit on the scale `√(2 * n * log (log n))` is positive has upper
limit `⊤` on the smaller scale `√n`. Upper limits are taken in `EReal`. -/
theorem limsup_div_sqrt_eq_top_of_limsup_div_sqrt_two_mul_log_log_pos {S : ℕ → ℝ}
    (hS : 0 < limsup (fun n : ℕ ↦ ((S n / √(2 * n * log (log n)) : ℝ) : EReal)) atTop) :
    limsup (fun n : ℕ ↦ ((S n / √n : ℝ) : EReal)) atTop = ⊤ := by
  rw [EReal.eq_top_iff_forall_lt]
  intro C
  obtain ⟨c, hc, hcS⟩ := EReal.lt_iff_exists_real_btwn.1 hS
  rw [EReal.coe_pos] at hc
  have hlog : Tendsto (fun n : ℕ ↦ log (log (n : ℝ))) atTop atTop :=
    (tendsto_log_atTop.comp tendsto_log_atTop).comp tendsto_natCast_atTop_atTop
  -- `S n / √n = S n / √(2 * n * log (log n)) * √(2 * log (log n))`, and the last factor diverges.
  have hfac : Tendsto (fun n : ℕ ↦ c * √(2 * log (log (n : ℝ)))) atTop atTop :=
    (tendsto_sqrt_atTop.comp (hlog.const_mul_atTop two_pos)).const_mul_atTop hc
  refine (EReal.coe_lt_coe_iff.2 (lt_add_one C)).trans_le (le_limsup_of_frequently_le
    (((frequently_lt_of_lt_limsup (by isBoundedDefault) hcS).and_eventually
      ((hfac.eventually_ge_atTop (C + 1)).and (hlog.eventually_gt_atTop 0))).mono ?_))
  rintro n ⟨hn, hC, hL⟩
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero fun h ↦ by simp [h] at hL)
  rw [EReal.coe_lt_coe_iff] at hn
  refine EReal.coe_le_coe_iff.2 (hC.trans ((mul_le_mul_of_nonneg_right hn.le
    (sqrt_nonneg _)).trans_eq ?_))
  rw [show 2 * (n : ℝ) * log (log n) = n * (2 * log (log n)) by ring, sqrt_mul hn0.le,
    ← div_div, div_mul_cancel₀ _ (by positivity)]

/-- A real sequence whose lower limit on the scale `√(2 * n * log (log n))` is negative has lower
limit `⊥` on the smaller scale `√n`. Lower limits are taken in `EReal`. -/
theorem liminf_div_sqrt_eq_bot_of_liminf_div_sqrt_two_mul_log_log_neg {S : ℕ → ℝ}
    (hS : liminf (fun n : ℕ ↦ ((S n / √(2 * n * log (log n)) : ℝ) : EReal)) atTop < 0) :
    liminf (fun n : ℕ ↦ ((S n / √n : ℝ) : EReal)) atTop = ⊥ := by
  -- The lower limit is minus the upper limit for `-S`.
  have h := limsup_div_sqrt_eq_top_of_limsup_div_sqrt_two_mul_log_log_pos (S := fun n ↦ -S n) (by
    simp only [neg_div, EReal.coe_neg]
    rwa [← Pi.neg_def, EReal.limsup_neg, EReal.neg_pos])
  simp only [neg_div, EReal.coe_neg] at h
  rwa [← Pi.neg_def, EReal.limsup_neg, EReal.neg_eq_top_iff] at h

/-- The function `x ↦ x / log (log x)` is monotone on `[exp (exp 1), ∞)`, where
`log x * log (log x) ≥ 1`, so that its derivative `(log (log x) - 1 / log x) / log (log x) ^ 2` is
nonnegative. -/
theorem monotoneOn_div_log_log :
    MonotoneOn (fun x : ℝ ↦ x / log (log x)) (Set.Ici (exp (exp 1))) := by
  intro x hx y hy hxy
  simp only [Set.mem_Ici] at hx hy
  have hx0 : 0 < x := (exp_pos _).trans_le hx
  have hlx : exp 1 ≤ log x := by rwa [le_log_iff_exp_le hx0]
  have hlx0 : 0 < log x := (exp_pos 1).trans_le hlx
  have hLx : 1 ≤ log (log x) := by rwa [le_log_iff_exp_le hlx0]
  have hly0 : 0 < log y := hlx0.trans_le (log_le_log hx0 hxy)
  have hLy : 1 ≤ log (log y) := hLx.trans (log_le_log hlx0 (log_le_log hx0 hxy))
  -- `log (log y) - log (log x) ≤ (y - x) / (x * log x)`, by `log t ≤ t - 1` twice.
  have h1 := log_sub_log_le_sub_div hlx0 hly0
  have h2 := log_sub_log_le_sub_div hx0 (hx0.trans_le hxy)
  have h3 : x * (log (log y) - log (log x)) ≤ (y - x) * log (log x) := by
    calc x * (log (log y) - log (log x)) ≤ x * ((y - x) / x / log x) :=
          mul_le_mul_of_nonneg_left (h1.trans (div_le_div_of_nonneg_right h2 hlx0.le)) hx0.le
      _ = (y - x) / log x := by field_simp
      _ ≤ (y - x) * 1 := div_le_of_le_mul₀ hlx0.le (by linarith) (by
          nlinarith [one_le_exp (zero_le_one' ℝ), add_one_le_exp (1 : ℝ)])
      _ ≤ (y - x) * log (log x) := mul_le_mul_of_nonneg_left hLx (by linarith)
  dsimp only
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  linarith

/-- The function `x ↦ x / log (log x)` tends to infinity: it is at least `x / log x` once
`log (log x) > 0`. -/
theorem tendsto_div_log_log_atTop : Tendsto (fun x : ℝ ↦ x / log (log x)) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ TauCeti.Real.tendsto_div_log_atTop
  filter_upwards [(tendsto_log_atTop.comp tendsto_log_atTop).eventually_gt_atTop 0,
    eventually_gt_atTop 1] with x hL hx
  exact div_le_div_of_nonneg_left (by linarith) hL
    ((log_le_sub_one_of_pos (log_pos hx)).trans (by linarith))

/-- Eventually in `n`, every `k < n` has `k / log (log k) ≤ n / log (log n)`: the running maximum
of `k / log (log k)` is eventually attained at the current index, although the function is not
monotone on small `k`. -/
theorem eventually_forall_lt_div_log_log_le :
    ∀ᶠ n : ℕ in atTop, ∀ k < n, (k : ℝ) / log (log k) ≤ n / log (log n) := by
  set K := ⌈exp (exp 1)⌉₊
  set M := ∑ k ∈ Finset.range K, |(k : ℝ) / log (log k)|
  filter_upwards [(tendsto_div_log_log_atTop.comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop M, eventually_ge_atTop K] with n hM hK
    k hk
  simp only [Function.comp_apply] at hM
  rcases lt_or_ge k K with hkK | hkK
  · exact (le_abs_self _).trans ((Finset.single_le_sum (fun i _ ↦ abs_nonneg _)
      (Finset.mem_range.2 hkK)).trans hM)
  · have hcast {i : ℕ} (hi : K ≤ i) : exp (exp 1) ≤ (i : ℝ) := Nat.ceil_le.1 hi
    exact monotoneOn_div_log_log (hcast hkK) (hcast hK) (by exact_mod_cast hk.le)

/-- **Uniform control of the summand bounds in Kolmogorov's condition.** If `b n → ∞` and
`m n / √(b n / log (log (b n))) → 0`, then for every `ε > 0` and every large `t`, each `m n` with
`b n ≤ t` is at most `ε * √(t / log (log t))`. -/
theorem eventually_forall_le_mul_sqrt_div_log_log {m b : ℕ → ℝ} (hb : Tendsto b atTop atTop)
    (hm : Tendsto (fun n ↦ m n / √(b n / log (log (b n)))) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, ∀ n, b n ≤ t → m n ≤ ε * √(t / log (log t)) := by
  obtain ⟨I, hI⟩ := eventually_atTop.1
    ((hb.eventually_ge_atTop (exp (exp 1))).and (hm.eventually (gt_mem_nhds hε)))
  -- The finitely many indices below `I` are handled by the bound `M` on their `|m n|`.
  set M := ∑ n ∈ Finset.range I, |m n|
  have hg : Tendsto (fun t : ℝ ↦ ε * √(t / log (log t))) atTop atTop :=
    (tendsto_sqrt_atTop.comp tendsto_div_log_log_atTop).const_mul_atTop hε
  filter_upwards [hg.eventually_ge_atTop M] with t hMt n hnt
  rcases lt_or_ge n I with hn | hn
  · exact (le_abs_self _).trans ((Finset.single_le_sum (fun i _ ↦ abs_nonneg (m i))
      (Finset.mem_range.2 hn)).trans hMt)
  obtain ⟨hbn, hmn⟩ := hI n hn
  have hbn0 : 0 < b n := (exp_pos _).trans_le hbn
  have h1 : 1 < exp 1 := by linarith [add_one_lt_exp (one_ne_zero (α := ℝ))]
  have hLn : 0 < log (log (b n)) :=
    log_pos ((lt_log_iff_exp_lt hbn0).2 ((exp_lt_exp.2 h1).trans_le hbn))
  rw [div_lt_iff₀ (by positivity)] at hmn
  exact hmn.le.trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt
    (monotoneOn_div_log_log hbn (hbn.trans hnt) hnt)) hε.le)

/-- **Kolmogorov's condition implies negligibility against `√b`.** If `b → ∞` and
`m / √(b / log (log b)) → 0`, then `m / √b → 0`, since eventually `log (log b) ≥ 1`. -/
theorem tendsto_div_sqrt_of_tendsto_div_sqrt_div_log_log {α : Type*} {l : Filter α}
    {m b : α → ℝ} (hb : Tendsto b l atTop)
    (hm : Tendsto (fun x ↦ m x / √(b x / log (log (b x)))) l (𝓝 0)) :
    Tendsto (fun x ↦ m x / √(b x)) l (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (by simpa only [norm_zero] using hm.norm)
  filter_upwards [hb.eventually_ge_atTop (exp (exp 1))] with x hx
  have hb1 : 0 < b x := (exp_pos _).trans_le hx
  have hL : 1 ≤ log (log (b x)) := by
    rw [← log_exp 1]
    exact log_le_log (exp_pos 1) ((le_log_iff_exp_le hb1).2 hx)
  rw [norm_div, norm_div, Real.norm_of_nonneg (sqrt_nonneg _),
    Real.norm_of_nonneg (sqrt_nonneg _)]
  exact div_le_div_of_nonneg_left (norm_nonneg _) (sqrt_pos.2 (div_pos hb1 (by linarith)))
    (sqrt_le_sqrt (div_le_self hb1.le hL))

/-- The reciprocal of `√((x + 1) * L')` is at most four times the increment of
`√(x / L)` to `√((x + 1) / L')`, provided `0 < L ≤ L'` and `2 * x * (L' - L) ≤ L`. -/
private theorem inv_sqrt_mul_le_four_mul_sqrt_div_sub {x L L' : ℝ} (hx : 0 ≤ x) (hL : 0 < L)
    (hLL : L ≤ L') (h : 2 * x * (L' - L) ≤ L) :
    (√((x + 1) * L'))⁻¹ ≤ 4 * (√((x + 1) / L') - √(x / L)) := by
  have hL' : 0 < L' := hL.trans_le hLL
  set a := √(x / L)
  set b := √((x + 1) / L')
  have ha2 : a ^ 2 = x / L := sq_sqrt (by positivity)
  have hb2 : b ^ 2 = (x + 1) / L' := sq_sqrt (by positivity)
  have hgap : 1 / (2 * L') ≤ (x + 1) / L' - x / L := by
    rw [div_sub_div _ _ hL'.ne' hL.ne', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hab : a ≤ b := sqrt_le_sqrt (by linarith [one_div_pos.mpr (mul_pos two_pos hL')])
  have hd : √((x + 1) * L') = L' * b := by
    rw [show (x + 1) * L' = L' ^ 2 * ((x + 1) / L') by field_simp, sqrt_mul (sq_nonneg _),
      sqrt_sq hL'.le]
  have h2 : 1 ≤ 2 * L' * (b ^ 2 - a ^ 2) := by
    rw [ha2, hb2]
    have := mul_le_mul_of_nonneg_left hgap (by positivity : (0 : ℝ) ≤ 2 * L')
    rwa [mul_one_div_cancel (by positivity)] at this
  have h3 : b ^ 2 - a ^ 2 ≤ 2 * b * (b - a) := by nlinarith [sqrt_nonneg (x / L)]
  rw [hd, inv_eq_one_div, div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 2 * L')]

/-- Eventually, `(√((k + 1) * log (log (k + 1))))⁻¹` is at most four times the increment of
`√(k / log (log k))` from `k` to `k + 1`. -/
theorem eventually_inv_sqrt_mul_log_log_le :
    ∀ᶠ k : ℕ in atTop, (√(((k : ℝ) + 1) * log (log ((k : ℝ) + 1))))⁻¹ ≤
      4 * (√(((k : ℝ) + 1) / log (log ((k : ℝ) + 1))) - √((k : ℝ) / log (log k))) := by
  have hlog : Tendsto (fun k : ℕ ↦ log (k : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hprod : Tendsto (fun k : ℕ ↦ log (log (k : ℝ)) * log k) atTop atTop :=
    (tendsto_log_atTop.comp hlog).atTop_mul_atTop₀ hlog
  filter_upwards [hlog.eventually_gt_atTop 1, hprod.eventually_ge_atTop 2,
    eventually_ge_atTop 2] with k hk1 hk2 hk
  have hx : 1 < (k : ℝ) := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  set x : ℝ := (k : ℝ)
  have hl : 0 < log x := log_pos hx
  have hL : 0 < log (log x) := log_pos hk1
  have hLL : log (log x) ≤ log (log (x + 1)) :=
    log_le_log hl (log_le_log (by linarith) (by linarith))
  refine inv_sqrt_mul_le_four_mul_sqrt_div_sub (by linarith) hL hLL ?_
  have hinc : x * (log (log (x + 1)) - log (log x)) ≤ 1 / log x := by
    calc x * (log (log (x + 1)) - log (log x)) ≤ x * (1 / (x * log x)) :=
          mul_le_mul_of_nonneg_left (log_log_add_one_sub_log_log_le hx) (by linarith)
      _ = 1 / log x := by field_simp
  have : 1 / log x ≤ log (log x) / 2 := by
    rw [div_le_div_iff₀ hl two_pos]
    linarith
  linarith

end TauCeti
