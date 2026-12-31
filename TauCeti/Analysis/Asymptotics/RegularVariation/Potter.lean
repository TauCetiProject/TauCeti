/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Asymptotics.RegularVariation.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Potter's bounds

For a measurable regularly varying function, ratios at two large arguments are controlled
by powers of the argument ratio, even when that ratio leaves every compact subset of the
positive half-line. This gives polynomial control of norming sequences in local limit theorems.

We prove Potter's bounds by chaining the additive uniform convergence theorem over unit intervals in
logarithmic coordinates. They hold on a late half-line `[x₀, ∞)` with any constant `C > 1`. They
also hold on a prescribed half-line `[x₁, ∞)`, `x₁ > 0`, with some constant `C`, if `log (U x)` is
bounded on `[x₁, M]` for every `M`: for `U > 0` this says that `U` is bounded away from `0` and `∞`
on these intervals.

## Main results

Let `U` be measurable and regularly varying with index `ρ`.

* `TauCeti.IsRegularlyVarying.potter_bound`: for `ε > 0` and `C > 1`,
  `U y / U x ≤ C max ((y / x) ^ (ρ + ε)) ((y / x) ^ (ρ - ε))` for all large `x` and `y`.
* `TauCeti.IsRegularlyVarying.exists_forall_le_mul_of_pos`: if `ρ > 0` and `C > 1`, then
  `U x ≤ C U y` for all large `x` and all `y ≥ x`.
* `TauCeti.IsRegularlyVarying.potter_bound_of_abs_log_le`: if `x₁ > 0` and `log (U x)` is bounded on
  `[x₁, M]` for every `M`, then for `ε > 0` some `C > 0` satisfies the same bound for `|U y / U x|`
  and all `x, y ≥ x₁`.
* `TauCeti.IsRegularlyVarying.exists_forall_le_mul_rpow_mul_of_antitone`: if `U` is nonincreasing,
  `x₁ > 0` and `σ > ρ`, some `C > 0` satisfies `U y ≤ C (y / x) ^ σ U x` for all `y ≥ x ≥ x₁`.
* `TauCeti.IsRegularlyVarying.exists_forall_inv_comp_mul_le_of_antitone`: the same bound for the
  reciprocal under a contraction of the argument, `1 / U (δ x) ≤ B δ ^ s / U x` for `s < -ρ`,
  `0 < δ ≤ 1` and `δ x ≥ x₁ > 0`.
* `TauCeti.IsRegularlyVarying.eventually_rpow_le_and_le_rpow`: for `ε > 0`,
  `x ^ (ρ - ε) ≤ U x ≤ x ^ (ρ + ε)` for all large `x`.
* `TauCeti.IsRegularlyVarying.tendsto_atTop`, `TauCeti.IsRegularlyVarying.tendsto_nhds_zero`: `U`
  tends to `∞` if `ρ > 0`, and to `0` if `ρ < 0`.

## References

* N. H. Bingham, C. M. Goldie and J. L. Teugels, *Regular Variation*, Encyclopedia of
  Mathematics and its Applications 27, Cambridge University Press, 1987, Theorem 1.5.6: part (iii)
  for the bound with a prescribed constant, and part (ii), which treats slowly varying functions,
  for the bound on a prescribed half-line.
-/

public section

open Filter Real Topology

namespace TauCeti

/-- Additive Potter bound. If every fixed increment of a measurable function tends to zero,
then on a sufficiently late half-line its oscillation between any two points is bounded by
an affine function of their distance with arbitrarily small positive slope and intercept. -/
theorem _root_.Measurable.exists_abs_sub_le_of_tendsto_add_sub {f : ℝ → ℝ} (hf : Measurable f)
    (hlim : ∀ u, Tendsto (fun y ↦ f (y + u) - f y) atTop (𝓝 0))
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ T : ℝ, ∀ x y : ℝ, T ≤ x → T ≤ y → |f y - f x| ≤ δ + ε * |y - x| := by
  have hu := tendstoUniformlyOn_add_sub_of_tendsto hf hlim 0 1
  obtain ⟨T, hT⟩ := eventually_atTop.1
    (Metric.tendstoUniformlyOn_iff.mp hu _ (lt_min hε hδ))
  have step (x u : ℝ) (hx : T ≤ x) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
      |f (x + u) - f x| < min ε δ := by
    simpa only [Pi.zero_apply, dist_zero_left, Real.norm_eq_abs] using hT x hx u hu
  refine ⟨T, ?_⟩
  intro x y hx hy
  wlog hxy : x ≤ y generalizing x y
  · rw [abs_sub_comm, abs_sub_comm y x]
    exact this y x hy hx (le_of_not_ge hxy)
  rw [abs_of_nonneg (sub_nonneg.mpr hxy)]
  obtain ⟨n, hn⟩ := exists_nat_gt (y - x)
  induction n generalizing x with
  | zero => simp at hn; linarith
  | succ n ih =>
    by_cases h : y ≤ x + 1
    · have hs := step x (y - x) hx ⟨sub_nonneg.mpr hxy, by linarith⟩
      rw [add_sub_cancel] at hs
      exact (lt_min_iff.mp hs).2.le.trans (le_add_of_nonneg_right
        (mul_nonneg hε.le (sub_nonneg.mpr hxy)))
    push_cast at hn
    have hi := ih (x + 1) (by linarith) (by linarith) (by linarith)
    refine (abs_sub_le _ (f (x + 1)) _).trans ?_
    linarith [(lt_min_iff.mp (step x 1 hx ⟨zero_le_one, le_rfl⟩)).1]

/-- Additive Potter bound on a prescribed half-line. If every fixed increment of a measurable
function tends to zero, and the function is bounded on `[T₀, T]` for every `T`, then on `[T₀, ∞)`
its oscillation between any two points is bounded by an affine function of their distance with
arbitrarily small positive slope. -/
theorem _root_.Measurable.exists_abs_sub_le_of_tendsto_add_sub_of_abs_le {f : ℝ → ℝ}
    (hf : Measurable f)
    (hlim : ∀ u, Tendsto (fun y ↦ f (y + u) - f y) atTop (𝓝 0)) {T₀ : ℝ}
    (hbdd : ∀ T, ∃ B, ∀ x ∈ Set.Icc T₀ T, |f x| ≤ B) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, ∀ x y : ℝ, T₀ ≤ x → T₀ ≤ y → |f y - f x| ≤ K + ε * |y - x| := by
  obtain ⟨T, hT⟩ := hf.exists_abs_sub_le_of_tendsto_add_sub hlim hε one_pos
  obtain ⟨B, hB⟩ := hbdd T
  -- Moving a point of `[T₀, ∞)` up to `[T, ∞)` changes `f` by at most `2 |B|`.
  have hmove (x : ℝ) (hx : T₀ ≤ x) : |f (max x T) - f x| ≤ 2 * |B| := by
    rcases le_total x T with h | h
    · rw [max_eq_right h]
      linarith [abs_sub (f T) (f x), hB T ⟨hx.trans h, le_rfl⟩, hB x ⟨hx, h⟩, le_abs_self B]
    · simp [max_eq_left h]
  refine ⟨4 * |B| + 1, fun x y hx hy ↦ ?_⟩
  have hfar := hT _ _ (le_max_right x T) (le_max_right y T)
  have hdist : ε * |max y T - max x T| ≤ ε * |y - x| :=
    mul_le_mul_of_nonneg_left (abs_max_sub_max_le_abs y x T) hε.le
  have hy' := hmove y hy
  rw [abs_sub_comm] at hy'
  linarith [abs_sub_le (f y) (f (max y T)) (f x), abs_sub_le (f (max y T)) (f (max x T)) (f x),
    hmove x hx]

variable {ρ : ℝ} {U : ℝ → ℝ}

/-- Potter's bound in logarithmic coordinates controls both signs of the error after
subtracting the linear term of slope `ρ`. -/
theorem IsRegularlyVarying.exists_abs_log_exp_sub_le (h : IsRegularlyVarying ρ U)
    (hU : Measurable U) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ T : ℝ, ∀ x y : ℝ, T ≤ x → T ≤ y →
      |(log (U (exp y)) - ρ * y) - (log (U (exp x)) - ρ * x)| ≤ δ + ε * |y - x| :=
  Measurable.exists_abs_sub_le_of_tendsto_add_sub
    (f := fun t ↦ log (U (exp t)) - ρ * t)
    ((measurable_log.comp (hU.comp measurable_exp)).sub (measurable_const_mul ρ))
    h.tendsto_log_exp_add_sub hε hδ

/-- The passage from logarithmic to multiplicative coordinates in Potter's bounds. The values `u`
and `v` may have any sign, or be zero, as `log 0 = 0` and `log (-u) = log u`. -/
private theorem abs_div_le_mul_max_rpow_of_abs_log_sub_le {u v x y ε C : ℝ} (hx : 0 < x)
    (hy : 0 < y) (hC : 0 < C)
    (h : |(log v - ρ * log y) - (log u - ρ * log x)| ≤ log C + ε * |log y - log x|) :
    |v / u| ≤ C * max ((y / x) ^ (ρ + ε)) ((y / x) ^ (ρ - ε)) := by
  have hlog : log v - log u ≤ log C +
      max ((log y - log x) * (ρ + ε)) ((log y - log x) * (ρ - ε)) := by
    have hs := (le_abs_self _).trans h
    rcases le_total (log x) (log y) with hxy | hyx
    · rw [abs_of_nonneg (sub_nonneg.mpr hxy)] at hs
      linarith [le_max_left ((log y - log x) * (ρ + ε)) ((log y - log x) * (ρ - ε))]
    · rw [abs_of_nonpos (sub_nonpos.mpr hyx)] at hs
      linarith [le_max_right ((log y - log x) * (ρ + ε)) ((log y - log x) * (ρ - ε))]
  calc
    |v / u| ≤ exp (log v - log u) := by
      rcases eq_or_ne v 0 with rfl | hv
      · simp [exp_nonneg]
      rcases eq_or_ne u 0 with rfl | hu
      · simp [exp_nonneg]
      rw [← log_div hv hu, exp_log_eq_abs (div_ne_zero hv hu)]
    _ ≤ exp (log C + max ((log y - log x) * (ρ + ε)) ((log y - log x) * (ρ - ε))) :=
      exp_le_exp.mpr hlog
    _ = C * max ((y / x) ^ (ρ + ε)) ((y / x) ^ (ρ - ε)) := by
      simp only [exp_add, exp_log hC, exp_monotone.map_max, rpow_def_of_pos (div_pos hy hx),
        log_div hy.ne' hx.ne']

/-- **Potter's bounds** for measurable regularly varying functions, with any prescribed
constant greater than one. The threshold is common to both arguments and both powers. -/
theorem IsRegularlyVarying.potter_bound (h : IsRegularlyVarying ρ U) (hU : Measurable U)
    {ε C : ℝ} (hε : 0 < ε) (hC : 1 < C) :
    ∃ x₀ : ℝ, 0 < x₀ ∧ (∀ x ≥ x₀, 0 < U x) ∧ ∀ x y : ℝ, x₀ ≤ x → x₀ ≤ y →
      U y / U x ≤ C * max ((y / x) ^ (ρ + ε)) ((y / x) ^ (ρ - ε)) := by
  obtain ⟨T, hT⟩ := h.exists_abs_log_exp_sub_le hU hε (log_pos hC)
  obtain ⟨A, hA⟩ := eventually_atTop.1 h.eventually_pos
  refine ⟨max A (exp T), lt_max_of_lt_right (exp_pos _),
    fun x hx ↦ hA x ((le_max_left _ _).trans hx), fun x y hx hy ↦ ?_⟩
  have hx' := (exp_pos T).trans_le ((le_max_right _ _).trans hx)
  have hy' := (exp_pos T).trans_le ((le_max_right _ _).trans hy)
  have hs := hT (log x) (log y) ((le_log_iff_exp_le hx').2 ((le_max_right _ _).trans hx))
    ((le_log_iff_exp_le hy').2 ((le_max_right _ _).trans hy))
  rw [exp_log hx', exp_log hy'] at hs
  exact (le_abs_self _).trans
    (abs_div_le_mul_max_rpow_of_abs_log_sub_le hx' hy' (one_pos.trans hC) hs)

/-- A measurable function regularly varying with positive index is nondecreasing near `∞` up to any
constant factor `C > 1`: beyond some `x₀`, it is positive and `U x ≤ C * U y` for `x ≤ y`. -/
theorem IsRegularlyVarying.exists_forall_le_mul_of_pos (h : IsRegularlyVarying ρ U)
    (hU : Measurable U) (hρ : 0 < ρ) {C : ℝ} (hC : 1 < C) :
    ∃ x₀ : ℝ, 0 < x₀ ∧ (∀ x ≥ x₀, 0 < U x) ∧ ∀ x y : ℝ, x₀ ≤ x → x ≤ y → U x ≤ C * U y := by
  obtain ⟨x₀, hx₀, hpos, hpot⟩ := h.potter_bound hU hρ hC
  refine ⟨x₀, hx₀, hpos, fun x y hx hxy ↦ ?_⟩
  have hy := hx.trans hxy
  have hy0 := hx₀.trans_le hy
  have hr0 : 0 ≤ x / y := div_nonneg (hx₀.le.trans hx) hy0.le
  have hr1 : x / y ≤ 1 := (div_le_one hy0).2 hxy
  refine (div_le_iff₀ (hpos y hy)).1 ((hpot y x hy hx).trans
    (mul_le_of_le_one_right (one_pos.trans hC).le (max_le ?_ ?_))) <;>
  exact rpow_le_one hr0 hr1 (by linarith)

/-- **Potter's bounds on a prescribed half-line.** Let `U` be measurable and regularly varying with
index `ρ`, let `x₁ > 0`, and suppose that `log (U x)` is bounded on `[x₁, M]` for every `M`. Then,
for every `ε > 0`, some constant `C > 0` satisfies
`|U y / U x| ≤ C max ((y / x) ^ (ρ + ε)) ((y / x) ^ (ρ - ε))` for all `x, y ≥ x₁`. Positivity of `U`
is not assumed; the hypothesis ignores the zeros of `U`, as `log 0 = 0`, and so does the conclusion,
as division by `0` gives `0`. -/
theorem IsRegularlyVarying.potter_bound_of_abs_log_le (h : IsRegularlyVarying ρ U)
    (hU : Measurable U) {x₁ : ℝ} (hx₁ : 0 < x₁)
    (hbdd : ∀ M, ∃ B, ∀ x ∈ Set.Icc x₁ M, |log (U x)| ≤ B) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ x y : ℝ, x₁ ≤ x → x₁ ≤ y →
      |U y / U x| ≤ C * max ((y / x) ^ (ρ + ε)) ((y / x) ^ (ρ - ε)) := by
  have hbdd' (T : ℝ) : ∃ B, ∀ t ∈ Set.Icc (log x₁) T, |log (U (exp t)) - ρ * t| ≤ B := by
    obtain ⟨B, hB⟩ := hbdd (exp T)
    obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (continuous_const_mul ρ).continuousOn (s := Set.Icc (log x₁) T)
    exact ⟨B + D, fun t ht ↦ (abs_sub _ _).trans (add_le_add
      (hB _ ⟨(log_le_iff_le_exp hx₁).1 ht.1, exp_le_exp.2 ht.2⟩)
      (by simpa only [Real.norm_eq_abs] using hD t ht))⟩
  obtain ⟨K, hK⟩ := Measurable.exists_abs_sub_le_of_tendsto_add_sub_of_abs_le
    (f := fun t ↦ log (U (exp t)) - ρ * t)
    ((measurable_log.comp (hU.comp measurable_exp)).sub (measurable_const_mul ρ))
    h.tendsto_log_exp_add_sub hbdd' hε
  refine ⟨exp K, exp_pos K, fun x y hx hy ↦ ?_⟩
  have hx' := hx₁.trans_le hx
  have hy' := hx₁.trans_le hy
  have hs := hK (log x) (log y) (log_le_log hx₁ hx) (log_le_log hx₁ hy)
  rw [exp_log hx', exp_log hy'] at hs
  exact abs_div_le_mul_max_rpow_of_abs_log_sub_le hx' hy' (exp_pos K) (by rwa [log_exp])

/-- On a prescribed half-line where `U` is positive and its logarithm is bounded on compact
intervals, Potter's bound for ordered arguments needs just the upper exponent. -/
theorem IsRegularlyVarying.exists_forall_le_mul_rpow_mul_of_abs_log_le
    (h : IsRegularlyVarying ρ U) (hU : Measurable U) {x₁ σ : ℝ} (hx₁ : 0 < x₁)
    (hpos : ∀ x ≥ x₁, 0 < U x) (hbdd : ∀ M, ∃ B, ∀ x ∈ Set.Icc x₁ M, |log (U x)| ≤ B)
    (hσ : ρ < σ) :
    ∃ C > 0, ∀ x y, x₁ ≤ x → x ≤ y → U y ≤ C * (y / x) ^ σ * U x := by
  obtain ⟨C, hC0, hC⟩ := h.potter_bound_of_abs_log_le hU hx₁ hbdd (sub_pos.2 hσ)
  refine ⟨C, hC0, fun x y hx hxy ↦ ?_⟩
  have hle := (le_abs_self _).trans (hC x y hx (hx.trans hxy))
  rw [max_eq_left (Real.rpow_le_rpow_of_exponent_le ((one_le_div (hx₁.trans_le hx)).2 hxy)
    (by linarith)), add_sub_cancel] at hle
  exact (div_le_iff₀ (hpos x hx)).1 hle

/-- **Potter's bound for a nonincreasing function.** Let `U` be nonincreasing and regularly varying
with index `ρ`, and let `x₁ > 0` and `σ > ρ`. Then `U y ≤ C (y / x) ^ σ U x` for all `y ≥ x ≥ x₁`,
for some `C > 0`. -/
theorem IsRegularlyVarying.exists_forall_le_mul_rpow_mul_of_antitone (h : IsRegularlyVarying ρ U)
    (hU : Antitone U) {x₁ σ : ℝ} (hx₁ : 0 < x₁) (hσ : ρ < σ) :
    ∃ C > 0, ∀ x y, x₁ ≤ x → x ≤ y → U y ≤ C * (y / x) ^ σ * U x := by
  have hpos := h.pos_of_antitone hU
  refine h.exists_forall_le_mul_rpow_mul_of_abs_log_le hU.measurable hx₁ (fun x _ ↦ hpos x)
    (fun M ↦ ⟨max |log (U M)| |log (U x₁)|, fun x hx ↦ abs_le_max_abs_abs ?_ ?_⟩) hσ
  · exact log_le_log (hpos M) (hU hx.2)
  · exact log_le_log (hpos x) (hU hx.1)

/-- Potter's bound for a nondecreasing function holds from any positive threshold at which
the function is positive. -/
theorem IsRegularlyVarying.exists_forall_le_mul_rpow_mul_of_monotone (h : IsRegularlyVarying ρ U)
    (hU : Monotone U) {x₁ σ : ℝ} (hx₁ : 0 < x₁) (hpos : 0 < U x₁) (hσ : ρ < σ) :
    ∃ C > 0, ∀ x y, x₁ ≤ x → x ≤ y → U y ≤ C * (y / x) ^ σ * U x := by
  refine h.exists_forall_le_mul_rpow_mul_of_abs_log_le hU.measurable hx₁
    (fun _ hx ↦ hpos.trans_le (hU hx))
    (fun M ↦ ⟨max |log (U x₁)| |log (U M)|, fun x hx ↦ abs_le_max_abs_abs ?_ ?_⟩) hσ
  · exact log_le_log hpos (hU hx.1)
  · exact log_le_log (hpos.trans_le (hU hx.1)) (hU hx.2)

/-- **Potter's bound for the reciprocal of a nonincreasing function.** Let `U` be nonincreasing and
regularly varying with index `ρ`, and let `x₁ > 0` and `s < -ρ`. Then `1 / U (δ x) ≤ B δ ^ s / U x`
for all `0 < δ ≤ 1` and all `x` with `δ x ≥ x₁`, for some `B > 0`. -/
theorem IsRegularlyVarying.exists_forall_inv_comp_mul_le_of_antitone (h : IsRegularlyVarying ρ U)
    (hU : Antitone U) {x₁ s : ℝ} (hx₁ : 0 < x₁) (hs : s < -ρ) :
    ∃ B > 0, ∀ δ ∈ Set.Ioc (0 : ℝ) 1, ∀ x, x₁ ≤ δ * x →
      (U (δ * x))⁻¹ ≤ B * δ ^ s * (U x)⁻¹ := by
  have hpos := h.pos_of_antitone hU
  obtain ⟨B, hB0, hB⟩ := h.exists_forall_le_mul_rpow_mul_of_antitone hU hx₁ (lt_neg_of_lt_neg hs)
  refine ⟨B, hB0, fun δ hδ x hx ↦ ?_⟩
  have hδ0 := hδ.1
  have hx0 : 0 < x := pos_of_mul_pos_right (hx₁.trans_le hx) hδ0.le
  have hUx := hpos x
  have hUy := hpos (δ * x)
  have hle := hB (δ * x) x hx (mul_le_of_le_one_left hx0.le hδ.2)
  rw [show x / (δ * x) = δ⁻¹ by field_simp, Real.inv_rpow hδ0.le, Real.rpow_neg hδ0.le,
    inv_inv] at hle
  rwa [← div_eq_mul_inv, inv_le_comm₀ hUy (by positivity), inv_div, div_le_iff₀' (by positivity)]

/-- A measurable regularly varying function eventually lies between the powers of index
`ρ - ε` and `ρ + ε`. At index zero this gives subpolynomial growth and decay. -/
theorem IsRegularlyVarying.eventually_rpow_le_and_le_rpow (h : IsRegularlyVarying ρ U)
    (hU : Measurable U) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in atTop, x ^ (ρ - ε) ≤ U x ∧ U x ≤ x ^ (ρ + ε) := by
  obtain ⟨T, hT⟩ := h.exists_abs_log_exp_sub_le hU (half_pos hε) one_pos
  -- Absorb the fixed error at T into the remaining half of the exponent.
  let B := |log (U (exp T)) - ρ * T| + 1 - ε / 2 * T
  filter_upwards [h.eventually_pos, eventually_gt_atTop 0,
    tendsto_log_atTop.eventually (eventually_ge_atTop T),
    tendsto_log_atTop.eventually (eventually_ge_atTop (B / (ε / 2)))] with x hUx hx hxT hxB
  have hb : B ≤ log x * (ε / 2) := (div_le_iff₀ (half_pos hε)).mp hxB
  have hs := hT T (log x) le_rfl hxT
  rw [exp_log hx, abs_of_nonneg (sub_nonneg.mpr hxT)] at hs
  have hbound : |log (U x) - ρ * log x| ≤ ε * log x := by
    unfold B at hb
    linarith [abs_sub_abs_le_abs_sub (log (U x) - ρ * log x) (log (U (exp T)) - ρ * T)]
  rw [← log_le_log_iff (by positivity) hUx, ← log_le_log_iff hUx (by positivity),
    log_rpow hx, log_rpow hx]
  constructor <;> linarith [abs_le.mp hbound]

/-- A measurable function regularly varying with positive index tends to `∞`. -/
theorem IsRegularlyVarying.tendsto_atTop (h : IsRegularlyVarying ρ U) (hU : Measurable U)
    (hρ : 0 < ρ) : Tendsto U atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (tendsto_rpow_atTop (half_pos hρ))
  filter_upwards [h.eventually_rpow_le_and_le_rpow hU (half_pos hρ)] with x hx
  simpa only [sub_half] using hx.1

/-- A measurable function regularly varying with negative index tends to `0`. -/
theorem IsRegularlyVarying.tendsto_nhds_zero (h : IsRegularlyVarying ρ U) (hU : Measurable U)
    (hρ : ρ < 0) : Tendsto U atTop (𝓝 0) := by
  simpa [Pi.inv_def] using (h.inv.tendsto_atTop hU.inv (neg_pos.2 hρ)).inv_tendsto_atTop

end TauCeti
