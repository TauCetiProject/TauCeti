/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Asymptotics.RegularVariation.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Karamata's theorem for the integral of a regularly varying function

If `U ≥ 0` is regularly varying at `∞` with index `ρ ≥ -1` and integrable on every interval
`(0, x]`, then `x ↦ ∫_0^x U` is regularly varying with index `ρ + 1`, and
`x U x / ∫_0^x U → ρ + 1`. For `ρ > -1` this says `∫_0^x U ~ x U x / (ρ + 1)`; for `ρ = -1` the
integral is slowly varying and grows faster than `x U x`.

## Main results

* `TauCeti.IsRegularlyVarying.tendsto_intervalIntegral_div`: for `U` regularly varying with
  index `ρ` and locally integrable on `(0, ∞)`, and `α, β > 0`,
  `(∫_{x α}^{x β} U) / (x U x) → ∫_α^β s ^ ρ ds`.
* `TauCeti.tendsto_zero_of_le_add_mul_half`: a nonnegative function bounded on the intervals
  `[X, 2 X]` and satisfying `e x ≤ δ x + d e (x / 2)` with `δ x → 0` and `d < 1` tends to `0`.
* `TauCeti.IsRegularlyVarying.integral`: **Karamata's theorem**: `x ↦ ∫_0^x U` is regularly
  varying with index `ρ + 1`, and `x U x / ∫_0^x U → ρ + 1`.

## Implementation notes

Write `G x = ∫_0^x U`. By the uniform convergence theorem
`TauCeti.IsRegularlyVarying.tendstoUniformlyOn`, `(∫_{x α}^{x β} U) / (x U x) → ∫_α^β s ^ ρ`. For
`ρ = -1` this gives `G x / (x U x) ≥ (∫_{δ x}^x U) / (x U x) → log (1 / δ)` for every `δ ∈ (0, 1)`,
so the ratio tends to `∞`. For `ρ > -1`, splitting `G x = G (x / 2) + ∫_{x / 2}^x U` writes
`φ x = G x / (x U x)` as `φ x = A x + D x φ (x / 2)` with `A x → (1 - 2 ^ (-(ρ + 1))) / (ρ + 1)` and
`D x → 2 ^ (-(ρ + 1)) < 1`, a contraction whose fixed point is `1 / (ρ + 1)`; the uniform
convergence theorem also bounds `φ` on the intervals `[X, 2 X]`. Finally
`G (t x) / G t = 1 + ((∫_t^{t x} U) / (t U t)) (t U t / G t)`, which tends to
`1 + (∫_1^x s ^ ρ ds) (ρ + 1) = x ^ (ρ + 1)`.

## References

* S. I. Resnick, *Heavy-Tail Phenomena: Probabilistic and Statistical Modeling*, Springer, 2007,
  Theorem 2.1(a), pp. 25–28.
* N. H. Bingham, C. M. Goldie and J. L. Teugels, *Regular Variation*, Encyclopedia of
  Mathematics and its Applications 27, Cambridge University Press, 1987, §1.5.
-/

public section

open Filter Set MeasureTheory Topology intervalIntegral

open scoped Interval

namespace TauCeti

/-! ### A contraction under halving -/

/-- A function satisfying eventually `e x ≤ δ x + d e (x / 2)`, with `δ x → 0` and `0 ≤ d < 1`,
and bounded above on `[X, 2 X]` for all large `X`, is eventually bounded above. -/
private theorem exists_eventually_le_of_le_add_mul_half {e δ : ℝ → ℝ} {d : ℝ} (hd0 : 0 ≤ d)
    (hd : d < 1) (hδ : Tendsto δ atTop (𝓝 0))
    (hrec : ∀ᶠ x in atTop, e x ≤ δ x + d * e (x / 2))
    (hbdd : ∀ᶠ X in atTop, BddAbove (e '' Icc X (2 * X))) : ∃ B, ∀ᶠ x in atTop, e x ≤ B := by
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.1 (hrec.and (hδ.eventually (gt_mem_nhds one_pos)))
  obtain ⟨X, ⟨B, hB⟩, hXX₀, hX⟩ :=
    (hbdd.and ((eventually_ge_atTop X₀).and (eventually_gt_atTop 0))).exists
  set M := max B (1 - d)⁻¹
  have hM : 1 ≤ (1 - d) * M :=
    calc (1 : ℝ) = (1 - d) * (1 - d)⁻¹ := (mul_inv_cancel₀ (by linarith)).symm
      _ ≤ (1 - d) * M := mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith)
  -- By induction, `e ≤ M` on `[X, 2 ^ n X]` for every `n`.
  have key : ∀ n : ℕ, ∀ x ∈ Icc X (2 ^ n * X), e x ≤ M := by
    intro n
    induction n with
    | zero =>
      intro x hx
      have hx2 : x ≤ 2 * X := by linarith [hx.2, pow_zero (2 : ℝ)]
      exact (hB ⟨x, ⟨hx.1, hx2⟩, rfl⟩).trans (le_max_left _ _)
    | succ n ih =>
      intro x hx
      rcases le_or_gt x (2 * X) with hx2 | hx2
      · exact (hB ⟨x, ⟨hx.1, hx2⟩, rfl⟩).trans (le_max_left _ _)
      · have hx' : x ≤ 2 ^ n * 2 * X := by simpa [pow_succ] using hx.2
        have hle := ih (x / 2) ⟨by linarith, by linarith⟩
        obtain ⟨hr, hδx⟩ := hX₀ x (by linarith)
        linarith [mul_le_mul_of_nonneg_left hle hd0]
  refine ⟨M, eventually_atTop.2 ⟨X, fun x hx ↦ ?_⟩⟩
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (x / X) one_lt_two
  exact key n x ⟨hx, ((div_lt_iff₀ hX).1 hn).le⟩

/-- **A contraction under halving.** Let `e` be eventually nonnegative, and suppose that
eventually `e x ≤ δ x + d e (x / 2)`, where `δ x → 0` and `d < 1`, and that `e` is bounded above on
`[X, 2 X]` for all large `X`. Then `e x → 0` as `x → ∞`. -/
theorem tendsto_zero_of_le_add_mul_half {e δ : ℝ → ℝ} {d : ℝ} (hd : d < 1)
    (he : ∀ᶠ x in atTop, 0 ≤ e x)
    (hδ : Tendsto δ atTop (𝓝 0)) (hrec : ∀ᶠ x in atTop, e x ≤ δ x + d * e (x / 2))
    (hbdd : ∀ᶠ X in atTop, BddAbove (e '' Icc X (2 * X))) : Tendsto e atTop (𝓝 0) := by
  -- Replace `d` by `d' = max d 0`, so that `0 ≤ d' < 1`.
  set d' := max d 0
  have hd' : d' < 1 := max_lt hd one_pos
  have hd'0 : 0 ≤ d' := le_max_right d 0
  have hrec' : ∀ᶠ x in atTop, e x ≤ δ x + d' * e (x / 2) := by
    filter_upwards [hrec, (tendsto_id.atTop_div_const two_pos).eventually he] with x hx hx2
    exact hx.trans (by gcongr; exact le_max_left d 0)
  obtain ⟨B, hB⟩ := exists_eventually_le_of_le_add_mul_half hd'0 hd' hδ hrec' hbdd
  have hB0 : 0 ≤ B := let ⟨_, hx, hx'⟩ := (hB.and he).exists; hx'.trans hx
  rw [Metric.tendsto_atTop]
  intro η hη
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos (half_pos hη) (by linarith : (0 : ℝ) < B + 1))
    hd'
  have hε : 0 < η / 2 * (1 - d') := mul_pos (half_pos hη) (by linarith)
  obtain ⟨Y, hY⟩ := eventually_atTop.1 (hrec'.and (hB.and
    ((hδ.eventually (gt_mem_nhds hε)).and (he.and (eventually_ge_atTop 0)))))
  have hY0 : 0 ≤ Y := (hY Y le_rfl).2.2.2.2
  have hYle : ∀ k : ℕ, Y ≤ 2 ^ k * Y := fun k ↦ le_mul_of_one_le_left hY0 (one_le_pow₀ one_le_two)
  -- By induction, `e x ≤ η / 2 + d' ^ k B` for `x ≥ 2 ^ k Y`.
  have key : ∀ k : ℕ, ∀ x ≥ 2 ^ k * Y, e x ≤ η / 2 + d' ^ k * B := by
    intro k
    induction k with
    | zero =>
      intro x hx
      have := (hY x (by simpa using hx)).2.1
      linarith
    | succ k ih =>
      intro x hx
      obtain ⟨hr, -, hδx, -⟩ := hY x ((hYle _).trans hx)
      have hx' : 2 ^ k * 2 * Y ≤ x := by simpa [pow_succ] using hx
      have h2 := ih (x / 2) (by linarith)
      calc e x ≤ δ x + d' * e (x / 2) := hr
        _ ≤ η / 2 * (1 - d') + d' * (η / 2 + d' ^ k * B) := by gcongr
        _ = η / 2 + d' ^ (k + 1) * B := by ring
  refine ⟨2 ^ n * Y, fun x hx ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hY x ((hYle n).trans hx)).2.2.2.1]
  have hpow : d' ^ n * B < η / 2 :=
    calc d' ^ n * B ≤ d' ^ n * (B + 1) := by gcongr; linarith
      _ < η / 2 / (B + 1) * (B + 1) := by gcongr
      _ = η / 2 := div_mul_cancel₀ _ (by linarith)
  linarith [key n x hx]

/-! ### Integrals of regularly varying functions over `[x α, x β]` -/

/-- If `U` is regularly varying with index `ρ` and locally integrable on `(0, ∞)`, then for every
`α, β > 0`, `(∫_{x α}^{x β} U) / (x U x) → ∫_α^β s ^ ρ ds` as `x → ∞`. -/
theorem IsRegularlyVarying.tendsto_intervalIntegral_div {ρ : ℝ} {U : ℝ → ℝ}
    (h : IsRegularlyVarying ρ U) (hU : LocallyIntegrableOn U (Ioi 0)) {α β : ℝ} (hα : 0 < α)
    (hβ : 0 < β) :
    Tendsto (fun x ↦ (∫ t in x * α..x * β, U t) / (x * U x)) atTop
      (𝓝 (∫ s in α..β, s ^ ρ)) := by
  have h0 : (0 : ℝ) ∉ [[α, β]] := fun h0 ↦ (lt_min hα hβ).not_ge h0.1
  -- The differences `U (x s) / U x - s ^ ρ` tend to `0` uniformly on `[[α, β]]`.
  have hunif : TendstoUniformlyOn (fun x s ↦ U (x * s) / U x - s ^ ρ) 0 atTop [[α, β]] := by
    have huct := h.tendstoUniformlyOn hU.aestronglyMeasurable.aemeasurable (lt_min hα hβ)
      (b := max α β)
    rw [Metric.tendstoUniformlyOn_iff] at huct ⊢
    intro ε hε
    filter_upwards [huct ε hε] with x hx s hs
    simpa [Real.dist_eq, abs_sub_comm] using hx s hs
  have hlim := (hunif.tendsto_intervalIntegral_nhds_zero (μ := volume)).add_const
    (∫ s in α..β, s ^ ρ)
  rw [zero_add] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  have hxU : IntervalIntegrable U volume (x * α) (x * β) :=
    (hU.integrableOn_compact_subset (fun y (hy : y ∈ [[x * α, x * β]]) ↦
      (lt_min (mul_pos hx hα) (mul_pos hx hβ)).trans_le hy.1) isCompact_uIcc).intervalIntegrable
  have hxs : IntervalIntegrable (fun s ↦ U (x * s)) volume α β := by
    simpa [hx.ne'] using hxU.comp_mul_left (c := x)
  rw [integral_sub (hxs.div_const _) (intervalIntegrable_rpow (Or.inr h0)), sub_add_cancel,
    intervalIntegral.integral_div, integral_comp_mul_left _ hx.ne', smul_eq_mul, inv_mul_eq_div,
    div_div]

/-! ### Karamata's theorem -/

/-- For `U` regularly varying, the absolute value of the ratio `(∫_0^x U) / (x U x)` is bounded on
`[X, 2 X]` for all large `X`. (If `U` is not integrable on some `(0, c]`, the integral is `0` for
`x ≥ c`.) -/
private theorem IsRegularlyVarying.eventually_bddAbove_abs_integral_div {ρ : ℝ} {U : ℝ → ℝ}
    (h : IsRegularlyVarying ρ U) :
    ∀ᶠ X in atTop,
      BddAbove ((fun x ↦ |(∫ t in Ioc 0 x, U t) / (x * U x)|) '' Icc X (2 * X)) := by
  by_cases hint : ∀ x > 0, IntegrableOn U (Ioc 0 x)
  swap
  · push Not at hint
    obtain ⟨c, -, hnot⟩ := hint
    filter_upwards [eventually_ge_atTop c] with X hX
    refine ⟨0, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hG : ∫ t in Ioc 0 x, U t = 0 := MeasureTheory.integral_undef fun hx' ↦
      hnot (IntegrableOn.mono_set hx' (Ioc_subset_Ioc_right (hX.trans hx.1)))
    simp [hG]
  have hloc : LocallyIntegrableOn U (Ioi 0) := fun x hx ↦
    ⟨_, mem_nhdsWithin_of_mem_nhds (Ioc_mem_nhds hx (lt_add_one x)), hint _ (add_pos hx one_pos)⟩
  -- A positive lower bound `m` for `s ^ ρ` on `[2⁻¹, 1]`.
  obtain ⟨s₀, hs₀, hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.2 (by norm_num : (2⁻¹ : ℝ) ≤ 1))
    (continuousOn_id.rpow_const fun s hs ↦ Or.inl (by linarith [hs.1] : (0 : ℝ) < s).ne')
  set m := s₀ ^ ρ
  have hm : 0 < m := Real.rpow_pos_of_pos (by linarith [hs₀.1]) ρ
  obtain ⟨T, hT⟩ := eventually_atTop.1 ((Metric.tendstoUniformlyOn_iff.1
    (h.tendstoUniformlyOn hloc.aestronglyMeasurable.aemeasurable (by norm_num : (0 : ℝ) < 2⁻¹)
      (b := 1)) _ (half_pos hm)).and h.eventually_pos)
  filter_upwards [eventually_ge_atTop (max T 1)] with X hX
  have hX0 : 0 < X := one_pos.trans_le ((le_max_right _ _).trans hX)
  obtain ⟨hXu, hUX⟩ := hT (2 * X) (by linarith [le_max_left T 1])
  refine ⟨(∫ t in Ioc 0 (2 * X), |U t|) / (X * (m / 2 * U (2 * X))), ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hx0 : 0 < x := hX0.trans_le hx.1
  -- `U x ≥ (m / 2) U (2 X)`, from the uniform convergence at `2 X`, with `s = x / (2 X)`.
  have hlow : m / 2 * U (2 * X) ≤ U x := by
    have hs : x / (2 * X) ∈ Icc (2⁻¹ : ℝ) 1 :=
      ⟨by rw [le_div_iff₀ (by positivity)]; linarith [hx.1], (div_le_one (by positivity)).2 hx.2⟩
    have hd := hXu _ hs
    have hms : m ≤ (x / (2 * X)) ^ ρ := hmin hs
    rw [mul_div_cancel₀ x (by positivity : 2 * X ≠ 0), Real.dist_eq, abs_sub_lt_iff] at hd
    exact ((lt_div_iff₀ hUX).1 (by linarith [hd.1])).le
  have hmU : 0 < m / 2 * U (2 * X) := mul_pos (half_pos hm) hUX
  dsimp only
  rw [abs_div, abs_of_pos (mul_pos hx0 (hmU.trans_le hlow))]
  exact div_le_div₀ (setIntegral_nonneg measurableSet_Ioc fun t _ ↦ abs_nonneg (U t))
    (abs_integral_le_integral_abs.trans (setIntegral_mono_set (hint _ (by positivity)).abs
      (ae_of_all _ fun t ↦ abs_nonneg (U t)) (Eventually.of_forall (Ioc_subset_Ioc_right hx.2))))
    (mul_pos hX0 hmU) (mul_le_mul hx.1 hlow hmU.le hx0.le)

/-- For `U ≥ 0` regularly varying with index `-1` and integrable on every `(0, x]`, the ratio
`(∫_0^x U) / (x U x)` tends to `∞`. -/
private theorem IsRegularlyVarying.tendsto_integral_div_atTop {U : ℝ → ℝ}
    (h : IsRegularlyVarying (-1) U) (hU0 : ∀ x > 0, 0 ≤ U x)
    (hint : ∀ x > 0, IntegrableOn U (Ioc 0 x)) :
    Tendsto (fun x ↦ (∫ t in Ioc 0 x, U t) / (x * U x)) atTop atTop := by
  have hloc : LocallyIntegrableOn U (Ioi 0) := fun x hx ↦
    ⟨_, mem_nhdsWithin_of_mem_nhds (Ioc_mem_nhds hx (lt_add_one x)), hint _ (add_pos hx one_pos)⟩
  refine tendsto_atTop.2 fun K ↦ ?_
  -- With `δ = exp (-(K' + 1))`, `K' = max K 0`, the integral `∫_δ^1 s⁻¹ ds` is `K' + 1`.
  set K' := max K 0
  have hval : ∫ s in Real.exp (-(K' + 1))..1, s ^ (-1 : ℝ) = K' + 1 := by
    simp_rw [Real.rpow_neg_one]
    rw [integral_inv_of_pos (Real.exp_pos _) one_pos, one_div, Real.log_inv, Real.log_exp,
      neg_neg]
  have hlim := h.tendsto_intervalIntegral_div hloc (Real.exp_pos (-(K' + 1))) one_pos
  rw [hval] at hlim
  filter_upwards [hlim.eventually (lt_mem_nhds (lt_add_one K')), eventually_gt_atTop 0,
    h.eventually_pos] with x hK hx hUx
  have hδ : x * Real.exp (-(K' + 1)) ≤ x :=
    mul_le_of_le_one_right hx.le (Real.exp_le_one_iff.2 (by linarith [le_max_right K 0]))
  refine (le_max_left K 0).trans (hK.le.trans (div_le_div_of_nonneg_right ?_ (mul_pos hx hUx).le))
  rw [mul_one, integral_of_le hδ]
  exact setIntegral_mono_set (hint x hx)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ hU0 t ht.1)
    (Eventually.of_forall (Ioc_subset_Ioc_left (mul_pos hx (Real.exp_pos _)).le))

/-- Splitting `∫_0^x U` at `x / 2`: the ratio `φ x = (∫_0^x U) / (x U x)` satisfies
`φ x = (∫_{x / 2}^x U) / (x U x) + (U (x / 2) / U x / 2) φ (x / 2)`. -/
private theorem integral_div_eq_add {U : ℝ → ℝ} (hint : ∀ x > 0, IntegrableOn U (Ioc 0 x))
    {x : ℝ} (hx : 0 < x) (hUx2 : U (x / 2) ≠ 0) :
    (∫ t in Ioc 0 x, U t) / (x * U x) = (∫ t in x / 2..x, U t) / (x * U x) +
      U (x / 2) / U x / 2 * ((∫ t in Ioc 0 (x / 2), U t) / (x / 2 * U (x / 2))) := by
  have hx2 : 0 < x / 2 := half_pos hx
  rw [← integral_of_le hx.le, ← integral_of_le hx2.le, ← integral_add_adjacent_intervals
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx2.le).2 (hint _ hx2))
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (half_le_self hx.le)).2
      ((hint x hx).mono_set (Ioc_subset_Ioc_left hx2.le)))]
  rcases eq_or_ne (U x) 0 with hUx | hUx
  · simp [hUx]
  field_simp
  ring

/-- For `U` regularly varying with index `ρ > -1` and integrable on every `(0, x]`, the ratio
`(∫_0^x U) / (x U x)` tends to `1 / (ρ + 1)`. -/
private theorem IsRegularlyVarying.tendsto_integral_div_of_neg_one_lt {ρ : ℝ} {U : ℝ → ℝ}
    (h : IsRegularlyVarying ρ U) (hρ : -1 < ρ)
    (hint : ∀ x > 0, IntegrableOn U (Ioc 0 x)) :
    Tendsto (fun x ↦ (∫ t in Ioc 0 x, U t) / (x * U x)) atTop (𝓝 (ρ + 1)⁻¹) := by
  have hloc : LocallyIntegrableOn U (Ioi 0) := fun x hx ↦
    ⟨_, mem_nhdsWithin_of_mem_nhds (Ioc_mem_nhds hx (lt_add_one x)), hint _ (add_pos hx one_pos)⟩
  set φ := fun x ↦ (∫ t in Ioc 0 x, U t) / (x * U x) with hφ
  set a := ρ + 1 with ha_def
  have ha : 0 < a := by linarith
  set c := ∫ s in (2⁻¹ : ℝ)..1, s ^ ρ with hc_def
  set d : ℝ := 2⁻¹ ^ a with hd_def
  have hd1 : d < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) ha
  have hcd : c + d * a⁻¹ = a⁻¹ := by
    rw [hc_def, hd_def, ha_def, integral_rpow (Or.inl hρ), Real.one_rpow]
    field_simp
    ring
  -- The two coefficients of the splitting converge to `c` and `d`.
  have hA : Tendsto (fun x ↦ (∫ t in x / 2..x, U t) / (x * U x)) atTop (𝓝 c) := by
    simpa only [div_eq_mul_inv, mul_one] using
      h.tendsto_intervalIntegral_div hloc (by norm_num : (0 : ℝ) < 2⁻¹) one_pos
  have hD : Tendsto (fun x ↦ U (x / 2) / U x / 2) atTop (𝓝 d) := by
    have hd2 : d = 2⁻¹ ^ ρ / 2 := by
      rw [hd_def, ha_def, Real.rpow_add_one (by norm_num), div_eq_mul_inv]
    rw [hd2]
    simpa only [div_eq_mul_inv] using (h.tendsto_div 2⁻¹ (by norm_num)).div_const 2
  have hδ : Tendsto (fun x ↦ |(∫ t in x / 2..x, U t) / (x * U x) - c| +
      |U (x / 2) / U x / 2 - d| * a⁻¹) atTop (𝓝 0) := by
    simpa using (hA.sub_const c).abs.add ((hD.sub_const d).abs.mul_const a⁻¹)
  have hrec : ∀ᶠ x in atTop, |φ x - a⁻¹| ≤ (|(∫ t in x / 2..x, U t) / (x * U x) - c| +
      |U (x / 2) / U x / 2 - d| * a⁻¹) + (1 + d) / 2 * |φ (x / 2) - a⁻¹| := by
    filter_upwards [eventually_gt_atTop 0, h.eventually_pos,
      (tendsto_id.atTop_div_const two_pos).eventually h.eventually_pos,
      hD.eventually (gt_mem_nhds (by linarith : d < (1 + d) / 2))] with x hx hUx hUx2 hDx
    have hD0 : 0 ≤ U (x / 2) / U x / 2 := div_nonneg (div_nonneg hUx2.le hUx.le) zero_le_two
    simp only [hφ]
    rw [integral_div_eq_add hint hx hUx2.ne']
    calc _ = |((∫ t in x / 2..x, U t) / (x * U x) - c) + (U (x / 2) / U x / 2 - d) * a⁻¹ +
          U (x / 2) / U x / 2 * ((∫ t in Ioc 0 (x / 2), U t) / (x / 2 * U (x / 2)) - a⁻¹)| := by
          congr 1
          linear_combination hcd
      _ ≤ _ := (abs_add_three _ _ _).trans_eq (by
          rw [abs_mul, abs_mul, abs_of_pos (inv_pos.2 ha), abs_of_nonneg hD0])
      _ ≤ _ := by gcongr
  have hbdd : ∀ᶠ X in atTop, BddAbove ((fun x ↦ |φ x - a⁻¹|) '' Icc X (2 * X)) := by
    filter_upwards [h.eventually_bddAbove_abs_integral_div] with X ⟨B, hB⟩
    refine ⟨B + a⁻¹, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hφB : |φ x| ≤ B := hB ⟨x, hx, rfl⟩
    calc |φ x - a⁻¹| ≤ |φ x| + |a⁻¹| := abs_sub _ _
      _ ≤ B + a⁻¹ := by rw [abs_of_pos (inv_pos.2 ha)]; linarith
  have he := tendsto_zero_of_le_add_mul_half (by linarith : (1 + d) / 2 < 1)
    (Eventually.of_forall fun x ↦ abs_nonneg (φ x - a⁻¹)) hδ hrec hbdd
  exact tendsto_iff_dist_tendsto_zero.2 (by simpa only [Real.dist_eq] using he)

/-- **Karamata's theorem.** If `U ≥ 0` is regularly varying with index `ρ ≥ -1` and integrable on
every `(0, x]`, then `x ↦ ∫_0^x U` is regularly varying with index `ρ + 1`, and
`x U x / ∫_0^x U → ρ + 1` as `x → ∞` (Resnick, Theorem 2.1(a)). For `ρ = -1` the integral is
slowly varying. -/
theorem IsRegularlyVarying.integral {ρ : ℝ} {U : ℝ → ℝ} (h : IsRegularlyVarying ρ U)
    (hρ : -1 ≤ ρ) (hU0 : ∀ x > 0, 0 ≤ U x) (hint : ∀ x > 0, IntegrableOn U (Ioc 0 x)) :
    IsRegularlyVarying (ρ + 1) (fun x ↦ ∫ t in Ioc 0 x, U t) ∧
      Tendsto (fun x ↦ x * U x / ∫ t in Ioc 0 x, U t) atTop (𝓝 (ρ + 1)) := by
  -- The ratio `x U x / ∫_0^x U` is the reciprocal of `(∫_0^x U) / (x U x)`.
  have hψ : Tendsto (fun x ↦ x * U x / ∫ t in Ioc 0 x, U t) atTop (𝓝 (ρ + 1)) := by
    refine Tendsto.congr (fun x ↦ inv_div _ _) ?_
    rcases hρ.lt_or_eq with hρ | rfl
    · simpa using (h.tendsto_integral_div_of_neg_one_lt hρ hint).inv₀ (inv_ne_zero (by linarith))
    · rw [neg_add_cancel]
      exact (h.tendsto_integral_div_atTop hU0 hint).inv_tendsto_atTop
  have hloc : LocallyIntegrableOn U (Ioi 0) := fun x hx ↦
    ⟨_, mem_nhdsWithin_of_mem_nhds (Ioc_mem_nhds hx (lt_add_one x)), hint _ (add_pos hx one_pos)⟩
  have hii : ∀ x > 0, IntervalIntegrable U volume 0 x := fun x hx ↦
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le).2 (hint x hx)
  -- The integral is eventually positive, since `(∫_{x / 2}^x U) / (x U x) → ∫_{1/2}^1 s ^ ρ > 0`.
  have hGpos : ∀ᶠ x in atTop, 0 < ∫ t in Ioc 0 x, U t := by
    have hc : 0 < ∫ s in (2⁻¹ : ℝ)..1, s ^ ρ := intervalIntegral_pos_of_pos_on
      (intervalIntegrable_rpow (Or.inr (by norm_num [mem_uIcc])))
      (fun s hs ↦ Real.rpow_pos_of_pos ((by norm_num : (0 : ℝ) < 2⁻¹).trans hs.1) ρ)
      (by norm_num)
    filter_upwards [(h.tendsto_intervalIntegral_div hloc (by norm_num) one_pos).eventually
      (eventually_gt_nhds hc), eventually_gt_atTop 0, h.eventually_pos] with x hA hx hUx
    rw [mul_one, div_pos_iff_of_pos_right (mul_pos hx hUx), integral_of_le (by linarith)] at hA
    exact hA.trans_le (setIntegral_mono_set (hint x hx)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ hU0 t ht.1)
      (Eventually.of_forall (Ioc_subset_Ioc_left (by linarith))))
  refine ⟨⟨hGpos, fun x hx ↦ ?_⟩, hψ⟩
  -- `G (t x) / G t = 1 + ((∫_t^{t x} U) / (t U t)) (t U t / G t) → 1 + (∫_1^x s ^ ρ) (ρ + 1)`.
  have hval : 1 + (∫ s in (1 : ℝ)..x, s ^ ρ) * (ρ + 1) = x ^ (ρ + 1) := by
    rcases eq_or_ne ρ (-1) with rfl | hne
    · simp
    · rw [integral_rpow (Or.inr ⟨hne, fun h0 ↦ (lt_min one_pos hx).not_ge h0.1⟩), Real.one_rpow,
        div_mul_cancel₀ _ fun h0 ↦ hne (by linarith)]
      ring
  have hlim := ((h.tendsto_intervalIntegral_div hloc one_pos hx).mul hψ).const_add 1
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0, h.eventually_pos, hGpos] with t ht hUt hGt
  have htx : 0 < t * x := mul_pos ht hx
  have hsplit : ∫ u in Ioc 0 (t * x), U u = (∫ u in Ioc 0 t, U u) + ∫ u in t * 1..t * x, U u := by
    rw [mul_one, ← integral_of_le ht.le, ← integral_of_le htx.le]
    exact (integral_add_adjacent_intervals (hii t ht) ((hii t ht).symm.trans (hii _ htx))).symm
  have := (mul_pos ht hUt).ne'
  rw [hsplit]
  field_simp

end TauCeti
