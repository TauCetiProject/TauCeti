/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Asymptotics.RegularVariation.Basic
public import TauCeti.MeasureTheory.Measure.Dirac
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Truncated second moments of slow variation

The *truncated second moment* of a measure `μ` on `ℝ` is `L₀ x = ∫_{[-x, x]} y² dμ`. By the
classical criterion, a nondegenerate law lies in the domain of attraction of the Gaussian law
exactly when `L₀` is slowly varying, that is, regularly varying with index `0`; this includes laws
with infinite variance, such as the symmetric Pareto law with `P(|ξ| > x) = x⁻²`, for which
`L₀ x = 2 log x` for `x ≥ 1`.

This file proves the two facts about such laws that the analysis of the Gaussian domain of
attraction uses (Kallenberg, Lemma 6.19).

* When `L₀` is slowly varying, the tails are negligible against it: for every `p < 2`,
  `x^{2-p} ∫_{|y| > x} |y|^p dμ / L₀ x → 0`. At `p = 0` this says
  `x² P(|ξ| > x) = o(L₀ x)`, and at `p = 1` it controls the truncated mean. This holds for every
  measure on `ℝ`, with no finiteness assumption.
* Slow variation of `L₀` does not depend on the centring: every translate of a nondegenerate law
  with slowly varying truncated second moment has slowly varying truncated second moment.

## Main definitions

* `TauCeti.truncSecondMoment μ x`: the truncated second moment `∫_{[-x, x]} y² dμ`.

## Main results

* `TauCeti.monotone_truncSecondMoment`, `TauCeti.tendsto_ofReal_truncSecondMoment`: the
  truncated second moment is nondecreasing and increases to the second moment `∫⁻ y² dμ`, which
  may be infinite.
* `TauCeti.tendsto_tail_div_truncSecondMoment`: if `L₀` is slowly varying, then
  `x^{2-p} ∫_{|y| > x} |y|^p dμ / L₀ x → 0` for every `p < 2`.
* `TauCeti.isRegularlyVarying_truncSecondMoment_map_sub`: if `μ` is a nondegenerate law with
  slowly varying `L₀`, the truncated second moment of the image of `μ` under `y ↦ y - c` is
  slowly varying for every `c`.

## Implementation notes

Slow variation is written `IsRegularlyVarying 0`. For the tails, choose `1 < r < 2^{2-p}`; slow
variation gives `L₀ (2 y) ≤ r L₀ y` for large `y`, hence `L₀ (2ᵏ x) ≤ rᵏ L₀ x`. On the shell
`2ᵏ x < |y| ≤ 2ᵏ⁺¹ x`, `|y|^p ≤ (2ᵏ x)^{p-2} y²`, so

  `x^{2-p} ∫_{|y| > x} |y|^p dμ / L₀ x ≤ ∑ₖ 2^{k(p-2)} (L₀ (2ᵏ⁺¹ x) - L₀ (2ᵏ x)) / L₀ x`.

Each term tends to `0` by slow variation and is at most `2^{k(p-2)} rᵏ⁺¹`, which is summable, so
the series tends to `0` by dominated convergence for series (Tannery's theorem).

For a translate, if the second moment is finite then both truncated second moments converge to
positive limits, positive by nondegeneracy. Otherwise `L₀ → ∞`; the truncated second moment of
the translate by `c` is `∫_{[c - x, c + x]} (y² - 2 c y + c²) dμ`, where the first term lies
between `L₀ (x / 2)` and `L₀ (2 x)`, the cross term is `o(L₀ x)` by `|y| ≤ M + y² / M` with
`M = √(L₀ x)`, and the last term is bounded. In both cases the two truncated second moments have
a positive limiting ratio, and `TauCeti.IsRegularlyVarying.of_tendsto_div` concludes.

## References

* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Probability Theory and Stochastic
  Modelling 99, Springer, 2021, Lemma 6.19, p. 140.
-/

public section

noncomputable section

open Filter Set MeasureTheory Topology

open scoped ENNReal

namespace TauCeti

/-- The **truncated second moment** `x ↦ ∫_{[-x, x]} y² dμ` of a measure `μ` on `ℝ`; it is `0`
for `x < 0`. -/
def truncSecondMoment (μ : Measure ℝ) (x : ℝ) : ℝ :=
  ∫ y in Icc (-x) x, y ^ 2 ∂μ

variable {μ : Measure ℝ}

/-- Unfolding `TauCeti.truncSecondMoment`. -/
theorem truncSecondMoment_def (μ : Measure ℝ) (x : ℝ) :
    truncSecondMoment μ x = ∫ y in Icc (-x) x, y ^ 2 ∂μ :=
  (rfl)

/-- The truncated second moment vanishes at negative levels, where the window is empty. -/
@[simp]
theorem truncSecondMoment_of_neg (μ : Measure ℝ) {x : ℝ} (hx : x < 0) :
    truncSecondMoment μ x = 0 := by
  rw [truncSecondMoment_def, Icc_eq_empty_of_lt (by linarith), Measure.restrict_empty,
    integral_zero_measure]

/-- The truncated second moment is nonnegative. -/
theorem truncSecondMoment_nonneg (μ : Measure ℝ) (x : ℝ) : 0 ≤ truncSecondMoment μ x :=
  integral_nonneg fun y ↦ sq_nonneg y

private theorem integrableOn_sq_Icc [IsFiniteMeasureOnCompacts μ] (a b : ℝ) :
    IntegrableOn (fun y : ℝ ↦ y ^ 2) (Icc a b) μ :=
  (continuous_pow 2).continuousOn.integrableOn_compact isCompact_Icc

/-- A positive truncated second moment at `b` is the integral of an integrable function. -/
private theorem integrableOn_sq_Icc_of_pos {b : ℝ} (hb : 0 < truncSecondMoment μ b) :
    IntegrableOn (fun y : ℝ ↦ y ^ 2) (Icc (-b) b) μ := by
  by_contra h
  rw [truncSecondMoment_def, integral_undef h] at hb
  exact hb.false

/-- The truncated second moment is nondecreasing up to any `b` at which `y²` is integrable on
`[-b, b]`. -/
private theorem truncSecondMoment_le_of_integrableOn {a b : ℝ} (hab : a ≤ b)
    (hb : IntegrableOn (fun y : ℝ ↦ y ^ 2) (Icc (-b) b) μ) :
    truncSecondMoment μ a ≤ truncSecondMoment μ b :=
  setIntegral_mono_set hb (Eventually.of_forall fun y ↦ sq_nonneg y)
    (Eventually.of_forall fun _ hy ↦ Icc_subset_Icc (neg_le_neg hab) hab hy)

/-- The truncated second moment is nondecreasing. -/
theorem monotone_truncSecondMoment [IsFiniteMeasureOnCompacts μ] :
    Monotone (truncSecondMoment μ) := fun _ _ hab ↦
  truncSecondMoment_le_of_integrableOn hab (integrableOn_sq_Icc _ _)

/-- The truncated second moment as a lower Lebesgue integral. -/
theorem ofReal_truncSecondMoment [IsFiniteMeasureOnCompacts μ] (x : ℝ) :
    ENNReal.ofReal (truncSecondMoment μ x) = ∫⁻ y in Icc (-x) x, ENNReal.ofReal (y ^ 2) ∂μ :=
  ofReal_integral_eq_lintegral_ofReal (integrableOn_sq_Icc _ _)
    (Eventually.of_forall fun y ↦ sq_nonneg y)

/-- The truncated second moment increases to the second moment `∫⁻ y² dμ`, which may be
infinite. -/
theorem tendsto_ofReal_truncSecondMoment [IsFiniteMeasureOnCompacts μ] :
    Tendsto (fun x ↦ ENNReal.ofReal (truncSecondMoment μ x)) atTop
      (𝓝 (∫⁻ y, ENNReal.ofReal (y ^ 2) ∂μ)) := by
  have hmono : Monotone fun x : ℝ ↦ Icc (-x) x := fun _ _ hab ↦ Icc_subset_Icc (neg_le_neg hab) hab
  have hU : ⋃ x : ℝ, Icc (-x) x = univ :=
    eq_univ_of_forall fun y ↦ mem_iUnion.2 ⟨|y|, abs_le.1 le_rfl⟩
  have := tendsto_measure_iUnion_atTop (μ := μ.withDensity fun y ↦ ENNReal.ofReal (y ^ 2)) hmono
  rw [hU, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at this
  refine this.congr fun x ↦ ?_
  rw [Function.comp_apply, withDensity_apply _ measurableSet_Icc, ofReal_truncSecondMoment]

/-- The truncated second moment of a translate: the image of `μ` under `y ↦ y - c` has truncated
second moment `∫_{[c - x, c + x]} (y - c)² dμ`. -/
theorem truncSecondMoment_map_sub (μ : Measure ℝ) (c x : ℝ) :
    truncSecondMoment (μ.map (· - c)) x = ∫ y in Icc (c - x) (c + x), (y - c) ^ 2 ∂μ := by
  have he : MeasurableEmbedding (· - c : ℝ → ℝ) := (MeasurableEquiv.subRight c).measurableEmbedding
  rw [truncSecondMoment_def, he.setIntegral_map, preimage_sub_const_Icc, neg_add_eq_sub,
    add_comm x c]

/-! ### Tails under slow variation -/

/-- The mass of `y²` on the shell `a < |y| ≤ b` is the increment of the truncated second
moment. -/
private theorem lintegral_shell_eq {a b : ℝ} (hab : a ≤ b)
    (hb : IntegrableOn (fun y : ℝ ↦ y ^ 2) (Icc (-b) b) μ) :
    ∫⁻ y in Icc (-b) b \ Icc (-a) a, ENNReal.ofReal (y ^ 2) ∂μ =
      ENNReal.ofReal (truncSecondMoment μ b - truncSecondMoment μ a) := by
  rw [truncSecondMoment_def, truncSecondMoment_def,
    ← setIntegral_sdiff measurableSet_Icc hb (Icc_subset_Icc (neg_le_neg hab) hab),
    ofReal_integral_eq_lintegral_ofReal (hb.mono_set sdiff_subset)
      (Eventually.of_forall fun y ↦ sq_nonneg y)]

/-- A point beyond `x > 0` lies in a dyadic shell `x 2ᵏ < t ≤ x 2ᵏ⁺¹`. -/
private theorem exists_mul_two_pow_lt_le {x t : ℝ} (hx : 0 < x) (ht : x < t) :
    ∃ k : ℕ, x * 2 ^ k < t ∧ t ≤ x * 2 ^ (k + 1) := by
  classical
  have hex : ∃ n : ℕ, t ≤ x * 2 ^ n := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (t / x) one_lt_two
    exact ⟨n, by rw [div_lt_iff₀ hx] at hn; linarith⟩
  have hn0 : Nat.find hex ≠ 0 := by
    intro h0
    have := Nat.find_spec hex
    rw [h0, pow_zero, mul_one] at this
    linarith
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  have hspec := Nat.find_spec hex
  rw [hk] at hspec
  exact ⟨k, lt_of_not_ge (Nat.find_min hex (by omega)), hspec⟩

/-- Iterating a doubling bound `L (2 y) ≤ r L y`, valid beyond `x₀ > 0`, gives
`L (x 2ᵏ) ≤ rᵏ L x` for `x ≥ x₀`. -/
private theorem le_pow_mul_of_le_mul {L : ℝ → ℝ} {r x₀ x : ℝ} (h₀ : 0 < x₀) (hr : 0 ≤ r)
    (h : ∀ y ≥ x₀, L (y * 2) ≤ r * L y) (hx : x₀ ≤ x) (k : ℕ) :
    L (x * 2 ^ k) ≤ r ^ k * L x := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hxk : x₀ ≤ x * 2 ^ k :=
      hx.trans (le_mul_of_one_le_right (h₀.le.trans hx) (one_le_pow₀ one_le_two))
    calc L (x * 2 ^ (k + 1)) = L (x * 2 ^ k * 2) := by rw [pow_succ, mul_assoc]
      _ ≤ r * L (x * 2 ^ k) := h _ hxk
      _ ≤ r * (r ^ k * L x) := mul_le_mul_of_nonneg_left ih hr
      _ = r ^ (k + 1) * L x := by ring

/-- On the dyadic shell `x 2ᵏ < |y|`, `|y|^p ≤ (2^{p-2})ᵏ x^{p-2} y²` for `p ≤ 2`. -/
private theorem rpow_abs_le_of_mul_two_pow_lt {p x y : ℝ} {k : ℕ} (hp : p ≤ 2) (hx : 0 < x)
    (hy : x * 2 ^ k < |y|) : |y| ^ p ≤ ((2 : ℝ) ^ (p - 2)) ^ k * x ^ (p - 2) * y ^ 2 := by
  have hy0 : 0 < |y| := (by positivity : (0 : ℝ) < x * 2 ^ k).trans hy
  have h2k : ((2 : ℝ) ^ k) ^ (p - 2) = ((2 : ℝ) ^ (p - 2)) ^ k := by
    rw [← Real.rpow_natCast_mul zero_le_two, ← Real.rpow_mul_natCast zero_le_two, mul_comm]
  calc |y| ^ p = |y| ^ (p - 2) * |y| ^ (2 : ℝ) := by rw [← Real.rpow_add hy0]; ring_nf
    _ ≤ (x * 2 ^ k) ^ (p - 2) * |y| ^ (2 : ℝ) :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos (by positivity) hy.le
          (by linarith)) (by positivity)
    _ = ((2 : ℝ) ^ (p - 2)) ^ k * x ^ (p - 2) * y ^ 2 := by
        rw [Real.mul_rpow hx.le (by positivity), h2k, Real.rpow_two, sq_abs]
        ring

/-- For a slowly varying `U` and `r > 1`, eventually `U (x 2ᵏ) > 0` and `U (x 2ᵏ) ≤ rᵏ U x` for
every `k`. -/
private theorem eventually_le_pow_mul_of_isRegularlyVarying_zero {U : ℝ → ℝ}
    (hU : IsRegularlyVarying 0 U) {r : ℝ} (hr : 1 < r) :
    ∀ᶠ x in atTop, (∀ k : ℕ, 0 < U (x * 2 ^ k)) ∧ ∀ k : ℕ, U (x * 2 ^ k) ≤ r ^ k * U x := by
  obtain ⟨x₀, hx₀⟩ := (hU.eventually_pos.and ((hU.tendsto_div 2 two_pos).eventually
    (gt_mem_nhds (show (2 : ℝ) ^ (0 : ℝ) < r by rwa [Real.rpow_zero])))).exists_forall_of_atTop
  have hdouble : ∀ y ≥ max x₀ 1, U (y * 2) ≤ r * U y := fun y hy ↦ by
    have := hx₀ y ((le_max_left _ _).trans hy)
    exact ((div_lt_iff₀ this.1).1 this.2).le
  filter_upwards [eventually_ge_atTop (max x₀ 1)] with x hx
  refine ⟨fun k ↦ (hx₀ _ ((le_max_left _ _).trans (hx.trans ?_))).1,
    le_pow_mul_of_le_mul (lt_max_of_lt_right one_pos) (by linarith) hdouble hx⟩
  exact le_mul_of_one_le_right ((lt_max_of_lt_right one_pos).le.trans hx)
    (one_le_pow₀ one_le_two)

/-- The dyadic-shell bound
`x^{2-p} ∫_{|y| > x} |y|^p dμ ≤ ∑ₖ (2^{p-2})ᵏ (L₀ (x 2ᵏ⁺¹) - L₀ (x 2ᵏ))` for `x > 0`, `p ≤ 2`. -/
private theorem ofReal_rpow_mul_lintegral_tail_le {p x : ℝ} (hp : p ≤ 2) (hx : 0 < x)
    (hpos : ∀ k : ℕ, 0 < truncSecondMoment μ (x * 2 ^ k)) :
    ENNReal.ofReal (x ^ (2 - p)) * ∫⁻ y in {y | x < |y|}, ENNReal.ofReal (|y| ^ p) ∂μ ≤
      ∑' k : ℕ, ENNReal.ofReal (((2 : ℝ) ^ (p - 2)) ^ k *
        (truncSecondMoment μ (x * 2 ^ (k + 1)) - truncSecondMoment μ (x * 2 ^ k))) := by
  set L := truncSecondMoment μ
  set q : ℝ := 2 ^ (p - 2)
  have hmono (k : ℕ) : x * 2 ^ k ≤ x * 2 ^ (k + 1) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two k.le_succ) hx.le
  have hcover : {y : ℝ | x < |y|} ⊆ ⋃ k : ℕ,
      Icc (-(x * 2 ^ (k + 1))) (x * 2 ^ (k + 1)) \ Icc (-(x * 2 ^ k)) (x * 2 ^ k) := by
    intro y hy
    obtain ⟨k, hk1, hk2⟩ := exists_mul_two_pow_lt_le hx hy
    exact mem_iUnion.2 ⟨k, abs_le.1 hk2, fun h ↦ hk1.not_ge (abs_le.2 h)⟩
  have hshell (k : ℕ) : ∫⁻ y in Icc (-(x * 2 ^ (k + 1))) (x * 2 ^ (k + 1)) \
        Icc (-(x * 2 ^ k)) (x * 2 ^ k), ENNReal.ofReal (|y| ^ p) ∂μ ≤
      ENNReal.ofReal (q ^ k * x ^ (p - 2)) *
        ENNReal.ofReal (L (x * 2 ^ (k + 1)) - L (x * 2 ^ k)) := by
    rw [← lintegral_shell_eq (hmono k) (integrableOn_sq_Icc_of_pos (hpos (k + 1))),
      ← lintegral_const_mul _ (by fun_prop)]
    refine setLIntegral_mono (by fun_prop) fun y hy ↦ ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (rpow_abs_le_of_mul_two_pow_lt hp hx ?_)
    exact lt_of_not_ge fun h ↦ hy.2 (abs_le.1 h)
  have hxx : x ^ (2 - p) * x ^ (p - 2) = 1 := by
    rw [← Real.rpow_add hx]; norm_num
  calc ENNReal.ofReal (x ^ (2 - p)) * ∫⁻ y in {y | x < |y|}, ENNReal.ofReal (|y| ^ p) ∂μ
      ≤ ENNReal.ofReal (x ^ (2 - p)) * ∑' k : ℕ, ENNReal.ofReal (q ^ k * x ^ (p - 2)) *
          ENNReal.ofReal (L (x * 2 ^ (k + 1)) - L (x * 2 ^ k)) := by
        gcongr
        exact (lintegral_mono_set hcover).trans
          ((lintegral_iUnion_le _ _).trans (tsum_le_tsum hshell))
    _ = ∑' k : ℕ, ENNReal.ofReal (q ^ k * (L (x * 2 ^ (k + 1)) - L (x * 2 ^ k))) := by
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun k ↦ ?_
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        linear_combination (q ^ k * (L (x * 2 ^ (k + 1)) - L (x * 2 ^ k))) * hxx

/-- For a slowly varying truncated second moment `L₀` and `0 ≤ q < 1`, the series
`∑ₖ qᵏ (L₀ (x 2ᵏ⁺¹) - L₀ (x 2ᵏ)) / L₀ x` tends to `0`: each term does, and the terms are
dominated by `r (q r)ᵏ` for some `r > 1` with `q r < 1`. -/
private theorem tendsto_tsum_ofReal_increment_div
    (hL : IsRegularlyVarying 0 (truncSecondMoment μ)) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Tendsto (fun x ↦ (∑' k : ℕ, ENNReal.ofReal (q ^ k *
      (truncSecondMoment μ (x * 2 ^ (k + 1)) - truncSecondMoment μ (x * 2 ^ k)))) /
        ENNReal.ofReal (truncSecondMoment μ x)) atTop (𝓝 0) := by
  set L := truncSecondMoment μ
  have hr1 : 1 < 2 / (1 + q) := by rw [lt_div_iff₀ (by linarith)]; linarith
  have hqr : q * (2 / (1 + q)) < 1 := by rw [mul_div_assoc', div_lt_one (by linarith)]; linarith
  set f : ℝ → ℕ → ℝ := fun x k ↦ q ^ k * ((L (x * 2 ^ (k + 1)) - L (x * 2 ^ k)) / L x)
  have hfb : ∀ᶠ x in atTop, 0 < L x ∧ ∀ k, 0 ≤ f x k ∧
      f x k ≤ 2 / (1 + q) * (q * (2 / (1 + q))) ^ k := by
    filter_upwards [eventually_le_pow_mul_of_isRegularlyVarying_zero hL hr1,
      eventually_ge_atTop 0] with x ⟨hposk, hpow⟩ hx
    have hLx : 0 < L x := by simpa using hposk 0
    refine ⟨hLx, fun k ↦ ⟨?_, ?_⟩⟩
    · have := truncSecondMoment_le_of_integrableOn
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two k.le_succ) hx)
        (integrableOn_sq_Icc_of_pos (hposk (k + 1)))
      exact mul_nonneg (pow_nonneg hq0 k) (div_nonneg (sub_nonneg.2 this) hLx.le)
    calc f x k ≤ q ^ k * (L (x * 2 ^ (k + 1)) / L x) := by
          simp only [f]
          gcongr
          exact sub_le_self _ (truncSecondMoment_nonneg μ _)
      _ ≤ q ^ k * (2 / (1 + q)) ^ (k + 1) := by
          gcongr
          exact (div_le_iff₀ hLx).2 (hpow (k + 1))
      _ = 2 / (1 + q) * (q * (2 / (1 + q))) ^ k := by ring
  have hsum := (summable_geometric_of_lt_one (by positivity) hqr).mul_left (2 / (1 + q))
  have hf : Tendsto (fun x ↦ ∑' k, f x k) atTop (𝓝 0) := by
    have := tendsto_tsum_of_dominated_convergence (𝓕 := atTop) (f := f) (g := fun _ ↦ (0 : ℝ))
      hsum (fun k ↦ ?_) ?_
    · simpa using this
    · have h1 := hL.tendsto_div (2 ^ (k + 1)) (by positivity)
      have h2 := hL.tendsto_div (2 ^ k) (by positivity)
      rw [Real.rpow_zero] at h1 h2
      have := (h1.sub h2).const_mul (q ^ k)
      rw [sub_self, mul_zero] at this
      exact this.congr fun x ↦ by simp only [f, sub_div]
    · filter_upwards [hfb] with x hx k
      rw [Real.norm_of_nonneg (hx.2 k).1]
      exact (hx.2 k).2
  have h0 : Tendsto (fun x ↦ ENNReal.ofReal (∑' k, f x k)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal hf
  refine h0.congr' ?_
  filter_upwards [hfb] with x hx
  rw [ENNReal.ofReal_tsum_of_nonneg (fun k ↦ (hx.2 k).1)
    (hsum.of_nonneg_of_le (fun k ↦ (hx.2 k).1) (fun k ↦ (hx.2 k).2)), div_eq_mul_inv,
    ← ENNReal.tsum_mul_right]
  refine tsum_congr fun k ↦ ?_
  rw [← div_eq_mul_inv, ← ENNReal.ofReal_div_of_pos hx.1, mul_div_assoc]

/-- **Tails under a slowly varying truncated second moment.** If the truncated second moment
`L₀` of `μ` is slowly varying, then `x^{2-p} ∫_{|y| > x} |y|^p dμ = o(L₀ x)` for every `p < 2`.
At `p = 0` this is `x² μ {|y| > x} = o(L₀ x)`. -/
theorem tendsto_tail_div_truncSecondMoment
    (hL : IsRegularlyVarying 0 (truncSecondMoment μ)) {p : ℝ} (hp : p < 2) :
    Tendsto (fun x ↦ ENNReal.ofReal (x ^ (2 - p)) *
        (∫⁻ y in {y | x < |y|}, ENNReal.ofReal (|y| ^ p) ∂μ) /
          ENNReal.ofReal (truncSecondMoment μ x)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_tsum_ofReal_increment_div hL (by positivity)
      (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith : p - 2 < 0)))
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [eventually_le_pow_mul_of_isRegularlyVarying_zero hL one_lt_two,
    eventually_gt_atTop 0] with x hx hx0
  exact ENNReal.div_le_div_right (ofReal_rpow_mul_lintegral_tail_le hp.le hx0 hx.1) _

/-! ### Translates -/

/-- A nondegenerate law has positive second moment about every point. -/
private theorem lintegral_ofReal_sub_sq_ne_zero [IsProbabilityMeasure μ] (hμ : ¬ IsDegenerate μ)
    (c : ℝ) : ∫⁻ y, ENNReal.ofReal ((y - c) ^ 2) ∂μ ≠ 0 := by
  intro h
  rw [lintegral_eq_zero_iff (by fun_prop)] at h
  have hc : ∀ᵐ y ∂μ, y ∈ (({c} : Finset ℝ) : Set ℝ) := by
    filter_upwards [h] with y hy
    have hy : (y - c) ^ 2 ≤ 0 := ENNReal.ofReal_eq_zero.1 hy
    simpa [sub_eq_zero] using (pow_eq_zero_iff two_ne_zero).1 (le_antisymm hy (sq_nonneg _))
  have h1 : μ {c} = 1 := (prob_compl_eq_zero_iff (measurableSet_singleton c)).1
    (ae_iff.1 (by simpa using hc))
  refine hμ (isDegenerate_iff.2 ⟨c, ?_⟩)
  rw [Measure.ae_mem_finset_iff.1 hc, Finset.sum_singleton, h1, one_smul]

/-- With finite second moment, the truncated second moments of a nondegenerate law and of its
translate converge to positive limits, so their ratio has a positive limit. -/
private theorem exists_tendsto_truncSecondMoment_map_sub_div_of_ne_top [IsProbabilityMeasure μ]
    (hμ : ¬ IsDegenerate μ) (h2 : ∫⁻ y, ENNReal.ofReal (y ^ 2) ∂μ ≠ ∞) (c : ℝ) :
    ∃ k > 0, Tendsto (fun x ↦ truncSecondMoment (μ.map (· - c)) x / truncSecondMoment μ x)
      atTop (𝓝 k) := by
  have hB : ∫⁻ y, ENNReal.ofReal (y ^ 2) ∂(μ.map (· - c)) =
      ∫⁻ y, ENNReal.ofReal ((y - c) ^ 2) ∂μ :=
    lintegral_map (by fun_prop) (by fun_prop)
  have hA0 : ∫⁻ y, ENNReal.ofReal (y ^ 2) ∂μ ≠ 0 := by
    simpa using lintegral_ofReal_sub_sq_ne_zero hμ 0
  have hB0 := hB ▸ lintegral_ofReal_sub_sq_ne_zero hμ c
  have hBtop : ∫⁻ y, ENNReal.ofReal (y ^ 2) ∂(μ.map (· - c)) ≠ ∞ := by
    rw [hB]
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal 2 * ∫⁻ y, ENNReal.ofReal (y ^ 2) ∂μ +
      ENNReal.ofReal (2 * c ^ 2) * μ univ) (by finiteness) ?_
    rw [← lintegral_const_mul _ (by fun_prop), ← lintegral_const, ← lintegral_add_right _
      measurable_const]
    refine lintegral_mono fun y ↦ ?_
    rw [← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (y + c)])
  have hlim {ν : Measure ℝ} [IsFiniteMeasure ν] (hν : ∫⁻ y, ENNReal.ofReal (y ^ 2) ∂ν ≠ ∞) :
      Tendsto (truncSecondMoment ν) atTop (𝓝 (∫⁻ y, ENNReal.ofReal (y ^ 2) ∂ν).toReal) := by
    have := (ENNReal.tendsto_toReal hν).comp (tendsto_ofReal_truncSecondMoment (μ := ν))
    simpa [Function.comp_def, ENNReal.toReal_ofReal (truncSecondMoment_nonneg _ _)] using this
  exact ⟨_, div_pos (ENNReal.toReal_pos hB0 hBtop) (ENNReal.toReal_pos hA0 h2),
    (hlim hBtop).div (hlim h2) (ENNReal.toReal_pos hA0 h2).ne'⟩

/-- The pointwise bound `|y| ≤ M + y² / M` for `M > 0`. -/
private theorem abs_le_add_sq_div {M : ℝ} (hM : 0 < M) (y : ℝ) : |y| ≤ M + y ^ 2 / M := by
  rcases le_or_gt |y| M with h | h
  · have := div_nonneg (sq_nonneg y) hM.le
    linarith
  · have : |y| ≤ y ^ 2 / M := by
      rw [le_div_iff₀ hM, ← sq_abs]
      nlinarith [abs_nonneg y]
    linarith

/-- With infinite second moment, the truncated second moment tends to `∞`. -/
private theorem tendsto_truncSecondMoment_atTop [IsFiniteMeasureOnCompacts μ]
    (h2 : ∫⁻ y, ENNReal.ofReal (y ^ 2) ∂μ = ∞) : Tendsto (truncSecondMoment μ) atTop atTop := by
  refine tendsto_atTop.2 fun M ↦ ?_
  have hM : ENNReal.ofReal M < ∫⁻ y, ENNReal.ofReal (y ^ 2) ∂μ := by
    rw [h2]; exact ENNReal.ofReal_lt_top
  filter_upwards [(tendsto_ofReal_truncSecondMoment (μ := μ)).eventually (lt_mem_nhds hM)]
    with x hx
  exact (ENNReal.ofReal_lt_ofReal_iff'.1 hx).1.le

/-- For a slowly varying truncated second moment `L₀`, the mass of `y²` on the shifted window
`[c - x, c + x]` is asymptotic to `L₀ x`: the window lies between `[-x / 2, x / 2]` and
`[-2 x, 2 x]`. -/
private theorem tendsto_setIntegral_sq_Icc_sub_add_div [IsFiniteMeasureOnCompacts μ]
    (hL : IsRegularlyVarying 0 (truncSecondMoment μ)) (c : ℝ) :
    Tendsto (fun x ↦ (∫ y in Icc (c - x) (c + x), y ^ 2 ∂μ) / truncSecondMoment μ x) atTop
      (𝓝 1) := by
  have h1 := hL.tendsto_div 2⁻¹ (by norm_num)
  have h2 := hL.tendsto_div 2 two_pos
  rw [Real.rpow_zero] at h1 h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2 ?_ ?_ <;>
  filter_upwards [hL.eventually_pos, eventually_ge_atTop (2 * |c|)] with x hx hxc <;>
  refine div_le_div_of_nonneg_right ?_ hx.le <;>
  refine setIntegral_mono_set (integrableOn_sq_Icc _ _)
    (Eventually.of_forall fun y ↦ sq_nonneg y) (Eventually.of_forall fun y hy ↦ ?_) <;>
  obtain ⟨hy1, hy2⟩ := hy <;>
  constructor <;> linarith [neg_abs_le c, le_abs_self c]

/-- Shifting the window changes the truncated second moment by at most
`(2 |c| M + c²) μ(ℝ) + (2 |c| / M) ∫_{[c - x, c + x]} y² dμ`, for every `M > 0`: the integrand
changes by `c² - 2 c y`, and `|y| ≤ M + y² / M`. -/
private theorem norm_truncSecondMoment_map_sub_sub_le [IsFiniteMeasure μ] {M : ℝ} (hM : 0 < M)
    (c x : ℝ) :
    ‖truncSecondMoment (μ.map (· - c)) x - ∫ y in Icc (c - x) (c + x), y ^ 2 ∂μ‖ ≤
      (2 * |c| * M + c ^ 2) * μ.real univ +
        2 * |c| / M * ∫ y in Icc (c - x) (c + x), y ^ 2 ∂μ := by
  rw [truncSecondMoment_map_sub, ← integral_sub ((by fun_prop : Continuous fun y : ℝ ↦
    (y - c) ^ 2).integrableOn_Icc) (integrableOn_sq_Icc _ _)]
  refine (norm_integral_le_of_norm_le ((by fun_prop : Continuous fun y : ℝ ↦
    2 * |c| * M + c ^ 2 + 2 * |c| / M * y ^ 2).integrableOn_Icc)
    (Eventually.of_forall fun y ↦ ?_)).trans ?_
  · have hy := abs_le_add_sq_div hM y
    rw [Real.norm_eq_abs, show (y - c) ^ 2 - y ^ 2 = c ^ 2 - 2 * c * y by ring]
    calc |c ^ 2 - 2 * c * y| ≤ c ^ 2 + 2 * |c| * |y| := by
          refine (abs_sub _ _).trans ?_
          rw [abs_of_nonneg (sq_nonneg c), abs_mul, abs_mul, abs_two]
      _ ≤ c ^ 2 + 2 * |c| * (M + y ^ 2 / M) := by gcongr
      _ = 2 * |c| * M + c ^ 2 + 2 * |c| / M * y ^ 2 := by ring
  · rw [integral_add (integrable_const _) ((integrableOn_sq_Icc _ _).const_mul _),
      setIntegral_const, integral_const_mul, smul_eq_mul, mul_comm]
    gcongr
    exacts [measure_ne_top μ univ, subset_univ _]

/-- With infinite second moment, the truncated second moment of a translate is asymptotic to that
of the law: the shift changes `∫_{[-x, x]} y² dμ` by a lower-order amount. -/
private theorem tendsto_truncSecondMoment_map_sub_div_of_eq_top [IsFiniteMeasure μ]
    (hL : IsRegularlyVarying 0 (truncSecondMoment μ))
    (h2 : ∫⁻ y, ENNReal.ofReal (y ^ 2) ∂μ = ∞) (c : ℝ) :
    Tendsto (fun x ↦ truncSecondMoment (μ.map (· - c)) x / truncSecondMoment μ x) atTop
      (𝓝 1) := by
  have hLtop := tendsto_truncSecondMoment_atTop h2
  have hAlim := tendsto_setIntegral_sq_Icc_sub_add_div hL c
  have hbound {M : ℝ} (hM : 0 < M) (x : ℝ) := norm_truncSecondMoment_map_sub_sub_le (μ := μ) hM c x
  set L := truncSecondMoment μ
  set A : ℝ → ℝ := fun x ↦ ∫ y in Icc (c - x) (c + x), y ^ 2 ∂μ
  set m := μ.real univ
  -- The difference of the two truncated second moments is `o(L x)`, by the bound with
  -- `M = √(L x)`.
  have hdiff : Tendsto (fun x ↦ (truncSecondMoment (μ.map (· - c)) x - A x) / L x) atTop
      (𝓝 0) := by
    have hlim : Tendsto (fun x ↦ (2 * |c| * m + 2 * |c| * (A x / L x)) * (√(L x))⁻¹ +
        c ^ 2 * m * (L x)⁻¹) atTop (𝓝 0) := by
      have hs := tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hLtop)
      have hi := tendsto_inv_atTop_zero.comp hLtop
      simpa using ((tendsto_const_nhds.add (hAlim.const_mul (2 * |c|))).mul hs).add
        (hi.const_mul (c ^ 2 * m))
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [hLtop.eventually_gt_atTop 0] with x hx
    have hM : 0 < √(L x) := Real.sqrt_pos.2 hx
    rw [norm_div, Real.norm_of_nonneg hx.le]
    refine (div_le_div_of_nonneg_right (hbound hM x) hx.le).trans_eq ?_
    have hLM : L x = √(L x) * √(L x) := (Real.mul_self_sqrt hx.le).symm
    set s := √(L x)
    rw [hLM]
    field_simp
    ring
  have hC := hAlim.add hdiff
  rw [add_zero] at hC
  exact hC.congr fun x ↦ by rw [← add_div, add_sub_cancel]

/-- **Translates of laws with slowly varying truncated second moment.** If `μ` is a nondegenerate
law whose truncated second moment is slowly varying, then so is the truncated second moment of
its image under `y ↦ y - c`, for every `c`. -/
theorem isRegularlyVarying_truncSecondMoment_map_sub [IsProbabilityMeasure μ]
    (hμ : ¬ IsDegenerate μ) (hL : IsRegularlyVarying 0 (truncSecondMoment μ)) (c : ℝ) :
    IsRegularlyVarying 0 (truncSecondMoment (μ.map (· - c))) := by
  by_cases h2 : ∫⁻ y, ENNReal.ofReal (y ^ 2) ∂μ = ∞
  · exact hL.of_tendsto_div (tendsto_truncSecondMoment_map_sub_div_of_eq_top hL h2 c) one_pos
  · obtain ⟨k, hk, hlim⟩ := exists_tendsto_truncSecondMoment_map_sub_div_of_ne_top hμ h2 c
    exact hL.of_tendsto_div hlim hk

end TauCeti
