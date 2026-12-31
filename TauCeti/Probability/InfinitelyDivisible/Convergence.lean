/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.InfinitelyDivisible.Representation
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Measure.LevyConvergence
import TauCeti.Analysis.Bochner.CharFun.Basic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Sinc
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.LocallyUniform
import TauCeti.MeasureTheory.Measure.LevyConvergence
import TauCeti.MeasureTheory.Measure.Portmanteau
import TauCeti.MeasureTheory.Measure.WithDensity
public import TauCeti.Probability.InfinitelyDivisible.Affine
public import TauCeti.MeasureTheory.Integral.TruncatedMoment
import TauCeti.Probability.InfinitelyDivisible.Existence

/-!
# Convergence of infinitely divisible laws through their triplets

Laws `μ n` with Lévy–Khintchine triplets `T n = (b n, σ² n, ν n)` converge weakly to a law with
triplet `T₀ = (b₀, σ₀², ν₀)`, whose Lévy measure does not charge `{|x| = 1}`, exactly when

* the Lévy measures converge away from the origin (`TauCeti.TendstoAwayFromZero`): the integrals
  of bounded continuous functions vanishing on a neighbourhood of `0` converge;
* the truncated second moments `σ² + ∫_{|x| ≤ 1} x² dν` (`TauCeti.LevyTriplet.truncVar`)
  converge;
* the drifts converge.

The proof runs through the finite measures `T.sincMeasure = (σ² / 6) δ₀ + (1 - sinc x) ν(dx)` of
`TauCeti.LevyTriplet.sincMeasure`. When `ν₀ {|x| = 1} = 0`, the first two conditions are equivalent
to weak convergence of these measures (`TauCeti.LevyTriplet.tendsto_sincFiniteMeasure_iff`): near
the origin `1 - sinc x` is `x² / 6` up to `o(x²)`, so there the sinc measures weigh a sixth of the
truncated second moment, while away from the origin they are the Lévy measures with a bounded
continuous density. Weak convergence of the laws gives locally uniform convergence of the
exponents, hence weak convergence of the sinc measures through their characteristic functions.
Conversely, every exponent is a drift term plus the integral of a bounded continuous kernel
against the sinc measure (`TauCeti.LevyTriplet.exponent_eq_integral_sincLevyKernel`), so weak
convergence of the sinc measures and of the drifts gives pointwise convergence of the
characteristic functions. The hypothesis on `{|x| = 1}` enters through both truncations at
level `1`: the truncated second moment `truncVar` needs convergence of the Lévy mass of
`{|x| > 1}`, and the drift truncation `x 1{|x| ≤ 1}` needs convergence of the Lévy masses of
`{x > 1}` and `{x < -1}`. These follow from the portmanteau theorem away from the origin
(`TauCeti.TendstoAwayFromZero.tendsto_measureReal_of_null_frontier`).

Convergence of the Lévy measures away from the origin follows from weak convergence of the laws
with no hypothesis on `{|x| = 1}`: after a dilation `x ↦ x / r`, with `r > 0` a radius whose
sphere the limit Lévy measure does not charge, the criterion above applies, and dilations
preserve convergence away from the origin.

## Main definitions

* `TauCeti.TendstoAwayFromZero ν ν₀`: the measures `ν n` converge to `ν₀` away from the origin.
* `TauCeti.LevyTriplet.truncVar T`: the truncated second moment `σ² + ∫_{[-1, 1]} x² dν`.

## Main results

* `TauCeti.TendstoAwayFromZero.tendsto_measureReal_of_null_frontier`: convergence away from the
  origin gives convergence of the masses of the continuity sets of the limit that stay away from
  the origin.
* `TauCeti.TendstoAwayFromZero.measure_sdiff_singleton_eq_zero_of_isOpen`: if the limit is
  finite on `{x | r ≤ |x|}` for every `r > 0`, an open set which is null for infinitely many of
  the measures is null for the limit, up to the origin.
* `TauCeti.TendstoAwayFromZero.tendsto_integral_abs_truncate_add_sub`: if measures `ν n` that are
  finite on `{1 / 2 ≤ |x|}` converge away from the origin to a limit that does not charge
  `{|x| = 1}`, then `∫ |truncate 1 (x + δ n) - (truncate 1 x + δ n)| dν n → 0` when `δ n → 0`.
* `TauCeti.tendstoAwayFromZero_map_mul_iff`: for `a ≠ 0`, convergence away from the origin is
  unchanged by the dilation `x ↦ a x`.
* `TauCeti.LevyTriplet.tendsto_sincFiniteMeasure_iff`: when `ν₀ {|x| = 1} = 0`, weak convergence
  of the sinc measures is convergence of the Lévy measures away from the origin together with
  convergence of the truncated second moments.
* `TauCeti.tendsto_of_tendsto_exponent`: pointwise convergence of the Lévy–Khintchine exponents
  gives weak convergence.
* `TauCeti.tendsto_of_tendsto_levyTriplet`: the conditions are sufficient without the hypothesis
  on `{|x| = 1}`, if the Lévy masses of `(1, ∞)` and `(-∞, -1)` converge.
* `TauCeti.tendsto_iff_levyTriplet`: weak convergence of infinitely divisible laws through their
  triplets.
* `TauCeti.tendstoAwayFromZero_levyMeasure_of_tendsto`: weak convergence of laws with triplets
  gives convergence of their Lévy measures away from the origin.
* `TauCeti.LevyTriplet.tendstoAwayFromZero_of_tendsto_exponent`,
  `TauCeti.LevyTriplet.tendsto_truncVar_of_tendsto_exponent` and
  `TauCeti.LevyTriplet.tendsto_drift_of_tendsto_exponent`: pointwise convergence of the exponents
  gives convergence of the Lévy measures away from the origin and, when the limit does not charge
  `{|x| = 1}`, of the truncated second moments and of the drifts.

## References

* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, 2021, Theorem 7.7(ii),
  p. 152, with the truncation level `h = 1`.
-/

public section

noncomputable section

open MeasureTheory Complex Filter Topology Set
open scoped ENNReal NNReal BoundedContinuousFunction

namespace TauCeti

/-- Measures `ν n` on `ℝ` **converge to `ν₀` away from the origin** when `∫ f dν n → ∫ f dν₀` for
every bounded continuous `f` vanishing on a neighbourhood of `0`. The measures may have infinite
mass near `0`, as Lévy measures do. This replaces the vague convergence on `[-∞, ∞] ∖ {0}` of
Kallenberg, *Foundations of Modern Probability*, Theorem 7.7, and avoids the extended line. -/
def TendstoAwayFromZero (ν : ℕ → Measure ℝ) (ν₀ : Measure ℝ) : Prop :=
  ∀ f : ℝ →ᵇ ℝ, (∃ ε > 0, ∀ x, |x| < ε → f x = 0) →
    Tendsto (fun n ↦ ∫ x, f x ∂ν n) atTop (𝓝 (∫ x, f x ∂ν₀))

/-- Unfolding `TauCeti.TendstoAwayFromZero`. -/
theorem tendstoAwayFromZero_iff {ν : ℕ → Measure ℝ} {ν₀ : Measure ℝ} :
    TendstoAwayFromZero ν ν₀ ↔ ∀ f : ℝ →ᵇ ℝ, (∃ ε > 0, ∀ x, |x| < ε → f x = 0) →
      Tendsto (fun n ↦ ∫ x, f x ∂ν n) atTop (𝓝 (∫ x, f x ∂ν₀)) :=
  Iff.rfl

namespace TendstoAwayFromZero

variable {ν : ℕ → Measure ℝ} {ν₀ : Measure ℝ}

/-- Convergence away from the origin, for a bounded continuous function given as a function. -/
theorem tendsto_integral (h : TendstoAwayFromZero ν ν₀) {f : ℝ → ℝ} (hf : Continuous f)
    {C : ℝ} (hC : ∀ x, |f x| ≤ C) {ε : ℝ} (hε : 0 < ε) (hf0 : ∀ x, |x| < ε → f x = 0) :
    Tendsto (fun n ↦ ∫ x, f x ∂ν n) atTop (𝓝 (∫ x, f x ∂ν₀)) :=
  h (.ofNormedAddCommGroup f hf C hC) ⟨ε, hε, hf0⟩

/-- **The portmanteau theorem away from the origin.** Let the measures `ν n` and `ν₀` be finite on
`{x | r ≤ |x|}` for some `r > 0`. If `ν n → ν₀` away from the origin, then `ν n s → ν₀ s` for
every measurable set `s` which lies in `{x | ρ ≤ |x|}` for some `ρ > r` and whose frontier is
`ν₀`-null. -/
theorem tendsto_measureReal_of_null_frontier (h : TendstoAwayFromZero ν ν₀) {r ρ : ℝ} (hr : 0 < r)
    (hrρ : r < ρ) (hν : ∀ n, ν n {x | r ≤ |x|} ≠ ∞) (hν₀ : ν₀ {x | r ≤ |x|} ≠ ∞) {s : Set ℝ}
    (hs : MeasurableSet s) (hsρ : s ⊆ {x | ρ ≤ |x|}) (hfr : ν₀ (frontier s) = 0) :
    Tendsto (fun n ↦ (ν n).real s) atTop (𝓝 (ν₀.real s)) := by
  -- Weight by `w = 1 - b`, with `b` a bump equal to `1` on `[-r, r]` and to `0` off `(-ρ, ρ)`.
  let b : ContDiffBump (0 : ℝ) := ⟨r, ρ, hr, hrρ⟩
  set w : ℝ → ℝ := fun x ↦ 1 - b x with hw
  have hw0 (x : ℝ) : 0 ≤ w x := sub_nonneg.2 b.le_one
  have hw1 (x : ℝ) : w x ≤ 1 := sub_le_self _ b.nonneg
  have hwr {x : ℝ} (hx : |x| ≤ r) : w x = 0 := by
    simp [hw, b.one_of_mem_closedBall (by simpa using hx)]
  have hwρ {x : ℝ} (hx : ρ ≤ |x|) : w x = 1 := by
    simp [hw, b.zero_of_le_dist (by simpa using hx)]
  have hwm : Measurable fun x ↦ ENNReal.ofReal (w x) := by fun_prop
  have hsub : s ⊆ {x | r ≤ |x|} := fun x hx ↦ hrρ.le.trans (hsρ hx)
  -- The weighted measures are finite, and agree with the original ones on `s`.
  have hfin (μ : Measure ℝ) (hμ : μ {x | r ≤ |x|} ≠ ∞) :
      IsFiniteMeasure (μ.withDensity fun x ↦ ENNReal.ofReal (w x)) := by
    refine isFiniteMeasure_withDensity (ne_top_of_le_ne_top hμ ?_)
    rw [← lintegral_indicator_one (measurableSet_le measurable_const (by fun_prop))]
    refine lintegral_mono fun x ↦ ?_
    by_cases hx : r ≤ |x|
    · simpa [hx] using hw1 x
    · simp [hx, hwr (not_le.1 hx).le]
  have heq (μ : Measure ℝ) : (μ.withDensity fun x ↦ ENNReal.ofReal (w x)) s = μ s :=
    withDensity_apply_eq_self_of_eqOn_one hs (fun x hx ↦ by simp [hwρ (hsρ hx)])
  let m (n : ℕ) : FiniteMeasure ℝ :=
    ⟨(ν n).withDensity fun x ↦ ENNReal.ofReal (w x), hfin _ (hν n)⟩
  let m₀ : FiniteMeasure ℝ := ⟨ν₀.withDensity fun x ↦ ENNReal.ofReal (w x), hfin _ hν₀⟩
  have hm : Tendsto m atTop (𝓝 m₀) := by
    refine FiniteMeasure.tendsto_iff_forall_integral_tendsto.2 fun f ↦ ?_
    have hint (μ : Measure ℝ) :
        ∫ x, f x ∂μ.withDensity (fun x ↦ ENNReal.ofReal (w x)) = ∫ x, w x * f x ∂μ := by
      rw [integral_withDensity_eq_integral_toReal_smul hwm
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      simp only [ENNReal.toReal_ofReal (hw0 _), smul_eq_mul]
    simp only [m, m₀, FiniteMeasure.toMeasure_mk, hint]
    refine h.tendsto_integral (C := ‖f‖) (by fun_prop) (fun x ↦ ?_) hr fun x hx ↦ ?_
    · rw [abs_mul, abs_of_nonneg (hw0 x)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hw1 x)).trans
        (f.norm_coe_le_norm x)
    · simp [hwr hx.le]
  have hfr' : (m₀ : Measure ℝ) (frontier s) = 0 :=
    withDensity_absolutelyContinuous ν₀ _ hfr
  have hlim := FiniteMeasure.tendsto_measure_of_null_frontier_of_tendsto hm hfr'
  simp only [m, m₀, FiniteMeasure.toMeasure_mk, heq] at hlim
  exact (ENNReal.tendsto_toReal (ne_top_of_le_ne_top hν₀ (measure_mono hsub))).comp hlim

/-- **Open null sets away from the origin.** Let `ν n → ν₀` away from the origin, where `ν₀` is
finite on `{x | r ≤ |x|}` for every `r > 0`, as Lévy measures are. If the open set `G` is
`ν n`-null for infinitely many `n`, then `G ∖ {0}` is `ν₀`-null. -/
theorem measure_sdiff_singleton_eq_zero_of_isOpen (h : TendstoAwayFromZero ν ν₀)
    (hν₀ : ∀ r > 0, ν₀ {x | r ≤ |x|} ≠ ∞) {G : Set ℝ} (hG : IsOpen G)
    (hνG : ∃ᶠ n in atTop, ν n G = 0) : ν₀ (G \ {0}) = 0 := by
  -- For each `r > 0`, test against a function whose support is `G ∩ {x | r < |x|}`.
  have key (r : ℝ) (hr : 0 < r) : ν₀ (G ∩ {x | r < |x|}) = 0 := by
    obtain ⟨f, hfs, hf, hf01⟩ :=
      (hG.inter (isOpen_lt continuous_const continuous_abs)).exists_contDiff_support_eq (n := 0)
    have hf0 (x : ℝ) : 0 ≤ f x := (hf01 (mem_range_self x)).1
    have hf1 (x : ℝ) : |f x| ≤ 1 := by
      rw [abs_of_nonneg (hf0 x)]
      exact (hf01 (mem_range_self x)).2
    have hint : Integrable f ν₀ := by
      refine (integrableOn_iff_integrable_of_support_subset (s := {x | r ≤ |x|}) ?_).1
        (Measure.integrableOn_of_bounded (hν₀ r hr) hf.continuous.aestronglyMeasurable
          (ae_of_all _ hf1))
      rw [hfs]
      exact inter_subset_right.trans (ofPred_subset_ofPred.2 fun _ ↦ le_of_lt)
    have hzero : ∃ᶠ n in atTop, ∫ x, f x ∂ν n = 0 := hνG.mono fun n hn ↦ by
      refine integral_eq_zero_of_ae ((measure_eq_zero_iff_ae_notMem.1 hn).mono fun x hx ↦ ?_)
      exact Function.notMem_support.1 fun h ↦ hx (hfs ▸ h).1
    have hlim : Tendsto (fun n ↦ ∫ x, f x ∂ν n) atTop (𝓝 (∫ x, f x ∂ν₀)) :=
      h.tendsto_integral hf.continuous hf1 hr fun x hx ↦
        Function.notMem_support.1 fun h ↦ lt_asymm hx (hfs ▸ h).2
    have h0 : ∫ x, f x ∂ν₀ = 0 := isClosed_singleton.mem_of_frequently_of_tendsto hzero hlim
    rw [← hfs, ← nonpos_iff_eq_zero, ← not_lt, ← integral_pos_iff_support_of_nonneg hf0 hint, h0]
    exact lt_irrefl 0
  refine measure_mono_null (fun x hx ↦ ?_)
    (measure_iUnion_null fun n : ℕ ↦ key (1 / (n + 1)) Nat.one_div_pos_of_nat)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.2 hx.2)
  exact mem_iUnion.2 ⟨n, hx.1, hn⟩

/-- Convergence away from the origin is preserved by the dilation `x ↦ a x`. -/
theorem map_mul (h : TendstoAwayFromZero ν ν₀) (a : ℝ) :
    TendstoAwayFromZero (fun n ↦ (ν n).map (a * ·)) (ν₀.map (a * ·)) := by
  rintro f ⟨ε, hε, hf0⟩
  have hint (m : Measure ℝ) : ∫ y, f y ∂m.map (a * ·) = ∫ x, f (a * x) ∂m :=
    integral_map (by fun_prop) f.continuous.aestronglyMeasurable
  simp only [hint]
  -- `x ↦ f (a x)` vanishes on `|x| < ε / (|a| + 1)`.
  refine h.tendsto_integral (C := ‖f‖) (f.continuous.comp (continuous_const_mul a))
    (fun x ↦ ?_) (div_pos hε (by positivity : (0 : ℝ) < |a| + 1)) fun x hx ↦ hf0 _ ?_
  · rw [← Real.norm_eq_abs]
    exact f.norm_coe_le_norm _
  · rw [lt_div_iff₀ (by positivity)] at hx
    rw [abs_mul]
    nlinarith [abs_nonneg a, abs_nonneg x]

/-- The error of truncating after a shift by `δ`, for `|δ| ≤ η ≤ 1`, is at most `3` in the shell
`||x| - 1| ≤ η`. Outside the shell it is `|δ|` for `|x| > 1` and `0` for `|x| < 1`. The right-hand
side is a continuous function of `x` that dominates it. -/
private theorem abs_truncate_add_sub_le {δ η : ℝ} (hη : η ≤ 1) (hδ : |δ| ≤ η) (x : ℝ) :
    |Real.truncate 1 (x + δ) - (Real.truncate 1 x + δ)| ≤
      |δ| * max 0 (min 1 (2 * |x| - 1)) + 3 * max 0 (2 - |(|x| - 1)| / η) := by
  have hg : 0 ≤ |δ| * max 0 (min 1 (2 * |x| - 1)) := by positivity
  have hf : 0 ≤ 3 * max 0 (2 - |(|x| - 1)| / η) := by positivity
  have hadd := abs_add_le x δ
  have hsub : |x| - |δ| ≤ |x + δ| := by simpa using abs_sub_abs_le_abs_sub x (-δ)
  rcases le_or_gt |(|x| - 1)| η with hx | hx
  · -- In the shell the error is at most `1 + 1 + |δ|`.
    have h1 : 1 ≤ max 0 (2 - |(|x| - 1)| / η) :=
      le_max_of_le_right (by linarith [div_le_one_of_le₀ hx ((abs_nonneg _).trans hδ)])
    have h2 := abs_sub (Real.truncate 1 (x + δ)) (Real.truncate 1 x + δ)
    linarith [abs_add_le (Real.truncate 1 x) δ, Real.abs_truncate_le zero_le_one (x + δ),
      Real.abs_truncate_le zero_le_one x]
  rcases lt_abs.1 hx with hx | hx
  · have h1 : min 1 (2 * |x| - 1) = 1 := min_eq_left (by linarith [(abs_nonneg _).trans hδ])
    rw [Real.truncate_of_lt_abs (by linarith), Real.truncate_of_lt_abs
      (by linarith [(abs_nonneg _).trans hδ]), h1]
    simp
  · rw [Real.truncate_of_abs_le (by linarith), Real.truncate_of_abs_le
      (by linarith [(abs_nonneg _).trans hδ]), sub_self, abs_zero]
    exact add_nonneg hg hf

/-- The tent `max 0 (2 - ||x| - 1| / η)`, a continuous majorant of the indicator of the shell
`||x| - 1| ≤ η`, vanishes at every `x` whose distance `||x| - 1|` to `{|x| = 1}` is at least
`2 η`. -/
private theorem tent_eq_zero {η x : ℝ} (hη : 0 < η) (hx : 2 * η ≤ |(|x| - 1)|) :
    max 0 (2 - |(|x| - 1)| / η) = 0 :=
  max_eq_left (sub_nonpos.2 ((le_div_iff₀ hη).2 hx))

private theorem tent_le_two {η : ℝ} (hη : 0 < η) (x : ℝ) : max 0 (2 - |(|x| - 1)| / η) ≤ 2 :=
  max_le zero_le_two (sub_le_self _ (by positivity))

/-- The shells `||x| - 1| ≤ η` shrink to `{|x| = 1}` as `η ↓ 0`, so the integrals of the tents tend
to `0` if that set is null. If no tent is integrable, all these integrals are `0` by convention. -/
private theorem tendsto_integral_tent (h1 : ν₀ {x | |x| = 1} = 0) :
    Tendsto (fun η ↦ ∫ x, max 0 (2 - |(|x| - 1)| / η) ∂ν₀) (𝓝[>] 0) (𝓝 0) := by
  by_cases hint : ∃ η₀ > 0, Integrable (fun x ↦ max 0 (2 - |(|x| - 1)| / η₀)) ν₀
  swap
  · push Not at hint
    exact tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun η hη ↦
      (integral_undef (hint η hη)).symm)
  obtain ⟨η₀, hη₀, hbound⟩ := hint
  have hlim := tendsto_integral_filter_of_dominated_convergence (μ := ν₀)
    (F := fun η x ↦ max 0 (2 - |(|x| - 1)| / η)) (f := 0) (l := 𝓝[>] 0) _
    (.of_forall fun η ↦ (by fun_prop : Continuous _).aestronglyMeasurable) ?_ hbound ?_
  · simpa using hlim
  · filter_upwards [Ioc_mem_nhdsGT hη₀] with η hη
    refine .of_forall fun x ↦ ?_
    have := hη.1
    rw [Real.norm_of_nonneg (le_max_left _ _)]
    gcongr
    exact hη.2
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1] with x hx
    have hpos : 0 < |(|x| - 1)| := abs_pos.2 (sub_ne_zero.2 hx)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioc_mem_nhdsGT (half_pos hpos)] with η hη
    exact (tent_eq_zero hη.1 (by linarith [hη.2])).symm

/-- **Truncation and small shifts.** Let measures `ν n`, finite on `{x | 1 / 2 ≤ |x|}`, converge
away from the origin to a measure `ν₀` that does not charge `{x | |x| = 1}`. If `δ n → 0`, then the
integral under `ν n` of the absolute value of `(x + δ n) 1{|x + δ n| ≤ 1} - (x 1{|x| ≤ 1} + δ n)`
tends to `0`, although the masses of the `ν n` may tend to infinity. -/
theorem tendsto_integral_abs_truncate_add_sub (h : TendstoAwayFromZero ν ν₀)
    (hν : ∀ n, ν n {x | 1 / 2 ≤ |x|} ≠ ∞) (h1 : ν₀ {x | |x| = 1} = 0) {δ : ℕ → ℝ}
    (hδ : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x, |Real.truncate 1 (x + δ n) - (Real.truncate 1 x + δ n)| ∂ν n) atTop
      (𝓝 0) := by
  let f (η x : ℝ) : ℝ := max 0 (2 - |(|x| - 1)| / η)
  let g (x : ℝ) : ℝ := max 0 (min 1 (2 * |x| - 1))
  have hfc (η : ℝ) : Continuous (f η) := by fun_prop
  have hgc : Continuous g := by fun_prop
  have hg (x : ℝ) : |g x| ≤ 1 := by
    rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (min_le_left _ _)
  refine tendsto_order.2 ⟨fun c hc ↦ .of_forall fun n ↦
    hc.trans_le (integral_nonneg fun _ ↦ abs_nonneg _), fun ε hε ↦ ?_⟩
  -- Choose a shell of small mass under `ν₀`; its mass under `ν n` is then small too.
  obtain ⟨η, hηε, hη0, hη⟩ := (((tendsto_integral_tent h1).const_mul 3).eventually_lt_const
    (by simpa using hε) |>.and (Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4))).exists
  have hf (x : ℝ) : |f η x| ≤ 2 := by
    rw [abs_of_nonneg (le_max_left _ _)]
    exact tent_le_two hη0 x
  have hg0 (x : ℝ) (hx : |x| < 1 / 2) : g x = 0 :=
    max_eq_left ((min_le_right _ _).trans (by linarith))
  have hf0 (x : ℝ) (hx : |x| < 1 / 2) : f η x = 0 :=
    tent_eq_zero hη0 (by linarith [neg_abs_le (|x| - 1)])
  have hlim : Tendsto (fun n ↦ |δ n| * ∫ x, g x ∂ν n + 3 * ∫ x, f η x ∂ν n) atTop
      (𝓝 (0 * ∫ x, g x ∂ν₀ + 3 * ∫ x, f η x ∂ν₀)) :=
    .add (.mul (by simpa using hδ.abs) (h.tendsto_integral hgc hg one_half_pos hg0))
      (.const_mul _ (h.tendsto_integral (hfc η) hf one_half_pos hf0))
  rw [zero_mul, zero_add] at hlim
  filter_upwards [hlim.eventually_lt_const hηε, hδ.abs.eventually_le_const
    (by rwa [abs_zero])] with n hn hδn
  have hint {u : ℝ → ℝ} {C : ℝ} (huc : Continuous u) (hu : ∀ x, |u x| ≤ C)
      (hu0 : ∀ x, |x| < 1 / 2 → u x = 0) : Integrable u (ν n) :=
    (integrableOn_iff_integrable_of_support_subset (s := {x | 1 / 2 ≤ |x|})
      fun x hx ↦ not_lt.1 fun hx' ↦ hx (hu0 x hx')).1
        (Measure.integrableOn_of_bounded (hν n) huc.aestronglyMeasurable (.of_forall hu))
  have hgint := hint hgc hg hg0
  have hfint := hint (hfc η) hf hf0
  refine lt_of_le_of_lt ?_ hn
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hgint.const_mul _)
    (hfint.const_mul _)]
  exact integral_mono_of_nonneg (.of_forall fun _ ↦ abs_nonneg _)
    ((hgint.const_mul _).add (hfint.const_mul _))
    (.of_forall fun x ↦ abs_truncate_add_sub_le (by linarith) hδn x)

end TendstoAwayFromZero

/-- For `a ≠ 0`, measures on `ℝ` converge away from the origin if and only if their images under
`x ↦ a x` do. -/
theorem tendstoAwayFromZero_map_mul_iff {ν : ℕ → Measure ℝ} {ν₀ : Measure ℝ} {a : ℝ}
    (ha : a ≠ 0) :
    TendstoAwayFromZero (fun n ↦ (ν n).map (a * ·)) (ν₀.map (a * ·)) ↔
      TendstoAwayFromZero ν ν₀ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_mul a⟩
  have hid (m : Measure ℝ) : (m.map (a * ·)).map (a⁻¹ * ·) = m := by
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    simp [Function.comp_def, inv_mul_cancel_left₀ ha]
  simpa only [hid] using h.map_mul a⁻¹

/-- Convergence away from the origin does not see the mass at the origin: measures `ν n` on `ℝ`
converge to `ν₀` away from the origin if and only if their restrictions to `ℝ ∖ {0}` do. -/
@[simp]
theorem tendstoAwayFromZero_restrict_compl_zero_iff {ν : ℕ → Measure ℝ} {ν₀ : Measure ℝ} :
    TendstoAwayFromZero (fun n ↦ (ν n).restrict {0}ᶜ) ν₀ ↔ TendstoAwayFromZero ν ν₀ := by
  refine forall_congr' fun f ↦ imp_congr_right fun ⟨ε, hε, hf0⟩ ↦ ?_
  have heq (m : Measure ℝ) : ∫ x in {0}ᶜ, f x ∂m = ∫ x, f x ∂m :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ hf0 x (by
      simp [Set.mem_singleton_iff.1 (Set.notMem_compl_iff.1 hx), hε])
  simp only [heq]

namespace LevyTriplet

section Triplet

variable (T : LevyTriplet)

/-- The **truncated second moment** `σ² + ∫_{[-1, 1]} x² dν` of a triplet `T = (b, σ², ν)`: the
second moment of the part of the law built from the Gaussian component and the jumps of size at
most `1`. -/
def truncVar : ℝ :=
  T.gaussVar + ∫ x in Icc (-1) 1, x ^ 2 ∂T.levyMeasure

/-- Unfolding `TauCeti.LevyTriplet.truncVar`. -/
theorem truncVar_def : T.truncVar = T.gaussVar + ∫ x in Icc (-1) 1, x ^ 2 ∂T.levyMeasure :=
  (rfl)

/-- The truncated second moment is nonnegative. -/
theorem truncVar_nonneg : 0 ≤ T.truncVar :=
  add_nonneg T.gaussVar.coe_nonneg (setIntegral_nonneg measurableSet_Icc fun x _ ↦ sq_nonneg x)

/-- For any Lévy triplet `T`, the truncated variance of the affine image by `x ↦ a x + d` is
`a ^ 2 * (σ² + truncSecondMoment ν |a|⁻¹)`, where `σ²` is the Gaussian variance. -/
theorem mapAffine_truncVar {a : ℝ} (ha : a ≠ 0) (d : ℝ) : (T.mapAffine ha d).truncVar =
      a ^ 2 * (T.gaussVar + truncSecondMoment T.levyMeasure |a|⁻¹) := by
  rw [LevyTriplet.truncVar_def, LevyTriplet.coe_mapAffine_gaussVar,
    LevyTriplet.mapAffine_levyMeasure, truncSecondMoment_def]
  have hmeas : Measurable (fun x : ℝ => a * x) := measurable_const.mul measurable_id
  have hval : (∫ x in Icc (-1) 1, x ^ 2 ∂T.levyMeasure.map (a * ·)) =
      a ^ 2 * ∫ r in Icc (-|a|⁻¹) |a|⁻¹, r ^ 2 ∂T.levyMeasure := by
    rw [setIntegral_map measurableSet_Icc (by fun_prop) hmeas.aemeasurable]
    have habs_pos : 0 < |a| := abs_pos.mpr ha
    have hpre : (fun x : ℝ => a * x) ⁻¹' Icc (-1) 1 = Icc (-|a|⁻¹) |a|⁻¹ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Icc, ← abs_le, abs_mul]
      constructor
      · intro h
        rw [inv_eq_one_div, le_div_iff₀ habs_pos]
        linarith [mul_comm |a| |x|]
      · intro h
        rw [inv_eq_one_div, le_div_iff₀ habs_pos] at h
        linarith [mul_comm |a| |x|]
    rw [hpre]
    have hfun : (fun x : ℝ => (a * x) ^ 2) = fun x => a ^ 2 * x ^ 2 := by funext x; ring
    rw [hfun, integral_const_mul]
  rw [hval]
  ring
private theorem integrable_indicator_one_of_subset {s : Set ℝ} (hs : MeasurableSet s)
    (hs1 : s ⊆ {x | 1 < |x|}) : Integrable (s.indicator (1 : ℝ → ℝ)) T.levyMeasure :=
  (integrable_indicator_iff hs).2 (integrableOn_const ((measure_mono (hs1.trans
    fun x hx ↦ (mem_ofPred.1 hx).le)).trans_lt (T.measure_abs_ge_lt_top one_pos)).ne)

/-- The truncated second moment through the integrable weight `min 1 x²`:
`σ² + ∫ min 1 x² dν - ν {x | 1 < |x|}`. -/
theorem truncVar_eq_integral_min_one_sq :
    T.truncVar = T.gaussVar + ∫ x, min 1 (x ^ 2) ∂T.levyMeasure -
      T.levyMeasure.real {x | 1 < |x|} := by
  have hm : MeasurableSet {x : ℝ | 1 < |x|} := measurableSet_lt measurable_const (by fun_prop)
  have hpt : (fun x : ℝ ↦ min 1 (x ^ 2)) =
      fun x ↦ (Icc (-1) 1).indicator (fun x ↦ x ^ 2) x + {x : ℝ | 1 < |x|}.indicator 1 x := by
    funext x
    by_cases hx : |x| ≤ 1
    · have : x ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one x).2 hx
      simp [abs_le.1 hx, not_lt.2 hx, this]
    · have h1 : 1 < |x| := not_le.1 hx
      have : 1 ≤ x ^ 2 := (one_le_sq_iff_one_le_abs x).2 h1.le
      have hI : x ∉ Icc (-1) 1 := fun h ↦ hx (abs_le.2 h)
      simp [h1, this, hI]
  rw [truncVar_def, hpt, integral_add T.integrable_indicator_sq
      (T.integrable_indicator_one_of_subset hm subset_rfl),
    integral_indicator measurableSet_Icc, integral_indicator_one hm]
  ring

/-- The drift correction between the continuous truncation `max (-1) (min x 1)` and
`truncate 1` is `ν {x > 1} - ν {x < -1}`. -/
theorem integral_max_neg_min_sub_truncate_one :
    ∫ x, (max (-1) (min x 1) - Real.truncate 1 x) ∂T.levyMeasure =
      T.levyMeasure.real (Ioi 1) - T.levyMeasure.real (Iio (-1)) := by
  have hpt : (fun x : ℝ ↦ max (-1) (min x 1) - Real.truncate 1 x) =
      fun x ↦ (Ioi 1).indicator 1 x - (Iio (-1)).indicator 1 x := by
    funext x
    rcases lt_or_ge 1 x with h | h
    · have : 1 < |x| := lt_abs.2 (.inl h)
      simp [h, Real.truncate_of_lt_abs this, h.le, not_lt.2 (by linarith : -1 ≤ x)]
    rcases lt_or_ge x (-1) with h' | h'
    · have : 1 < |x| := lt_abs.2 (.inr (lt_neg.1 h'))
      simp [h', Real.truncate_of_lt_abs this, not_lt.2 h, h'.le]
    · simp [Real.truncate_of_abs_le (abs_le.2 ⟨h', h⟩), not_lt.2 h, not_lt.2 h', h, h']
  rw [hpt, integral_sub
      (T.integrable_indicator_one_of_subset measurableSet_Ioi fun _ hx ↦ lt_abs.2 (.inl hx))
      (T.integrable_indicator_one_of_subset measurableSet_Iio fun _ hx ↦
        lt_abs.2 (.inr (lt_neg.1 (mem_Iio.1 hx)))),
    integral_indicator_one measurableSet_Ioi, integral_indicator_one measurableSet_Iio]

end Triplet

/-! ### Bounded continuous kernels against the sinc measure -/

private theorem continuous_div_one_sub_sinc {f : ℝ → ℝ} (hf : Continuous f) {ε : ℝ} (hε : 0 < ε)
    (hf0 : ∀ x, |x| < ε → f x = 0) : Continuous fun x ↦ f x / (1 - Real.sinc x) := by
  refine continuous_iff_continuousAt.2 fun x₀ ↦ ?_
  by_cases hx₀ : |x₀| < ε
  · refine (continuousAt_const (y := (0 : ℝ))).congr (Filter.EventuallyEq.symm ?_)
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hx₀] with x hx
    simp [hf0 x hx]
  · have hx : x₀ ≠ 0 := by
      rintro rfl
      exact hx₀ (by simpa using hε)
    exact hf.continuousAt.div (by fun_prop) (Real.one_sub_sinc_pos hx).ne'

private theorem abs_div_one_sub_sinc_le {f : ℝ → ℝ} {C ε : ℝ} (hC : ∀ x, |f x| ≤ C) (hε : 0 < ε)
    (hf0 : ∀ x, |x| < ε → f x = 0) (x : ℝ) :
    |f x / (1 - Real.sinc x)| ≤ 14 * C / min 1 (ε ^ 2) := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hm : 0 < min 1 (ε ^ 2) := lt_min one_pos (by positivity)
  by_cases hx : |x| < ε
  · simp only [hf0 x hx, zero_div, abs_zero]
    positivity
  have hεx : ε ≤ |x| := not_lt.1 hx
  have hpos := Real.one_sub_sinc_pos (abs_pos.1 (hε.trans_le hεx))
  have hmin : min 1 (ε ^ 2) ≤ 14 * (1 - Real.sinc x) :=
    (min_le_min_left 1 (by
      simpa only [sq_abs] using (sq_le_sq₀ hε.le (abs_nonneg x)).2 hεx)).trans
      (Real.min_one_sq_le_mul_one_sub_sinc x)
  rw [abs_div, abs_of_pos hpos, div_le_div_iff₀ hpos hm]
  calc |f x| * min 1 (ε ^ 2) ≤ C * min 1 (ε ^ 2) := by gcongr; exact hC x
    _ ≤ C * (14 * (1 - Real.sinc x)) := by gcongr
    _ = 14 * C * (1 - Real.sinc x) := by ring

/-- Away from the origin a Lévy measure is the sinc measure with density `(1 - sinc x)⁻¹`. -/
private theorem integral_div_one_sub_sinc {f : ℝ → ℝ} (hf : Continuous f) {C ε : ℝ}
    (hC : ∀ x, |f x| ≤ C) (hε : 0 < ε) (hf0 : ∀ x, |x| < ε → f x = 0) (S : LevyTriplet) :
    ∫ x, f x / (1 - Real.sinc x) ∂S.sincMeasure = ∫ x, f x ∂S.levyMeasure := by
  rw [S.integral_sincMeasure (Integrable.of_bound
    (continuous_div_one_sub_sinc hf hε hf0).aestronglyMeasurable _
    (ae_of_all _ (abs_div_one_sub_sinc_le hC hε hf0)))]
  simp only [Real.sinc_zero, sub_self, div_zero, smul_zero, zero_add]
  refine integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.mpr S.measure_zero] with x (hx : x ≠ 0)
  exact mul_div_cancel₀ (f x) (Real.one_sub_sinc_pos hx).ne'

/-- The weight `min 1 x² / (1 - sinc x)`, extended by its limit `6` at the origin. Its integral
against the sinc measure is `σ² + ∫ min 1 x² dν`. -/
private def truncVarKernel (x : ℝ) : ℝ :=
  if x = 0 then 6 else min 1 (x ^ 2) / (1 - Real.sinc x)

private theorem continuous_truncVarKernel : Continuous truncVarKernel := by
  refine continuous_iff_continuousAt.2 fun x₀ ↦ ?_
  rcases eq_or_ne x₀ 0 with rfl | hx₀
  · rw [← continuousWithinAt_compl_self, ContinuousWithinAt]
    have hlim := Real.tendsto_one_sub_sinc_div_sq.inv₀ (by norm_num)
    rw [show ((1 : ℝ) / 6)⁻¹ = truncVarKernel 0 by simp [truncVarKernel]] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.closedBall_mem_nhds (0 : ℝ) one_pos)] with x (hx : x ≠ 0) hx1
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hx1
    have : x ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one x).2 hx1
    simp [truncVarKernel, hx, min_eq_right this]
  · refine ContinuousAt.congr (f := fun x ↦ min 1 (x ^ 2) / (1 - Real.sinc x))
      (ContinuousAt.div (by fun_prop) (by fun_prop) (Real.one_sub_sinc_pos hx₀).ne')
      ((eventually_ne_nhds hx₀).mono fun x hx ↦ ?_)
    simp [truncVarKernel, hx]

private theorem norm_truncVarKernel_le (x : ℝ) : ‖truncVarKernel x‖ ≤ 14 := by
  rcases eq_or_ne x 0 with rfl | hx
  · norm_num [truncVarKernel]
  have hpos := Real.one_sub_sinc_pos hx
  simp only [truncVarKernel, hx, ↓reduceIte]
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos,
    abs_of_nonneg (le_min zero_le_one (sq_nonneg x)), div_le_iff₀ hpos]
  exact Real.min_one_sq_le_mul_one_sub_sinc x

private theorem integral_truncVarKernel (S : LevyTriplet) :
    ∫ x, truncVarKernel x ∂S.sincMeasure = S.gaussVar + ∫ x, min 1 (x ^ 2) ∂S.levyMeasure := by
  rw [S.integral_sincMeasure (Integrable.of_bound
    continuous_truncVarKernel.aestronglyMeasurable _ (ae_of_all _ norm_truncVarKernel_le))]
  congr 1
  · simp [truncVarKernel]
  refine integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.mpr S.measure_zero] with x (hx : x ≠ 0)
  simp only [truncVarKernel, hx, ↓reduceIte, smul_eq_mul]
  exact mul_div_cancel₀ _ (Real.one_sub_sinc_pos hx).ne'

/-! ### A cutoff near the origin -/

section Cutoff

variable {χ : ℝ → ℝ} (hχ0 : ∀ x, 0 ≤ χ x) (hχ1 : ∀ x, χ x ≤ 1) (hχs : ∀ x, 1 ≤ |x| → χ x = 0)
include hχ0 hχ1 hχs

private theorem abs_sq_mul_le (x : ℝ) : |x ^ 2 * χ x| ≤ min 1 (x ^ 2) := by
  rw [abs_of_nonneg (mul_nonneg (sq_nonneg x) (hχ0 x))]
  by_cases hx : 1 ≤ |x|
  · simp [hχs x hx, sq_nonneg]
  have : x ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one x).2 (not_le.1 hx).le
  rw [min_eq_right this]
  exact mul_le_of_le_one_right (sq_nonneg x) (hχ1 x)

private theorem integrable_sq_mul (hχ : Continuous χ) (S : LevyTriplet) :
    Integrable (fun x ↦ x ^ 2 * χ x) S.levyMeasure :=
  S.integrable_min_one_sq.mono' (by fun_prop) (ae_of_all _ fun x ↦
    (Real.norm_eq_abs _).trans_le (abs_sq_mul_le hχ0 hχ1 hχs x))

private theorem gaussVar_add_integral_sq_mul_le_truncVar (hχ : Continuous χ) (S : LevyTriplet) :
    S.gaussVar + ∫ x, x ^ 2 * χ x ∂S.levyMeasure ≤ S.truncVar := by
  rw [truncVar_def, ← integral_indicator measurableSet_Icc]
  refine add_le_add_right (integral_mono (integrable_sq_mul hχ0 hχ1 hχs hχ S)
    S.integrable_indicator_sq fun x ↦ ?_) _
  by_cases hx : x ∈ Icc (-1) 1
  · simpa [hx] using mul_le_of_le_one_right (sq_nonneg x) (hχ1 x)
  · have : 1 ≤ |x| := by
      by_contra h
      exact hx (abs_le.1 (not_le.1 h).le)
    simp [hx, hχs x this]

/-- The splitting of an integral against the sinc measure behind its convergence: a sixth of
`φ 0` times the cut-off second moment `σ² + ∫ x² χ dν`, a part away from the origin, and an error
which is small when `χ` is supported near the origin, where `1 - sinc x` is close to `x² / 6`. -/
private theorem integral_sincMeasure_eq (hχ : Continuous χ) (S : LevyTriplet) (φ : ℝ →ᵇ ℝ) :
    ∫ x, φ x ∂S.sincMeasure =
      φ 0 / 6 * (S.gaussVar + ∫ x, x ^ 2 * χ x ∂S.levyMeasure) +
        ∫ x, φ x * (1 - Real.sinc x) * (1 - χ x) ∂S.levyMeasure +
        ∫ x, (φ x * (1 - Real.sinc x) - φ 0 * x ^ 2 / 6) * χ x ∂S.levyMeasure := by
  have hφ (x : ℝ) : |φ x| ≤ ‖φ‖ := φ.norm_coe_le_norm x
  have hA : Integrable (fun x ↦ φ x * (1 - Real.sinc x)) S.levyMeasure :=
    (S.integrable_one_sub_sinc.const_mul ‖φ‖).mono' (by fun_prop) (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.2 (Real.sinc_le_one x))]
      exact mul_le_mul_of_nonneg_right (hφ x) (sub_nonneg.2 (Real.sinc_le_one x)))
  have hG : Integrable (fun x ↦ φ x * (1 - Real.sinc x) * (1 - χ x)) S.levyMeasure :=
    hA.mono (by fun_prop) (ae_of_all _ fun x ↦ by
      rw [norm_mul (φ x * _), Real.norm_of_nonneg (sub_nonneg.2 (hχ1 x))]
      exact mul_le_of_le_one_right (norm_nonneg _) (sub_le_self _ (hχ0 x)))
  have hB := integrable_sq_mul hχ0 hχ1 hχs hχ S
  have hE : Integrable (fun x ↦ (φ x * (1 - Real.sinc x) - φ 0 * x ^ 2 / 6) * χ x)
      S.levyMeasure :=
    ((hA.sub hG).sub (hB.const_mul (φ 0 / 6))).congr (ae_of_all _ fun x ↦ by
      simp only [Pi.sub_apply]
      ring)
  have hsplit : ∫ x, (1 - Real.sinc x) * φ x ∂S.levyMeasure =
      φ 0 / 6 * ∫ x, x ^ 2 * χ x ∂S.levyMeasure +
        ∫ x, φ x * (1 - Real.sinc x) * (1 - χ x) ∂S.levyMeasure +
        ∫ x, (φ x * (1 - Real.sinc x) - φ 0 * x ^ 2 / 6) * χ x ∂S.levyMeasure := by
    have hBG : Integrable (fun x ↦ φ 0 / 6 * (x ^ 2 * χ x) +
        φ x * (1 - Real.sinc x) * (1 - χ x)) S.levyMeasure := (hB.const_mul _).add hG
    rw [← integral_const_mul, ← integral_add (hB.const_mul _) hG, ← integral_add hBG hE]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
  rw [S.integral_sincMeasure (φ.integrable _)]
  simp only [smul_eq_mul]
  rw [hsplit]
  ring

/-- The error of `TauCeti.LevyTriplet.integral_sincMeasure_eq` is at most `η` times the cut-off
second moment when `|φ x (1 - sinc x) - φ 0 x² / 6| ≤ η x²` on the support of `χ`. -/
private theorem abs_integral_error_le (hχ : Continuous χ) (S : LevyTriplet) (φ : ℝ → ℝ)
    {η δ : ℝ} (hη : 0 ≤ η) (hχδ : ∀ x, δ ≤ |x| → χ x = 0)
    (hφ : ∀ x, |x| < δ → |φ x * (1 - Real.sinc x) - φ 0 * x ^ 2 / 6| ≤ η * x ^ 2) :
    |∫ x, (φ x * (1 - Real.sinc x) - φ 0 * x ^ 2 / 6) * χ x ∂S.levyMeasure| ≤
      η * (S.gaussVar + ∫ x, x ^ 2 * χ x ∂S.levyMeasure) := by
  have hB := integrable_sq_mul hχ0 hχ1 hχs hχ S
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hB.const_mul η) (ae_of_all _ fun x ↦ ?_)).trans ?_
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hχ0 x), ← mul_assoc]
    by_cases hx : |x| < δ
    · exact mul_le_mul_of_nonneg_right (hφ x hx) (hχ0 x)
    · simp [hχδ x (not_lt.1 hx)]
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left S.gaussVar.coe_nonneg) hη

end Cutoff

/-- Near the origin `φ x (1 - sinc x)` is `φ 0 x² / 6` up to `o(x²)`. -/
private theorem exists_abs_mul_one_sub_sinc_sub_le {φ : ℝ → ℝ} (hφ : ContinuousAt φ 0) {η : ℝ}
    (hη : 0 < η) : ∃ δ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ x, |x| < δ → |φ x * (1 - Real.sinc x) - φ 0 * x ^ 2 / 6| ≤ η * x ^ 2 := by
  have hlim : Tendsto (fun x ↦ φ x * ((1 - Real.sinc x) / x ^ 2)) (𝓝[≠] 0)
      (𝓝 (φ 0 * (1 / 6))) :=
    (hφ.tendsto.mono_left nhdsWithin_le_nhds).mul Real.tendsto_one_sub_sinc_div_sq
  obtain ⟨δ, hδ, hδx⟩ := Metric.tendsto_nhdsWithin_nhds.1 hlim η hη
  refine ⟨min δ 1, lt_min hδ one_pos, min_le_right _ _, fun x hx ↦ ?_⟩
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  have hd := hδx (mem_compl_singleton_iff.2 hx0)
    (by rw [dist_zero_right, Real.norm_eq_abs]; exact hx.trans_le (min_le_left _ _))
  rw [Real.dist_eq] at hd
  have hx2 : 0 < x ^ 2 := by positivity
  calc |φ x * (1 - Real.sinc x) - φ 0 * x ^ 2 / 6| =
        |φ x * ((1 - Real.sinc x) / x ^ 2) - φ 0 * (1 / 6)| * x ^ 2 := by
        rw [← abs_of_pos hx2, ← abs_mul, abs_of_pos hx2]
        congr 1
        field_simp
    _ ≤ η * x ^ 2 := mul_le_mul_of_nonneg_right hd.le hx2.le

/-! ### Sequences of triplets -/

section Sequence

variable {T : ℕ → LevyTriplet} {T₀ : LevyTriplet}

private theorem tendsto_levyMeasure_real
    (hT : TendstoAwayFromZero (fun n ↦ (T n).levyMeasure) T₀.levyMeasure)
    (h1 : T₀.levyMeasure {x | |x| = 1} = 0) {s : Set ℝ} (hs : MeasurableSet s)
    (hs1 : s ⊆ {x | 1 ≤ |x|}) (hfr : frontier s ⊆ {x | |x| = 1}) :
    Tendsto (fun n ↦ (T n).levyMeasure.real s) atTop (𝓝 (T₀.levyMeasure.real s)) :=
  hT.tendsto_measureReal_of_null_frontier (r := 1 / 2) (by norm_num) (by norm_num)
    (fun n ↦ ((T n).measure_abs_ge_lt_top (by norm_num)).ne)
    (T₀.measure_abs_ge_lt_top (by norm_num)).ne hs hs1 (measure_mono_null hfr h1)

private theorem tendsto_levyMeasure_real_one_lt_abs
    (hT : TendstoAwayFromZero (fun n ↦ (T n).levyMeasure) T₀.levyMeasure)
    (h1 : T₀.levyMeasure {x | |x| = 1} = 0) :
    Tendsto (fun n ↦ (T n).levyMeasure.real {x | 1 < |x|}) atTop
      (𝓝 (T₀.levyMeasure.real {x | 1 < |x|})) :=
  tendsto_levyMeasure_real hT h1 (measurableSet_lt measurable_const (by fun_prop))
    (fun x hx ↦ (mem_ofPred.1 hx).le)
    ((frontier_lt_subset_eq continuous_const continuous_abs).trans
      fun x hx ↦ (mem_ofPred.1 hx).symm)

private theorem tendsto_levyMeasure_real_Ioi_one
    (hT : TendstoAwayFromZero (fun n ↦ (T n).levyMeasure) T₀.levyMeasure)
    (h1 : T₀.levyMeasure {x | |x| = 1} = 0) :
    Tendsto (fun n ↦ (T n).levyMeasure.real (Ioi 1)) atTop (𝓝 (T₀.levyMeasure.real (Ioi 1))) :=
  tendsto_levyMeasure_real hT h1 measurableSet_Ioi (fun _ hx ↦ (lt_abs.2 (.inl hx)).le) (by simp)

private theorem tendsto_levyMeasure_real_Iio_neg_one
    (hT : TendstoAwayFromZero (fun n ↦ (T n).levyMeasure) T₀.levyMeasure)
    (h1 : T₀.levyMeasure {x | |x| = 1} = 0) :
    Tendsto (fun n ↦ (T n).levyMeasure.real (Iio (-1))) atTop
      (𝓝 (T₀.levyMeasure.real (Iio (-1)))) :=
  tendsto_levyMeasure_real hT h1 measurableSet_Iio
    (fun _ hx ↦ (lt_abs.2 (.inr (lt_neg.1 (mem_Iio.1 hx)))).le) (by simp)

/-- Weak convergence of the sinc measures gives convergence of the Lévy measures away from the
origin. -/
theorem tendstoAwayFromZero_of_tendsto_sincFiniteMeasure
    (h : Tendsto (fun n ↦ (T n).sincFiniteMeasure) atTop (𝓝 T₀.sincFiniteMeasure)) :
    TendstoAwayFromZero (fun n ↦ (T n).levyMeasure) T₀.levyMeasure := by
  rintro f ⟨ε, hε, hf0⟩
  have hC (x : ℝ) : |f x| ≤ ‖f‖ := f.norm_coe_le_norm x
  have hlim := FiniteMeasure.tendsto_integral_of_continuous_of_norm_le _
    (continuous_div_one_sub_sinc f.continuous hε hf0)
    (fun x ↦ (Real.norm_eq_abs _).trans_le (abs_div_one_sub_sinc_le hC hε hf0 x)) h
  simpa only [toMeasure_sincFiniteMeasure, integral_div_one_sub_sinc f.continuous hC hε hf0]
    using hlim

private theorem tendsto_truncVar_of_tendsto_sincFiniteMeasure
    (h : Tendsto (fun n ↦ (T n).sincFiniteMeasure) atTop (𝓝 T₀.sincFiniteMeasure))
    (h1 : T₀.levyMeasure {x | |x| = 1} = 0) :
    Tendsto (fun n ↦ (T n).truncVar) atTop (𝓝 T₀.truncVar) := by
  have hk := FiniteMeasure.tendsto_integral_of_continuous_of_norm_le _ continuous_truncVarKernel
    norm_truncVarKernel_le h
  simp only [toMeasure_sincFiniteMeasure, integral_truncVarKernel] at hk
  simp only [truncVar_eq_integral_min_one_sq]
  exact hk.sub (tendsto_levyMeasure_real_one_lt_abs
    (tendstoAwayFromZero_of_tendsto_sincFiniteMeasure h) h1)

/-- Convergence of the cut-off second moments `σ² + ∫ x² χ dν`, for a continuous `χ` equal to
`1` near the origin and supported in `(-1, 1)`. -/
private theorem tendsto_gaussVar_add_integral_sq_mul
    (hT : TendstoAwayFromZero (fun n ↦ (T n).levyMeasure) T₀.levyMeasure)
    (hv : Tendsto (fun n ↦ (T n).truncVar) atTop (𝓝 T₀.truncVar))
    (h1 : Tendsto (fun n ↦ (T n).levyMeasure.real {x | 1 < |x|}) atTop
      (𝓝 (T₀.levyMeasure.real {x | 1 < |x|})))
    {χ : ℝ → ℝ} (hχ : Continuous χ) (hχ0 : ∀ x, 0 ≤ χ x) (hχ1 : ∀ x, χ x ≤ 1)
    (hχs : ∀ x, 1 ≤ |x| → χ x = 0) {ε : ℝ} (hε : 0 < ε) (hχε : ∀ x, |x| < ε → χ x = 1) :
    Tendsto (fun n ↦ ((T n).gaussVar : ℝ) + ∫ x, x ^ 2 * χ x ∂(T n).levyMeasure) atTop
      (𝓝 (T₀.gaussVar + ∫ x, x ^ 2 * χ x ∂T₀.levyMeasure)) := by
  have key (S : LevyTriplet) : (S.gaussVar : ℝ) + ∫ x, x ^ 2 * χ x ∂S.levyMeasure =
      S.truncVar + S.levyMeasure.real {x | 1 < |x|} -
        ∫ x, (min 1 (x ^ 2) - x ^ 2 * χ x) ∂S.levyMeasure := by
    rw [truncVar_eq_integral_min_one_sq, integral_sub S.integrable_min_one_sq
      (integrable_sq_mul hχ0 hχ1 hχs hχ S)]
    ring
  simp only [key]
  refine (hv.add h1).sub
    (hT.tendsto_integral (C := 1) (by fun_prop) (fun x ↦ ?_) (lt_min hε one_pos) fun x hx ↦ ?_)
  · have h := abs_sq_mul_le hχ0 hχ1 hχs x
    rw [abs_le] at h ⊢
    constructor <;> linarith [min_le_left 1 (x ^ 2), mul_nonneg (sq_nonneg x) (hχ0 x)]
  · have hx1 : x ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one x).2 (lt_min_iff.1 hx).2.le
    simp [hχε x (lt_min_iff.1 hx).1, min_eq_right hx1]

private theorem tendsto_sincFiniteMeasure_of_tendstoAwayFromZero
    (hT : TendstoAwayFromZero (fun n ↦ (T n).levyMeasure) T₀.levyMeasure)
    (hv : Tendsto (fun n ↦ (T n).truncVar) atTop (𝓝 T₀.truncVar))
    (h1 : Tendsto (fun n ↦ (T n).levyMeasure.real {x | 1 < |x|}) atTop
      (𝓝 (T₀.levyMeasure.real {x | 1 < |x|}))) :
    Tendsto (fun n ↦ (T n).sincFiniteMeasure) atTop (𝓝 T₀.sincFiniteMeasure) := by
  refine FiniteMeasure.tendsto_iff_forall_integral_tendsto.2 fun φ ↦ ?_
  simp only [toMeasure_sincFiniteMeasure]
  refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
  have hV := T₀.truncVar_nonneg
  set η := ε / (4 * (T₀.truncVar + 1)) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨δ, hδ0, hδ1, hδ⟩ := exists_abs_mul_one_sub_sinc_sub_le φ.continuous.continuousAt hη0
  -- A cutoff `χ` equal to `1` on `[-δ/2, δ/2]` and supported in `(-δ, δ)`.
  let b : ContDiffBump (0 : ℝ) := ⟨δ / 2, δ, by positivity, by linarith⟩
  have hχ0 (x : ℝ) : 0 ≤ b x := b.nonneg
  have hχ1 (x : ℝ) : b x ≤ 1 := b.le_one
  have hχδ (x : ℝ) (hx : δ ≤ |x|) : b x = 0 := b.zero_of_le_dist (by simpa using hx)
  have hχs (x : ℝ) (hx : 1 ≤ |x|) : b x = 0 := hχδ x (hδ1.trans hx)
  have hA := tendsto_gaussVar_add_integral_sq_mul hT hv h1 b.continuous hχ0 hχ1 hχs
    (half_pos hδ0) fun x hx ↦ b.one_of_mem_closedBall (by simpa using hx.le)
  have hG : Tendsto (fun n ↦ ∫ x, φ x * (1 - Real.sinc x) * (1 - b x) ∂(T n).levyMeasure) atTop
      (𝓝 (∫ x, φ x * (1 - Real.sinc x) * (1 - b x) ∂T₀.levyMeasure)) := by
    refine hT.tendsto_integral (C := ‖φ‖ * 2 * 1) (by fun_prop) (fun x ↦ ?_) (half_pos hδ0)
      fun x hx ↦ by simp [b.one_of_mem_closedBall (by simpa using hx.le)]
    have e₁ : 0 ≤ 1 - Real.sinc x := sub_nonneg.2 (Real.sinc_le_one x)
    have e₂ : 0 ≤ 1 - b x := sub_nonneg.2 (hχ1 x)
    rw [abs_mul, abs_mul, abs_of_nonneg e₁, abs_of_nonneg e₂]
    exact mul_le_mul (mul_le_mul (φ.norm_coe_le_norm x)
      (by linarith [Real.neg_one_le_sinc x]) e₁ (norm_nonneg _)) (by linarith [hχ0 x]) e₂
      (by positivity)
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 ((hA.const_mul (φ 0 / 6)).add hG) (ε / 2)
    (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.1 hA 1 one_pos
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have hM := hN₁ n (le_of_max_le_left hn)
  have hAn := hN₂ n (le_of_max_le_right hn)
  have hEn := abs_integral_error_le hχ0 hχ1 hχs b.continuous (T n) φ hη0.le hχδ hδ
  have hE₀ := abs_integral_error_le hχ0 hχ1 hχs b.continuous T₀ φ hη0.le hχδ hδ
  have hA₀ := gaussVar_add_integral_sq_mul_le_truncVar hχ0 hχ1 hχs b.continuous T₀
  rw [Real.dist_eq] at hM hAn ⊢
  rw [integral_sincMeasure_eq hχ0 hχ1 hχs b.continuous (T n),
    integral_sincMeasure_eq hχ0 hχ1 hχs b.continuous T₀]
  set Aₙ := ((T n).gaussVar : ℝ) + ∫ x, x ^ 2 * b x ∂(T n).levyMeasure
  set A₀ := (T₀.gaussVar : ℝ) + ∫ x, x ^ 2 * b x ∂T₀.levyMeasure
  have hηA : η * Aₙ + η * A₀ ≤ ε / 2 := by
    have h1' : Aₙ ≤ T₀.truncVar + 1 := by linarith [(abs_lt.1 hAn).2]
    have h2' : η * (2 * T₀.truncVar + 1) ≤ ε / 2 := by
      rw [hη, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h1' hη0.le, mul_le_mul_of_nonneg_left hA₀ hη0.le]
  rw [abs_lt] at hM ⊢
  rw [abs_le] at hEn hE₀
  constructor <;> linarith [hM.1, hM.2, hEn.1, hEn.2, hE₀.1, hE₀.2]

/-- **Weak convergence of the sinc measures.** When the limiting Lévy measure does not charge
`{|x| = 1}`, the sinc measures of triplets converge weakly exactly when the Lévy measures converge
away from the origin and the truncated second moments converge. -/
theorem tendsto_sincFiniteMeasure_iff (h1 : T₀.levyMeasure {x | |x| = 1} = 0) :
    Tendsto (fun n ↦ (T n).sincFiniteMeasure) atTop (𝓝 T₀.sincFiniteMeasure) ↔
      TendstoAwayFromZero (fun n ↦ (T n).levyMeasure) T₀.levyMeasure ∧
        Tendsto (fun n ↦ (T n).truncVar) atTop (𝓝 T₀.truncVar) :=
  ⟨fun h ↦ ⟨tendstoAwayFromZero_of_tendsto_sincFiniteMeasure h,
      tendsto_truncVar_of_tendsto_sincFiniteMeasure h h1⟩,
    fun h ↦ tendsto_sincFiniteMeasure_of_tendstoAwayFromZero h.1 h.2
      (tendsto_levyMeasure_real_one_lt_abs h.1 h1)⟩

/-- Locally uniform convergence of the exponents gives weak convergence of the sinc measures,
whose characteristic functions are averaged second differences of the exponents. -/
private theorem tendsto_sincFiniteMeasure_of_tendstoLocallyUniformly
    (h : TendstoLocallyUniformly (fun n ↦ (T n).exponent) T₀.exponent atTop) :
    Tendsto (fun n ↦ (T n).sincFiniteMeasure) atTop (𝓝 T₀.sincFiniteMeasure) := by
  obtain ⟨κ, ⟨hκ, hlim⟩, -⟩ := exists_finiteMeasure_of_tendsto_charFun
    (μ := fun n ↦ (T n).sincFiniteMeasure) (f := charFun T₀.sincMeasure)
    continuous_charFun_of_opensMeasurableSpace.continuousAt fun t ↦ by
      simpa only [toMeasure_sincFiniteMeasure, ← charFun_sincMeasure] using
        tendsto_charFun_sincMeasure h t
  rwa [show κ = T₀.sincFiniteMeasure from
    FiniteMeasure.toMeasure_injective (Measure.ext_of_charFun (by simpa using hκ))] at hlim

end Sequence

end LevyTriplet

/-- **Convergence of exponents.** Let the laws `μ n` and `μ₀` on `ℝ` have triplets `T n` and `T₀`.
If the Lévy–Khintchine exponents of the `T n` converge pointwise to that of `T₀`, then `μ n → μ₀`
weakly. -/
theorem tendsto_of_tendsto_exponent {μ : ℕ → ProbabilityMeasure ℝ} {μ₀ : ProbabilityMeasure ℝ}
    {T : ℕ → LevyTriplet} {T₀ : LevyTriplet} (hT : ∀ n, HasLevyTriplet (μ n) (T n))
    (hT₀ : HasLevyTriplet μ₀ T₀)
    (h : ∀ t, Tendsto (fun n ↦ (T n).exponent t) atTop (𝓝 (T₀.exponent t))) :
    Tendsto μ atTop (𝓝 μ₀) :=
  ProbabilityMeasure.tendsto_iff_tendsto_charFun.2 fun t ↦ by
    simpa only [(hT _).charFun_eq t, hT₀.charFun_eq t] using (h t).cexp

/-- **Sufficient conditions for convergence of infinitely divisible laws.** Let the laws `μ n` and
`μ₀` on `ℝ` have triplets `T n` and `T₀`. If the Lévy measures converge away from the origin, the
Lévy masses of `(1, ∞)` and of `(-∞, -1)` converge, and the truncated second moments and the drifts
converge, then `μ n → μ₀` weakly. The limiting Lévy measure may charge `{|x| = 1}`; when it does
not, the convergence of the two masses follows from that away from the origin, and the conditions
are also necessary (`TauCeti.tendsto_iff_levyTriplet`). -/
theorem tendsto_of_tendsto_levyTriplet {μ : ℕ → ProbabilityMeasure ℝ} {μ₀ : ProbabilityMeasure ℝ}
    {T : ℕ → LevyTriplet} {T₀ : LevyTriplet} (hT : ∀ n, HasLevyTriplet (μ n) (T n))
    (hT₀ : HasLevyTriplet μ₀ T₀)
    (hν : TendstoAwayFromZero (fun n ↦ (T n).levyMeasure) T₀.levyMeasure)
    (hright : Tendsto (fun n ↦ (T n).levyMeasure.real (Ioi 1)) atTop
      (𝓝 (T₀.levyMeasure.real (Ioi 1))))
    (hleft : Tendsto (fun n ↦ (T n).levyMeasure.real (Iio (-1))) atTop
      (𝓝 (T₀.levyMeasure.real (Iio (-1)))))
    (hv : Tendsto (fun n ↦ (T n).truncVar) atTop (𝓝 T₀.truncVar))
    (hb : Tendsto (fun n ↦ (T n).drift) atTop (𝓝 T₀.drift)) :
    Tendsto μ atTop (𝓝 μ₀) := by
  have hκ := LevyTriplet.tendsto_sincFiniteMeasure_of_tendstoAwayFromZero hν hv
    (by simpa only [LevyTriplet.measureReal_abs_gt_eq_add _ one_pos] using hright.add hleft)
  refine tendsto_of_tendsto_exponent hT hT₀ fun t ↦ ?_
  have hc := hright.sub hleft
  simp only [← LevyTriplet.integral_max_neg_min_sub_truncate_one] at hc
  simpa only [LevyTriplet.toMeasure_sincFiniteMeasure, ofReal_add,
    LevyTriplet.exponent_eq_integral_sincLevyKernel] using
    LevyTriplet.tendsto_exponent_of_tendsto_sincFiniteMeasure hκ (hb.add hc) t

/-- **Convergence of infinitely divisible laws.** Let the laws `μ n` and `μ₀` on `ℝ` have triplets
`T n` and `T₀`, where the Lévy measure of `T₀` does not charge `{|x| = 1}`. Then `μ n → μ₀` weakly
if and only if the Lévy measures converge away from the origin, the truncated second moments
converge and the drifts converge (Kallenberg, *Foundations of Modern Probability*,
Theorem 7.7(ii)). -/
theorem tendsto_iff_levyTriplet {μ : ℕ → ProbabilityMeasure ℝ} {μ₀ : ProbabilityMeasure ℝ}
    {T : ℕ → LevyTriplet} {T₀ : LevyTriplet} (hT : ∀ n, HasLevyTriplet (μ n) (T n))
    (hT₀ : HasLevyTriplet μ₀ T₀) (h1 : T₀.levyMeasure {x | |x| = 1} = 0) :
    Tendsto μ atTop (𝓝 μ₀) ↔
      TendstoAwayFromZero (fun n ↦ (T n).levyMeasure) T₀.levyMeasure ∧
        Tendsto (fun n ↦ (T n).truncVar) atTop (𝓝 T₀.truncVar) ∧
        Tendsto (fun n ↦ (T n).drift) atTop (𝓝 T₀.drift) := by
  constructor
  · intro h
    -- The exponents, the distinguished logarithms of the characteristic functions, converge
    -- locally uniformly.
    have hψ : TendstoLocallyUniformly (fun n ↦ (T n).exponent) T₀.exponent atTop := by
      have := tendstoLocallyUniformly_distLog (fun n ↦ continuous_charFun_of_opensMeasurableSpace)
        (fun n ↦ by simp) (fun n t ↦ by simp [(hT n).charFun_eq t])
        (fun t ↦ by simp [hT₀.charFun_eq t]) (tendstoLocallyUniformly_charFun h)
      simpa only [(hT _).distLog_charFun, hT₀.distLog_charFun] using this
    have hκ := LevyTriplet.tendsto_sincFiniteMeasure_of_tendstoLocallyUniformly hψ
    obtain ⟨hν, hv⟩ := (LevyTriplet.tendsto_sincFiniteMeasure_iff h1).1 hκ
    refine ⟨hν, hv, ?_⟩
    have hc := (LevyTriplet.tendsto_levyMeasure_real_Ioi_one hν h1).sub
      (LevyTriplet.tendsto_levyMeasure_real_Iio_neg_one hν h1)
    simp only [← LevyTriplet.integral_max_neg_min_sub_truncate_one] at hc
    have hb := (LevyTriplet.tendsto_drift_add_of_tendstoLocallyUniformly hψ hκ).sub hc
    simpa only [LevyTriplet.toMeasure_sincFiniteMeasure,
      LevyTriplet.im_exponent_one_sub_integral_sincLevyKernel, add_sub_cancel_right] using hb
  · rintro ⟨hν, hv, hb⟩
    exact tendsto_of_tendsto_levyTriplet hT hT₀ hν
      (LevyTriplet.tendsto_levyMeasure_real_Ioi_one hν h1)
      (LevyTriplet.tendsto_levyMeasure_real_Iio_neg_one hν h1) hv hb

/-- **Convergence of Lévy measures.** Let the laws `μ n` and `μ₀` on `ℝ` have triplets `T n` and
`T₀`. If `μ n → μ₀` weakly, then the Lévy measures of `T n` converge to that of `T₀` away from the
origin. Unlike `TauCeti.tendsto_iff_levyTriplet`, this needs no hypothesis on the Lévy mass of
`{|x| = 1}`. -/
theorem tendstoAwayFromZero_levyMeasure_of_tendsto {μ : ℕ → ProbabilityMeasure ℝ}
    {μ₀ : ProbabilityMeasure ℝ} {T : ℕ → LevyTriplet} {T₀ : LevyTriplet}
    (hT : ∀ n, HasLevyTriplet (μ n) (T n)) (hT₀ : HasLevyTriplet μ₀ T₀)
    (h : Tendsto μ atTop (𝓝 μ₀)) :
    TendstoAwayFromZero (fun n ↦ (T n).levyMeasure) T₀.levyMeasure := by
  -- Dilate by `r⁻¹`, for a radius `r > 0` whose sphere `T₀.levyMeasure` does not charge, so that
  -- the image of `T₀.levyMeasure` does not charge `{|x| = 1}`.
  obtain ⟨r, hr, hr0⟩ := exists_null_frontier_thickening T₀.levyMeasure {0} zero_lt_one
  rw [Metric.thickening_singleton, frontier_ball _ hr.1.ne'] at hr0
  have ha : r⁻¹ ≠ 0 := inv_ne_zero hr.1.ne'
  have hmap (m : ProbabilityMeasure ℝ) (S : LevyTriplet) (hS : HasLevyTriplet m S) :
      HasLevyTriplet (m.map (r⁻¹ * ·)) (S.mapAffine ha 0) := by
    simpa only [ProbabilityMeasure.toMeasure_map, add_zero] using hS.map_mul_add ha 0
  have h1 : (T₀.mapAffine ha 0).levyMeasure {x | |x| = 1} = 0 := by
    rw [LevyTriplet.mapAffine_levyMeasure, Measure.map_apply (by fun_prop)
      (measurableSet_eq_fun (by fun_prop) measurable_const)]
    convert hr0 using 2
    ext x
    simp [abs_mul, abs_of_pos hr.1, inv_mul_eq_one₀ hr.1.ne', eq_comm]
  have hlim := ((tendsto_iff_levyTriplet (fun n ↦ hmap _ _ (hT n)) (hmap _ _ hT₀) h1).1
    (((ProbabilityMeasure.continuous_map (continuous_const_mul r⁻¹)).tendsto μ₀).comp h)).1
  simpa only [LevyTriplet.mapAffine_levyMeasure, tendstoAwayFromZero_map_mul_iff ha] using hlim

namespace LevyTriplet

/-! ### Convergence of triplets from their exponents -/

variable {T : ℕ → LevyTriplet} {T₀ : LevyTriplet}

/-- Triplets whose exponents converge pointwise are the triplets of laws that converge weakly. -/
private theorem exists_tendsto_of_tendsto_exponent
    (h : ∀ t, Tendsto (fun n ↦ (T n).exponent t) atTop (𝓝 (T₀.exponent t))) :
    ∃ (μ : ℕ → ProbabilityMeasure ℝ) (μ₀ : ProbabilityMeasure ℝ),
      (∀ n, HasLevyTriplet (μ n) (T n)) ∧ HasLevyTriplet μ₀ T₀ ∧ Tendsto μ atTop (𝓝 μ₀) := by
  have hex (S : LevyTriplet) : ∃ μ : ProbabilityMeasure ℝ, HasLevyTriplet μ S := by
    obtain ⟨μ, -, hμ⟩ := S.exists_hasLevyTriplet
    exact ⟨⟨μ, hμ.isProbabilityMeasure⟩, hμ⟩
  choose μ hμ using hex
  exact ⟨_, _, fun n ↦ hμ (T n), hμ T₀, tendsto_of_tendsto_exponent (fun n ↦ hμ (T n)) (hμ T₀) h⟩

/-- If the exponents of the triplets `T n` converge pointwise to that of `T₀`, then the Lévy
measures of the `T n` converge to that of `T₀` away from the origin. -/
theorem tendstoAwayFromZero_of_tendsto_exponent
    (h : ∀ t, Tendsto (fun n ↦ (T n).exponent t) atTop (𝓝 (T₀.exponent t))) :
    TendstoAwayFromZero (fun n ↦ (T n).levyMeasure) T₀.levyMeasure := by
  obtain ⟨μ, μ₀, hμ, hμ₀, hlim⟩ := exists_tendsto_of_tendsto_exponent h
  exact tendstoAwayFromZero_levyMeasure_of_tendsto hμ hμ₀ hlim

/-- If the exponents of the triplets `T n` converge pointwise to that of `T₀`, and the Lévy measure
of `T₀` does not charge `{|x| = 1}`, then the truncated second moments of the `T n` converge to that
of `T₀`. -/
theorem tendsto_truncVar_of_tendsto_exponent (h1 : T₀.levyMeasure {x | |x| = 1} = 0)
    (h : ∀ t, Tendsto (fun n ↦ (T n).exponent t) atTop (𝓝 (T₀.exponent t))) :
    Tendsto (fun n ↦ (T n).truncVar) atTop (𝓝 T₀.truncVar) := by
  obtain ⟨μ, μ₀, hμ, hμ₀, hlim⟩ := exists_tendsto_of_tendsto_exponent h
  exact ((tendsto_iff_levyTriplet hμ hμ₀ h1).1 hlim).2.1

/-- If the exponents of the triplets `T n` converge pointwise to that of `T₀`, and the Lévy measure
of `T₀` does not charge `{|x| = 1}`, then the drifts of the `T n` converge to that of `T₀`. -/
theorem tendsto_drift_of_tendsto_exponent (h1 : T₀.levyMeasure {x | |x| = 1} = 0)
    (h : ∀ t, Tendsto (fun n ↦ (T n).exponent t) atTop (𝓝 (T₀.exponent t))) :
    Tendsto (fun n ↦ (T n).drift) atTop (𝓝 T₀.drift) := by
  obtain ⟨μ, μ₀, hμ, hμ₀, hlim⟩ := exists_tendsto_of_tendsto_exponent h
  exact ((tendsto_iff_levyTriplet hμ hμ₀ h1).1 hlim).2.2

end LevyTriplet

end TauCeti
