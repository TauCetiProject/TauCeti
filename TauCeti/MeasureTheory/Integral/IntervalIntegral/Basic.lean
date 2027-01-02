/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Int.Interval
public import Mathlib.MeasureTheory.Integral.IntervalAverage
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith
import Mathlib.Topology.MetricSpace.Equicontinuity
import TauCeti.Analysis.Convex.Segment.Basic
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.Topology.Path.Extend.Basic

/-!
# Additional lemmas for interval integrals

This file records general-purpose lemmas about interval integrals `∫ x in a..b, f x ∂μ` that do
not belong to any particular application.

## Main results

* `TauCeti.intervalIntegral.norm_integral_smul_eq_norm_integral_abs_smul`: replacing a real weight
  of constant weak sign almost everywhere by its absolute value preserves the norm of an interval
  integral, without integrability or completeness assumptions.
* `TauCeti.intervalIntegral.integral_eq_neg_integral_comp_neg`: the substitution `t ↦ -t` turns
  the integral over `a..b` into minus the integral over `-a..-b`.
* `TauCeti.intervalIntegral.sum_integral_adjacent_intervals_fin` and
  `TauCeti.intervalIntegral.sum_integral_adjacent_intervals_Ico_int`: additivity of interval
  integrals over `Fin`-indexed and `ℤ`-indexed (`Finset.Ico a n`) partitions;
  `TauCeti.intervalIntegral.sum_integral_adjacent_intervals_add_mul`: additivity over the `n`
  adjacent panels `[a + i h, a + (i + 1) h]` of width `h`.
* `MonotoneOn.mul_sub_le_intervalIntegral`: the integral of a nondecreasing function from
  `a` to `b` is at least `f a * (b - a)` in either order of the endpoints.
* `MonotoneOn.intervalIntegrable_mul`: the product of a monotone function and an interval integrable
  function is interval integrable.
* `IntervalIntegrable.exists_mul_le_intervalIntegral`: a function integrable on `[a, b]`, `a < b`,
  has a point `x ∈ (a, b)` with `(b - a) * f x ≤ ∫ t in a..b, f t`.
* `TauCeti.intervalIntegral.monotoneOn_primitive_of_nonneg`: the primitive `t ↦ ∫ x in a..t, f x`
  of a function that is nonnegative and interval integrable on `[a, b]` is nondecreasing on
  `[a, b]`.
* `Continuous.eq_zero_of_nonneg_of_tendsto_integral_zero`: a nonnegative continuous
  function on `ℝ` whose integrals over `[-R, R]` tend to `0` vanishes.
* `TauCeti.intervalIntegral.strictMonoOn_primitive_iff_integral_pos`: for a vector-valued weight
  in a preordered real normed space where translations preserve strict order, assume interval
  integrability from the base point to every point of a set. The primitive is strictly increasing
  there exactly when the integral from `u` to `v` is positive for every `u < v` in the set.
* `ContinuousOn.strictMonoOn_primitive`: for a locally finite measure positive on nonempty
  open sets, a continuous weight positive in the interior gives a strictly increasing
  primitive based in the interval, even in the presence of point masses.
* `TauCeti.intervalIntegral.strictMonoOn_primitive_of_ae_pos`: for a measure vanishing on
  singletons and positive on nonempty open sets, almost everywhere positivity in the interior
  of an interval suffices for strict increase, given interval integrability from the base
  point to every point of the interval. For the same measures,
  `IntervalIntegrable.strictMonoOn_primitive` gives the closed-interval case with pointwise
  positivity in the interior.
* `TauCeti.intervalIntegral.eq_of_integral_eq_sub`: if the increments of `F` are the interval
  integrals of a function vanishing outside `[-r, r]` with total integral zero, then `F` is
  constant outside `[-r, r]`.
* `TauCeti.intervalIntegral.integral_re_mul_im_sub_im_mul_re_eq`: a polarization identity
  expressing `∫ (x v - y u)` for `f = x + i y` and `g = u + i v` through the integrals of
  `‖g‖²`, `‖f‖²` and `‖g - i k f‖²`.
* `TauCeti.intervalIntegral.norm_sub_sub_integral_le`: the defect `a₂ - a₁ - ∫ g` from an integral
  equation changes by at most the changes of the endpoint values plus `δ |t₂ - t₁|` when the
  integrand changes by at most `δ`.
* `TauCeti.intervalIntegral.abs_integral_le_of_abs_le_const`: a real function bounded by `C` in
  absolute value on `uIoc a b` has integral over `a..b` bounded by `C * |b - a|` in absolute value.
* `TauCeti.intervalIntegral.abs_integral_sq_sub_integral_sq_le`: for `|f|, |g| ≤ M` and
  `|f - g| ≤ δ` on `uIoc a b`, `|∫_a^b f² - ∫_a^b g²| ≤ 2 M δ |b - a|`.
* `TauCeti.intervalIntegral.integral_mul_le_mul_of_le_of_integral_le`: if `0 ≤ β` and `y ≤ Y` on
  `[a, b]`, with `0 ≤ Y` and `∫ₐᵇ β ≤ B`, then `∫ₐᵇ β y ≤ Y B`.
* `TauCeti.intervalIntegral.norm_sub_smul_sub_integral_le`: bounding
  `‖(v - u) • c - ∫ t in u..v, g t‖` by `C * |v - u|` when `‖c - g t‖ ≤ C` on `uIoc u v`.
* `TauCeti.intervalIntegral.norm_sub_inv_smul_integral_le`: a value within `C` of `f` on `(a, b]`
  is within `C` of the mean `(b - a)⁻¹ • ∫ t in a..b, f t`.
* `TauCeti.intervalIntegral.sum_integral_lineMap_div`: splitting an interval integral over `a..b`
  as the sum of integrals over the `N + 1` uniform affine subintervals.
* `TauCeti.intervalIntegral.norm_riemannSum_sub_integral_le`: quantitative error bound for
  uniform `(N + 1)`-subinterval left-endpoint Riemann sums in terms of subinterval oscillation.
* `LipschitzWith.norm_riemannSum_sub_integral_le`: the uniform left-endpoint Riemann sum of a
  `K`-Lipschitz function has error at most `K * (b - a)² / n`, for `n ≠ 0`.
* `TauCeti.intervalIntegral.tendsto_integral_nhds_zero_of_ae_norm_le`: if `‖F i x‖ ≤ B i` almost
  everywhere on `Ι a b` eventually along `l` and `B i → 0`, then `∫ x in a..b, F i x ∂μ → 0`.
* `TauCeti.intervalIntegral.eq_zero_of_tendsto_average_const`: a constant whose time averages
  `T⁻¹ ∫₀ᵀ c dt` tend to `0` vanishes.
* `TauCeti.intervalIntegral.integral_eq_integral_Ioo_of_le`: for `a ≤ b` and a measure vanishing
  on singletons, the integral over `a..b` is the integral over `Ioo a b`.
* `TauCeti.intervalIntegral.integral_eq_integral_of_support_subset_Icc`: for a measure vanishing
  on singletons, the integral of a function supported in `Icc a b` is its integral over `a..b`.
* `TauCeti.intervalIntegral.integral_eq_zero_of_forall_lt`: for `b ≤ a` and a measure vanishing
  on singletons, the integral over `a..b` of a function vanishing on `(-∞, a)` is zero.
* `IntervalIntegrable.of_forall_eq_zero`, `TauCeti.intervalIntegral.integral_eq_of_forall_eq_zero`:
  for a measure vanishing on singletons and a function vanishing strictly between `b` and `c`,
  integrability over `a..b` gives integrability over `a..c`, and the two integrals are equal.
* `TauCeti.intervalIntegral_sub_intervalAverage`: subtracting its average over `a..b` from a
  function leaves a function of integral zero over `a..b`.
* `TauCeti.setLIntegral_Ioo_ofReal_eq_ofReal_intervalIntegral`: for `F` interval integrable and
  nonnegative on `(a, b)`, `∫⁻ t in Ioo a b, ofReal (F t) = ofReal (∫ t in a..b, F t)`.
* `TauCeti.tendsto_intervalIntegral_atTop_atBot`: the accumulated integral of a locally
  integrable function bounded below almost everywhere by a positive constant tends to `+∞` at
  `+∞` and to `-∞` at `-∞`.
* `TauCeti.integral_integral_sub_mul_mul`: the double integral
  `∫_u^v ∫_{u'}^{v'} (t - s) F(s) G(t) dt ds` over a product of two segments is the determinant
  `(∫ F) (∫ t G) - (∫ s F) (∫ G)` of the first two moments of `F` and `G`.
* `TauCeti.intervalIntegral.integral_mul_comp_mul_neg`: for an even `f : ℂ → ℂ`, the integral
  `∫ t in a..b, z f(tz)` is odd in `z`; `TauCeti.intervalIntegral.integral_mul_comp_mul_conj`:
  for `f` commuting with conjugation, it commutes with conjugation in `z`.
* `MeasureTheory.IntegrableOn.intervalIntegrable_of_mem_Icc`: a function integrable on `(a, b)`
  for a measure without mass at points is interval integrable between any two points of `[a, b]`.
* `IntervalIntegrable.of_forall_integrableOn_Ioc`: a function integrable on every `(c, x]` is
  interval integrable between any two points of `[c, ∞)`.
* `MeasureTheory.MemLp.intervalIntegrable_of_Icc`: an `Lᵖ` function with `1 ≤ p` on a finite
  measure closed interval is interval integrable between its endpoints.
* `MeasureTheory.IntegrableOn.intervalIntegrable_clm_comp`: for an operator field `P` integrable
  on `[a, b]` and an operator field `N` continuous on `[a, b]`, the composition `u ↦ P u ∘L N u`
  is interval integrable between any two points of `[a, b]`.
* `TauCeti.intervalIntegral.norm_integral_le_setIntegral_norm` and
  `TauCeti.intervalIntegral.norm_integral_le_abs_of_ae_norm_le`: for such a function
  and measure, the integral between two points of `[a, b]` is bounded by the `L¹(a, b)` norm, and
  by the integral of a function dominating `‖f‖` almost everywhere on `(a, b)`.
* `TauCeti.intervalIntegral.abs_integral_norm_le`: for `M` integrable on `[a, b]`, the integral
  of `‖M‖` between two points of `[a, b]` is at most its integral over `[a, b]`.
* `TauCeti.intervalIntegral.abs_integral_norm_le_abs_integral_of_norm_le`: if `‖M‖ ≤ m` almost
  everywhere between `c` and `d`, then `|∫ r in c..d, ‖M r‖| ≤ |∫ r in c..d, m r|`.
* `MeasureTheory.IntegrableOn.setIntegral_Ioo_eq_sub`: for `f` integrable on `(a, b)`, the
  integral over a subinterval `(s, t)` is a difference of primitives based at any `c ∈ [a, b]`.
* `MeasureTheory.Integrable.norm_intervalIntegral_le_integral_norm`: an interval integral of an
  integrable function is bounded in norm by the integral of its norm over the whole space.
* `MeasureTheory.setIntegral_Ioc_comp_add_left`: translating a set integral over `(a, b]` to one
  over `(d + a, d + b]`.
* `MeasureTheory.IntegrableOn.comp_add_right_Icc`: a function integrable on `[a, b]` has its
  translate `u ↦ f (u + c)` integrable on `[a - c, b - c]`.
* `intervalIntegral.integral_of_not_completeSpace`: in an incomplete codomain every interval
  integral is `0`.
* `ContinuousOn.eqOn_zero_of_intervalIntegral_eq_zero`: for a measure positive on nonempty open
  sets, a real function continuous on `(a, b)`, interval integrable and almost everywhere
  nonnegative on `(a, b]`, with integral zero over `a..b`, vanishes on `(a, b)`.
* `ContinuousLinearEquiv.intervalIntegral_comp_comm`: a continuous linear equivalence commutes
  with interval integrals, with no integrability assumption.
* `PiLp.ofLp_intervalIntegral`: `WithLp.ofLp` commutes with interval integrals of `PiLp`-valued
  functions, with no integrability assumption.
* `MeasureTheory.LocallyIntegrableOn.intervalIntegrable_comp_max`: if `f` is locally integrable
  on `[c, ∞)`, then its constant extension `x ↦ f (max x c)` is interval integrable on every
  interval.
* `MeasureTheory.LocallyIntegrableOn.intervalIntegrable`: if `f` is locally integrable on a set
  `s` containing `[[x, y]]`, then `f` is interval integrable between `x` and `y`.
* `MeasureTheory.LocallyIntegrableOn.monotoneOn_intervalIntegral`: if `f` is locally integrable
  and almost everywhere nonnegative on an interval `s`, then its primitive based at a point of `s`
  is nondecreasing on `s`.
* `MeasureTheory.LocallyIntegrable.intervalIntegrable`: a locally integrable function on `ℝ` is
  interval integrable between any two points.
* `LipschitzOnWith.integral_norm_sub_sq_le`: if `N` is `K`-Lipschitz on a set containing the
  values of `y` and `z` on `[a, b]`, then `∫ₐᵇ ‖N (y s) - N (z s)‖² ≤ K² ∫ₐᵇ ‖y s - z s‖²`.
* `TauCeti.intervalIntegral.tendstoUniformlyOn_riemannSum` and
  `TauCeti.intervalIntegral.tendsto_riemannSum`: for a Banach-space-valued function jointly
  continuous on `uIcc a b ×ˢ K` (with `K` compact), or continuous on `uIcc a b`, uniform
  left-endpoint Riemann sums converge uniformly on `K`, respectively pointwise, to
  `∫ t in a..b, f t`.
* `Path.intervalIntegral_extend_fract`: over `[0, 1]`, a loop read at the fractional part of the
  time has the same integrals as the loop itself.
* `IntervalIntegrable.locallyIntegrableOn_Ici_iff`: changing the endpoint of a half-line preserves
  local integrability if the function is integrable between the endpoints. This adapts a lemma
  from B. Braams’s `lean-SFIT`, `SFIT/Laplace/Substitution.lean`.
-/

public section

open MeasureTheory Set
open scoped ComplexConjugate

/-- If `f` is integrable between `a` and `b`, in either order, then `f` is locally integrable on
`[a, ∞)` if and only if it is locally integrable on `[b, ∞)`. -/
theorem IntervalIntegrable.locallyIntegrableOn_Ici_iff {E : Type*} [TopologicalSpace E]
    [ENormedAddMonoid E] [TopologicalSpace.PseudoMetrizableSpace E] {f : ℝ → E} {μ : Measure ℝ}
    [NullSingletonClass μ] {a b : ℝ} (hf : IntervalIntegrable f μ a b) :
    LocallyIntegrableOn f (Ici a) μ ↔ LocallyIntegrableOn f (Ici b) μ := by
  have key {a b : ℝ} (hf : IntervalIntegrable f μ a b) (hb : LocallyIntegrableOn f (Ici b) μ) :
      LocallyIntegrableOn f (Ici a) μ := by
    refine locallyIntegrableOn_Ici_of_integrableOn_Icc fun T hT ↦
      (integrableOn_congr_set_ae Ioc_ae_eq_Icc).1
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).1 ?_)
    rcases le_total T b with hTb | hbT
    · exact hf.mono_set (uIcc_subset_uIcc_left (mem_uIcc_of_le hT hTb))
    · exact hf.trans (hb.integrableOn_uIcc_of_Ici hbT).intervalIntegrable
  exact ⟨key hf.symm, key hf⟩

/-- A nondecreasing integrand gives a supporting line for its primitive at either endpoint,
even if the integrand has a jump there. -/
theorem MonotoneOn.mul_sub_le_intervalIntegral {f : ℝ → ℝ} {a b : ℝ}
    (hf : MonotoneOn f (uIcc a b)) : f a * (b - a) ≤ ∫ t in a..b, f t := by
  have hi : IntervalIntegrable f volume a b := hf.intervalIntegrable
  rw [mul_comm, ← smul_eq_mul, ← intervalIntegral.integral_const]
  rcases le_total a b with h | h
  · rw [uIcc_of_le h] at hf
    exact intervalIntegral.integral_mono_on h intervalIntegrable_const hi
      fun _ ht ↦ hf (left_mem_Icc.mpr h) ht ht.1
  · rw [uIcc_of_ge h] at hf
    rw [intervalIntegral.integral_symm, intervalIntegral.integral_symm (f := f), neg_le_neg_iff]
    exact intervalIntegral.integral_mono_on h hi.symm intervalIntegrable_const
      fun _ ht ↦ hf ht (right_mem_Icc.mpr h) ht.2

/-- The product of a function monotone on `[a, b]` and an interval integrable function is interval
integrable. -/
theorem MonotoneOn.intervalIntegrable_mul {A w : ℝ → ℝ} {a b : ℝ} {μ : Measure ℝ}
    (hA : MonotoneOn A (uIcc a b)) (hw : IntervalIntegrable w μ a b) :
    IntervalIntegrable (fun u ↦ A u * w u) μ a b := by
  rw [intervalIntegrable_iff] at hw ⊢
  refine hw.bdd_mul (c := max |A (min a b)| |A (max a b)|)
    (aemeasurable_restrict_of_monotoneOn measurableSet_uIoc
      (hA.mono uIoc_subset_uIcc)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
  have hu' := uIoc_subset_uIcc hu
  exact abs_le_max_abs_abs (hA ⟨le_rfl, min_le_max⟩ hu' hu'.1) (hA hu' ⟨min_le_max, le_rfl⟩ hu'.2)

/-- A function integrable on `[a, b]`, `a < b`, is somewhere in `(a, b)` at most its mean value:
`(b - a) * f x ≤ ∫ t in a..b, f t`. -/
theorem IntervalIntegrable.exists_mul_le_intervalIntegral {f : ℝ → ℝ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) (hab : a < b) :
    ∃ x ∈ Ioo a b, (b - a) * f x ≤ ∫ t in a..b, f t := by
  obtain ⟨x, hx, h⟩ := exists_le_setAverage (by simpa using hab) measure_Ioo_lt_top.ne
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).1 hf)
  refine ⟨x, hx, ?_⟩
  rwa [setAverage_eq, Real.volume_real_Ioo_of_le hab.le, smul_eq_mul,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le,
    le_inv_mul_iff₀ (sub_pos.2 hab)] at h

/-- An `Lᵖ` function for `1 ≤ p` on a finite measure closed interval is interval integrable
between its endpoints. -/
theorem MeasureTheory.MemLp.intervalIntegrable_of_Icc
    {E : Type*} [NormedAddCommGroup E] {a b : ℝ} {μ : Measure ℝ}
    [IsFiniteMeasure (μ.restrict (Icc a b))] {p : ENNReal} {f : ℝ → E}
    (hf : MemLp f p (μ.restrict (Icc a b))) (hp : 1 ≤ p) (hab : a ≤ b) :
    IntervalIntegrable f μ a b := by
  have hi : IntegrableOn f (Icc a b) μ := hf.integrable hp
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 (hi.mono_set Ioc_subset_Icc_self)

/-- An `Lᵖ` function for `1 ≤ p` on a finite measure half-open interval is interval integrable
between its ordered endpoints. -/
theorem MeasureTheory.MemLp.intervalIntegrable_of_Ioc
    {E : Type*} [TopologicalSpace E] [ENormedAddMonoid E]
    {a b : ℝ} {μ : Measure ℝ}
    [IsFiniteMeasure (μ.restrict (Ioc a b))] {p : ENNReal} {f : ℝ → E}
    (hf : MemLp f p (μ.restrict (Ioc a b))) (hp : 1 ≤ p) (hab : a ≤ b) :
    IntervalIntegrable f μ a b :=
  ⟨hf.integrable hp, by simp [Ioc_eq_empty_of_le hab]⟩

/-- The square of a real function in `L²` on a half-open interval is interval integrable
between its ordered endpoints. -/
theorem MeasureTheory.MemLp.intervalIntegrable_sq_of_Ioc
    {a b : ℝ} {μ : Measure ℝ} {f : ℝ → ℝ}
    (hf : MemLp f 2 (μ.restrict (Ioc a b))) (hab : a ≤ b) :
    IntervalIntegrable (fun t ↦ f t ^ 2) μ a b :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hf.integrable_sq

/-- For a measure vanishing on singletons, a function interval integrable from `a` to `b` and zero
strictly between `b` and `c` is interval integrable from `a` to `c`. The three endpoints may be in
any order. -/
theorem IntervalIntegrable.of_forall_eq_zero {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    {μ : Measure ℝ} [NullSingletonClass μ] {a b c : ℝ} (hf : IntervalIntegrable f μ a b)
    (h0 : ∀ t ∈ uIoo b c, f t = 0) : IntervalIntegrable f μ a c :=
  hf.trans (IntervalIntegrable.zero.congr_uIoo fun t ht ↦ (h0 t ht).symm)

/-- Conjugating an interval-integrable real or complex scalar function preserves
interval integrability for any measure on the real line. -/
theorem IntervalIntegrable.conj {K : Type*} [RCLike K] {f : ℝ → K}
    {μ : Measure ℝ} {a b : ℝ} (hf : IntervalIntegrable f μ a b) :
    IntervalIntegrable (fun x ↦ conj (f x)) μ a b := by
  have h : IntervalIntegrable (fun x ↦ (RCLike.conjCLE : K ≃L[ℝ] K) (f x)) μ a b :=
    ⟨(RCLike.conjCLE : K ≃L[ℝ] K).toContinuousLinearMap.integrable_comp hf.1,
      (RCLike.conjCLE : K ≃L[ℝ] K).toContinuousLinearMap.integrable_comp hf.2⟩
  simpa only [RCLike.conjCLE_apply] using h

namespace TauCeti

/-- For an observable bounded by `M`, a shift by `s` changes the average
over a time interval of length `T` by at most `2 * (M * |s|) / T`. -/
theorem dist_intervalAverage_add_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q : ℝ → E}
    (hi : ∀ a b, IntervalIntegrable q volume a b)
    {M : ℝ} (hb : ∀ t, ‖q t‖ ≤ M) {T : ℝ} (hT : 0 < T) (s : ℝ) :
    dist (⨍ t in (0 : ℝ)..T, q (t + s)) (⨍ t in (0 : ℝ)..T, q t) ≤ 2 * (M * |s|) / T := by
  have he : (∫ t in s..T + s, q t) - (∫ t in (0 : ℝ)..T, q t) =
      (∫ t in T..T + s, q t) - ∫ t in (0 : ℝ)..s, q t := by
    have h := (intervalIntegral.integral_add_adjacent_intervals (hi 0 s) (hi s (T + s))).trans
      (intervalIntegral.integral_add_adjacent_intervals (hi 0 T) (hi T (T + s))).symm
    rw [sub_eq_sub_iff_add_eq_add]
    simpa only [add_comm] using h
  have bound (a : ℝ) : ‖∫ t in a..a + s, q t‖ ≤ M * |s| := by
    simpa only [add_sub_cancel_left] using
      (intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := a + s)
        (f := q) fun _ _ ↦ hb _)
  rw [dist_eq_norm, interval_average_eq, interval_average_eq, ← smul_sub, norm_smul]
  simp only [sub_zero, Real.norm_eq_abs, abs_inv, abs_of_pos hT, ← div_eq_inv_mul]
  rw [intervalIntegral.integral_comp_add_right q s, zero_add, he, two_mul]
  exact div_le_div_of_nonneg_right ((norm_sub_le _ _).trans
    (add_le_add (bound T) (by simpa using bound 0))) hT.le

/-- Reflection symmetry on the averaging window gives equal averages at opposite centers. -/
theorem intervalAverage_neg_sub_add_of_even {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {r x : ℝ} (he : ∀ t ∈ uIcc (x - r) (x + r), f (-t) = f t) :
    ⨍ t in -x - r..-x + r, f t = ⨍ t in x - r..x + r, f t := by
  have h := intervalIntegral.integral_congr (μ := volume) he
  rw [intervalIntegral.integral_comp_neg, neg_add', neg_sub', sub_neg_eq_add] at h
  simp only [interval_average_eq, add_sub_sub_cancel, h]

namespace intervalIntegral

/-- **Reflection of an interval integral.** The substitution `t ↦ -t` negates both endpoints, in
the same order, and changes the sign of the integral. -/
theorem integral_eq_neg_integral_comp_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) (a b : ℝ) :
    ∫ t in a..b, g t = -∫ t in -a..-b, g (-t) := by
  rw [intervalIntegral.integral_comp_neg, neg_neg, neg_neg, ← intervalIntegral.integral_symm]

/-- For ordered endpoints and a measure giving points zero mass, the closed interval integral
agrees with the oriented interval integral. -/
theorem integral_Icc_eq_intervalIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure ℝ} [NullSingletonClass μ] {a b : ℝ} (hab : a ≤ b) {f : ℝ → E} :
    ∫ x in Icc a b, f x ∂μ = ∫ x in a..b, f x ∂μ :=
  integral_Icc_eq_integral_Ioc.trans (intervalIntegral.integral_of_le hab).symm

/-- For a measure for which points are null, the interval integral over `a..b` of a function
supported in `[a, b]` is its integral over the whole line. -/
theorem integral_eq_integral_of_support_subset_Icc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure ℝ} [NullSingletonClass μ] {f : ℝ → E} {a b : ℝ}
    (h : Function.support f ⊆ Icc a b) : ∫ x in a..b, f x ∂μ = ∫ x, f x ∂μ := by
  rcases le_or_gt a b with hab | hab
  · rw [← integral_Icc_eq_intervalIntegral hab]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero (Function.support_subset_iff'.1 h)
  · rw [Icc_eq_empty hab.not_ge, subset_empty_iff, Function.support_eq_empty_iff] at h
    simp [h]

open Filter in
/-- If `f` is not interval integrable on `a..b` with `a ≤ b`, then its primitive from `a`
is eventually zero at positive infinity. -/
theorem eventually_integral_eq_zero_of_not_intervalIntegrable {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (h : ¬IntervalIntegrable f volume a b) : ∀ᶠ x in atTop, ∫ t in a..x, f t = 0 := by
  filter_upwards [eventually_ge_atTop b] with x hx
  exact intervalIntegral.integral_undef fun hi ↦ h (hi.mono_set
    (uIcc_subset_uIcc_left (mem_uIcc_of_le hab hx)))


/-- For a real weight of constant weak sign almost everywhere on the interval, replacing the
weight by its absolute value preserves the norm of the integral. -/
theorem norm_integral_smul_eq_norm_integral_abs_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure ℝ} {a b : ℝ} {g : ℝ → ℝ} (F : ℝ → E)
    (hg : (∀ᵐ x ∂μ.restrict (uIoc a b), 0 ≤ g x) ∨
      (∀ᵐ x ∂μ.restrict (uIoc a b), g x ≤ 0)) :
    ‖∫ x in a..b, g x • F x ∂μ‖ = ‖∫ x in a..b, |g x| • F x ∂μ‖ := by
  rcases hg with hp | hn
  · congr 1
    apply _root_.intervalIntegral.integral_congr_ae_restrict
    filter_upwards [hp] with x hx
    rw [abs_of_nonneg hx]
  · have heq : (∫ x in a..b, g x • F x ∂μ) =
        -(∫ x in a..b, |g x| • F x ∂μ) := by
      rw [← _root_.intervalIntegral.integral_neg]
      apply _root_.intervalIntegral.integral_congr_ae_restrict
      filter_upwards [hn] with x hx
      simp only [abs_of_nonpos hx, neg_smul, neg_neg]
    rw [heq, norm_neg]

/-- Interval integrals add over a `Fin`-indexed partition, which need not be increasing. -/
theorem sum_integral_adjacent_intervals_fin {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure ℝ} {f : ℝ → E} {n : ℕ} (τ : Fin (n + 1) → ℝ)
    (hint : ∀ i : Fin n, IntervalIntegrable f μ (τ i.castSucc) (τ i.succ)) :
    ∑ i : Fin n, ∫ t in τ i.castSucc..τ i.succ, f t ∂μ =
      ∫ t in τ 0..τ (Fin.last n), f t ∂μ := by
  let a (k : ℕ) := τ (Fin.ofNat (n + 1) k)
  have ha (i : Fin (n + 1)) : a i = τ i := by
    simp [a, Fin.ofNat_eq_cast]
  have hint' (k : ℕ) (hk : k < n) : IntervalIntegrable f μ (a k) (a (k + 1)) := by
    simpa only [← ha (⟨k, hk⟩ : Fin n).castSucc, ← ha (⟨k, hk⟩ : Fin n).succ,
      Fin.val_castSucc, Fin.val_succ, Fin.val_mk] using hint ⟨k, hk⟩
  have h0 : a 0 = τ 0 := by simpa only [Fin.val_zero] using ha 0
  have hn : a n = τ (Fin.last n) := by simpa only [Fin.val_last] using ha (Fin.last n)
  have hsum := _root_.intervalIntegral.sum_integral_adjacent_intervals hint'
  rw [← Fin.sum_univ_eq_sum_range, h0, hn] at hsum
  rw [← hsum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [← ha i.castSucc, ← ha i.succ, Fin.val_castSucc, Fin.val_succ]

/-- Interval integrals add over an integer-indexed interval `Finset.Ico a n` (`a ≤ n`) for any
sequence of endpoints `τ : ℤ → ℝ` (which need not be monotone). -/
theorem sum_integral_adjacent_intervals_Ico_int {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure ℝ} {f : ℝ → E} {a n : ℤ} (han : a ≤ n) (τ : ℤ → ℝ)
    (hint : ∀ j ∈ Finset.Ico a n, IntervalIntegrable f μ (τ j) (τ (j + 1))) :
    ∑ j ∈ Finset.Ico a n, ∫ t in τ j..τ (j + 1), f t ∂μ = ∫ t in τ a..τ n, f t ∂μ := by
  rw [Int.Ico_eq_finset_map, Finset.sum_map]
  have hm : max (n - a) 0 = n - a := by omega
  have hsum := _root_.intervalIntegral.sum_integral_adjacent_intervals (n := (n - a).toNat)
    (a := fun k : ℕ => τ (a + k)) fun k hk => by
      simpa [Nat.cast_add, add_assoc] using hint (a + k) (Finset.mem_Ico.mpr (by omega))
  simpa [Nat.cast_add, add_assoc, hm] using hsum

/-- Interval integrals add over the `n` adjacent panels `[a + i h, a + (i + 1) h]` of width `h`,
which run from `a` to `a + n h`. No sign condition on `h` is needed. -/
theorem sum_integral_adjacent_intervals_add_mul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure ℝ} {f : ℝ → E} {a h : ℝ} {n : ℕ}
    (hint : ∀ i < n, IntervalIntegrable f μ (a + i * h) (a + (i + 1) * h)) :
    ∑ i ∈ Finset.range n, ∫ x in a + i * h..a + (i + 1) * h, f x ∂μ =
      ∫ x in a..a + n * h, f x ∂μ := by
  have hsum := _root_.intervalIntegral.sum_integral_adjacent_intervals (μ := μ)
    (a := fun i : ℕ ↦ a + i * h) (n := n) (by exact_mod_cast hint)
  simpa only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_add, Nat.cast_one] using hsum

/-- The primitive `t ↦ ∫ x in a..t, f x ∂μ` of a function that is almost everywhere nonnegative and
interval integrable on `[a, b]` is nondecreasing on `[a, b]`. -/
theorem monotoneOn_primitive_of_nonneg {f : ℝ → ℝ} {μ : Measure ℝ} {a b : ℝ}
    (hf : 0 ≤ᵐ[μ.restrict (Ioc a b)] f) (hfi : IntervalIntegrable f μ a b) :
    MonotoneOn (fun t ↦ ∫ x in a..t, f x ∂μ) (Icc a b) := fun _ hs _ ht hst ↦
  _root_.intervalIntegral.integral_mono_interval le_rfl hs.1 hst
    (ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right ht.2) le_rfl) hf)
    (hfi.mono_set (uIcc_subset_uIcc_left (mem_uIcc_of_le ht.1 ht.2)))

open Filter Topology in
/-- A nonnegative continuous function on `ℝ` whose integrals over `[-R, R]` tend to `0` as `R → ∞`
vanishes. -/
theorem _root_.Continuous.eq_zero_of_nonneg_of_tendsto_integral_zero {f : ℝ → ℝ} (hf : Continuous f)
    (hf₀ : ∀ s, 0 ≤ f s) (h : Tendsto (fun R : ℝ ↦ ∫ s in -R..R, f s) atTop (𝓝 0)) (s : ℝ) :
    f s = 0 := by
  by_contra hs
  -- The integral over `[-R₀, R₀]`, with `R₀ = |s| + 1`, is positive and bounds later ones below.
  have hR₀ : (0 : ℝ) < |s| + 1 := by positivity
  have hpos : 0 < ∫ s in -(|s| + 1)..|s| + 1, f s :=
    _root_.intervalIntegral.integral_pos (by linarith) hf.continuousOn (fun x _ ↦ hf₀ x)
      ⟨s, ⟨by linarith [neg_abs_le s], by linarith [le_abs_self s]⟩, (hf₀ s).lt_of_ne' hs⟩
  refine hpos.not_ge (ge_of_tendsto h ((eventually_ge_atTop (|s| + 1)).mono fun R hR ↦ ?_))
  exact _root_.intervalIntegral.integral_mono_interval (by linarith) (by linarith) hR
    (ae_of_all _ hf₀) (hf.intervalIntegrable _ _)

/-- A continuous multiple of the primitive of an a.e. nonnegative function that is
not interval integrable vanishes throughout the interval. Indeed, the primitive is monotone
up to every point where it is nonzero, but the undefined integral at `b` has value zero. -/
theorem _root_.ContinuousOn.eq_zero_of_eq_mul_integral_of_not_intervalIntegrable
    {f g : ℝ → ℝ} {a b c : ℝ} {μ : Measure ℝ} (hf : ContinuousOn f (Icc a b))
    (hg : 0 ≤ᵐ[μ.restrict (Ioc a b)] g) (hpi : ¬ IntervalIntegrable g μ a b)
    (hfc : ∀ x ∈ Icc a b, f x = c * ∫ t in a..x, g t ∂μ) {x : ℝ} (hx : x ∈ Icc a b) :
    f x = 0 := by
  by_contra hfx
  have hsub : Icc x b ⊆ Icc a b := Icc_subset_Icc_left hx.1
  have hfb : f b = 0 := by
    rw [hfc b (right_mem_Icc.2 (hx.1.trans hx.2)), _root_.intervalIntegral.integral_undef hpi,
      mul_zero]
  -- `f` takes the value `f x / 2 ≠ 0` at some `y ∈ [x, b]`.
  obtain ⟨y, hy, hfy⟩ : f x / 2 ∈ f '' uIcc x b :=
    intermediate_value_uIcc ((uIcc_of_le hx.2).symm ▸ hf.mono hsub) (by
      rw [hfb, mem_uIcc]
      rcases le_total 0 (f x) with h | h
      · exact .inr ⟨by linarith, by linarith⟩
      · exact .inl ⟨by linarith, by linarith⟩)
  rw [uIcc_of_le hx.2] at hy
  rw [hfc y (hsub hy), hfc x hx, mul_div_assoc] at hfy
  rw [hfc x hx] at hfx
  have hPx := right_ne_zero_of_mul hfx
  have hPy : ∫ t in a..y, g t ∂μ = (∫ t in a..x, g t ∂μ) / 2 :=
    mul_left_cancel₀ (left_ne_zero_of_mul hfx) hfy
  have hm := monotoneOn_primitive_of_nonneg
    (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right hy.2) hg)
    (_root_.intervalIntegral.intervalIntegrable_of_integral_ne_zero
      (hPy ▸ div_ne_zero hPx two_ne_zero))
  have h0 := hm (left_mem_Icc.2 (hx.1.trans hy.1)) ⟨hx.1, hy.1⟩ hx.1
  have h1 := hm ⟨hx.1, hy.1⟩ (right_mem_Icc.2 (hx.1.trans hy.1)) hy.1
  simp only [intervalIntegral.integral_same] at h0
  simp only [hPy] at h1
  exact hPx (by linarith)

/-- Let `f` take values in a preordered real normed space where translations preserve strict
order. Suppose `f` is interval integrable from `a` to each point of `s`. Its primitive is strictly
increasing on `s` exactly when the integral from `u` to `v` is positive for every `u < v` in `s`.
The base point `a` can lie outside `s`. -/
theorem strictMonoOn_primitive_iff_integral_pos {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Preorder E] [AddRightStrictMono E] {f : ℝ → E} {μ : Measure ℝ}
    {a : ℝ} {s : Set ℝ} (hfi : ∀ t ∈ s, IntervalIntegrable f μ a t) :
    StrictMonoOn (fun t ↦ ∫ x in a..t, f x ∂μ) s ↔
      ∀ u ∈ s, ∀ v ∈ s, u < v → 0 < ∫ x in u..v, f x ∂μ := by
  constructor
  · intro hm u hu v hv huv
    rw [← _root_.intervalIntegral.integral_interval_sub_left (hfi v hv) (hfi u hu)]
    exact sub_pos.mpr (hm hu hv huv)
  · intro h u hu v hv huv
    rw [← sub_pos, _root_.intervalIntegral.integral_interval_sub_left (hfi v hv) (hfi u hu)]
    exact h u hu v hv huv

/-- For a locally finite measure positive on nonempty open sets, the primitive based in an
interval is strictly increasing there if the continuous weight is positive in the interior.
Point masses are allowed because continuity forces nonnegative values at the included
endpoints of any nontrivial interval. -/
theorem _root_.ContinuousOn.strictMonoOn_primitive {μ : Measure ℝ}
    [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] {w : ℝ → ℝ} {s : Set ℝ} {a : ℝ}
    (hw : ContinuousOn w s) (hc : s.OrdConnected) (ha : a ∈ s) (hpos : ∀ t ∈ interior s, 0 < w t) :
    StrictMonoOn (fun b ↦ ∫ r in a..b, w r ∂μ) s := by
  refine (strictMonoOn_primitive_iff_integral_pos fun _ ht ↦
    (hw.mono (hc.uIcc_subset ha ht)).intervalIntegrable).mpr fun u hu v hv huv ↦ ?_
  have hsub := hc.out hu hv
  have hcont := hw.mono hsub
  have hp (t : ℝ) (ht : t ∈ Ioo u v) : 0 < w t :=
    hpos t (interior_maximal (Ioo_subset_Icc_self.trans hsub) isOpen_Ioo ht)
  have hn : 0 ≤ᵐ[μ.restrict (Ioc u v)] w := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    refine le_on_closure (fun x hx ↦ (hp x hx).le) continuousOn_const ?_ ?_
    · rwa [closure_Ioo huv.ne]
    · rw [closure_Ioo huv.ne]
      exact Ioc_subset_Icc_self ht
  rw [_root_.intervalIntegral.integral_of_le huv.le,
    setIntegral_pos_iff_support_of_nonneg_ae hn (hcont.intervalIntegrable_of_Icc huv.le).1]
  exact (isOpen_Ioo.measure_pos μ (nonempty_Ioo.mpr huv)).trans_le
    (measure_mono fun t ht ↦ ⟨(hp t ht).ne', Ioo_subset_Ioc_self ht⟩)

/-- If the increments of `F` are the interval integrals of a function `f` that vanishes outside
`[-r, r]` and has total integral zero, then `F` is constant outside `[-r, r]`. -/
theorem eq_of_integral_eq_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f F : ℝ → E} {r : ℝ} (hF : ∀ a b, ∫ t in a..b, f t = F b - F a)
    (hf : ∀ t, r < |t| → f t = 0) (h : ∫ t, f t = 0) {x y : ℝ} (hx : r < |x|) (hy : r < |y|) :
    F x = F y := by
  wlog hxy : x ≤ y generalizing x y
  · exact (this hy hx (le_of_not_ge hxy)).symm
  have hxy' := hF x y
  rw [_root_.intervalIntegral.integral_of_le hxy] at hxy'
  refine (sub_eq_zero.mp (hxy'.symm.trans ?_)).symm
  rcases lt_abs.mp hx with hx | hx <;> rcases lt_abs.mp hy with hy | hy
  · -- Both points lie to the right of `[-r, r]`, so `f` vanishes between them.
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ hf t (lt_abs.mpr (.inl ?_))
    linarith [ht.1]
  · -- `r < x ≤ y < -r` forces `r < 0`, so `f` vanishes everywhere.
    exact setIntegral_eq_zero_of_forall_eq_zero fun t _ ↦ hf t (by linarith [abs_nonneg t])
  · -- The interval `(x, y]` contains `[-r, r]`, so the integral over it is the total integral.
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ hf t ?_, h]
    rw [mem_Ioc, not_and_or, not_lt, not_le] at ht
    exact lt_abs.mpr (ht.elim (fun ht ↦ .inr (by linarith)) fun ht ↦ .inl (by linarith))
  · -- Both points lie to the left of `[-r, r]`, so `f` vanishes between them.
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ hf t (lt_abs.mpr (.inr ?_))
    linarith [ht.2]

/-- A polarization identity for complex functions `f = x + i y` and `g = u + i v`, square
integrable on `uIoc a b`: for real `k ≠ 0`,
`∫ₐᵇ (x v - y u) = (∫ₐᵇ ‖g‖² + k² ∫ₐᵇ ‖f‖² - ∫ₐᵇ ‖g - i k f‖²) / (2k)`.
For a curve `f` with velocity `g`, the left side is twice the signed area of `f`. -/
theorem integral_re_mul_im_sub_im_mul_re_eq {a b : ℝ} {k : ℝ} (hk : k ≠ 0)
    {f g : ℝ → ℂ} (hf : MemLp f 2 (volume.restrict (uIoc a b)))
    (hg : MemLp g 2 (volume.restrict (uIoc a b))) :
    (∫ t in a..b, ((f t).re * (g t).im - (f t).im * (g t).re)) =
      ((∫ t in a..b, ‖g t‖ ^ 2) + k ^ 2 * (∫ t in a..b, ‖f t‖ ^ 2) -
        ∫ t in a..b, ‖g t - (k * Complex.I) * f t‖ ^ 2) / (2 * k) := by
  have hint {h : ℝ → ℂ} (hh : MemLp h 2 (volume.restrict (uIoc a b))) :
      IntervalIntegrable (fun t ↦ ‖h t‖ ^ 2) volume a b :=
    intervalIntegrable_iff.2 (hh.integrable_norm_pow two_ne_zero)
  have hG := hint hg
  have hF := hint hf
  have hH := hint (h := fun t ↦ g t - (k * Complex.I) * f t) (hg.sub (hf.const_mul _))
  -- Pointwise, `‖g - i k f‖² = ‖g‖² + k² ‖f‖² - 2 k (x v - y u)`.
  have hpt (t : ℝ) : (f t).re * (g t).im - (f t).im * (g t).re =
      (‖g t‖ ^ 2 + k ^ 2 * ‖f t‖ ^ 2 - ‖g t - (k * Complex.I) * f t‖ ^ 2) / (2 * k) := by
    field_simp
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im]
    ring
  simp_rw [hpt]
  rw [_root_.intervalIntegral.integral_div,
    _root_.intervalIntegral.integral_sub (hG.add (hF.const_mul _)) hH,
    _root_.intervalIntegral.integral_add hG (hF.const_mul _),
    _root_.intervalIntegral.integral_const_mul]

/-- The defect `a₂ - a₁ - ∫ g` from an integral equation over `[t₁, t₂]` differs from the defect
`b₂ - b₁ - ∫ g'` by at most `‖a₁ - b₁‖ + ‖a₂ - b₂‖ + δ |t₂ - t₁|` when `‖g - g'‖ ≤ δ` on the
interval. -/
theorem norm_sub_sub_integral_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a₁ a₂ b₁ b₂ : E} {g g' : ℝ → E} {t₁ t₂ δ : ℝ} (hg : IntervalIntegrable g volume t₁ t₂)
    (hg' : IntervalIntegrable g' volume t₁ t₂) (hgg : ∀ t ∈ uIoc t₁ t₂, ‖g t - g' t‖ ≤ δ) :
    ‖a₂ - a₁ - ∫ t in t₁..t₂, g t‖ ≤
      ‖b₂ - b₁ - ∫ t in t₁..t₂, g' t‖ + ‖a₁ - b₁‖ + ‖a₂ - b₂‖ + δ * |t₂ - t₁| := by
  have hI : ‖∫ t in t₁..t₂, (g t - g' t)‖ ≤ δ * |t₂ - t₁| :=
    _root_.intervalIntegral.norm_integral_le_of_norm_le_const hgg
  have hsplit : a₂ - a₁ - ∫ t in t₁..t₂, g t = (b₂ - b₁ - ∫ t in t₁..t₂, g' t) + (a₂ - b₂) -
      (a₁ - b₁) - ∫ t in t₁..t₂, (g t - g' t) := by
    rw [_root_.intervalIntegral.integral_sub hg hg']
    abel
  rw [hsplit]
  linarith [norm_sub_le ((b₂ - b₁ - ∫ t in t₁..t₂, g' t) + (a₂ - b₂) - (a₁ - b₁))
      (∫ t in t₁..t₂, (g t - g' t)),
    norm_sub_le ((b₂ - b₁ - ∫ t in t₁..t₂, g' t) + (a₂ - b₂)) (a₁ - b₁),
    norm_add_le (b₂ - b₁ - ∫ t in t₁..t₂, g' t) (a₂ - b₂)]

/-- A real function bounded by `C` in absolute value on `uIoc a b` has integral over `a..b`
bounded by `C * |b - a|` in absolute value. -/
theorem abs_integral_le_of_abs_le_const {f : ℝ → ℝ} {a b C : ℝ}
    (hf : ∀ t ∈ uIoc a b, |f t| ≤ C) : |∫ t in a..b, f t| ≤ C * |b - a| := by
  simpa only [Real.norm_eq_abs] using
    _root_.intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦
      (Real.norm_eq_abs (f t)).trans_le (hf t ht)

/-- For functions `f` and `g` that are bounded by `M` in absolute value on `uIoc a b` and
`δ`-close there, `|∫_a^b f² - ∫_a^b g²| ≤ 2 M δ |b - a|`. -/
theorem abs_integral_sq_sub_integral_sq_le {f g : ℝ → ℝ} {a b M δ : ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (uIoc a b)))
    (hg : AEStronglyMeasurable g (volume.restrict (uIoc a b)))
    (hfM : ∀ x ∈ uIoc a b, |f x| ≤ M) (hgM : ∀ x ∈ uIoc a b, |g x| ≤ M)
    (hfg : ∀ x ∈ uIoc a b, |f x - g x| ≤ δ) :
    |(∫ x in a..b, f x ^ 2) - ∫ x in a..b, g x ^ 2| ≤ 2 * M * δ * |b - a| := by
  have hint : ∀ h : ℝ → ℝ, AEStronglyMeasurable h (volume.restrict (uIoc a b)) →
      (∀ x ∈ uIoc a b, |h x| ≤ M) → IntervalIntegrable (fun x ↦ h x ^ 2) volume a b :=
    fun h hm hM ↦ intervalIntegrable_iff.2 <|
      IntegrableOn.of_bound measure_Ioc_lt_top (hm.pow 2) (M ^ 2) <|
        (ae_restrict_mem measurableSet_uIoc).mono fun x hx ↦ by
          rw [Real.norm_eq_abs, abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (hM x hx) 2
  rw [← _root_.intervalIntegral.integral_sub (hint f hf hfM) (hint g hg hgM)]
  refine abs_integral_le_of_abs_le_const fun x hx ↦ ?_
  rw [sq_sub_sq, abs_mul]
  exact mul_le_mul ((abs_add_le _ _).trans (by linarith [hfM x hx, hgM x hx])) (hfg x hx)
    (abs_nonneg _) (by linarith [abs_nonneg (f x), hfM x hx])

/-- If `0 ≤ β` and `y ≤ Y` on `[a, b]`, with `0 ≤ Y` and `∫ₐᵇ β ≤ B`, then `∫ₐᵇ β y ≤ Y B`. -/
theorem integral_mul_le_mul_of_le_of_integral_le {y β : ℝ → ℝ} {μ : Measure ℝ} {a b B Y : ℝ}
    (hab : a ≤ b) (hβ : IntervalIntegrable β μ a b)
    (hβy : IntervalIntegrable (fun r ↦ β r * y r) μ a b) (hβ₀ : ∀ r ∈ Icc a b, 0 ≤ β r)
    (hβB : ∫ r in a..b, β r ∂μ ≤ B) (hY₀ : 0 ≤ Y) (hY : ∀ r ∈ Icc a b, y r ≤ Y) :
    ∫ r in a..b, β r * y r ∂μ ≤ Y * B := by
  calc _ ≤ ∫ r in a..b, β r * Y ∂μ :=
        _root_.intervalIntegral.integral_mono_on hab hβy (hβ.mul_const _)
          fun r hr ↦ mul_le_mul_of_nonneg_left (hY r hr) (hβ₀ r hr)
    _ ≤ B * Y := by
      rw [_root_.intervalIntegral.integral_mul_const]
      exact mul_le_mul_of_nonneg_right hβB hY₀
    _ = Y * B := mul_comm _ _

/-- For an even function `f : ℂ → ℂ`, the integral `∫ t in a..b, z f(tz)` is odd in `z`:
`∫ t in a..b, (−z) f(t(−z)) = −∫ t in a..b, z f(tz)`. -/
theorem integral_mul_comp_mul_neg {f : ℂ → ℂ} (hf : ∀ u, f (-u) = f u) (a b : ℝ) (z : ℂ) :
    ∫ t : ℝ in a..b, -z * f (t * -z) = -∫ t : ℝ in a..b, z * f (t * z) := by
  simp only [mul_neg, hf, neg_mul, _root_.intervalIntegral.integral_neg]

open scoped ComplexConjugate in
/-- For a function `f : ℂ → ℂ` commuting with conjugation, the integral `∫ t in a..b, z f(tz)`
commutes with conjugation in `z`:
`∫ t in a..b, conj z f(t conj z) = conj (∫ t in a..b, z f(tz))`. -/
theorem integral_mul_comp_mul_conj {f : ℂ → ℂ} (hf : ∀ u, f (conj u) = conj (f u)) (a b : ℝ)
    (z : ℂ) :
    ∫ t : ℝ in a..b, conj z * f (t * conj z) =
      conj (∫ t : ℝ in a..b, z * f (t * z)) := by
  rw [← _root_.intervalIntegral.intervalIntegral_conj]
  congr 1
  funext t
  rw [map_mul, ← hf, map_mul, Complex.conj_ofReal]

/-- Approximating an interval integral by a constant value `c` incurs error at most `C * |v - u|`
whenever `‖c - g t‖ ≤ C` on `uIoc u v`. -/
theorem norm_sub_smul_sub_integral_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {g : ℝ → E} {c : E} {u v C : ℝ}
    (hg : IntervalIntegrable g volume u v) (hC : ∀ t ∈ uIoc u v, ‖c - g t‖ ≤ C) :
    ‖(v - u) • c - ∫ t in u..v, g t‖ ≤ C * |v - u| := by
  rw [← _root_.intervalIntegral.integral_const,
    ← _root_.intervalIntegral.integral_sub intervalIntegrable_const hg]
  exact _root_.intervalIntegral.norm_integral_le_of_norm_le_const hC

/-- A value within `C` of `f` on `(a, b]` is within `C` of the mean of `f` over `[a, b]`. -/
theorem norm_sub_inv_smul_integral_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ → E} {c : E} {a b C : ℝ} (hab : a < b)
    (hf : IntervalIntegrable f volume a b) (hC : ∀ u ∈ Ioc a b, ‖f u - c‖ ≤ C) :
    ‖c - (b - a)⁻¹ • ∫ t in a..b, f t‖ ≤ C := by
  have hba := sub_pos.2 hab
  have h := norm_sub_smul_sub_integral_le (c := c) hf fun u hu ↦ by
    rw [uIoc_of_le hab.le] at hu
    rw [norm_sub_rev]
    exact hC u hu
  rw [abs_of_pos hba] at h
  rw [← inv_smul_smul₀ hba.ne' c, ← smul_sub, norm_smul, Real.norm_of_nonneg (inv_pos.2 hba).le,
    inv_mul_le_iff₀ hba, mul_comm]
  exact h

/-- An interval integral over `a..b` splits as the sum of the integrals over the `N + 1` uniform
subintervals determined by `AffineMap.lineMap a b (k / (N + 1))`. -/
theorem sum_integral_lineMap_div {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure ℝ} {g : ℝ → E} {a b : ℝ} (hg : IntervalIntegrable g μ a b) (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1),
      ∫ t in AffineMap.lineMap a b ((k : ℝ) / (N + 1 : ℝ))..
        AffineMap.lineMap a b (((k + 1 : ℕ) : ℝ) / (N + 1 : ℝ)), g t ∂μ =
      ∫ t in a..b, g t ∂μ := by
  have hint : ∀ k < N + 1, IntervalIntegrable g μ
      (AffineMap.lineMap a b ((k : ℝ) / (N + 1 : ℝ)))
      (AffineMap.lineMap a b (((k + 1 : ℕ) : ℝ) / (N + 1 : ℝ))) := fun k hk ↦
    hg.mono_set (uIcc_subset_uIcc
      (TauCeti.lineMap_div_mem_uIcc (Nat.cast_nonneg k) (by exact_mod_cast hk.le))
      (TauCeti.lineMap_div_mem_uIcc (Nat.cast_nonneg _) (by exact_mod_cast hk)))
  have htop : AffineMap.lineMap a b (((N + 1 : ℕ) : ℝ) / (N + 1 : ℝ)) = b := by
    simp [div_self (Nat.cast_add_one_pos (α := ℝ) N).ne']
  simpa only [Nat.cast_zero, zero_div, AffineMap.lineMap_apply_zero, htop] using
    _root_.intervalIntegral.sum_integral_adjacent_intervals hint

/-- **Quantitative error bound for uniform left-endpoint Riemann sums.** If an interval-integrable
function `g : ℝ → E` into a Banach space varies by at most `M` from its left endpoint on each of
the `N + 1` uniform subintervals of `a..b`, then the uniform left-endpoint Riemann sum approximates
`∫ t in a..b, g t` within `M * |b - a|`. -/
theorem norm_riemannSum_sub_integral_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {g : ℝ → E} {a b M : ℝ} (hg : IntervalIntegrable g volume a b) (N : ℕ)
    (hM : ∀ k < N + 1, ∀ t ∈ uIoc (AffineMap.lineMap a b ((k : ℝ) / (N + 1 : ℝ)))
      (AffineMap.lineMap a b (((k + 1 : ℕ) : ℝ) / (N + 1 : ℝ))),
      ‖g (AffineMap.lineMap a b ((k : ℝ) / (N + 1 : ℝ))) - g t‖ ≤ M) :
    ‖((b - a) / (N + 1 : ℝ)) •
      ∑ k ∈ Finset.range (N + 1), g (AffineMap.lineMap a b ((k : ℝ) / (N + 1 : ℝ))) -
      ∫ t in a..b, g t‖ ≤ M * |b - a| := by
  let τ : ℕ → ℝ := fun k ↦ AffineMap.lineMap a b ((k : ℝ) / (N + 1 : ℝ))
  have hN1 : (0 : ℝ) < N + 1 := Nat.cast_add_one_pos N
  have hτ_diff (k : ℕ) : τ (k + 1) - τ k = (b - a) / (N + 1 : ℝ) := by
    simp only [τ, AffineMap.lineMap_apply_module, Nat.cast_add, Nat.cast_one, smul_eq_mul]; ring
  rw [← sum_integral_lineMap_div hg N, Finset.smul_sum, ← Finset.sum_sub_distrib]
  have hterm : ∀ k ∈ Finset.range (N + 1),
      ‖((b - a) / (N + 1 : ℝ)) • g (τ k) - ∫ t in τ k..τ (k + 1), g t‖ ≤
        M * (|b - a| / (N + 1 : ℝ)) := fun k hk ↦ by
    have hk' : k < N + 1 := Finset.mem_range.mp hk
    have hsub : uIcc (τ k) (τ (k + 1)) ⊆ uIcc a b := uIcc_subset_uIcc
      (TauCeti.lineMap_div_mem_uIcc (Nat.cast_nonneg k) (by exact_mod_cast hk'.le))
      (TauCeti.lineMap_div_mem_uIcc (Nat.cast_nonneg _) (by exact_mod_cast hk'))
    rw [← hτ_diff k]
    exact (norm_sub_smul_sub_integral_le (hg.mono_set hsub) (hM k hk')).trans_eq
      (by rw [hτ_diff, abs_div, abs_of_pos hN1])
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum hterm)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add_one]
  field_simp [hN1.ne']

/-- For `n ≠ 0`, the uniform left-endpoint Riemann sum of a `K`-Lipschitz function on
`a..b` differs from its integral by at most `K * (b - a)² / n`, in either order of the endpoints. -/
theorem _root_.LipschitzWith.norm_riemannSum_sub_integral_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {K : NNReal} {g : ℝ → E}
    (hg : LipschitzWith K g) (a b : ℝ) {n : ℕ} (hn : n ≠ 0) :
    ‖((b - a) / n) • ∑ k ∈ Finset.range n, g (a + k * ((b - a) / n)) -
      ∫ t in a..b, g t‖ ≤ (K : ℝ) * (b - a) ^ 2 / n := by
  obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hN : (0 : ℝ) < N + 1 := Nat.cast_add_one_pos N
  have hpt (k : ℕ) : AffineMap.lineMap a b ((k : ℝ) / (N + 1 : ℝ)) =
      a + k * ((b - a) / (N + 1)) := by
    rw [AffineMap.lineMap_apply_module, smul_eq_mul, smul_eq_mul]
    ring
  have hosc : ∀ k < N + 1, ∀ t ∈ uIoc
      (AffineMap.lineMap a b ((k : ℝ) / (N + 1 : ℝ)))
      (AffineMap.lineMap a b (((k + 1 : ℕ) : ℝ) / (N + 1 : ℝ))),
      ‖g (AffineMap.lineMap a b ((k : ℝ) / (N + 1 : ℝ))) - g t‖ ≤
        (K : ℝ) * (|b - a| / (N + 1)) := by
    intro k _ t ht
    have hd := Real.dist_left_le_of_mem_uIcc (uIoc_subset_uIcc ht)
    rw [← dist_eq_norm]
    refine ((hg.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left hd K.coe_nonneg)).trans_eq ?_
    rw [hpt, hpt, Real.dist_eq, show
      a + (k : ℝ) * ((b - a) / (N + 1)) -
        (a + (k + 1 : ℕ) * ((b - a) / (N + 1))) = -(b - a) / (N + 1) by
          push_cast; ring, abs_div, abs_neg, abs_of_pos hN]
  have h := TauCeti.intervalIntegral.norm_riemannSum_sub_integral_le
    (hg.continuous.intervalIntegrable a b) N hosc
  simp only [hpt] at h
  have hM : (K : ℝ) * (|b - a| / (N + 1)) * |b - a| = K * (b - a) ^ 2 / (N + 1) := by
    rw [sq, ← abs_mul_abs_self (b - a)]
    ring
  simpa only [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one] using h.trans_eq hM

/-- **Parametric uniform convergence of uniform left-endpoint Riemann sums.** If `f : ℝ → α → E`
is jointly continuous on `uIcc a b ×ˢ K` with `K` compact in `α` and `E` a Banach space, then the
uniform `(N + 1)`-subinterval left-endpoint Riemann sums converge to `x ↦ ∫ t in a..b, f t x`
uniformly on `K` as `N → ∞`, with no order assumption on `a` and `b`. -/
theorem tendstoUniformlyOn_riemannSum {α E : Type*} [TopologicalSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : ℝ → α → E} {a b : ℝ} {K : Set α} (hK : IsCompact K)
    (hf : ContinuousOn (Function.uncurry f) (uIcc a b ×ˢ K)) :
    TendstoUniformlyOn
      (fun (N : ℕ) (x : α) ↦ ((b - a) / (N + 1 : ℝ)) •
        ∑ k ∈ Finset.range (N + 1), f (AffineMap.lineMap a b ((k : ℝ) / (N + 1 : ℝ))) x)
      (fun x : α ↦ ∫ t in a..b, f t x) Filter.atTop K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  rcases eq_or_ne a b with rfl | hab
  · exact Filter.Eventually.of_forall fun _ _ _ ↦ by simp [hε]
  have hba : 0 < |b - a| := abs_pos.mpr (sub_ne_zero.mpr hab.symm)
  -- Compactness of `K` gives equicontinuity of `t ↦ f t x` on `uIcc a b`, hence uniform
  -- equicontinuity by compactness of `uIcc a b`.
  have : CompactSpace (uIcc a b) := isCompact_iff_compactSpace.mp isCompact_uIcc
  have hEq : Equicontinuous fun (x : K) (t : uIcc a b) ↦ f t x := fun t ↦
    Metric.equicontinuousAt_iff_right.mpr fun η hη ↦ by
      obtain ⟨v, hv, hvf⟩ := hK.mem_uniformity_of_prod hf t.property (Metric.dist_mem_uniformity hη)
      filter_upwards [nhdsWithin_eq_map_subtypeVal t.property ▸ hv] with s hs x
      exact dist_comm (f s x) (f t x) ▸ hvf s hs x x.property
  obtain ⟨δ, hδ, hδF⟩ := Metric.uniformEquicontinuous_iff.mp
    (CompactSpace.uniformEquicontinuous_of_equicontinuous hEq) (ε / (2 * |b - a|)) (by positivity)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (|b - a| / δ)
  refine Filter.eventually_atTop.mpr ⟨N₀, fun N hN x hx ↦ ?_⟩
  have hN1 : (0 : ℝ) < N + 1 := Nat.cast_add_one_pos N
  have hstep_lt : |b - a| / (N + 1 : ℝ) < δ := (div_lt_iff₀ hN1).mpr <| by
    have hlt : (N₀ : ℝ) < N + 1 := by exact_mod_cast Nat.lt_succ_of_le hN
    nlinarith [(div_lt_iff₀ hδ).mp hN₀, hlt]
  have hfx : ContinuousOn (fun t ↦ f t x) (uIcc a b) :=
    hf.comp (continuous_id.prodMk continuous_const).continuousOn fun t ht ↦ ⟨ht, hx⟩
  rw [dist_comm, dist_eq_norm]
  refine (norm_riemannSum_sub_integral_le (M := ε / (2 * |b - a|)) hfx.intervalIntegrable N
    fun k hk t ht ↦ ?_).trans_lt ?_
  · have hk_mem : AffineMap.lineMap a b ((k : ℝ) / (N + 1 : ℝ)) ∈ uIcc a b :=
      TauCeti.lineMap_div_mem_uIcc (Nat.cast_nonneg k) (by exact_mod_cast hk.le)
    have hsub : uIcc (AffineMap.lineMap a b ((k : ℝ) / (N + 1 : ℝ)))
        (AffineMap.lineMap a b (((k + 1 : ℕ) : ℝ) / (N + 1 : ℝ))) ⊆ uIcc a b :=
      uIcc_subset_uIcc hk_mem
        (TauCeti.lineMap_div_mem_uIcc (Nat.cast_nonneg _) (by exact_mod_cast hk))
    have hdiff : AffineMap.lineMap a b (((k + 1 : ℕ) : ℝ) / (N + 1 : ℝ)) -
        AffineMap.lineMap a b ((k : ℝ) / (N + 1 : ℝ)) = (b - a) / (N + 1 : ℝ) := by
      simp only [AffineMap.lineMap_apply_module, Nat.cast_add, Nat.cast_one, smul_eq_mul]; ring
    have htdist : dist (⟨AffineMap.lineMap a b ((k : ℝ) / (N + 1 : ℝ)), hk_mem⟩ : uIcc a b)
        ⟨t, hsub (uIoc_subset_uIcc ht)⟩ < δ := by
      refine ((Real.dist_le_of_mem_uIcc left_mem_uIcc (uIoc_subset_uIcc ht)).trans_eq ?_).trans_lt
        hstep_lt
      rw [Real.dist_eq, abs_sub_comm, hdiff, abs_div, abs_of_pos hN1]
    rw [← dist_eq_norm]
    exact (hδF _ _ htdist ⟨x, hx⟩).le
  · have hhalf : ε / (2 * |b - a|) * |b - a| = ε / 2 := by field_simp [hba.ne']
    linarith

/-- For `f : ℝ → α → E` jointly continuous on `[0, 1] ×ˢ K` with `K` compact and `E` a Banach
space, parametric uniform left-endpoint Riemann sums on `[0, 1]` converge uniformly on `K`. -/
theorem tendstoUniformlyOn_riemannSum_zero_one {α E : Type*} [TopologicalSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {f : ℝ → α → E} {K : Set α}
    (hK : IsCompact K) (hf : ContinuousOn (Function.uncurry f) (Icc 0 1 ×ˢ K)) :
    TendstoUniformlyOn
      (fun (N : ℕ) (x : α) ↦ (N + 1 : ℝ)⁻¹ •
        ∑ k ∈ Finset.range (N + 1), f ((k : ℝ) / (N + 1 : ℝ)) x)
      (fun x : α ↦ ∫ t in (0 : ℝ)..1, f t x) Filter.atTop K := by
  have h := tendstoUniformlyOn_riemannSum (a := 0) (b := 1) hK (by rwa [uIcc_of_le zero_le_one])
  simpa [one_div, AffineMap.lineMap_apply_module] using h

/-- **Convergence of uniform left-endpoint Riemann sums.** For a Banach-space-valued function `f`
continuous on `uIcc a b`, the uniform `(N + 1)`-subinterval left-endpoint Riemann sums converge to
`∫ t in a..b, f t` as `N → ∞`, with no order assumption on `a` and `b`. -/
theorem tendsto_riemannSum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ → E} {a b : ℝ} (hf : ContinuousOn f (uIcc a b)) :
    Filter.Tendsto
      (fun N : ℕ ↦ ((b - a) / (N + 1 : ℝ)) •
        ∑ k ∈ Finset.range (N + 1), f (AffineMap.lineMap a b ((k : ℝ) / (N + 1 : ℝ))))
      Filter.atTop (nhds (∫ t in a..b, f t)) :=
  (tendstoUniformlyOn_riemannSum (α := PUnit.{1}) (f := fun t _ ↦ f t) isCompact_univ
    (hf.comp continuous_fst.continuousOn fun _ hp ↦ hp.1)).tendsto_at (mem_univ PUnit.unit)

/-- For a Banach-space-valued function `f` continuous on `[0, 1]`, uniform left-endpoint Riemann
sums on `[0, 1]` converge to `∫ t in 0..1, f t`. -/
theorem tendsto_riemannSum_zero_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ → E} (hf : ContinuousOn f (Icc 0 1)) :
    Filter.Tendsto
      (fun N : ℕ ↦ (N + 1 : ℝ)⁻¹ • ∑ k ∈ Finset.range (N + 1), f ((k : ℝ) / (N + 1 : ℝ)))
      Filter.atTop (nhds (∫ t in (0 : ℝ)..1, f t)) := by
  have h := tendsto_riemannSum (a := 0) (b := 1) (by rwa [uIcc_of_le zero_le_one])
  simpa [one_div, AffineMap.lineMap_apply_module] using h

open Filter Topology Interval in
/-- If `‖F i x‖ ≤ B i` almost everywhere on `Ι a b` eventually along `l` and `B i → 0`, then for
any locally finite measure `μ` the interval integrals `∫ x in a..b, F i x ∂μ` tend to `0` along
`l`. -/
theorem tendsto_integral_nhds_zero_of_ae_norm_le {ι E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure ℝ} [IsLocallyFiniteMeasure μ] {l : Filter ι} {F : ι → ℝ → E}
    {B : ι → ℝ} {a b : ℝ} (hB : Tendsto B l (𝓝 0))
    (hF : ∀ᶠ i in l, ∀ᵐ x ∂μ, x ∈ Ι a b → ‖F i x‖ ≤ B i) :
    Tendsto (fun i ↦ ∫ x in a..b, F i x ∂μ) l (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (hF.mono fun i hi ↦ ?_) (by simpa using hB.mul_const (μ.real (Ι a b))))
  rw [_root_.intervalIntegral.norm_integral_eq_norm_integral_uIoc]
  exact norm_setIntegral_le_of_norm_le_const_ae' measure_Ioc_lt_top hi

open Filter Topology in
/-- If the time averages `T⁻¹ ∫₀ᵀ c dt` of a constant `c` tend to `0` as `T → ∞`, then `c = 0`:
the averages are eventually equal to `c`. -/
theorem eq_zero_of_tendsto_average_const {c : ℝ}
    (h : Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ _ in (0 : ℝ)..T, c) atTop (𝓝 0)) : c = 0 := by
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) h
  filter_upwards [eventually_gt_atTop 0] with T hT
  rw [_root_.intervalIntegral.integral_const, sub_zero, smul_eq_mul, inv_mul_cancel_left₀ hT.ne']

/-- For `b ≤ a` and a measure vanishing on singletons, the integral over `a..b` of a function
vanishing on `(-∞, a)` is zero. -/
theorem integral_eq_zero_of_forall_lt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure ℝ} [NullSingletonClass μ] {F : ℝ → E} {a b : ℝ} (hF : ∀ t < a, F t = 0)
    (hb : b ≤ a) :
    ∫ t in a..b, F t ∂μ = 0 := by
  refine _root_.intervalIntegral.integral_zero_ae ?_
  filter_upwards [Measure.ae_ne μ a] with t hta ht
  rw [uIoc_of_ge hb] at ht
  exact hF t (lt_of_le_of_ne ht.2 hta)

/-- Let `s` be an interval with greatest point `b`, and let `μ` vanish on singletons.
For `x ∈ s`, integrating over `Ici x` against the restriction of `μ` to `s` with density
`ENNReal.ofReal ∘ w` gives the interval integral of `max (w t) 0 • φ t` from `x` to `b`. -/
theorem setIntegral_Ici_withDensity_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure ℝ} [NullSingletonClass μ] {s : Set ℝ} {w : ℝ → ℝ} {b x : ℝ}
    (hs : s.OrdConnected) (hb : IsGreatest s b) (hw : AEMeasurable w (μ.restrict s))
    (hx : x ∈ s) (φ : ℝ → E) :
    ∫ t in Ici x, φ t ∂(μ.restrict s).withDensity (fun t => ENNReal.ofReal (w t)) =
      ∫ t in x..b, max (w t) 0 • φ t ∂μ := by
  have hIcc : Icc x b ⊆ s := hs.out hx hb.1
  have hIci : Ici x ∩ s = Icc x b :=
    Subset.antisymm (fun t ht => ⟨ht.1, hb.2 ht.2⟩) fun t ht => ⟨ht.1, hIcc ht⟩
  rw [restrict_withDensity measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici, hIci,
    TauCeti.MeasureTheory.integral_withDensity_ofReal_eq_integral_max_smul
      (hw.mono_measure (Measure.restrict_mono hIcc le_rfl)) φ,
    intervalIntegral.integral_of_le (hb.2 hx), ← integral_Icc_eq_integral_Ioc]

/-- For a measure vanishing on singletons, the integrals over `a..c` and `a..b` of a function that
is zero strictly between `b` and `c` are equal. The three endpoints may be in any order, and the
function need not be integrable. -/
theorem integral_eq_of_forall_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure ℝ} [NullSingletonClass μ] {f : ℝ → E} {a b c : ℝ}
    (h0 : ∀ t ∈ uIoo b c, f t = 0) : ∫ t in a..c, f t ∂μ = ∫ t in a..b, f t ∂μ := by
  by_cases hf : IntervalIntegrable f μ a b
  · have hbc : IntervalIntegrable f μ b c := .of_forall_eq_zero .refl h0
    rw [← _root_.intervalIntegral.integral_add_adjacent_intervals hf hbc,
      _root_.intervalIntegral.integral_congr_uIoo (g := fun _ ↦ 0) h0,
      _root_.intervalIntegral.integral_zero, add_zero]
  · rw [_root_.intervalIntegral.integral_undef hf, _root_.intervalIntegral.integral_undef
      fun h ↦ hf (h.of_forall_eq_zero (uIoo_comm b c ▸ h0))]

/-- For a measure vanishing on singletons, integrating from `a` on the right half-line
agrees with the interval integral to any `T ≥ a` beyond which the integrand vanishes. -/
theorem integral_Ici_eq_intervalIntegral_of_forall_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure ℝ} [NullSingletonClass μ] {g : ℝ → E} {a T : ℝ}
    (hT : a ≤ T) (hg : ∀ s ≥ T, g s = 0) :
    (∫ s : ℝ in Ici a, g s ∂μ) = ∫ s in a..T, g s ∂μ := by
  rw [← restrict_Ioi_eq_restrict_Ici, intervalIntegral.integral_of_le hT,
    ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  exact ae_of_all _ fun s ↦ by
    by_cases hs : s ∈ Ioc a T
    · rw [indicator_of_mem hs, indicator_of_mem hs.1]
    · rw [indicator_of_notMem hs]
      by_cases hs' : a < s
      · rw [indicator_of_mem hs', hg s (le_of_not_ge fun h ↦ hs ⟨hs', h⟩)]
      · rw [indicator_of_notMem hs']

end intervalIntegral

/-- A function vanishing on `(-∞, a]` and on a ball around `a` has zero integral on `a..t` for
every `t < a + ε`, where `ε` is the radius of that ball. -/
lemma integral_eq_zero_of_lt_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure ℝ} {a ε t : ℝ} {φ : ℝ → E} (hφ0 : ∀ x, x ≤ a → φ x = 0)
    (hφa : ∀ ⦃y⦄, dist y a < ε → φ y = 0) (ht : t < a + ε) : ∫ s in a..t, φ s ∂μ = 0 := by
  refine (intervalIntegral.integral_congr (g := fun _ ↦ (0 : E)) fun s hs ↦ ?_).trans
    intervalIntegral.integral_zero
  rcases le_or_gt s a with hsa | hsa
  · exact hφ0 s hsa
  · refine hφa ?_
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hsa)]
    linarith [(le_max_iff.1 hs.2).resolve_left hsa.not_ge]

/-- The primitive of a step velocity corrected by its average defect reaches the prescribed
endpoint. -/
theorem add_integral_add_inv_smul_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {a b : ℝ} (hab : a ≠ b) {s : ℝ → E} (hsi : IntervalIntegrable s volume a b)
    (x y : E) :
    x + ∫ t in a..b, (s t + (b - a)⁻¹ • (y - x - ∫ t in a..b, s t)) = y := by
  rw [_root_.intervalIntegral.integral_add hsi (intervalIntegrable_const),
    _root_.intervalIntegral.integral_const, smul_smul, mul_inv_cancel₀ (sub_ne_zero.mpr hab.symm),
    one_smul]
  abel

/-- The `L¹` norm over `(a, b]` of the constant `(b - a)⁻¹ • D` is `‖D‖`. -/
theorem setIntegral_norm_inv_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a < b) (D : E) :
    (∫ _ in Ioc a b, ‖(b - a)⁻¹ • D‖) = ‖D‖ := by
  rw [setIntegral_const, measureReal_def, Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le)]
  simp only [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (sub_pos.mpr hab), smul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel₀ (sub_pos.mpr hab).ne', one_mul]

/-- Subtracting its average over `a..b` from a function leaves a function of integral zero over
`a..b`. -/
theorem intervalIntegral_sub_intervalAverage {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (f : ℝ → E) (a b : ℝ) :
    ∫ t in a..b, (f t - ⨍ t in a..b, f t) = 0 := by
  have : IsFiniteMeasure (volume.restrict (uIoc a b)) :=
    isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
  rw [_root_.intervalIntegral.intervalIntegral_eq_integral_uIoc, integral_sub_average, smul_zero]

/-- For an interval integrable `F` that is nonnegative on `(a, b)`, the lower integral of
`ofReal ∘ F` over `(a, b)` is `ofReal` of the interval integral of `F`. -/
theorem setLIntegral_Ioo_ofReal_eq_ofReal_intervalIntegral {a b : ℝ} (hab : a ≤ b) {F : ℝ → ℝ}
    (hF : IntervalIntegrable F volume a b) (hF0 : ∀ t ∈ Ioo a b, 0 ≤ F t) :
    ∫⁻ t in Ioo a b, ENNReal.ofReal (F t) = ENNReal.ofReal (∫ t in a..b, F t) := by
  rw [_root_.intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo,
    ofReal_integral_eq_lintegral_ofReal
      (((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 hF).mono_set Ioo_subset_Ioc_self)
      (ae_restrict_of_forall_mem measurableSet_Ioo hF0)]

open Filter in
/-- The accumulated integral `t ↦ ∫ r in a..t, w r` of a locally integrable function bounded below
almost everywhere by a positive constant tends to `+∞` at `+∞` and to `-∞` at `-∞`. -/
theorem tendsto_intervalIntegral_atTop_atBot {w : ℝ → ℝ}
    {a : ℝ} (hw : ∀ t, IntervalIntegrable w volume a t) {m : ℝ} (hm : 0 < m)
    (hwm : ∀ᵐ t ∂volume, m ≤ w t) :
    Tendsto (fun t ↦ ∫ r in a..t, w r) atTop atTop ∧
      Tendsto (fun t ↦ ∫ r in a..t, w r) atBot atBot := by
  -- Compare with the integral `(t - a) * m` of the constant lower bound.
  refine ⟨tendsto_atTop_mono' _ ?_
      ((tendsto_atTop_add_const_right _ (-a) tendsto_id).atTop_mul_const hm),
    tendsto_atBot_mono' _ ?_
      ((tendsto_atBot_add_const_right _ (-a) tendsto_id).atBot_mul_const hm)⟩
  · filter_upwards [eventually_ge_atTop a] with t ht
    simpa [sub_eq_add_neg] using
      intervalIntegral.integral_mono_ae ht intervalIntegrable_const (hw t) hwm
  · filter_upwards [eventually_le_atBot a] with t ht
    rw [intervalIntegral.integral_symm t, neg_le]
    simpa [sub_eq_add_neg, add_comm, ← neg_mul] using
      intervalIntegral.integral_mono_ae ht intervalIntegrable_const (hw t).symm hwm

/-- The double integral `∫ᵤᵛ ∫ᵤ'ᵛ' (t - s) F(s) G(t) dt ds` is the determinant
`(∫ᵤᵛ F) (∫ᵤ'ᵛ' t G) - (∫ᵤᵛ s F) (∫ᵤ'ᵛ' G)` of the first two moments of `F` on `[u, v]` and of `G`
on `[u', v']`. -/
theorem integral_integral_sub_mul_mul {𝕜 : Type*} [RCLike 𝕜] {μ ν : Measure ℝ}
    {F G : ℝ → 𝕜} {u v u' v' : ℝ} (hF : IntervalIntegrable F μ u v)
    (hG : IntervalIntegrable G ν u' v') :
    ∫ s in u..v, ∫ t in u'..v', ((t : 𝕜) - s) * F s * G t ∂ν ∂μ =
      (∫ s in u..v, F s ∂μ) * (∫ t in u'..v', (t : 𝕜) * G t ∂ν) -
        (∫ s in u..v, (s : 𝕜) * F s ∂μ) * ∫ t in u'..v', G t ∂ν := by
  -- The first moments are integrable: `t ↦ (t : 𝕜)` is continuous on each segment.
  have hF₁ := hF.continuousOn_mul RCLike.continuous_ofReal.continuousOn
  have hG₁ := hG.continuousOn_mul RCLike.continuous_ofReal.continuousOn
  have hinner (s : ℝ) : ∫ t in u'..v', ((t : 𝕜) - s) * F s * G t ∂ν =
      F s * (∫ t in u'..v', (t : 𝕜) * G t ∂ν) - (s : 𝕜) * F s * ∫ t in u'..v', G t ∂ν := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hG₁.const_mul _) (hG.const_mul _)]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  simp_rw [hinner]
  rw [intervalIntegral.integral_sub (hF.mul_const _) (hF₁.mul_const _),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]

end TauCeti

/-- A function integrable on `(a, b)` for a measure without mass at points is interval integrable
between any two points `s, t ∈ [a, b]`. -/
theorem MeasureTheory.IntegrableOn.intervalIntegrable_of_mem_Icc {E : Type*}
    [NormedAddCommGroup E] {f : ℝ → E} {μ : Measure ℝ} [NullSingletonClass μ] {a b s t : ℝ}
    (hf : IntegrableOn f (Ioo a b) μ) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    IntervalIntegrable f μ s t :=
  ((integrableOn_Icc_iff_integrableOn_Ioo (f := f)).2 hf |>.mono_set
    (uIcc_subset_Icc hs ht)).intervalIntegrable

/-- A function integrable on `(c, x]` for every `x` is interval integrable between any two points
`a, b ≥ c`. -/
theorem IntervalIntegrable.of_forall_integrableOn_Ioc {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} {μ : Measure ℝ} {a b c : ℝ} (hf : ∀ x, IntegrableOn f (Ioc c x) μ)
    (ha : c ≤ a) (hb : c ≤ b) : IntervalIntegrable f μ a b :=
  intervalIntegrable_iff.2 ((hf (max a b)).mono_set (Ioc_subset_Ioc_left (le_min ha hb)))

/-- For `P` integrable on `[a, b]` and `N` continuous on `[a, b]`, the integrand
`u ↦ P u ∘L N u` is interval integrable between any two points of `[a, b]`. -/
theorem MeasureTheory.IntegrableOn.intervalIntegrable_clm_comp {𝕜 : Type*}
    [NontriviallyNormedField 𝕜] {E F G : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    {P : ℝ → F →L[𝕜] G} {N : ℝ → E →L[𝕜] F} {a b c d : ℝ} (hP : IntegrableOn P (Icc a b))
    (hN : ContinuousOn N (Icc a b)) (hc : c ∈ Icc a b) (hd : d ∈ Icc a b) :
    IntervalIntegrable (fun u ↦ P u ∘L N u) volume c d := by
  have hsub := uIcc_subset_Icc hc hd
  obtain ⟨C, hC⟩ := isCompact_uIcc.exists_bound_of_continuousOn (hN.mono hsub)
  exact IntegrableOn.intervalIntegrable <|
    (ContinuousLinearMap.compL 𝕜 E F G).integrable_of_bilin_of_bdd_right C (hP.mono_set hsub)
      ((hN.mono hsub).aestronglyMeasurable measurableSet_uIcc)
      (ae_restrict_of_forall_mem measurableSet_uIcc hC)

/-- For `f` integrable on `(a, b)`, `c ∈ [a, b]` and `a ≤ s ≤ t ≤ b`, the integral of `f` over
`(s, t)` is the difference of the primitives `∫ x in c..t, f x` and `∫ x in c..s, f x` based at
`c`. -/
theorem MeasureTheory.IntegrableOn.setIntegral_Ioo_eq_sub {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {μ : Measure ℝ} [NullSingletonClass μ] {a b c s t : ℝ}
    (hf : IntegrableOn f (Ioo a b) μ) (hc : c ∈ Icc a b) (has : a ≤ s) (hst : s ≤ t)
    (htb : t ≤ b) :
    ∫ x in Ioo s t, f x ∂μ = (∫ x in c..t, f x ∂μ) - ∫ x in c..s, f x ∂μ := by
  rw [intervalIntegral.integral_interval_sub_left
      (hf.intervalIntegrable_of_mem_Icc hc ⟨has.trans hst, htb⟩)
      (hf.intervalIntegrable_of_mem_Icc hc ⟨has, hst.trans htb⟩),
    intervalIntegral.integral_of_le hst, integral_Ioc_eq_integral_Ioo]

/-- The norm of an interval integral of an integrable function is at most the integral of its
norm over the whole space. -/
theorem MeasureTheory.Integrable.norm_intervalIntegral_le_integral_norm {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {μ : Measure ℝ} (hf : Integrable f μ)
    (a b : ℝ) : ‖∫ x in a..b, f x ∂μ‖ ≤ ∫ x, ‖f x‖ ∂μ :=
  intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
    (setIntegral_le_integral hf.norm (.of_forall fun _ ↦ norm_nonneg _))

/-- Translating a set integral over `(a, b]` to one over `(d + a, d + b]`; the set-integral form
of `intervalIntegral.integral_comp_add_left`, with no order assumption on `a` and `b`. -/
theorem MeasureTheory.setIntegral_Ioc_comp_add_left {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℝ → E) (d a b : ℝ) :
    ∫ x in Ioc a b, f (d + x) = ∫ x in Ioc (d + a) (d + b), f x := by
  rcases le_total a b with hab | hab
  · rw [← intervalIntegral.integral_of_le hab,
      ← intervalIntegral.integral_of_le (add_le_add_right hab d),
      intervalIntegral.integral_comp_add_left]
  · rw [Ioc_eq_empty_of_le hab, Ioc_eq_empty_of_le (add_le_add_right hab d), setIntegral_empty,
      setIntegral_empty]

/-- A function integrable on `[a, b]` has its translate by `c` integrable on `[a - c, b - c]`. -/
theorem MeasureTheory.IntegrableOn.comp_add_right_Icc {F : Type*} [NormedAddCommGroup F]
    {f : ℝ → F} {a b : ℝ} (hf : IntegrableOn f (Icc a b)) (c : ℝ) :
    IntegrableOn (fun u ↦ f (u + c)) (Icc (a - c) (b - c)) := by
  have h := (measurePreserving_add_right volume c).integrableOn_comp_preimage
    (measurableEmbedding_addRight c) (f := f) (s := Icc a b)
  rw [preimage_add_const_Icc] at h
  exact h.2 hf

/-- In an incomplete codomain every interval integral is `0`, as for the Bochner integral
(`MeasureTheory.integral_of_not_completeSpace`). -/
theorem intervalIntegral.integral_of_not_completeSpace {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hE : ¬CompleteSpace E) (f : ℝ → E) (a b : ℝ) (μ : Measure ℝ) :
    ∫ x in a..b, f x ∂μ = 0 := by
  rw [intervalIntegral, MeasureTheory.integral_of_not_completeSpace hE,
    MeasureTheory.integral_of_not_completeSpace hE, sub_zero]

namespace TauCeti.intervalIntegral

open scoped Interval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {μ : Measure ℝ}
  [NullSingletonClass μ] {a b s t : ℝ}

/-- For a measure without mass at points and `a ≤ b`, the interval integral over `a..b` is the
integral over the open interval `Ioo a b`. -/
theorem integral_eq_integral_Ioo_of_le (hab : a ≤ b) :
    ∫ x in a..b, f x ∂μ = ∫ x in Ioo a b, f x ∂μ := by
  rw [_root_.intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]

/-- An interval integral is positive when its integrand is integrable and almost everywhere
positive on the open interval, whose measure is nonzero. -/
theorem integral_pos_of_ae_pos {f : ℝ → ℝ} (hμ : μ (Ioo a b) ≠ 0)
    (hf : IntervalIntegrable f μ a b) (hpos : ∀ᵐ x ∂μ.restrict (Ioo a b), 0 < f x) :
    0 < ∫ x in a..b, f x ∂μ := by
  have hab := (nonempty_Ioo.mp (nonempty_of_measure_ne_zero hμ)).le
  rw [integral_eq_integral_Ioo_of_le hab]
  exact TauCeti.setIntegral_pos_of_ae_pos hμ (hf.1.mono_set Ioo_subset_Ioc_self) hpos

section StrictMono

variable [μ.IsOpenPosMeasure] {w : ℝ → ℝ} {S : Set ℝ} [hS : S.OrdConnected]

/-- For a measure vanishing on singletons and positive on nonempty open sets, the primitive
is strictly increasing on an interval if the weight is positive almost everywhere in its
interior and interval integrable from the base point to each point of the interval. -/
theorem strictMonoOn_primitive_of_ae_pos (hw : ∀ᵐ x ∂μ.restrict (interior S), 0 < w x)
    (hi : ∀ t ∈ S, IntervalIntegrable w μ a t) :
    StrictMonoOn (fun t ↦ ∫ x in a..t, w x ∂μ) S := by
  refine (strictMonoOn_primitive_iff_integral_pos hi).mpr fun u hu v hv huv ↦ ?_
  have hsub : Ioo u v ⊆ interior S := by
    rw [← interior_Icc]
    exact interior_mono (hS.out hu hv)
  exact integral_pos_of_ae_pos (isOpen_Ioo.measure_ne_zero μ (nonempty_Ioo.mpr huv))
    ((hi u hu).symm.trans (hi v hv)) (ae_restrict_of_ae_restrict_of_subset hsub hw)

/-- For a measure vanishing on singletons and positive on nonempty open sets, a weight
integrable on `[a, b]` and positive on `(a, b)` has a strictly increasing primitive based at
`a` on `[a, b]`. No condition is imposed on the endpoint values. -/
theorem _root_.IntervalIntegrable.strictMonoOn_primitive
    (hfi : IntervalIntegrable w μ a b) (hw : ∀ x ∈ Ioo a b, 0 < w x) :
    StrictMonoOn (fun t ↦ ∫ x in a..t, w x ∂μ) (Icc a b) :=
  strictMonoOn_primitive_of_ae_pos
    (by rw [interior_Icc]; exact ae_restrict_of_forall_mem measurableSet_Ioo hw)
    fun _ ht ↦ hfi.mono_set (uIcc_subset_uIcc_left (Icc_subset_uIcc ht))

end StrictMono

/-- For a measure without mass at points, the integral of `f` between two points of `[a, b]` is
bounded by the `L¹(a, b)` norm of `f`. -/
theorem norm_integral_le_setIntegral_norm (hf : IntegrableOn f (Ioo a b) μ)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    ‖∫ x in s..t, f x ∂μ‖ ≤ ∫ x in Ioo a b, ‖f x‖ ∂μ := by
  have hf' : IntegrableOn f (Icc a b) μ := (integrableOn_Icc_iff_integrableOn_Ioo (f := f)).2 hf
  calc ‖∫ x in s..t, f x ∂μ‖ ≤ ∫ x in Ι s t, ‖f x‖ ∂μ :=
        _root_.intervalIntegral.norm_integral_le_integral_norm_uIoc
    _ ≤ ∫ x in Icc a b, ‖f x‖ ∂μ :=
        setIntegral_mono_set hf'.norm (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
          (uIoc_subset_uIcc.trans (uIcc_subset_Icc hs ht)).eventuallySubset
    _ = ∫ x in Ioo a b, ‖f x‖ ∂μ := integral_Icc_eq_integral_Ioo

/-- For a measure without mass at points, if `‖f‖ ≤ g` almost everywhere on `(a, b)`, with `g`
integrable there, then the integral of `f` between two points of `[a, b]` is bounded by the
integral of `g` between them. -/
theorem norm_integral_le_abs_of_ae_norm_le {g : ℝ → ℝ}
    (hg : IntegrableOn g (Ioo a b) μ) (hfg : ∀ᵐ x ∂μ.restrict (Ioo a b), ‖f x‖ ≤ g x)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    ‖∫ x in s..t, f x ∂μ‖ ≤ |∫ x in s..t, g x ∂μ| := by
  rw [restrict_Ioo_eq_restrict_Icc] at hfg
  exact _root_.intervalIntegral.norm_integral_le_abs_of_norm_le
    (ae_restrict_of_ae_restrict_of_subset (uIoc_subset_uIcc.trans (uIcc_subset_Icc hs ht)) hfg)
    (hg.intervalIntegrable_of_mem_Icc hs ht)

/-- For a function `M` into a normed group, integrable on `[a, b]`, the integral of `‖M‖` between
two points of `[a, b]` is at most its integral over `[a, b]`. -/
theorem abs_integral_norm_le {G : Type*} [NormedAddCommGroup G] {M : ℝ → G}
    (hM : IntegrableOn M (Icc a b)) {c d : ℝ} (hc : c ∈ Icc a b) (hd : d ∈ Icc a b) :
    |∫ s in c..d, ‖M s‖| ≤ ∫ s in a..b, ‖M s‖ := by
  rw [_root_.intervalIntegral.abs_integral_eq_abs_integral_uIoc,
    abs_of_nonneg (setIntegral_nonneg measurableSet_uIoc fun _ _ ↦ norm_nonneg _),
    _root_.intervalIntegral.integral_of_le (hc.1.trans hc.2)]
  have hsub : Ι c d ⊆ Ioc a b := fun x hx ↦
    ⟨(le_min hc.1 hd.1).trans_lt hx.1, hx.2.trans (max_le hc.2 hd.2)⟩
  exact setIntegral_mono_set (IntegrableOn.mono_set hM.norm Ioc_subset_Icc_self)
    (ae_of_all _ fun _ ↦ norm_nonneg _) hsub.eventuallySubset

/-- For a function `M` into a normed group and `m` integrable between `c` and `d` with
`‖M r‖ ≤ m r` for almost every `r` between them, `|∫ r in c..d, ‖M r‖| ≤ |∫ r in c..d, m r|`. -/
theorem abs_integral_norm_le_abs_integral_of_norm_le {G : Type*} [NormedAddCommGroup G]
    {M : ℝ → G} {m : ℝ → ℝ} {c d : ℝ} (hm : IntervalIntegrable m volume c d)
    (hMm : ∀ᵐ r, r ∈ Ι c d → ‖M r‖ ≤ m r) :
    |∫ r in c..d, ‖M r‖| ≤ |∫ r in c..d, m r| := by
  simpa only [Real.norm_eq_abs] using
    _root_.intervalIntegral.norm_integral_le_abs_of_norm_le (f := fun r ↦ ‖M r‖)
      ((ae_restrict_iff' measurableSet_uIoc).2 (by simpa only [norm_norm] using hMm)) hm

/-- The integral of an affine function is the signed width times its midpoint value. -/
theorem integral_mul_add (a b c d : ℝ) :
    ∫ x in a..b, (c * x + d) = (b - a) * (c * ((a + b) / 2) + d) := by
  have hc : Continuous (fun x : ℝ ↦ c * x) := by fun_prop
  rw [_root_.intervalIntegral.integral_add (hc.intervalIntegrable _ _) intervalIntegrable_const,
    _root_.intervalIntegral.integral_const_mul, integral_id,
    _root_.intervalIntegral.integral_const, smul_eq_mul]
  ring

end TauCeti.intervalIntegral

/-- For a measure positive on nonempty open sets, a real function continuous on `(a, b)`,
interval integrable and almost everywhere nonnegative on `(a, b]`, whose integral over `a..b`
vanishes, vanishes on `(a, b)`. This abstracts the argument in
`Function.Periodic.eqOn_zero_of_intervalIntegral_eq_zero`. -/
theorem ContinuousOn.eqOn_zero_of_intervalIntegral_eq_zero {μ : Measure ℝ} [μ.IsOpenPosMeasure]
    {f : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (Ioo a b)) (hfi : IntervalIntegrable f μ a b)
    (h0 : 0 ≤ᵐ[μ.restrict (Ioc a b)] f) (h : ∫ x in a..b, f x ∂μ = 0) : EqOn f 0 (Ioo a b) := by
  rw [← interior_Ioc] at hf ⊢
  exact hf.eqOn_zero_of_setIntegral_eq_zero hfi.1 h0 (by
    rcases le_or_gt a b with hab | hab
    · rwa [← intervalIntegral.integral_of_le hab]
    · simp [Ioc_eq_empty hab.not_gt])

/-- A continuous linear equivalence commutes with interval integrals of arbitrary functions;
compare `ContinuousLinearMap.intervalIntegral_comp_comm`, which needs integrability. -/
theorem ContinuousLinearEquiv.intervalIntegral_comp_comm {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace ℝ F] {μ : Measure ℝ} {a b : ℝ}
    (L : E ≃L[𝕜] F) (f : ℝ → E) :
    ∫ x in a..b, L (f x) ∂μ = L (∫ x in a..b, f x ∂μ) := by
  simp_rw [intervalIntegral, L.integral_comp_comm, map_sub]

/-- `WithLp.ofLp` commutes with interval integrals of arbitrary `PiLp`-valued functions. -/
@[simp]
theorem PiLp.ofLp_intervalIntegral {p : ENNReal} [Fact (1 ≤ p)] {ι : Type*} [Fintype ι]
    {β : ι → Type*} [∀ i, NormedAddCommGroup (β i)] [∀ i, NormedSpace ℝ (β i)]
    {μ : Measure ℝ} {a b : ℝ} (f : ℝ → PiLp p β) :
    WithLp.ofLp (∫ x in a..b, f x ∂μ) = ∫ x in a..b, WithLp.ofLp (f x) ∂μ :=
  ((PiLp.continuousLinearEquiv p ℝ β).intervalIntegral_comp_comm f).symm

/-- If `f` is locally integrable on `[c, ∞)` for a locally finite measure, then its constant
extension `x ↦ f (max x c)` to all of `ℝ` is interval integrable between any two points. -/
theorem MeasureTheory.LocallyIntegrableOn.intervalIntegrable_comp_max {E : Type*}
    [NormedAddCommGroup E] {f : ℝ → E} {μ : Measure ℝ} [IsLocallyFiniteMeasure μ] {c : ℝ}
    (hf : LocallyIntegrableOn f (Ici c) μ) (a b : ℝ) :
    IntervalIntegrable (fun x ↦ f (max x c)) μ a b := by
  suffices h : ∀ x, IntervalIntegrable (fun x ↦ f (max x c)) μ c x from (h a).symm.trans (h b)
  intro x
  rcases le_total c x with hx | hx
  · refine IntegrableOn.intervalIntegrable ?_
    rw [uIcc_of_le hx]
    exact (hf.integrableOn_compact_subset Icc_subset_Ici_self isCompact_Icc).congr_fun
      (fun y hy ↦ by rw [max_eq_left hy.1]) measurableSet_Icc
  · refine (intervalIntegrable_const (c := f c)).congr fun y hy ↦ ?_
    rw [uIoc_of_ge hx] at hy
    simp only [max_eq_right hy.2]

/-- If `f` is locally integrable on a set `s` containing `[[x, y]]`, then `f` is interval
integrable between `x` and `y`. -/
theorem MeasureTheory.LocallyIntegrableOn.intervalIntegrable {E : Type*}
    [NormedAddCommGroup E] {f : ℝ → E} {μ : Measure ℝ} {s : Set ℝ} {x y : ℝ}
    (hf : LocallyIntegrableOn f s μ) (hxy : uIcc x y ⊆ s) :
    IntervalIntegrable f μ x y :=
  (hf.integrableOn_compact_subset hxy isCompact_uIcc).intervalIntegrable

/-- Let `f` be locally integrable on an interval `s` and nonnegative at almost every point of `s`.
Its primitive based at a point of `s` is nondecreasing on `s`. -/
theorem MeasureTheory.LocallyIntegrableOn.monotoneOn_intervalIntegral {f : ℝ → ℝ} {μ : Measure ℝ}
    {s : Set ℝ} {t₀ : ℝ} (hf : LocallyIntegrableOn f s μ) (hs : s.OrdConnected) (ht₀ : t₀ ∈ s)
    (hnonneg : ∀ᵐ x ∂μ, x ∈ s → 0 ≤ f x) :
    MonotoneOn (fun x ↦ ∫ r in t₀..x, f r ∂μ) s := fun x hx y hy hxy ↦ by
  rw [← sub_nonneg, intervalIntegral.integral_interval_sub_left
    (hf.intervalIntegrable (hs.uIcc_subset ht₀ hy)) (hf.intervalIntegrable (hs.uIcc_subset ht₀ hx))]
  refine intervalIntegral.integral_nonneg_of_ae_restrict hxy ?_
  rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
  exact hnonneg.mono fun r hr hrs ↦ hr (hs.out hx hy hrs)

/-- A locally integrable function on `ℝ` is interval integrable between any two points. -/
theorem MeasureTheory.LocallyIntegrable.intervalIntegrable {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} {μ : Measure ℝ} (hf : LocallyIntegrable f μ) (x y : ℝ) :
    IntervalIntegrable f μ x y :=
  (hf.locallyIntegrableOn univ).intervalIntegrable (subset_univ _)

/-- If `N` is `K`-Lipschitz on a set that contains the values of `y` and `z` on `[a, b]`, then
`∫ₐᵇ ‖N (y s) - N (z s)‖² ≤ K² ∫ₐᵇ ‖y s - z s‖²`. -/
theorem LipschitzOnWith.integral_norm_sub_sq_le {E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] {N : E → F} {K : NNReal} {S : Set E} (hN : LipschitzOnWith K N S)
    {y z : ℝ → E} {μ : Measure ℝ} {a b : ℝ} (hab : a ≤ b) (hy : MapsTo y (Icc a b) S)
    (hz : MapsTo z (Icc a b) S)
    (hNyz : IntervalIntegrable (fun s ↦ ‖N (y s) - N (z s)‖ ^ 2) μ a b)
    (hyz : IntervalIntegrable (fun s ↦ ‖y s - z s‖ ^ 2) μ a b) :
    ∫ s in a..b, ‖N (y s) - N (z s)‖ ^ 2 ∂μ ≤ (K : ℝ) ^ 2 * ∫ s in a..b, ‖y s - z s‖ ^ 2 ∂μ := by
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hab hNyz (hyz.const_mul _) fun s hs ↦ ?_
  rw [← mul_pow, ← dist_eq_norm, ← dist_eq_norm]
  exact pow_le_pow_left₀ dist_nonneg (hN.dist_le_mul _ (hy hs) _ (hz hs)) 2

/-- Over `[0, 1]`, a loop read at the fractional part of the time has the same integrals as the
loop itself: the two readings agree on `[0, 1]` (`Path.extend_fract`). -/
theorem Path.intervalIntegral_extend_fract {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {x : X} (γ : Path x x) (f : ℝ → X → E)
    (μ : Measure ℝ) :
    ∫ t in (0 : ℝ)..1, f t (γ.extend (Int.fract t)) ∂μ = ∫ t in (0 : ℝ)..1, f t (γ.extend t) ∂μ :=
  intervalIntegral.integral_congr fun t ht ↦ by
    rw [γ.extend_fract (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ ht)]
