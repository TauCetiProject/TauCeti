/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.MeasureTheory.Function.Lp.CompactlySupported
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.Analysis.Normed.Lp.L2Norm
import TauCeti.Topology.Algebra.InfiniteSum.Real
import TauCeti.Topology.Algebra.InfiniteSum.Ring

/-!
# Infinite sums in `Lᵖ`: pointwise behaviour and absolutely convergent series in `L^r`

If a family `u` in `Lᵖ` has sum `v` in the `Lᵖ` norm, then `‖v x‖ₑ ≤ ∑' i, ‖u i x‖ₑ` at almost
every point. Unlike `MeasureTheory.Lp.hasSum_coeFn_tsum`, this needs neither a countable index
type nor summability of the norms `‖u i‖`: it only uses that some sequence of finite partial sums
converges to `v` almost everywhere. A typical use is a sum of functions with disjoint supports in
`L²`, whose norms are square-summable but need not be summable.

Countably many integrable functions with summable `L¹` norms have an absolutely convergent
pointwise series at almost every point. Hence a power series `∑ k, a k x * t ^ k` with
square-integrable coefficients converges at almost every point, for all `|t| < R` at once, when
`∑ k, ∫ a k ² r ^ (2 k) < ∞` for every `r < R`. In the other direction, nonnegative functions whose
partial sums are dominated by one integrable function have summable integrals.

Conversely, a series `∑ᵢ xᵢ` of `Lᵖ` functions whose `L^r` seminorms are summable has a sum `v` in
the Banach space `L^r`, even though the `xᵢ` are a priori elements of a different space `Lᵖ`, and
the tails of the series obey `‖v - ∑_{i ∈ s} xᵢ‖_{L^r} ≤ ∑_{i ∉ s} ‖xᵢ‖_{L^r}`.

For `1 ≤ p < ∞`, cutting an `Lᵖ` function off to countably many pairwise disjoint measurable pieces
covering almost every point where it does not vanish decomposes it as a sum in `Lᵖ`, by dominated
convergence.

## Main declarations

* `MeasureTheory.Lp.ae_enorm_le_tsum_enorm_of_hasSum`: the pointwise bound.
* `HasSum.setLIntegral_compl_iUnion_enorm_le_tsum`: integrating the pointwise
  bound, bounds on the integrals of the `‖u i‖` off sets `S i` add up to a bound on the integral
  of `‖v‖` off `⋃ i, S i`.
* `MeasureTheory.Lp.ae_eq_of_hasSum_of_ae_hasSum`: for a countable family, the sum in `Lᵖ`
  agrees almost everywhere with the pointwise sum, wherever the latter exists.
* `MeasureTheory.Lp.ae_hasSum_of_hasSum`: for a countable family in `Lᵖ` with sum `v` and
  summable `Lᵖ` norms, the pointwise series converges absolutely to `v` almost everywhere.
* `MeasureTheory.ae_summable_norm_of_summable_integral_norm`: countably many integrable functions
  with summable `L¹` norms have an almost everywhere absolutely convergent pointwise series.
* `MeasureTheory.ae_summable_of_summable_integral`: the same for almost everywhere nonnegative real
  functions with summable integrals.
* `MeasureTheory.exists_pos_ae_memℓp`: for `0 < p ≤ ∞`, positive weights placing a countable family
  of functions in `Lᵖ` in `ℓᵖ` at almost every point.
* `MeasureTheory.ae_summable_mul_pow`: a power series `∑ k, a k x * t ^ k` with square-integrable
  coefficients whose second moments satisfy `∑ k, ∫ a k ² r ^ (2 k) < ∞` for every `r < R`
  converges at almost every point for every `|t| < R` at once.
* `MeasureTheory.ae_analyticOnNhd_tsum_mul_pow`: under the same moment condition, at almost every
  point the sum `t ↦ ∑' k, a k x * t ^ k` is analytic on `{t | |t| < R}`.
* `MeasureTheory.ae_hasSum_iteratedDeriv_tsum_mul_pow`: under the same moment condition, at almost
  every point each derivative of the sum is the sum of the termwise differentiated series.
* `MeasureTheory.ae_tsum_mul_pow_eq_add_tsum_succ`, `MeasureTheory.ae_deriv_tsum_mul_pow_succ_eq`
  and `MeasureTheory.ae_map_analyticOnNhd_tsum_mul_pow_succ`: under the same moment condition, at
  almost every point the constant coefficient splits off the sum, and the rest has the same
  derivative as the sum and is analytic on `{t | |t| < R}`.
* `MeasureTheory.summable_integral_of_ae_sum_range_le`: almost everywhere nonnegative real functions
  whose partial sums are dominated by one integrable function have summable integrals.
* `MeasureTheory.exists_eLpNorm_sub_sum_le_tsum_compl`: a series of `Lᵖ` functions whose `L^r`
  seminorms are summable has a sum in `L^r`, with the tail bound
  `‖v - ∑_{i ∈ s} xᵢ‖_{L^r} ≤ ∑_{i ∉ s} ‖xᵢ‖_{L^r}`.
* `MeasureTheory.ae_eq_of_tendsto_eLpNorm_sub_sum_of_tendsto_sum`: a sum in `L^r` agrees almost
  everywhere with a limit in `Lᵖ` of partial sums along an exhausting sequence of finite sets.
* `MeasureTheory.MemLp.hasSum_toLp_indicator`: for `1 ≤ p < ∞`, a function in `Lᵖ` is the sum in
  `Lᵖ` of its cut-offs to countably many disjoint pieces covering almost every point of its
  support.
* `MeasureTheory.integrable_tsum_of_summable_integral_norm`,
  `MeasureTheory.integrable_mul_norm_tsum` and
  `MeasureTheory.integrable_norm_rpow_mul_norm_tsum`: summing L¹ norms or weighted norms
  gives integrability of the pointwise sum or its weighted norm.
* `CompactlySupportedContinuousMap.ae_hasSum_of_hasSum_toLp`: for a countable family of compactly
  supported continuous functions whose `Lᵖ` classes sum to `v` with summable `Lᵖ` norms, the
  pointwise series converges absolutely to `v` almost everywhere.
-/

public section

open Filter
open scoped ENNReal NNReal Topology

namespace MeasureTheory

namespace Lp

variable {α E κ : Type*} {m : MeasurableSpace α} {μ : Measure α} [NormedAddCommGroup E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- If a family `u` in `Lᵖ` has sum `v`, then at almost every point the extended norm of `v` is at
most the sum of the extended norms of the `u i`. -/
theorem ae_enorm_le_tsum_enorm_of_hasSum {u : κ → Lp E p μ} {v : Lp E p μ} (h : HasSum u v) :
    ∀ᵐ x ∂μ, ‖v x‖ₑ ≤ ∑' i, ‖u i x‖ₑ := by
  -- A summable family in the metric space `Lᵖ` has countable support, so we may sum over it.
  have := h.summable.countable_support.to_subtype
  obtain ⟨S, -, hS⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (hasSum_subtype_support.2 h)).exists_seq_tendsto_ae'
  have hsum : ∀ᵐ x ∂μ, ∀ n, (⇑(∑ i ∈ S n, u i) : α → E) x = ∑ i ∈ S n, u i x :=
    ae_all_iff.2 fun n => coeFn_fun_finsetSum (S n) _
  filter_upwards [hS, hsum] with x hx hxsum
  refine le_of_tendsto' (continuous_eNorm.tendsto _ |>.comp hx) fun n => ?_
  simp only [Function.comp_apply, hxsum n]
  exact (eNorm_sum_le _ _).trans <| (_root_.sum_le_tsum _).trans <|
    tsum_comp_le_tsum_of_injective Subtype.val_injective fun i => ‖u i x‖ₑ

/-- **Bounds off sets add up along a sum in `Lᵖ`.** If `v = ∑ q, u q` in `Lᵖ(μ)`, `1 ≤ p`, and
`∫_{α \ S q} ‖u q‖ ≤ c q` for every `q`, then `∫_{α \ ⋃ q, S q} ‖v‖ ≤ ∑ q, c q`. In the proof of
the Calderón–Zygmund theorem, `u q` is the image of the bad part on the stopping cube `q` and
`S q` the enlarged ball about that cube. -/
theorem _root_.HasSum.setLIntegral_compl_iUnion_enorm_le_tsum {u : κ → Lp E p μ} {v : Lp E p μ}
    (h : HasSum u v) {S : κ → Set α} {c : κ → ℝ≥0∞}
    (hc : ∀ q, ∫⁻ x in (S q)ᶜ, ‖u q x‖ₑ ∂μ ≤ c q) :
    ∫⁻ x in (⋃ q, S q)ᶜ, ‖v x‖ₑ ∂μ ≤ ∑' q, c q := by
  -- A summable family in `Lᵖ` has countable support, so we may sum over it.
  have := h.summable.countable_support.to_subtype
  calc ∫⁻ x in (⋃ q, S q)ᶜ, ‖v x‖ₑ ∂μ
      ≤ ∫⁻ x in (⋃ q, S q)ᶜ, ∑' q : Function.support u, ‖u q x‖ₑ ∂μ :=
        lintegral_mono_ae (ae_restrict_of_ae
          (ae_enorm_le_tsum_enorm_of_hasSum (hasSum_subtype_support.2 h)))
    _ = ∑' q : Function.support u, ∫⁻ x in (⋃ q, S q)ᶜ, ‖u q x‖ₑ ∂μ :=
        lintegral_tsum fun _ => (Lp.aestronglyMeasurable _).eNorm.restrict
    _ ≤ ∑' q : Function.support u, c q := tsum_le_tsum fun q =>
        (lintegral_mono_set (Set.compl_subset_compl.2 (Set.subset_iUnion S q))).trans (hc q)
    _ ≤ ∑' q, c q := tsum_comp_le_tsum_of_injective Subtype.val_injective c

/-- If a countable family `u` in `Lᵖ` has sum `v`, and at almost every point the values `u i x`
have sum `g x`, then `v = g` almost everywhere: the `Lᵖ` sum agrees with the pointwise sum. -/
theorem ae_eq_of_hasSum_of_ae_hasSum [Countable κ] {u : κ → Lp E p μ} {v : Lp E p μ}
    {g : α → E} (h : HasSum u v) (hg : ∀ᵐ x ∂μ, HasSum (fun i ↦ u i x) (g x)) :
    v =ᵐ[μ] g := by
  obtain ⟨S, hS, hSv⟩ := (tendstoInMeasure_of_tendsto_Lp h).exists_seq_tendsto_ae'
  have hsum : ∀ᵐ x ∂μ, ∀ n, (⇑(∑ i ∈ S n, u i) : α → E) x = ∑ i ∈ S n, u i x :=
    ae_all_iff.2 fun n => coeFn_fun_finsetSum (S n) _
  filter_upwards [hSv, hsum, hg] with x hx hxsum hgx
  simp only [hxsum] at hx
  exact tendsto_nhds_unique hx (hgx.comp hS)

/-- If a countable family `u` in `Lᵖ` has sum `v` with summable `Lᵖ` norms, then at almost every
point `x` the pointwise series `u i x` converges absolutely to `v x`. -/
theorem ae_hasSum_of_hasSum [Countable κ] {u : κ → Lp E p μ} {v : Lp E p μ}
    (hsum : HasSum u v) (hnorm : Summable fun i => ‖u i‖) :
    ∀ᵐ x ∂μ, HasSum (fun i => u i x) (v x) ∧ Summable fun i => ‖u i x‖ := by
  have heNorm : ∑' i, ‖u i‖ₑ ≠ ∞ := tsum_eNorm_ne_top_iff_summable_norm.2 hnorm
  obtain ⟨S, hS, hSv⟩ := (tendstoInMeasure_of_tendsto_Lp hsum).exists_seq_tendsto_ae'
  have hfin : ∀ᵐ x ∂μ, ∀ n, (⇑(∑ i ∈ S n, u i) : α → E) x = ∑ i ∈ S n, u i x :=
    ae_all_iff.2 fun n => coeFn_fun_finsetSum (S n) _
  filter_upwards [hSv, hfin,
    summable_norm_of_tsum_eLpNorm_ne_top Fact.out (by simpa [Lp.eNorm_def] using heNorm)]
    with x hx hfx hnx
  simp only [hfx] at hx
  exact ⟨hasSum_of_subseq_of_summable hnx hS hx, hnx⟩

end Lp

variable {α ι F : Type*} {mα : MeasurableSpace α} {μ : Measure α} [NormedAddCommGroup F]
  {p r : ℝ≥0∞} [Fact (1 ≤ r)]

/-- If countably many integrable functions have summable `L¹` norms `∫ ‖f i‖`, then the pointwise
series `∑ᵢ ‖f i x‖` converges at almost every point. -/
theorem ae_summable_norm_of_summable_integral_norm [Countable ι] {f : ι → α → F}
    (hf : ∀ i, Integrable (f i) μ) (hs : Summable fun i ↦ ∫ x, ‖f i x‖ ∂μ) :
    ∀ᵐ x ∂μ, Summable fun i ↦ ‖f i x‖ := by
  refine summable_norm_of_tsum_eLpNorm_ne_top le_rfl ?_
  simp_rw [fun i ↦ (hf i).eLpNorm_one_eq_ofReal_integral_norm,
    ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hs]
  exact ENNReal.ofReal_ne_top

/-- Absolute convergence in L¹ gives an integrable pointwise sum almost everywhere. -/
theorem integrable_tsum_of_summable_integral_norm [Countable ι] {X V : Type*}
    [MeasurableSpace X] [NormedAddCommGroup V] [CompleteSpace V] {μ : Measure X}
    {f : ι → X → V} (hi : ∀ i, Integrable (f i) μ) (hs : Summable fun i ↦ ∫ x, ‖f i x‖ ∂μ) :
    Integrable (fun x ↦ ∑' i, f i x) μ :=
  TauCeti.integrable_of_hasSum_of_summable_integral_norm hi hs
    ((ae_summable_norm_of_summable_integral_norm hi hs).mono fun _ h ↦ h.of_norm.hasSum)

/-- A countable sum has integrable weighted norm if the weighted norms of the terms
have summable integrals. The weight may vanish where the series fails to converge. -/
theorem integrable_mul_norm_tsum [Countable ι] {X V : Type*} [MeasurableSpace X]
    [SeminormedAddCommGroup V] [CompleteSpace V] {μ : Measure X} {w : X → ℝ} {f : ι → X → V}
    (hwm : AEStronglyMeasurable w μ) (hw0 : 0 ≤ᵐ[μ] w)
    (hi : ∀ n, AEStronglyMeasurable (f n) μ)
    (hw : ∀ n, Integrable (fun x ↦ w x * ‖f n x‖) μ)
    (hs : Summable fun n ↦ ∫ x, w x * ‖f n x‖ ∂μ) :
    Integrable (fun x ↦ w x * ‖∑' n, f n x‖) μ := by
  have hs' : Summable fun n ↦ ∫ x, ‖w x * ‖f n x‖‖ ∂μ := hs.congr fun n ↦ integral_congr_ae <| by
    filter_upwards [hw0] with x hx using (Real.norm_of_nonneg (mul_nonneg hx (norm_nonneg _))).symm
  refine (integrable_tsum_of_summable_integral_norm hw hs').mono'
    (hwm.mul (AEStronglyMeasurable.tsum hi).norm) ?_
  filter_upwards [hw0, ae_summable_norm_of_summable_integral_norm hw hs'] with x hx h
  rw [Real.norm_of_nonneg (mul_nonneg hx (norm_nonneg _)), tsum_mul_left]
  by_cases h0 : w x = 0
  · simp [h0]
  exact mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm ((summable_mul_left_iff h0).mp
    h.of_norm)) hx

/-- The spatial moment of a sum is integrable whenever the absolute moments are summable. -/
theorem integrable_norm_rpow_mul_norm_tsum [Countable ι] {X V : Type*}
    [SeminormedAddGroup X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [SeminormedAddCommGroup V]
    [CompleteSpace V] {μ : Measure X} {f : ι → X → V} {β : ℝ}
    (hi : ∀ n, AEStronglyMeasurable (f n) μ)
    (hw : ∀ n, Integrable (fun x ↦ ‖x‖ ^ β * ‖f n x‖) μ)
    (hs : Summable fun n ↦ ∫ x, ‖x‖ ^ β * ‖f n x‖ ∂μ) :
    Integrable (fun x ↦ ‖x‖ ^ β * ‖∑' n, f n x‖) μ :=
  integrable_mul_norm_tsum (continuous_norm.measurable.pow_const β).aestronglyMeasurable
    (.of_forall fun x ↦ Real.rpow_nonneg (norm_nonneg x) β) hi hw hs

/-- If countably many almost everywhere nonnegative integrable real functions have summable
integrals, then the pointwise series `∑ᵢ f i x` converges at almost every point. -/
theorem ae_summable_of_summable_integral [Countable ι] {f : ι → α → ℝ} (hf0 : ∀ i, 0 ≤ᵐ[μ] f i)
    (hf : ∀ i, Integrable (f i) μ) (hs : Summable fun i ↦ ∫ x, f i x ∂μ) :
    ∀ᵐ x ∂μ, Summable fun i ↦ f i x := by
  have hs' : Summable fun i ↦ ∫ x, ‖f i x‖ ∂μ := hs.congr fun i ↦ integral_congr_ae <| by
    filter_upwards [hf0 i] with x hx using (Real.norm_of_nonneg hx).symm
  filter_upwards [ae_summable_norm_of_summable_integral_norm hf hs'] with x hx using hx.of_norm

/-- A countable family of functions in `Lᵖ`, for `0 < p ≤ ∞`, admits positive weights for which the
weighted family `i ↦ c i • f i x` lies in `ℓᵖ` for almost every `x`. -/
theorem exists_pos_ae_memℓp [Countable ι] [NormedSpace ℝ F] {f : ι → α → F} (hp : p ≠ 0)
    (hf : ∀ i, MemLp (f i) p μ) :
    ∃ c : ι → ℝ, (∀ i, 0 < c i) ∧ ∀ᵐ x ∂μ, Memℓp (fun i ↦ c i • f i x) p := by
  rcases eq_or_ne p ∞ with rfl | hp'
  · -- For `p = ∞`, divide `f i` by a positive essential bound of its norm.
    have hpos (i : ι) : 0 < 1 + lpNorm (f i) ∞ μ := add_pos_of_pos_of_nonneg one_pos lpNorm_nonneg
    refine ⟨fun i ↦ (1 + lpNorm (f i) ∞ μ)⁻¹, fun i ↦ inv_pos.2 (hpos i), ?_⟩
    filter_upwards [ae_all_iff.2 fun i ↦ ae_le_lpNorm_exponent_top (hf i)] with x hx
    refine memℓp_infty ⟨1, Set.forall_mem_range.2 fun i ↦ ?_⟩
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (hpos i).le]
    exact inv_mul_le_one_of_le₀ ((hx i).trans (le_add_of_nonneg_left zero_le_one)) (hpos i).le
  · -- For `p < ∞`, weight the integrals of `‖f i‖ ^ p` and take `p`-th roots of the weights.
    obtain ⟨c, hc, hsum⟩ := TauCeti.exists_pos_forall_summable_mul (X := Unit)
      (F := fun i _ ↦ ∫ x, ‖f i x‖ ^ p.toReal ∂μ) fun _ ↦ continuous_const
    refine ⟨fun i ↦ c i ^ p.toReal⁻¹, fun i ↦ Real.rpow_pos_of_pos (hc i) _, ?_⟩
    filter_upwards [ae_summable_of_summable_integral
      (fun i ↦ .of_forall fun x ↦ mul_nonneg (hc i).le (Real.rpow_nonneg (norm_nonneg (f i x)) _))
      (fun i ↦ ((hf i).integrable_norm_rpow hp hp').const_mul _)
      ((hsum ()).congr fun i ↦ (integral_const_mul _ _).symm)] with x hx
    refine memℓp_gen (hx.congr fun i ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (hc i).le _),
      Real.mul_rpow (Real.rpow_nonneg (hc i).le _) (norm_nonneg _),
      Real.rpow_inv_rpow (hc i).le (ENNReal.toReal_pos hp hp').ne']

/-- If the second moments of real functions `a k` satisfy `∑ k, ∫ a k ² r ^ (2 k) < ∞` for every
`r < R`, then at almost every point the power series `∑ k, a k x * t ^ k` converges for every
`|t| < R` at once. For random variables `a k` this needs neither independence nor Gaussianity. -/
theorem ae_summable_mul_pow {a : ℕ → α → ℝ} (ha : ∀ k, MemLp (a k) 2 μ) {R : ℝ≥0∞}
    (hR : ∀ r : ℝ≥0, (r : ℝ≥0∞) < R →
      Summable fun k ↦ (∫ x, a k x ^ 2 ∂μ) * (r : ℝ) ^ (2 * k)) :
    ∀ᵐ x ∂μ, ∀ t : ℝ, ENNReal.ofReal |t| < R → Summable fun k ↦ a k x * t ^ k := by
  -- Rational radii suffice, and there are countably many of them.
  have hall : ∀ᵐ x ∂μ, ∀ q : ℚ, 0 ≤ (q : ℝ) → ENNReal.ofReal q < R →
      Summable fun k ↦ (a k x * (q : ℝ) ^ k) ^ 2 := by
    refine ae_all_iff.2 fun q ↦ ?_
    by_cases hq : 0 ≤ (q : ℝ) ∧ ENNReal.ofReal q < R
    · have hr : Summable fun k ↦ (∫ x, a k x ^ 2 ∂μ) * (q : ℝ) ^ (2 * k) := by
        simpa only [Real.coe_toNNReal _ hq.1] using hR _ hq.2
      filter_upwards [ae_summable_of_summable_integral (f := fun k x ↦ (a k x * (q : ℝ) ^ k) ^ 2)
        (fun _ ↦ .of_forall fun _ ↦ sq_nonneg _) (fun k ↦ ((ha k).mul_const _).integrable_sq)
        (hr.congr fun k ↦ by rw [← integral_mul_const]; congr 1 with x; ring)] with x hx _ _
        using hx
    · exact Eventually.of_forall fun _ h₀ h ↦ absurd ⟨h₀, h⟩ hq
  filter_upwards [hall] with x hx t ht
  obtain ⟨q, hq0, htq, hqR⟩ := ENNReal.lt_iff_exists_rat_btwn.1 ht
  have htr : |t| < q := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (abs_nonneg t)).1 htq
  have hq : (0 : ℝ) < q := (abs_nonneg t).trans_lt htr
  have hρ : (t / q) ^ 2 < 1 := by
    rw [div_pow, div_lt_one (by positivity), sq_lt_sq, abs_of_pos hq]
    exact htr
  -- `a k t ^ k = (a k q ^ k) * (t / q) ^ k`, a product of two square-summable sequences.
  have hgeo : Summable fun k ↦ ((t / q) ^ k) ^ 2 :=
    (summable_geometric_of_lt_one (sq_nonneg _) hρ).congr fun k ↦ by ring
  refine (TauCeti.summable_mul_of_summable_sq (hx q (by exact_mod_cast hq0) hqR) hgeo).congr
    fun k ↦ ?_
  rw [div_pow, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero _ hq.ne')]

/-- **Power series with square-integrable coefficients are analytic.** If the second moments of
real functions `a k` satisfy `∑ k, ∫ a k ² r ^ (2 k) < ∞` for every `r < R`, then at almost every
point `x` the sum `t ↦ ∑' k, a k x * t ^ k` is analytic on `{t | |t| < R}`. For random variables
`a k` this needs neither independence nor Gaussianity. -/
theorem ae_analyticOnNhd_tsum_mul_pow {a : ℕ → α → ℝ} (ha : ∀ k, MemLp (a k) 2 μ) {R : ℝ≥0∞}
    (hR : ∀ r : ℝ≥0, (r : ℝ≥0∞) < R →
      Summable fun k ↦ (∫ x, a k x ^ 2 ∂μ) * (r : ℝ) ^ (2 * k)) :
    ∀ᵐ x ∂μ, AnalyticOnNhd ℝ (fun t ↦ ∑' k, a k x * t ^ k) {t | ENNReal.ofReal |t| < R} := by
  filter_upwards [ae_summable_mul_pow ha hR] with x hx t ht
  have hR' := FormalMultilinearSeries.le_radius_ofScalars_of_summable (fun k ↦ a k x)
    fun z _ hz ↦ hx z (by rwa [← Real.eNorm_eq_ofReal_abs])
  exact (TauCeti.hasFPowerSeriesOnBall_tsum_mul_pow _ (zero_le.trans_lt ht) hR').analyticOnNhd t
    (by rwa [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs])

/-- **Termwise derivatives of power series with square-integrable coefficients.** If the second
moments of real functions `a k` satisfy `∑ k, ∫ a k ² r ^ (2 k) < ∞` for every `r < R`, then at
almost every point `x`, for every `j` and every `|t| < R`, the `j`-th termwise derivative series
`∑ k, a k x * (k (k - 1) ⋯ (k - j + 1) t ^ (k - j))` converges to the `j`-th derivative at `t` of
the sum `s ↦ ∑' k, a k x * s ^ k`. -/
theorem ae_hasSum_iteratedDeriv_tsum_mul_pow {a : ℕ → α → ℝ} (ha : ∀ k, MemLp (a k) 2 μ)
    {R : ℝ≥0∞} (hR : ∀ r : ℝ≥0, (r : ℝ≥0∞) < R →
      Summable fun k ↦ (∫ x, a k x ^ 2 ∂μ) * (r : ℝ) ^ (2 * k)) :
    ∀ᵐ x ∂μ, ∀ j : ℕ, ∀ t : ℝ, ENNReal.ofReal |t| < R →
      HasSum (fun k ↦ a k x * (k.descFactorial j * t ^ (k - j)))
        (iteratedDeriv j (fun s ↦ ∑' k, a k x * s ^ k) t) := by
  filter_upwards [ae_summable_mul_pow ha hR] with x hx j t ht
  have hR' := FormalMultilinearSeries.le_radius_ofScalars_of_summable (fun k ↦ a k x)
    fun z _ hz ↦ hx z (by rwa [← Real.eNorm_eq_ofReal_abs])
  exact TauCeti.hasSum_iteratedDeriv_tsum_mul_pow _
    ((Real.eNorm_eq_ofReal_abs t ▸ ht).trans_le hR') j

/-- **The constant coefficient of a power series with square-integrable coefficients splits off.**
If the real functions `a (k + 1)` are square-integrable and
`∑ k, ∫ a k ² r ^ (2 k) < ∞` for every `r < R`, then at almost every point `x`,
`∑' k, a k x * t ^ k = a 0 x + ∑' k, a (k + 1) x * t ^ (k + 1)` for every `|t| < R` at once. Nothing
is assumed of the constant coefficient `a 0`. -/
theorem ae_tsum_mul_pow_eq_add_tsum_succ {a : ℕ → α → ℝ} (ha : ∀ k, MemLp (a (k + 1)) 2 μ)
    {R : ℝ≥0∞} (hR : ∀ r : ℝ≥0, (r : ℝ≥0∞) < R →
      Summable fun k ↦ (∫ x, a k x ^ 2 ∂μ) * (r : ℝ) ^ (2 * k)) :
    ∀ᵐ x ∂μ, ∀ t : ℝ, ENNReal.ofReal |t| < R →
      ∑' k, a k x * t ^ k = a 0 x + ∑' k, a (k + 1) x * t ^ (k + 1) := by
  have hR' (r : ℝ≥0) (hr : (r : ℝ≥0∞) < R) :
      Summable fun k ↦ (∫ x, a (k + 1) x ^ 2 ∂μ) * (r : ℝ) ^ (2 * k) := by
    simp only [pow_mul] at hR ⊢
    exact (TauCeti.summable_nat_add_mul_pow_iff 1).2 (hR r hr)
  filter_upwards [ae_summable_mul_pow ha hR'] with x hx t ht
  have hs : Summable fun k ↦ a (k + 1) x * t ^ (k + 1) := by
    simpa only [pow_succ, mul_assoc] using (hx t ht).mul_right t
  simpa using ((summable_nat_add_iff (f := fun k ↦ a k x * t ^ k) 1).1 hs).tsum_eq_zero_add

/-- If the real functions `a (k + 1)` are square-integrable and `∑ k, ∫ a k ² r ^ (2 k) < ∞` for
every `r < R`, then at almost every point the power series without its constant coefficient has the
same derivative as the whole series at every `|t| < R`. -/
theorem ae_deriv_tsum_mul_pow_succ_eq {a : ℕ → α → ℝ} (ha : ∀ k, MemLp (a (k + 1)) 2 μ)
    {R : ℝ≥0∞} (hR : ∀ r : ℝ≥0, (r : ℝ≥0∞) < R →
      Summable fun k ↦ (∫ x, a k x ^ 2 ∂μ) * (r : ℝ) ^ (2 * k)) :
    ∀ᵐ x ∂μ, ∀ t : ℝ, ENNReal.ofReal |t| < R →
      deriv (fun s ↦ ∑' k, a (k + 1) x * s ^ (k + 1)) t =
        deriv (fun s ↦ ∑' k, a k x * s ^ k) t := by
  have hopen : IsOpen {t : ℝ | ENNReal.ofReal |t| < R} :=
    isOpen_lt (ENNReal.continuous_ofReal.comp continuous_abs) continuous_const
  filter_upwards [ae_tsum_mul_pow_eq_add_tsum_succ ha hR] with x hx t ht
  have h : (fun s ↦ ∑' k, a k x * s ^ k) =ᶠ[𝓝 t]
      fun s ↦ a 0 x + ∑' k, a (k + 1) x * s ^ (k + 1) :=
    Filter.mem_of_superset (hopen.mem_nhds ht) hx
  rw [h.deriv_eq, deriv_const_add]

/-- **The power series without its constant coefficient is analytic.** If the real functions
`a (k + 1)` are square-integrable and `∑ k, ∫ a k ² r ^ (2 k) < ∞` for every `r < R`, then for
almost every value `y` of the sequence `(a 1, a 2, …)` the sum `t ↦ ∑' k, y k * t ^ (k + 1)` is
analytic on `{t | |t| < R}`. The statement is about the image of `μ` on `ℕ → ℝ`, so it can be used
without checking that the set of sequences with this property is measurable. -/
theorem ae_map_analyticOnNhd_tsum_mul_pow_succ {a : ℕ → α → ℝ} (ha : ∀ k, MemLp (a (k + 1)) 2 μ)
    {R : ℝ≥0∞} (hR : ∀ r : ℝ≥0, (r : ℝ≥0∞) < R →
      Summable fun k ↦ (∫ x, a k x ^ 2 ∂μ) * (r : ℝ) ^ (2 * k)) :
    ∀ᵐ y ∂μ.map (fun x k ↦ a (k + 1) x),
      AnalyticOnNhd ℝ (fun t ↦ ∑' k, y k * t ^ (k + 1)) {t | ENNReal.ofReal |t| < R} := by
  have hmeas : AEMeasurable (fun x k ↦ a (k + 1) x) μ :=
    .of_eval fun k ↦ (ha k).aestronglyMeasurable.aemeasurable
  -- The coordinates have the same second moments under the image measure as the `a (k + 1)`.
  have hy (k : ℕ) : MemLp (fun y : ℕ → ℝ ↦ y k) 2 (μ.map fun x k ↦ a (k + 1) x) :=
    (memLp_map_measure_iff (measurable_pi_apply k).aestronglyMeasurable hmeas).2 (ha k)
  have hsq (k : ℕ) : ∫ y : ℕ → ℝ, y k ^ 2 ∂μ.map (fun x k ↦ a (k + 1) x) =
      ∫ x, a (k + 1) x ^ 2 ∂μ :=
    integral_map hmeas ((measurable_pi_apply k).pow_const 2).aestronglyMeasurable
  have hsum (r : ℝ≥0) (hr : (r : ℝ≥0∞) < R) :
      Summable fun k ↦ (∫ y : ℕ → ℝ, y k ^ 2 ∂μ.map fun x k ↦ a (k + 1) x) * (r : ℝ) ^ (2 * k) := by
    simp only [hsq, pow_mul] at hR ⊢
    exact (TauCeti.summable_nat_add_mul_pow_iff 1).2 (hR r hr)
  filter_upwards [ae_analyticOnNhd_tsum_mul_pow hy hsum] with y hy
  have hfac (t : ℝ) : ∑' k, y k * t ^ (k + 1) = t * ∑' k, y k * t ^ k := by
    rw [← tsum_mul_left]
    exact tsum_congr fun k ↦ by ring
  simpa only [hfac] using analyticOnNhd_id.mul hy

/-- If the partial sums of almost everywhere nonnegative real functions `f i` are dominated almost
everywhere by one integrable function `G`, then the integrals `∫ f i` are summable. -/
theorem summable_integral_of_ae_sum_range_le {f : ℕ → α → ℝ}
    (hf : ∀ i, AEStronglyMeasurable (f i) μ) (hf0 : ∀ i, 0 ≤ᵐ[μ] f i) {G : α → ℝ}
    (hG : Integrable G μ) (hsum : ∀ n, ∀ᵐ x ∂μ, ∑ i ∈ Finset.range n, f i x ≤ G x) :
    Summable fun i ↦ ∫ x, f i x ∂μ := by
  have hint (i : ℕ) : Integrable (f i) μ := by
    refine hG.mono' (hf i) ?_
    filter_upwards [ae_all_iff.2 hf0, hsum (i + 1)] with x hx0 hx
    rw [Real.norm_of_nonneg (hx0 i)]
    exact (Finset.single_le_sum (fun j _ ↦ hx0 j) (Finset.self_mem_range_succ i)).trans hx
  refine summable_of_sum_range_le (c := ∫ x, G x ∂μ) (fun i ↦ integral_nonneg_of_ae (hf0 i))
    fun n ↦ ?_
  rw [← integral_finsetSum _ fun i _ ↦ hint i]
  exact integral_mono_ae (integrable_finsetSum _ fun i _ ↦ hint i) hG (hsum n)

/-- **Absolutely convergent series in `L^r`.** If `xᵢ ∈ Lᵖ(μ)` have summable `L^r` seminorms, then
`∑ᵢ xᵢ` has a sum `v` in `L^r(μ)`: for every finite set `s` of indices,
`‖v - ∑_{i ∈ s} xᵢ‖_{L^r} ≤ ∑_{i ∉ s} ‖xᵢ‖_{L^r}`, and
`‖∑_{i ∈ t} xᵢ - ∑_{i ∈ s} xᵢ‖_{L^r} → ‖v - ∑_{i ∈ s} xᵢ‖_{L^r}` as the finite set `t` grows. -/
theorem exists_eLpNorm_sub_sum_le_tsum_compl [CompleteSpace F] {x : ι → Lp F p μ}
    (hx : ∑' i, eLpNorm (x i) r μ ≠ ∞) :
    ∃ v : Lp F r μ,
      (∀ s : Finset ι,
        eLpNorm (⇑v - ⇑(∑ i ∈ s, x i)) r μ ≤ ∑' i : ↥(s : Set ι)ᶜ, eLpNorm (x i) r μ) ∧
      ∀ s : Finset ι, Tendsto (fun t : Finset ι ↦ eLpNorm (⇑(∑ i ∈ t, x i) - ⇑(∑ i ∈ s, x i)) r μ)
        atTop (𝓝 (eLpNorm (⇑v - ⇑(∑ i ∈ s, x i)) r μ)) := by
  have hmem (i : ι) : MemLp (x i) r μ :=
    (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le Fact.out).ne').2
      ((le_tsum _ i).trans_lt hx.lt_top)
  set y : ι → Lp F r μ := fun i ↦ (hmem i).toLp _
  have hy (i : ι) : ‖y i‖ₑ = eLpNorm (x i) r μ := Lp.eNorm_toLp _
  have hsum : Summable y :=
    .of_norm (tsum_eNorm_ne_top_iff_summable_norm.1 (by simpa only [hy] using hx))
  -- A partial sum of the `xᵢ` and the same partial sum of the `yᵢ` are the same function.
  have hcoe (t : Finset ι) : ⇑(∑ i ∈ t, x i) =ᵐ[μ] ⇑(∑ i ∈ t, y i) := by
    filter_upwards [Lp.coeFn_finsetSum t x, Lp.coeFn_finsetSum t y,
      t.eventually_all.2 fun i _ ↦ (hmem i).coeFn_toLp] with a h₁ h₂ h₃
    simp only [h₁, h₂, Finset.sum_apply, y]
    exact Finset.sum_congr rfl fun i hi ↦ (h₃ i hi).symm
  have hnorm (v : Lp F r μ) (s : Finset ι) :
      eLpNorm (⇑v - ⇑(∑ i ∈ s, x i)) r μ = ‖v - ∑ i ∈ s, y i‖ₑ := by
    rw [Lp.eNorm_def]
    exact eLpNorm_congr_ae
      (((EventuallyEq.refl _ (⇑v)).sub (hcoe s)).trans (Lp.coeFn_sub _ _).symm)
  refine ⟨∑' i, y i, fun s ↦ ?_, fun s ↦ ?_⟩
  · rw [hnorm _ s, ← hsum.sum_add_tsum_compl, add_sub_cancel_left]
    refine eNorm_tsum_le_tsum_eNorm.trans_eq ?_
    simp only [hy]
  · have hlim := ((hsum.hasSum.sub_const (∑ i ∈ s, y i)).eNorm)
    rw [← hnorm _ s] at hlim
    refine hlim.congr fun t ↦ ?_
    rw [eLpNorm_congr_ae ((hcoe t).sub (hcoe s) |>.trans (Lp.coeFn_sub _ _).symm), ← Lp.eNorm_def]

/-- **A sum in `L^r` agrees with a limit in `Lᵖ` of its partial sums.** If the partial sums
`∑_{i ∈ s} gᵢ` of `gᵢ ∈ Lᵖ(μ)` converge to `U` in `L^r(μ)` along the finite sets `s` of indices,
and along an exhausting sequence `sₙ` of finite sets they converge to `v` in `Lᵖ(μ)`, then `U = v`
almost everywhere: both limits are limits in measure. -/
theorem ae_eq_of_tendsto_eLpNorm_sub_sum_of_tendsto_sum [Fact (1 ≤ p)] {g : ι → Lp F p μ}
    {U : Lp F r μ}
    (hU : Tendsto (fun s : Finset ι ↦ eLpNorm (⇑U - ⇑(∑ i ∈ s, g i)) r μ) atTop (𝓝 0))
    {s : ℕ → Finset ι} (hs : Tendsto s atTop atTop) {v : Lp F p μ}
    (hv : Tendsto (fun n ↦ ∑ i ∈ s n, g i) atTop (𝓝 v)) :
    ⇑U =ᵐ[μ] ⇑v := by
  refine tendstoInMeasure_ae_unique ?_ (tendstoInMeasure_of_tendsto_Lp hv)
  refine tendstoInMeasure_of_tendsto_eLpNorm (zero_lt_one.trans_le (Fact.out : 1 ≤ r)).ne' ?_
  refine (hU.comp hs).congr fun n ↦ ?_
  rw [Function.comp_apply, eLpNorm_sub_comm]

namespace MemLp

open Function

variable {α E ι : Type*} {m : MeasurableSpace α} {μ : Measure α} [NormedAddCommGroup E]
  {p : ℝ≥0∞} {f : α → E} {s : ι → Set α}

/-- Cutting `f` off to the union of finitely many pairwise disjoint null-measurable sets gives the
sum of its cut-offs to these sets, in `Lᵖ`. -/
theorem sum_toLp_indicator (hf : MemLp f p μ)
    (hs : ∀ i, NullMeasurableSet (s i) μ) (hd : Pairwise (Disjoint on s)) (F : Finset ι) :
    ∑ i ∈ F, (hf.indicator (hs i)).toLp ((s i).indicator f) =
      (hf.indicator (F.nullMeasurableSet_biUnion fun i _ ↦ hs i)).toLp
        ((⋃ i ∈ F, s i).indicator f) := by
  refine Lp.ext ((Lp.coeFn_finsetSum _ _).trans ?_)
  filter_upwards [MemLp.coeFn_toLp (hf.indicator (F.nullMeasurableSet_biUnion fun i _ ↦ hs i)),
    ae_all_iff.2 fun i : F ↦ MemLp.coeFn_toLp (hf.indicator (hs i))] with x hx hxi
  rw [hx, Finset.indicator_biUnion_apply F s (hd.set_pairwise _), Finset.sum_apply]
  exact Finset.sum_congr rfl fun i hi ↦ hxi ⟨i, hi⟩

/-- **Decomposition of an `Lᵖ` function along a countable partition**, for `1 ≤ p < ∞`. If pairwise
disjoint null-measurable sets `sᵢ` cover almost every point where `f` does not vanish, the classes
of the cut-offs of `f` to the `sᵢ` sum to the class of `f` in `Lᵖ`. -/
theorem hasSum_toLp_indicator [Countable ι] [Fact (1 ≤ p)] (hf : MemLp f p μ) (hp : p ≠ ∞)
    (hs : ∀ i, NullMeasurableSet (s i) μ) (hd : Pairwise (Disjoint on s))
    (hcov : ∀ᵐ x ∂μ, f x ≠ 0 → x ∈ ⋃ i, s i) :
    HasSum (fun i ↦ (hf.indicator (hs i)).toLp ((s i).indicator f)) (hf.toLp f) := by
  unfold HasSum
  simp only [SummationFilter.unconditional_filter, hf.sum_toLp_indicator hs hd]
  refine TauCeti.tendsto_toLp_of_ae_tendsto_of_norm_le hp _ (MemLp.coeFn_toLp hf)
    (fun _ ↦ .of_forall fun _ ↦ norm_indicator_le_norm_self _ _) ?_
  filter_upwards [hcov] with x hx
  by_cases hfx : f x = 0
  · rw [hfx]
    exact tendsto_const_nhds.congr fun F ↦ (Set.indicator_apply_eq_zero.2 fun _ ↦ hfx).symm
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hx hfx)
  refine tendsto_const_nhds.congr' ((eventually_ge_atTop {i}).mono fun F hF ↦ ?_)
  exact (Set.indicator_of_mem (Set.mem_biUnion (Finset.singleton_subset_iff.1 hF) hi) f).symm

end MemLp

end MeasureTheory

namespace CompactlySupportedContinuousMap

open MeasureTheory
open scoped CompactlySupported

/-- If a countable family of compactly supported continuous functions has sum `v` in `Lᵖ` with
summable `Lᵖ` norms, then at almost every point `t` the pointwise series `ψ i t` converges
absolutely to `v t`. -/
theorem ae_hasSum_of_hasSum_toLp {X E ι : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [NormedAddCommGroup E] {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    [Countable ι] {p : ℝ≥0∞} [Fact (1 ≤ p)] (𝕜 : Type*) [NormedRing 𝕜] [Module 𝕜 E]
    [IsBoundedSMul 𝕜 E] {ψ : ι → C_c(X, E)} {v : Lp E p μ}
    (hsum : HasSum (fun i => toLp p μ 𝕜 (ψ i)) v)
    (hnorm : Summable fun i => ‖toLp p μ 𝕜 (ψ i)‖) :
    ∀ᵐ t ∂μ, HasSum (fun i => ψ i t) (v t) ∧ Summable fun i => ‖ψ i t‖ := by
  filter_upwards [Lp.ae_hasSum_of_hasSum hsum hnorm,
    ae_all_iff.2 fun i => coeFn_toLp (p := p) (μ := μ) 𝕜 (ψ i)] with t ⟨ht, hnt⟩ hcoe
  simpa only [hcoe] using And.intro ht hnt

end CompactlySupportedContinuousMap
