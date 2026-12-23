/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Covering.EssentialBoundary.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Approximate continuity

Let `μ` be a measure on a metric space. A function `f` is **approximately continuous** at `x`
(`TauCeti.ApproximatelyContinuousAt μ f x`) when, for every `ε > 0`, the set
`{y | ε ≤ dist (f y) (f x)}` of points where `f` is at least `ε` away from `f x` has density `0`
at `x` with respect to `μ`, in the sense of `TauCeti.HasDensityAt`. For Lebesgue measure on `ℝ`
this is Denjoy's approximate continuity: `f` is continuous at `x` once a set of density zero at
`x` is ignored.

Continuity implies approximate continuity, but not conversely: the indicator of `ℚ` is
continuous nowhere, yet it is approximately continuous at every irrational point. Approximate
continuity at `x` depends only on the value `f x` and on the `μ`-a.e. class of `f`. On the line it
is the pointwise regularity that suffices for the fundamental theorem of calculus for bounded
functions: a function `f : ℝ → E` that is integrable on `a..x`, and strongly measurable and
essentially bounded near `x`, has derivative `f x` at `x` for its indefinite integral
`u ↦ ∫ t in a..u, f t` as soon as it is approximately continuous at `x`.

## Main definitions

* `TauCeti.ApproximatelyContinuousAt μ f x`: `f` is approximately continuous at `x` with respect
  to `μ`.

## Main results

* `ContinuousAt.approximatelyContinuousAt`: continuity implies approximate continuity.
* `ContinuousAt.comp_approximatelyContinuousAt`, `TauCeti.ApproximatelyContinuousAt.prodMk`,
  `TauCeti.ApproximatelyContinuousAt.add`, `TauCeti.ApproximatelyContinuousAt.mul`: stability
  under composition with a function continuous at `f x`, pairing and arithmetic operations.
* `TauCeti.ApproximatelyContinuousAt.congr_ae`: approximate continuity at `x` survives changing
  the function on a null set, keeping its value at `x`.
* `TauCeti.approximatelyContinuousAt_indicator_const_iff_of_mem` and
  `TauCeti.approximatelyContinuousAt_indicator_const_iff_of_notMem`: the indicator of `s` is
  approximately continuous at `x` exactly when the set on which it differs from its value at `x`
  has density `0` there.
* `TauCeti.approximatelyContinuousAt_indicator_rat_iff`: the indicator of `ℚ` on `ℝ` is
  approximately continuous exactly at the irrational points.
* `TauCeti.hasDerivAt_integral_of_approximatelyContinuousAt`: a function essentially bounded near
  `x` is the derivative at `x` of its indefinite integral if it is approximately continuous at `x`.
* `AEMeasurable.ae_approximatelyContinuousAt`,
  `TauCeti.aemeasurable_of_ae_approximatelyContinuousAt` and
  `TauCeti.aemeasurable_iff_ae_approximatelyContinuousAt`: **Denjoy's theorem**, a function
  into a second-countable metric space is almost everywhere measurable iff it is approximately
  continuous almost everywhere, for a locally finite measure on a second-countable metric space
  with the Besicovitch covering property (Lebesgue measure on `ℝ`, for instance). The proof
  applies `TauCeti.nullMeasurableSet_iff_ae_isDensityPoint` to the preimages of open sets.

## Proof of the derivative theorem

Let `|f| ≤ C` almost everywhere near `x` and at `x`, and let `A_ε = {y | ε ≤ ‖f y - f x‖}`. Then
`‖∫ t in x..x + h, (f t - f x)‖ ≤ ε |h| + 2 C λ(A_ε ∩ [x - |h|, x + |h|])`, and the second term
is `o(h)` because `A_ε` has density `0` at `x`.

## Implementation notes

The density is that of `TauCeti.HasDensityAt`: it is measured with centred closed balls and outer
measure, so no measurability of `f` is needed to state approximate continuity. Where small balls
around `x` are null or of infinite measure, every set has density `0` at `x`, and every function is
approximately continuous there.

## References

* A. M. Bruckner, *Differentiation of Real Functions*, Lecture Notes in Mathematics 659,
  Springer, 1978, Chapter II, §5, p. 19 (definition) and Theorem 5.5, p. 21 (derivatives).
* A. M. Bruckner, *Differentiation of Real Functions*, CRM Monograph Series 5, AMS 1994,
  Chapter II, §5, Theorem 5.2 (Denjoy), p. 19.
* B. Braams, `lean-CKMA` (<https://github.com/bjbraams/lean-CKMA>), file
  `CKMA/Analysis/Real/ApproximateContinuity.lean`: the density points and the forward half of
  Denjoy's theorem (`CKMA.ae_approximatelyContinuousAt`) are adapted from there.
-/

public section

open Filter Metric MeasureTheory Set Topology Asymptotics
open scoped ENNReal Interval

namespace TauCeti

section PseudoMetricSpace

variable {α β γ : Type*} [PseudoMetricSpace α] [MeasurableSpace α] [PseudoMetricSpace β]
  [PseudoMetricSpace γ] {μ : Measure α} {f : α → β} {x : α}

/-- A function `f` is **approximately continuous** at `x` with respect to `μ` when, for every
`ε > 0`, the set of points `y` with `ε ≤ dist (f y) (f x)` has density `0` at `x`. -/
def ApproximatelyContinuousAt (μ : Measure α) (f : α → β) (x : α) : Prop :=
  ∀ ε > 0, HasDensityAt μ {y | ε ≤ dist (f y) (f x)} x 0

/-- The defining property of `TauCeti.ApproximatelyContinuousAt`. -/
theorem approximatelyContinuousAt_iff : ApproximatelyContinuousAt μ f x ↔
    ∀ ε > 0, HasDensityAt μ {y | ε ≤ dist (f y) (f x)} x 0 :=
  Iff.rfl

/-- Approximate continuity in terms of the essential exterior: for every `ε > 0`, the point `x`
lies in the essential exterior of the set where `f` is at least `ε` away from `f x`. -/
theorem approximatelyContinuousAt_iff_mem_essentialExterior : ApproximatelyContinuousAt μ f x ↔
    ∀ ε > 0, x ∈ essentialExterior μ {y | ε ≤ dist (f y) (f x)} := by
  simp only [approximatelyContinuousAt_iff, mem_essentialExterior]

namespace ApproximatelyContinuousAt

/-- If `f` is approximately continuous at `x`, then for every `ε > 0` the set where `f` is at
least `ε` away from `f x` has density `0` at `x`. -/
theorem hasDensityAt (hf : ApproximatelyContinuousAt μ f x) {ε : ℝ} (hε : 0 < ε) :
    HasDensityAt μ {y | ε ≤ dist (f y) (f x)} x 0 :=
  hf ε hε

/-- Approximate continuity at `x` only depends on the function up to a `μ`-null set, provided the
value at `x` is unchanged. -/
theorem congr_ae {g : α → β} (hf : ApproximatelyContinuousAt μ f x) (hfg : f =ᵐ[μ] g)
    (hx : f x = g x) : ApproximatelyContinuousAt μ g x := fun ε hε => by
  refine (hf ε hε).congr_ae ?_
  filter_upwards [hfg] with y hy
  simp only [hy, hx]

/-- Approximate continuity at `x` only depends on the function near `x`. -/
theorem congr_of_eventuallyEq {g : α → β} (hf : ApproximatelyContinuousAt μ f x)
    (hfg : f =ᶠ[𝓝 x] g) : ApproximatelyContinuousAt μ g x := fun ε hε => by
  refine (hf ε hε).congr_of_eventuallyEq ?_
  filter_upwards [hfg] with y hy
  simp only [hy, hfg.eq_of_nhds]

/-- Pairing preserves approximate continuity. -/
theorem prodMk {g : α → γ} (hf : ApproximatelyContinuousAt μ f x)
    (hg : ApproximatelyContinuousAt μ g x) :
    ApproximatelyContinuousAt μ (fun y => (f y, g y)) x := by
  rw [approximatelyContinuousAt_iff_mem_essentialExterior] at hf hg ⊢
  intro ε hε
  have hsub : {y | ε ≤ dist (f y, g y) (f x, g x)} =
      {y | ε ≤ dist (f y) (f x)} ∪ {y | ε ≤ dist (g y) (g x)} := by
    ext y
    simp [Prod.dist_eq, le_max_iff]
  rw [hsub, essentialExterior_union]
  exact ⟨hf ε hε, hg ε hε⟩

end ApproximatelyContinuousAt

/-- A function continuous at `x` is approximately continuous at `x`. -/
theorem _root_.ContinuousAt.approximatelyContinuousAt (hf : ContinuousAt f x) :
    ApproximatelyContinuousAt μ f x := by
  rw [approximatelyContinuousAt_iff_mem_essentialExterior]
  intro ε hε
  -- Near `x`, `f` is within `ε` of `f x`, so the set in question misses a neighbourhood of `x`.
  obtain ⟨δ, hδ, hδf⟩ := Metric.continuousAt_iff.1 hf ε hε
  refine compl_closure_subset_essentialExterior fun hcl => ?_
  obtain ⟨y, hy, hyx⟩ := Metric.mem_closure_iff.1 hcl δ hδ
  exact (not_lt.2 hy) (hδf (by rwa [dist_comm]))

/-- A constant function is approximately continuous everywhere. -/
theorem approximatelyContinuousAt_const {b : β} : ApproximatelyContinuousAt μ (fun _ => b) x :=
  continuousAt_const.approximatelyContinuousAt

/-- Composing an approximately continuous function with a function continuous at its value gives
an approximately continuous function. -/
theorem _root_.ContinuousAt.comp_approximatelyContinuousAt {g : β → γ}
    (hg : ContinuousAt g (f x)) (hf : ApproximatelyContinuousAt μ f x) :
    ApproximatelyContinuousAt μ (g ∘ f) x := by
  rw [approximatelyContinuousAt_iff_mem_essentialExterior] at hf ⊢
  intro ε hε
  -- If `g` moves less than `ε` within `δ` of `f x`, the bad set of `g ∘ f` for `ε` lies in the
  -- bad set of `f` for `δ`.
  obtain ⟨δ, hδ, hδg⟩ := Metric.continuousAt_iff.1 hg ε hε
  refine essentialExterior_anti (fun y hy => ?_) (hf δ hδ)
  by_contra h
  exact not_le.2 (hδg (not_le.1 h)) hy

namespace ApproximatelyContinuousAt

/-- The product of two approximately continuous functions is approximately continuous. -/
@[to_additive /-- The sum of two approximately continuous functions is approximately
continuous. -/]
theorem mul [Mul β] [ContinuousMul β] {g : α → β} (hf : ApproximatelyContinuousAt μ f x)
    (hg : ApproximatelyContinuousAt μ g x) :
    ApproximatelyContinuousAt μ (fun y => f y * g y) x :=
  ContinuousAt.comp_approximatelyContinuousAt (g := fun p : β × β => p.1 * p.2)
    continuous_mul.continuousAt (hf.prodMk hg)

end ApproximatelyContinuousAt

section Indicator

variable {E : Type*} [NormedAddGroup E] {s : Set α} {c : E}

/-- If the sets where `f` is at least `ε > 0` away from `f x` all lie in `T`, and one of them is
`T`, then `f` is approximately continuous at `x` exactly when `T` has density `0` there. -/
private theorem approximatelyContinuousAt_iff_of_subset {T : Set α} {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hT : ∀ ε > 0, {y | ε ≤ dist (f y) (f x)} ⊆ T) (hT₀ : {y | ε₀ ≤ dist (f y) (f x)} = T) :
    ApproximatelyContinuousAt μ f x ↔ HasDensityAt μ T x 0 :=
  ⟨fun h => hT₀ ▸ h.hasDensityAt hε₀, fun h ε hε =>
    mem_essentialExterior.1 (essentialExterior_anti (hT ε hε) (mem_essentialExterior.2 h))⟩

/-- At a point of `s`, the indicator of `s` with a nonzero value is approximately continuous
exactly when the complement of `s` has density `0`. -/
theorem approximatelyContinuousAt_indicator_const_iff_of_mem (hc : c ≠ 0) (hx : x ∈ s) :
    ApproximatelyContinuousAt μ (s.indicator fun _ => c) x ↔ HasDensityAt μ sᶜ x 0 := by
  refine approximatelyContinuousAt_iff_of_subset (norm_pos_iff.2 hc) (fun ε hε y hy => ?_) ?_
  · by_contra hys
    simp [not_notMem.1 hys, hx, not_le.2 hε] at hy
  · ext y
    by_cases hy : y ∈ s <;> simp [hy, hx, hc]

/-- Away from `s`, the indicator of `s` with a nonzero value is approximately continuous exactly
when `s` has density `0`. -/
theorem approximatelyContinuousAt_indicator_const_iff_of_notMem (hc : c ≠ 0) (hx : x ∉ s) :
    ApproximatelyContinuousAt μ (s.indicator fun _ => c) x ↔ HasDensityAt μ s x 0 := by
  refine approximatelyContinuousAt_iff_of_subset (norm_pos_iff.2 hc) (fun ε hε y hy => ?_) ?_
  · by_contra hys
    simp [hys, hx, not_le.2 hε] at hy
  · ext y
    by_cases hy : y ∈ s <;> simp [hy, hx, hc]

end Indicator

end PseudoMetricSpace

/-- The indicator of `ℚ` on `ℝ` is approximately continuous exactly at the irrational points. As
it is continuous nowhere (`Real.not_continuousAt_indicator_rat`), approximate continuity is
strictly weaker than continuity. -/
theorem approximatelyContinuousAt_indicator_rat_iff {x : ℝ} :
    ApproximatelyContinuousAt volume
        (Set.indicator (Set.range ((↑) : ℚ → ℝ)) fun _ => (1 : ℝ)) x ↔
      x ∉ Set.range ((↑) : ℚ → ℝ) := by
  have hnull : volume (Set.range ((↑) : ℚ → ℝ)) = 0 := (countable_range _).measure_zero _
  -- A null set has density zero everywhere.
  have hzero : HasDensityAt volume (Set.range ((↑) : ℚ → ℝ)) x 0 :=
    mem_essentialExterior.1 <| subset_essentialExterior_of_measure_inter_eq_zero isOpen_univ
      (measure_mono_null inter_subset_left hnull) (mem_univ x)
  by_cases hx : x ∈ Set.range ((↑) : ℚ → ℝ)
  · rw [approximatelyContinuousAt_indicator_const_iff_of_mem one_ne_zero hx]
    refine iff_of_false ?_ (not_not.2 hx)
    -- The complement of `ℚ` is conull, so it has density one at `x`, not zero.
    rw [hasDensityAt_compl_zero_iff (countable_range _).measurableSet.nullMeasurableSet
      (Metric.eventually_measure_closedBall_ne_zero_ne_top volume x)]
    intro h
    exact one_ne_zero (h.unique hzero)
  · rw [approximatelyContinuousAt_indicator_const_iff_of_notMem one_ne_zero hx]
    exact iff_of_true hzero hx

section Derivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- The estimate behind `TauCeti.hasDerivAt_integral_of_approximatelyContinuousAt`: if `‖f‖ ≤ C`
at `x` and almost everywhere on `Ι x u`, and the set where `f` is at least `ε` away from `f x` has
outer measure at most `δ` in `Ι x u`, then `‖∫ t in x..u, (f t - f x)‖ ≤ ε |u - x| + 2 C δ`. -/
private theorem norm_integral_sub_le {f : ℝ → E} {x u ε C δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hC : ∀ᵐ t ∂volume.restrict (Ι x u), ‖f t‖ ≤ C) (hCx : ‖f x‖ ≤ C)
    (hA : volume ({y | ε ≤ dist (f y) (f x)} ∩ Ι x u) ≤ ENNReal.ofReal δ) :
    ‖∫ t in x..u, (f t - f x)‖ ≤ ε * |u - x| + 2 * C * δ := by
  set A := {y | ε ≤ dist (f y) (f x)}
  have hC0 : 0 ≤ C := (norm_nonneg _).trans hCx
  -- Off `A` the integrand is below `ε`; on `A`, below `2 C`.
  have hpt : ∀ᵐ t ∂volume.restrict (Ι x u), ‖f t - f x‖ₑ ≤
      ENNReal.ofReal ε + ENNReal.ofReal (2 * C) * A.indicator 1 t := by
    filter_upwards [hC] with t ht
    by_cases htA : t ∈ A
    · rw [indicator_of_mem htA, Pi.one_apply, mul_one, ← ofReal_norm]
      refine le_add_left (ENNReal.ofReal_le_ofReal ?_)
      linarith [norm_sub_le (f t) (f x)]
    · rw [indicator_of_notMem htA, mul_zero, add_zero, ← ofReal_norm]
      simp only [A, mem_ofPred_eq, not_le, dist_eq_norm] at htA
      exact ENNReal.ofReal_le_ofReal htA.le
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ofReal_norm]
  calc ‖∫ t in x..u, (f t - f x)‖ₑ ≤ ∫⁻ t in Ι x u, ‖f t - f x‖ₑ := by
        rw [← ofReal_norm, intervalIntegral.norm_integral_eq_norm_integral_uIoc, ofReal_norm]
        exact eNorm_integral_le_lintegral_eNorm _
    _ ≤ ∫⁻ t in Ι x u, ENNReal.ofReal ε + ENNReal.ofReal (2 * C) * A.indicator 1 t :=
        lintegral_mono_ae hpt
    _ ≤ ENNReal.ofReal ε * ENNReal.ofReal |u - x| + ENNReal.ofReal (2 * C) * ENNReal.ofReal δ := by
        rw [lintegral_add_left measurable_const, setLIntegral_const, Real.volume_uIoc,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        gcongr
        calc ∫⁻ t in Ι x u, A.indicator 1 t ≤ volume.restrict (Ι x u) A :=
              lintegral_indicator_one_le A
          _ = volume (A ∩ Ι x u) := Measure.restrict_apply' measurableSet_uIoc
          _ ≤ _ := hA
    _ = ENNReal.ofReal (ε * |u - x| + 2 * C * δ) := by
        rw [← ENNReal.ofReal_mul hε, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]

/-- **Bounded approximately continuous functions are derivatives.** If `f : ℝ → E` is integrable
on `a..x`, strongly measurable and essentially bounded near `x`, and approximately continuous at
`x`, then `f x` is the derivative at `x` of its indefinite integral `u ↦ ∫ t in a..u, f t`.

The boundedness cannot be dropped: tall narrow spikes accumulating at `x` on a set of density
zero keep `f` approximately continuous at `x` but can carry a definite proportion of the integral
over every interval `[x, x + h]`. -/
theorem hasDerivAt_integral_of_approximatelyContinuousAt {f : ℝ → E} {a x C : ℝ}
    (hf : IntervalIntegrable f volume a x) (hmeas : StronglyMeasurableAtFilter f (𝓝 x))
    (hC : ∀ᶠ y in 𝓝 x ⊓ ae volume, ‖f y‖ ≤ C) (hx : ApproximatelyContinuousAt volume f x) :
    HasDerivAt (fun u => ∫ t in a..u, f t) (f x) x := by
  -- `f` is integrable on every interval `x..u` with `u` close to `x`.
  have hint : ∀ᶠ u in 𝓝 x, IntervalIntegrable f volume x u := by
    have hloc := (((volume : Measure ℝ).finiteAt_nhds x).inf_of_left.integrableAtFilter
      (hmeas.filter_mono inf_le_left) ⟨C, by simpa using hC⟩).of_inf_ae
    exact ((tendsto_const_nhds.Ioc tendsto_id).eventually hloc.eventually).and
      ((tendsto_id.Ioc tendsto_const_nhds).eventually hloc.eventually)
  -- `‖f‖ ≤ C' := max C ‖f x‖` at `x` and almost everywhere on a ball around `x`.
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_inf_iff.1 hC
  obtain ⟨ρ, hρ, hρU⟩ := Metric.mem_nhds_iff.1 hU
  set C' := max C ‖f x‖
  have hC0 : 0 ≤ C' := (norm_nonneg _).trans (le_max_right _ _)
  rw [hasDerivAt_iff_isLittleO, isLittleO_iff]
  intro c hc
  -- Allow `f` the tolerance `c / 2`, and the set exceeding it a proportion `η` of small balls.
  set η := c / (4 * (2 * C' + 1)) with hη_def
  have hη : 0 < η := by positivity
  have hdens := (hasDensityAt_iff.1 (hx.hasDensityAt (half_pos hc))).eventually
    (gt_mem_nhds (ENNReal.ofReal_pos.2 hη))
  obtain ⟨ρ', hρ', hρ'A⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hdens)
  filter_upwards [hint, Metric.ball_mem_nhds x (lt_min hρ hρ')] with u hu hux
  rw [mem_ball, lt_min_iff] at hux
  rcases eq_or_ne u x with rfl | hne
  · simp
  have hr : 0 < |u - x| := abs_pos.2 (sub_ne_zero.2 hne)
  have hsub : Ι x u ⊆ closedBall x |u - x| := by
    refine uIoc_subset_uIcc.trans ((uIcc_subset_Icc ?_ ?_).trans Real.closedBall_eq_Icc.ge) <;>
      constructor <;> linarith [neg_abs_le (u - x), le_abs_self (u - x)]
  -- That set fills at most a proportion `η` of the closed ball of radius `|u - x|`.
  have hA : volume ({y | c / 2 ≤ dist (f y) (f x)} ∩ Ι x u) ≤
      ENNReal.ofReal (η * (2 * |u - x|)) := by
    have hlt := hρ'A (y := |u - x|) (by simpa [Real.dist_eq] using hux.2) hr
    rw [Real.volume_closedBall,
      ENNReal.div_lt_iff (Or.inl (ENNReal.ofReal_pos.2 (by positivity)).ne')
        (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul hη.le] at hlt
    exact (measure_mono (inter_subset_inter_right _ hsub)).trans hlt.le
  have heq : (∫ t in x..u, f t) - (u - x) • f x = ∫ t in x..u, (f t - f x) := by
    rw [intervalIntegral.integral_sub hu intervalIntegrable_const, intervalIntegral.integral_const]
  rw [intervalIntegral.integral_interval_sub_left (hf.trans hu) hf, heq, Real.norm_eq_abs]
  have hCu : ∀ᵐ t ∂volume.restrict (Ι x u), ‖f t‖ ≤ C' := by
    filter_upwards [ae_restrict_of_ae hV, ae_restrict_mem measurableSet_uIoc] with t ht htu
    exact (hUV.ge ⟨hρU ((mem_closedBall.1 (hsub htu)).trans_lt hux.1), ht⟩ : ‖f t‖ ≤ C).trans
      (le_max_left _ _)
  refine (norm_integral_sub_le (half_pos hc).le (by positivity) hCu (le_max_right _ _) hA).trans ?_
  -- It remains to check `c / 2 * |u - x| + 2 C η (2 |u - x|) ≤ c |u - x|`.
  have h1 : 0 < 2 * C' + 1 := by positivity
  have : 2 * C' * (η * (2 * |u - x|)) ≤ c / 2 * |u - x| := by
    rw [hη_def]
    field_simp
    nlinarith
  linarith

end Derivative

/-! ### Denjoy's theorem -/

section Denjoy

variable {α Y : Type*} [MetricSpace α] [MeasurableSpace α] [SecondCountableTopology α]
  [BorelSpace α] [HasBesicovitchCovering α] {μ : Measure α} [IsLocallyFiniteMeasure μ]
  [PseudoMetricSpace Y] {f : α → Y}

/-- **Denjoy's theorem, forward half.** An almost everywhere measurable function into a
second-countable metric space is approximately continuous almost everywhere. -/
theorem _root_.AEMeasurable.ae_approximatelyContinuousAt [SecondCountableTopology Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] (hf : AEMeasurable f μ) :
    ∀ᵐ x ∂μ, ApproximatelyContinuousAt μ f x := by
  have key (g : α → Y) (hg : Measurable g) : ∀ᵐ x ∂μ, ApproximatelyContinuousAt μ g x := by
    have hall : ∀ᵐ x ∂μ, ∀ U ∈ TopologicalSpace.countableBasis Y,
        x ∈ g ⁻¹' U → IsDensityPoint (g ⁻¹' U) x μ :=
      (ae_ball_iff (TopologicalSpace.countable_countableBasis Y)).2 fun U hU ↦
        ((TopologicalSpace.isOpen_of_mem_countableBasis hU).measurableSet.preimage
          hg).nullMeasurableSet.ae_isDensityPoint
    filter_upwards [hall] with x hx
    refine approximatelyContinuousAt_iff.2 fun ε hε ↦ ?_
    obtain ⟨U, hU, hxU, hUball⟩ :=
      (TopologicalSpace.isBasis_countableBasis Y).mem_nhds_iff.1 (ball_mem_nhds (g x) hε)
    have hsub : {y | ε ≤ dist (g y) (g x)} ⊆ (g ⁻¹' U)ᶜ := fun y hy hyU ↦
      not_lt.2 hy (mem_ball.1 (hUball hyU))
    exact HasDensityZeroAt.mono (isDensityPoint_iff.1 (hx U hU hxU)) hsub.eventuallySubset
  filter_upwards [key _ hf.measurable_mk, hf.ae_eq_mk] with x hx hfx
  exact hx.congr_ae hf.ae_eq_mk.symm hfx.symm

/-- **Denjoy's theorem, backward half.** A function into a second-countable metric space that is
approximately continuous almost everywhere is almost everywhere measurable. -/
theorem aemeasurable_of_ae_approximatelyContinuousAt [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y] (h : ∀ᵐ x ∂μ, ApproximatelyContinuousAt μ f x) :
    AEMeasurable f μ := by
  refine NullMeasurable.aemeasurable (μ := μ) ?_
  refine measurable_of_isOpen fun U hU ↦ ?_
  -- a measurable set for the completed σ-algebra is a null-measurable set
  have hU' : NullMeasurableSet (f ⁻¹' U) μ :=
    nullMeasurableSet_of_ae_isDensityPoint (h.mono fun x hx hxU ↦ by
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU _ hxU
      have hsub : (f ⁻¹' U)ᶜ ⊆ {y | ε ≤ dist (f y) (f x)} := fun y hy ↦
        not_lt.1 fun hlt ↦ hy (hball (mem_ball.2 hlt))
      exact isDensityPoint_iff.2 (HasDensityZeroAt.mono (hx.hasDensityAt hε) hsub.eventuallySubset))
  exact hU'

/-- **Denjoy's theorem** (Bruckner 1994, Chapter II, Theorem 5.2): a function into a
second-countable metric space is almost everywhere measurable iff it is approximately continuous
almost everywhere. -/
theorem aemeasurable_iff_ae_approximatelyContinuousAt [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y] :
    AEMeasurable f μ ↔ ∀ᵐ x ∂μ, ApproximatelyContinuousAt μ f x :=
  ⟨AEMeasurable.ae_approximatelyContinuousAt, aemeasurable_of_ae_approximatelyContinuousAt⟩

end Denjoy

end TauCeti
