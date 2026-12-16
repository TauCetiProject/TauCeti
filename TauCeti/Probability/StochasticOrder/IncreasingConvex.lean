/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Quantile
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Integral.IntegrableOn
import TauCeti.MeasureTheory.Integral.LayerCake.StopLoss

/-!
# The increasing convex order

For two measures `μ, ν` on `ℝ` under which `id` is integrable, `μ` is below `ν` in the
*increasing convex order* when `∫ φ dμ ≤ ∫ φ dν` for every nondecreasing convex `φ` integrable
under both. For probability measures this is equivalent to the comparison of the stop-loss
transforms `t ↦ ∫ (x - t)⁺`, and to the comparison of the upper quantile integrals
`p ↦ ∫_(p,1) Q`, where `Q` is the lower quantile function.

The stop-loss functions are nondecreasing and convex. Conversely, for a nondecreasing convex `φ`
and `a ∈ ℝ`, `φ (max x a) - φ a` is the integral from `0` to `(x - a)⁺` of the right derivative
`g` of `φ` shifted by `a`, so by the layer-cake formula its integral is
`∫_(0,∞) μ(x > a + t) g(t) dt`. Since `g` is nondecreasing, a second layer-cake formula in `g`
reduces this to integrals of `t ↦ μ(x > a + t)` over upper sets, that is over half-lines, where
they are stop-loss transforms (`TauCeti.lintegral_comp_max_sub_le_of_lintegral_max_sub_le`).
Letting `a → -∞` gives the comparison for `φ`. For the quantile form, `∫_(p,1) Q ≤ (1 - p) t +
∫ (x - t)⁺` for `p ∈ [0, 1]` and all `t`, with equality at `t = Q(p)` for `p ∈ (0, 1)`, and
`∫ (x - t)⁺ = ∫_(p,1) Q - (1 - p) t` for `p = F(t)`, where `F` is the distribution function
(`MeasureTheory.Measure.setIntegral_quantile_le_add_integral_max_sub` and the lemmas after it).

## Main definitions

* `TauCeti.IncreasingConvexOrderLE μ ν`: `μ` is below `ν` in the increasing convex order.

## Main results

* `TauCeti.increasingConvexOrderLE_iff_stopLoss`: the stop-loss characterization.
* `TauCeti.increasingConvexOrderLE_iff_quantile`: the upper quantile-integral characterization.
* `TauCeti.IncreasingConvexOrderLE.integral_max_sub_le`,
  `TauCeti.IncreasingConvexOrderLE.integral_id_le`: the order compares the stop-loss transforms and
  the first moments.
* `TauCeti.IncreasingConvexOrderLE.integrable_of_integrable_right`: a nondecreasing convex
  function integrable under the larger measure is integrable under the smaller one, if that is
  finite.
* `TauCeti.increasingConvexOrderLE_refl`, `TauCeti.IncreasingConvexOrderLE.trans`.

## References

* M. Shaked and J. G. Shanthikumar, *Stochastic Orders*, Springer, 2007, (4.A.1), p. 181, and
  Theorems 4.A.2 and 4.A.3, p. 183.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace TauCeti

/-- The increasing convex order `μ ≤icx ν` between measures on `ℝ` with finite first moment:
every nondecreasing convex `φ` integrable under both has `∫ φ dμ ≤ ∫ φ dν`. -/
def IncreasingConvexOrderLE (μ ν : Measure ℝ) : Prop :=
  Integrable id μ ∧ Integrable id ν ∧
    ∀ φ : ℝ → ℝ, Monotone φ → ConvexOn ℝ Set.univ φ → Integrable φ μ → Integrable φ ν →
      ∫ x, φ x ∂μ ≤ ∫ x, φ x ∂ν

section Basic

variable {μ ν : Measure ℝ}

/-- Unfolding `IncreasingConvexOrderLE`. -/
theorem increasingConvexOrderLE_def : IncreasingConvexOrderLE μ ν ↔
    Integrable id μ ∧ Integrable id ν ∧
      ∀ φ : ℝ → ℝ, Monotone φ → ConvexOn ℝ Set.univ φ → Integrable φ μ → Integrable φ ν →
        ∫ x, φ x ∂μ ≤ ∫ x, φ x ∂ν :=
  Iff.rfl

/-- The smaller measure in the increasing convex order has a finite first moment. -/
theorem IncreasingConvexOrderLE.integrable_left (h : IncreasingConvexOrderLE μ ν) :
    Integrable id μ :=
  h.1

/-- The larger measure in the increasing convex order has a finite first moment. -/
theorem IncreasingConvexOrderLE.integrable_right (h : IncreasingConvexOrderLE μ ν) :
    Integrable id ν :=
  h.2.1

/-- The increasing convex order compares the integrals of every nondecreasing convex function
integrable under both measures. -/
theorem IncreasingConvexOrderLE.integral_le (h : IncreasingConvexOrderLE μ ν) {φ : ℝ → ℝ}
    (hφ : Monotone φ) (hφc : ConvexOn ℝ univ φ) (hφμ : Integrable φ μ) (hφν : Integrable φ ν) :
    ∫ x, φ x ∂μ ≤ ∫ x, φ x ∂ν :=
  h.2.2 φ hφ hφc hφμ hφν

/-- The increasing convex order compares the first moments. -/
theorem IncreasingConvexOrderLE.integral_id_le (h : IncreasingConvexOrderLE μ ν) :
    ∫ x, x ∂μ ≤ ∫ x, x ∂ν :=
  h.integral_le monotone_id (convexOn_id convex_univ) h.integrable_left h.integrable_right

/-- The increasing convex order is reflexive on measures with finite first moment. -/
theorem increasingConvexOrderLE_refl (hμ : Integrable id μ) : IncreasingConvexOrderLE μ μ :=
  ⟨hμ, hμ, fun _ _ _ _ _ ↦ le_rfl⟩

/-- The increasing convex order compares the stop-loss transforms `∫ (x - t)⁺` at every `t` at
which `(x - t)⁺` is integrable under the larger measure. -/
theorem IncreasingConvexOrderLE.integral_max_sub_le_of_integrable
    (h : IncreasingConvexOrderLE μ ν) {t : ℝ} (hν : Integrable (fun x ↦ max (x - t) 0) ν) :
    ∫ x, max (x - t) 0 ∂μ ≤ ∫ x, max (x - t) 0 ∂ν := by
  by_cases hμ : Integrable (fun x ↦ max (x - t) 0) μ
  · exact h.integral_le (fun _ _ hxy ↦ max_le_max (sub_le_sub_right hxy t) le_rfl)
      (ConvexOn.sup (f := fun x ↦ x - t) ((convexOn_id convex_univ).sub
        (concaveOn_const t convex_univ)) (convexOn_const 0 convex_univ)) hμ hν
  · rw [integral_undef hμ]
    exact integral_nonneg fun _ ↦ le_max_right _ _

/-- The increasing convex order compares the stop-loss transforms `∫ (x - t)⁺` at every `t ≥ 0`
and at every `t` beyond which the larger measure has finite mass. -/
theorem IncreasingConvexOrderLE.integral_max_sub_le (h : IncreasingConvexOrderLE μ ν) {t : ℝ}
    (ht : 0 ≤ t ∨ ν (Ioi t) ≠ ∞) : ∫ x, max (x - t) 0 ∂μ ≤ ∫ x, max (x - t) 0 ∂ν :=
  h.integral_max_sub_le_of_integrable (h.integrable_right.max_sub_zero ht)

/-- The increasing convex order compares the stop-loss transforms `∫⁻ (x - t)⁺`, in `ℝ≥0∞`, at
every `t` at which `(x - t)⁺` is integrable under the smaller measure. -/
theorem IncreasingConvexOrderLE.lintegral_max_sub_le_of_integrable
    (h : IncreasingConvexOrderLE μ ν) {t : ℝ} (hμ : Integrable (fun x ↦ max (x - t) 0) μ) :
    ∫⁻ x, ENNReal.ofReal (max (x - t) 0) ∂μ ≤ ∫⁻ x, ENNReal.ofReal (max (x - t) 0) ∂ν := by
  have h0 (ρ : Measure ℝ) : 0 ≤ᵐ[ρ] fun x ↦ max (x - t) 0 := ae_of_all _ fun _ ↦ le_max_right _ _
  by_cases hν : Integrable (fun x ↦ max (x - t) 0) ν
  · rw [← ofReal_integral_eq_lintegral_ofReal hμ (h0 μ),
      ← ofReal_integral_eq_lintegral_ofReal hν (h0 ν)]
    exact ENNReal.ofReal_le_ofReal (h.integral_max_sub_le_of_integrable hν)
  · rw [← lintegral_ofReal_ne_top_iff_integrable (by fun_prop) (h0 ν), not_not] at hν
    exact hν ▸ le_top

/-- The lower-integral stop-loss comparison holds at every threshold `t ≥ 0` and at every threshold
above which the smaller measure has finite mass. -/
theorem IncreasingConvexOrderLE.lintegral_max_sub_le (h : IncreasingConvexOrderLE μ ν) {t : ℝ}
    (ht : 0 ≤ t ∨ μ (Ioi t) ≠ ∞) :
    ∫⁻ x, ENNReal.ofReal (max (x - t) 0) ∂μ ≤ ∫⁻ x, ENNReal.ofReal (max (x - t) 0) ∂ν :=
  h.lintegral_max_sub_le_of_integrable (h.integrable_left.max_sub_zero ht)

end Basic

section Finite

variable {μ ν ρ : Measure ℝ}

/-- If `μ` is finite and below `ν` in the increasing convex order, then every nondecreasing convex
`φ` integrable under `ν` is integrable under `μ`. -/
theorem IncreasingConvexOrderLE.integrable_of_integrable_right [IsFiniteMeasure μ]
    (h : IncreasingConvexOrderLE μ ν) {φ : ℝ → ℝ} (hφ : Monotone φ) (hφc : ConvexOn ℝ univ φ)
    (hφν : Integrable φ ν) : Integrable φ μ := by
  -- Below, `φ` is bounded by an affine function of `|x|`.
  have hlow (x : ℝ) : φ 0 - (φ 1 - φ 0) * |x| ≤ φ x := by
    have h01 : φ 0 ≤ φ 1 := hφ zero_le_one
    rcases lt_or_ge x 0 with hx | hx
    · have := hφc.slope_mono_adjacent (mem_univ x) (mem_univ 1) hx one_pos
      rw [sub_zero, div_one, zero_sub, div_le_iff₀ (neg_pos.2 hx)] at this
      rw [abs_of_neg hx]
      linarith
    · nlinarith [hφ hx, abs_nonneg x]
  have hlowi : Integrable (fun x ↦ φ 0 - (φ 1 - φ 0) * |x|) μ :=
    (integrable_const _).sub (h.integrable_left.abs.const_mul _)
  -- Above, it is bounded by `0` or by a truncation.
  by_cases ha : ∃ a, 0 ≤ φ a
  · obtain ⟨a, ha⟩ := ha
    have hm : Measurable fun x ↦ φ (max x a) - φ a :=
      (hφ.measurable.comp (measurable_id.max measurable_const)).sub_const _
    have h0 (x : ℝ) : 0 ≤ φ (max x a) - φ a := sub_nonneg.2 (hφ (le_max_right x a))
    have hν : Integrable (fun x ↦ φ (max x a) - φ a) ν := by
      refine hφν.norm.mono' hm.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_of_nonneg (h0 x)]
      rcases le_total x a with hx | hx
      · simp [max_eq_right hx]
      · rw [max_eq_left hx, Real.norm_eq_abs]
        linarith [le_abs_self (φ x)]
    have hμ : Integrable (fun x ↦ φ (max x a) - φ a) μ := by
      refine (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable (ae_of_all _ h0)).1
        (ne_top_of_le_ne_top hν.lintegral_lt_top.ne ?_)
      exact lintegral_comp_max_sub_le_of_lintegral_max_sub_le
        (fun _ _ ↦ h.lintegral_max_sub_le (Or.inr (measure_ne_top _ _))) hφ hφc
    exact integrable_of_le_of_le hφ.measurable.aestronglyMeasurable (ae_of_all _ hlow)
      (ae_of_all _ fun x ↦ by simpa using hφ (le_max_left x a)) hlowi
      (hμ.add (integrable_const (φ a)))
  · push Not at ha
    exact integrable_of_le_of_le hφ.measurable.aestronglyMeasurable (ae_of_all _ hlow)
      (ae_of_all _ fun x ↦ (ha x).le) hlowi (integrable_zero _ _ _)

/-- **Transitivity of the increasing convex order**, for a finite middle measure. -/
theorem IncreasingConvexOrderLE.trans [IsFiniteMeasure ν] (h₁ : IncreasingConvexOrderLE μ ν)
    (h₂ : IncreasingConvexOrderLE ν ρ) : IncreasingConvexOrderLE μ ρ :=
  ⟨h₁.integrable_left, h₂.integrable_right, fun _ hφ hφc hφμ hφρ ↦
    have hφν := h₂.integrable_of_integrable_right hφ hφc hφρ
    (h₁.integral_le hφ hφc hφμ hφν).trans (h₂.integral_le hφ hφc hφν hφρ)⟩

/-- Between finite measures with the same total mass and finite first moment, comparison of the
stop-loss transforms `t ↦ ∫ (x - t)⁺` implies the increasing convex order. -/
theorem increasingConvexOrderLE_of_integral_max_sub_le [IsFiniteMeasure ν]
    (hmass : μ univ = ν univ) (hμ : Integrable id μ) (hν : Integrable id ν)
    (h : ∀ t, ∫ x, max (x - t) 0 ∂μ ≤ ∫ x, max (x - t) 0 ∂ν) : IncreasingConvexOrderLE μ ν := by
  have : IsFiniteMeasure μ := ⟨hmass ▸ measure_lt_top ν univ⟩
  have hreal : μ.real univ = ν.real univ := by simp only [measureReal_def, hmass]
  refine ⟨hμ, hν, fun φ hφ hφc hφμ hφν ↦ ?_⟩
  have hlin (t : ℝ) : ∫⁻ x, ENNReal.ofReal (max (x - t) 0) ∂μ ≤
      ∫⁻ x, ENNReal.ofReal (max (x - t) 0) ∂ν := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hμ.max_sub_zero (Or.inr (measure_ne_top _ _)))
      (ae_of_all _ fun _ ↦ le_max_right _ _), ← ofReal_integral_eq_lintegral_ofReal
      (hν.max_sub_zero (Or.inr (measure_ne_top _ _))) (ae_of_all _ fun _ ↦ le_max_right _ _)]
    exact ENNReal.ofReal_le_ofReal (h t)
  refine le_of_tendsto_of_tendsto'
    (hφ.tendsto_integral_comp_max_atBot hφμ (Or.inr (measure_ne_top _ (Iio 0))))
    (hφ.tendsto_integral_comp_max_atBot hφν (Or.inr (measure_ne_top _ (Iio 0)))) fun a ↦ ?_
  have hiμ := hφμ.comp_max (a := a) measurableSet_Iio.nullMeasurableSet (integrable_const _)
  have hiν := hφν.comp_max (a := a) measurableSet_Iio.nullMeasurableSet (integrable_const _)
  have hfin := (hiν.sub (integrable_const (φ a))).lintegral_lt_top.ne
  have hle (x : ℝ) : φ a ≤ φ (max x a) := hφ (le_max_right x a)
  rw [hiμ.integral_eq_const_add_lintegral_sub (integrable_const _) (ae_of_all _ hle),
    hiν.integral_eq_const_add_lintegral_sub (integrable_const _) (ae_of_all _ hle), hreal]
  exact (add_le_add_iff_left _).2 (ENNReal.toReal_mono hfin
    (lintegral_comp_max_sub_le_of_lintegral_max_sub_le (fun t _ ↦ hlin t) hφ hφc))

end Finite

section Probability

variable {μ ν : Measure ℝ}

/-- **The stop-loss characterization of the increasing convex order.** For probability measures,
`μ ≤icx ν` exactly when both have a finite first moment and `∫ (x - t)⁺ dμ ≤ ∫ (x - t)⁺ dν` for
every `t`. -/
theorem increasingConvexOrderLE_iff_stopLoss [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IncreasingConvexOrderLE μ ν ↔ Integrable id μ ∧ Integrable id ν ∧
      ∀ t : ℝ, ∫ x, max (x - t) 0 ∂μ ≤ ∫ x, max (x - t) 0 ∂ν :=
  ⟨fun h ↦ ⟨h.integrable_left, h.integrable_right,
      fun _ ↦ h.integral_max_sub_le (Or.inr (measure_ne_top _ _))⟩,
    fun ⟨hμ, hν, h⟩ ↦ increasingConvexOrderLE_of_integral_max_sub_le (by simp) hμ hν h⟩

/-- **The upper quantile-integral characterization of the increasing convex order.** For
probability measures, `μ ≤icx ν` exactly when both have a finite first moment and
`∫_(p,1) Q_μ ≤ ∫_(p,1) Q_ν` for every `p ∈ [0, 1]`, where `Q` is the lower quantile function. -/
theorem increasingConvexOrderLE_iff_quantile [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IncreasingConvexOrderLE μ ν ↔ Integrable id μ ∧ Integrable id ν ∧
      ∀ p ∈ Icc (0 : ℝ) 1, ∫ u in Ioo p 1, μ.quantile u ≤ ∫ u in Ioo p 1, ν.quantile u := by
  rw [increasingConvexOrderLE_iff_stopLoss]
  -- The quantile function of a law with finite first moment is integrable on every `(p, 1)`.
  have hQ {ρ : Measure ℝ} [IsProbabilityMeasure ρ] (hρ : Integrable id ρ) {p : ℝ} (hp : 0 ≤ p) :
      IntegrableOn ρ.quantile (Ioo p 1) :=
    ((Measure.integrableOn_quantile_iff ρ).2 hρ).mono_set (Ioo_subset_Ioo_left hp)
  refine and_congr_right fun hμ ↦ and_congr_right fun hν ↦ ⟨fun h p hp ↦ ?_, fun h t ↦ ?_⟩
  · rcases hp.1.eq_or_lt with rfl | hp0
    · -- At `p = 0` both sides are the means.
      rw [Measure.setIntegral_quantile_eq_integral, Measure.setIntegral_quantile_eq_integral]
      exact (increasingConvexOrderLE_iff_stopLoss.2 ⟨hμ, hν, h⟩).integral_id_le
    rcases hp.2.eq_or_lt with rfl | hp1
    · simp
    -- For `p ∈ (0, 1)`, compare at `t = Q_ν(p)`, where the bound for `ν` is attained.
    calc ∫ u in Ioo p 1, μ.quantile u ≤ (1 - p) * ν.quantile p +
          ∫ x, max (x - ν.quantile p) 0 ∂μ :=
            Measure.setIntegral_quantile_le_add_integral_max_sub μ hp (hQ hμ hp.1) _
      _ ≤ (1 - p) * ν.quantile p + ∫ x, max (x - ν.quantile p) 0 ∂ν :=
          (add_le_add_iff_left _).2 (h _)
      _ = ∫ u in Ioo p 1, ν.quantile u := by
        rw [Measure.integral_max_sub_quantile_eq ν ⟨hp0, hp1⟩ (hQ hν hp.1)]
        ring
  · -- Compare at `p = F_μ(t)`, where the bound for `μ` is attained.
    have hp : cdf μ t ∈ Icc (0 : ℝ) 1 := ⟨cdf_nonneg μ t, cdf_le_one μ t⟩
    calc ∫ x, max (x - t) 0 ∂μ = (∫ u in Ioo (cdf μ t) 1, μ.quantile u) - (1 - cdf μ t) * t :=
          Measure.integral_max_sub_eq_setIntegral_quantile_cdf_sub μ (hQ hμ hp.1)
      _ ≤ (∫ u in Ioo (cdf μ t) 1, ν.quantile u) - (1 - cdf μ t) * t :=
          sub_le_sub_right (h _ hp) _
      _ ≤ ∫ x, max (x - t) 0 ∂ν := by
          linarith [Measure.setIntegral_quantile_le_add_integral_max_sub ν hp (hQ hν hp.1) t]

end Probability

end TauCeti
