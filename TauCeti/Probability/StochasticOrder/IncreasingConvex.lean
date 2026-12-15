/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Quantile
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Integral.LayerCake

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
they are stop-loss transforms. Letting `a → -∞` gives the comparison for `φ`. For the quantile
form, `∫_(p,1) Q ≤ (1 - p) t + ∫ (x - t)⁺` for `p ∈ [0, 1]` and all `t`, with equality at
`t = Q(p)` for `p ∈ (0, 1)`, and
`∫ (x - t)⁺ = ∫_(p,1) Q - (1 - p) t` for `p = F(t)`, where `F` is the distribution function.

## Main definitions

* `TauCeti.IncreasingConvexOrderLE μ ν`: `μ` is below `ν` in the increasing convex order.

## Main results

* `TauCeti.lintegral_comp_max_sub_le_of_lintegral_max_sub_le`: comparison of the stop-loss
  transforms at every `t ≥ a`, in `ℝ≥0∞`, implies comparison of `∫⁻ (φ (max x a) - φ a)` for every
  nondecreasing convex `φ`.
* `TauCeti.increasingConvexOrderLE_iff_stopLoss`: the stop-loss characterization.
* `TauCeti.increasingConvexOrderLE_iff_quantile`: the upper quantile-integral characterization.
* `TauCeti.setIntegral_quantile_le_add_integral_max_sub`,
  `TauCeti.integral_max_sub_eq_setIntegral_quantile_sub`, `TauCeti.integral_max_sub_quantile_eq`,
  `TauCeti.integral_max_sub_eq_setIntegral_quantile_cdf_sub`: the upper quantile integral
  `∫_(p,1) Q ≤ (1 - p) t + ∫ (x - t)⁺` for `p ∈ [0, 1]` and `Q` integrable on `(p, 1)`, with
  equality at `t = Q(p)` for `p ∈ (0, 1)` and at `p = F(t)`.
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

/-- The increasing convex order compares the stop-loss transforms `∫ (x - t)⁺` at every `t`
beyond which the larger measure has finite mass. -/
theorem IncreasingConvexOrderLE.integral_max_sub_le (h : IncreasingConvexOrderLE μ ν) {t : ℝ}
    (ht : ν (Ioi t) ≠ ∞) : ∫ x, max (x - t) 0 ∂μ ≤ ∫ x, max (x - t) 0 ∂ν :=
  h.integral_max_sub_le_of_integrable (h.integrable_right.max_sub_zero ht)

/-- The increasing convex order compares the stop-loss transforms `∫⁻ (x - t)⁺`, in `ℝ≥0∞`, at
every `t` beyond which the smaller measure has finite mass. -/
theorem IncreasingConvexOrderLE.lintegral_max_sub_le (h : IncreasingConvexOrderLE μ ν) {t : ℝ}
    (ht : μ (Ioi t) ≠ ∞) :
    ∫⁻ x, ENNReal.ofReal (max (x - t) 0) ∂μ ≤ ∫⁻ x, ENNReal.ofReal (max (x - t) 0) ∂ν := by
  have hμ := h.integrable_left.max_sub_zero ht
  have h0 (ρ : Measure ℝ) : 0 ≤ᵐ[ρ] fun x ↦ max (x - t) 0 := ae_of_all _ fun _ ↦ le_max_right _ _
  by_cases hν : Integrable (fun x ↦ max (x - t) 0) ν
  · rw [← ofReal_integral_eq_lintegral_ofReal hμ (h0 μ),
      ← ofReal_integral_eq_lintegral_ofReal hν (h0 ν)]
    exact ENNReal.ofReal_le_ofReal (h.integral_max_sub_le_of_integrable hν)
  · rw [← lintegral_ofReal_ne_top_iff_integrable (by fun_prop) (h0 ν), not_not] at hν
    exact hν ▸ le_top

end Basic

/-- If the stop-loss transforms of `μ` are dominated by those of `ν` from `a` on, then so are the
tail integrals `∫⁻_(0,∞) μ(x > a + t) g(t) dt` against a nondecreasing weight `g`: the layer-cake
formula in `g` reduces them to integrals over half-lines. -/
private theorem setLIntegral_measure_Ioi_mul_le {μ ν : Measure ℝ} {a : ℝ}
    (h : ∀ t ≥ a,
      ∫⁻ x, ENNReal.ofReal (max (x - t) 0) ∂μ ≤ ∫⁻ x, ENNReal.ofReal (max (x - t) 0) ∂ν)
    {g : ℝ → ℝ} (hg : Monotone g) :
    ∫⁻ t in Ioi 0, μ (Ioi (a + t)) * ENNReal.ofReal (g t) ≤
      ∫⁻ t in Ioi 0, ν (Ioi (a + t)) * ENNReal.ofReal (g t) := by
  have hshift (ρ : Measure ℝ) (c : ℝ) : ∫⁻ t in Ioi c, ρ (Ioi (a + t)) =
      ∫⁻ x, ENNReal.ofReal (max (x - (a + c)) 0) ∂ρ := by
    rw [lintegral_max_sub_zero_eq_lintegral_measure_Ioi, ← lintegral_indicator measurableSet_Ioi,
      ← lintegral_indicator measurableSet_Ioi, ← lintegral_add_left_eq_self _ c]
    refine lintegral_congr fun s ↦ ?_
    simp only [indicator, mem_Ioi, lt_add_iff_pos_right, add_assoc]
  have hm (ρ : Measure ℝ) : Measurable fun t ↦ ρ (Ioi (a + t)) :=
    Antitone.measurable fun x y hxy ↦ measure_mono (Ioi_subset_Ioi (by linarith))
  have hgm : Measurable fun t ↦ max (g t) 0 := hg.measurable.max measurable_const
  -- Each superlevel set of `g` in `(0, ∞)` is an upper set, hence a half-line up to a point.
  have key (r : ℝ) : ∫⁻ t in {t | r < max (g t) 0} ∩ Ioi 0, μ (Ioi (a + t)) ≤
      ∫⁻ t in {t | r < max (g t) 0} ∩ Ioi 0, ν (Ioi (a + t)) := by
    set V := {t | r < max (g t) 0} ∩ Ioi 0
    have hV : IsUpperSet V := fun x y hxy hx ↦
      ⟨hx.1.trans_le (max_le_max (hg hxy) le_rfl), hx.2.trans_le hxy⟩
    rcases V.eq_empty_or_nonempty with hV0 | hne
    · simp [hV0]
    have hbdd : BddBelow V := ⟨0, fun x hx ↦ hx.2.le⟩
    have h0 : 0 ≤ sInf V := le_csInf hne fun x hx ↦ hx.2.le
    have h₁ : Ioi (sInf V) ⊆ V := fun x hx ↦
      let ⟨_, hv, hvx⟩ := exists_lt_of_csInf_lt hne hx; hV hvx.le hv
    have hIci : volume.restrict (Ici (sInf V)) = volume.restrict (Ioi (sInf V)) :=
      (Measure.restrict_congr_set (Ioi_ae_eq_Ici' Real.volume_singleton)).symm
    calc ∫⁻ t in V, μ (Ioi (a + t)) ≤ ∫⁻ t in Ici (sInf V), μ (Ioi (a + t)) :=
          lintegral_mono_set fun x hx ↦ csInf_le hbdd hx
      _ ≤ ∫⁻ t in Ioi (sInf V), ν (Ioi (a + t)) := by
          rw [hIci, hshift, hshift]
          exact h _ (le_add_of_nonneg_right h0)
      _ ≤ ∫⁻ t in V, ν (Ioi (a + t)) := lintegral_mono_set h₁
  have hlc (ρ : Measure ℝ) : ∫⁻ t in Ioi 0, ρ (Ioi (a + t)) * ENNReal.ofReal (g t) =
      ∫⁻ r in Ioi 0, ∫⁻ t in {t | r < max (g t) 0} ∩ Ioi 0, ρ (Ioi (a + t)) := by
    calc _ = ∫⁻ t, ENNReal.ofReal (max (g t) 0) ∂(volume.restrict (Ioi 0)).withDensity
          fun t ↦ ρ (Ioi (a + t)) := by
          have hgm' : Measurable fun t ↦ ENNReal.ofReal (max (g t) 0) :=
            ENNReal.measurable_ofReal.comp hgm
          rw [lintegral_withDensity_eq_lintegral_mul _ (hm ρ) hgm']
          simp only [Pi.mul_apply, ENNReal.ofReal_max, ENNReal.ofReal_zero, zero_le, max_eq_left]
      _ = _ := by
        rw [lintegral_eq_lintegral_meas_lt (f := fun t ↦ max (g t) 0) _
          (ae_of_all _ fun _ ↦ le_max_right _ _) hgm.aemeasurable]
        refine setLIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
        rw [withDensity_apply _ (measurableSet_lt measurable_const hgm),
          Measure.restrict_restrict (measurableSet_lt measurable_const hgm)]
  rw [hlc, hlc]
  exact lintegral_mono fun r ↦ key r

/-- **Stop-loss comparison for nondecreasing convex functions**, in `ℝ≥0∞`. If the stop-loss
transforms `∫⁻ (x - t)⁺` of `μ` are dominated by those of `ν` for every `t ≥ a`, then
`∫⁻ (φ (max x a) - φ a) dμ ≤ ∫⁻ (φ (max x a) - φ a) dν` for every nondecreasing convex `φ`. No
finiteness or integrability is assumed. -/
theorem lintegral_comp_max_sub_le_of_lintegral_max_sub_le {μ ν : Measure ℝ} {a : ℝ}
    (h : ∀ t ≥ a,
      ∫⁻ x, ENNReal.ofReal (max (x - t) 0) ∂μ ≤ ∫⁻ x, ENNReal.ofReal (max (x - t) 0) ∂ν)
    {φ : ℝ → ℝ} (hφ : Monotone φ) (hφc : ConvexOn ℝ univ φ) :
    ∫⁻ x, ENNReal.ofReal (φ (max x a) - φ a) ∂μ ≤
      ∫⁻ x, ENNReal.ofReal (φ (max x a) - φ a) ∂ν := by
  -- `g` is the right derivative of `φ`, shifted by `a`.
  set g : ℝ → ℝ := fun t ↦ derivWithin φ (Ioi (a + t)) (a + t)
  have hD : Monotone fun x ↦ derivWithin φ (Ioi x) x := by
    have := hφc.monotoneOn_rightDeriv
    rw [interior_univ] at this
    exact monotoneOn_univ.1 this
  have hg : Monotone g := fun s t hst ↦ hD ((add_le_add_iff_left a).2 hst)
  have hgi (t : ℝ) : IntervalIntegrable g volume 0 t := hg.intervalIntegrable
  have hcont : Continuous φ := by
    have := hφc.continuousOn_interior
    rw [interior_univ] at this
    exact continuousOn_univ.1 this
  -- `φ (max x a) - φ a = ∫ t in 0..(x - a)⁺, g t`.
  have hrep (x : ℝ) : φ (max x a) - φ a = ∫ t in 0..max (x - a) 0, g t := by
    rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le (f := fun t ↦ φ (a + t))
      (le_max_right _ _) (hcont.comp (continuous_const.add continuous_id)).continuousOn
      (fun t _ ↦ ?_) (hgi _), ← max_add_add_left, add_sub_cancel, add_zero]
    have := (hφc.hasDerivWithinAt_rightDeriv_of_mem_interior (by simp)).comp t
      ((hasDerivAt_id t).const_add a).hasDerivWithinAt (s := Ioi t) fun s hs ↦ by
        simp only [id, mem_Ioi] at hs ⊢
        linarith
    simp only [id, mul_one] at this
    -- `φ ∘ (a + ·)` is `fun t ↦ φ (a + t)` and the derivative is `g t`, by definition.
    exact this
  have hfm : Measurable fun x : ℝ ↦ max (x - a) 0 :=
    (measurable_id.sub_const a).max measurable_const
  have hlc (ρ : Measure ℝ) : ∫⁻ x, ENNReal.ofReal (φ (max x a) - φ a) ∂ρ =
      ∫⁻ t in Ioi 0, ρ (Ioi (a + t)) * ENNReal.ofReal (g t) := by
    simp_rw [hrep]
    rw [lintegral_comp_eq_lintegral_meas_lt_mul (f := fun x ↦ max (x - a) 0) (g := g) ρ
      (ae_of_all _ fun _ ↦ le_max_right _ _)
      hfm.aemeasurable (fun t _ ↦ hgi t)
      (ae_of_all _ fun _ ↦ (hφ.monotoneOn _).derivWithin_nonneg)]
    exact setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ by
      rw [setOf_lt_max_sub_zero ht.le]
  rw [hlc, hlc]
  exact setLIntegral_measure_Ioi_mul_le h hg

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
        (fun _ _ ↦ h.lintegral_max_sub_le (measure_ne_top _ _)) hφ hφc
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
    rw [← ofReal_integral_eq_lintegral_ofReal (hμ.max_sub_zero (measure_ne_top _ _))
      (ae_of_all _ fun _ ↦ le_max_right _ _), ← ofReal_integral_eq_lintegral_ofReal
      (hν.max_sub_zero (measure_ne_top _ _)) (ae_of_all _ fun _ ↦ le_max_right _ _)]
    exact ENNReal.ofReal_le_ofReal (h t)
  refine le_of_tendsto_of_tendsto'
    (hφ.tendsto_integral_comp_max_atBot hφμ (measure_ne_top _ (Iio 0)))
    (hφ.tendsto_integral_comp_max_atBot hφν (measure_ne_top _ (Iio 0))) fun a ↦ ?_
  have hfin : ∫⁻ x, ENNReal.ofReal (φ (max x a) - φ a) ∂ν ≠ ∞ :=
    ((hφν.comp_max measurableSet_Iio.nullMeasurableSet (measure_ne_top _ _)).sub
      (integrable_const _)).lintegral_lt_top.ne
  rw [hφ.integral_comp_max_eq hφμ, hφ.integral_comp_max_eq hφν, hreal]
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
      fun _ ↦ h.integral_max_sub_le (measure_ne_top _ _)⟩,
    fun ⟨hμ, hν, h⟩ ↦ increasingConvexOrderLE_of_integral_max_sub_le (by simp) hμ hν h⟩

/-- If the lower quantile function `Q` is integrable on `(p, 1)`, with `p < 1`, then every
`(Q - t)⁺` is integrable on `(0, 1)`, since `Q` is bounded above on `(0, p]`. -/
private theorem integrableOn_max_quantile_sub {p : ℝ} (hp1 : p < 1)
    (hQ : IntegrableOn μ.quantile (Ioo p 1)) (t : ℝ) :
    IntegrableOn (fun u ↦ max (μ.quantile u - t) 0) (Ioo 0 1) := by
  obtain ⟨q, hpq, hq1⟩ := exists_between hp1
  have hbig : IntegrableOn (fun u ↦ max (μ.quantile u - t) 0) (Ioo p 1) :=
    (hQ.sub (integrableOn_const (by simp))).pos_part
  have hsmall : IntegrableOn (fun u ↦ max (μ.quantile u - t) 0) (Ioc 0 p) := by
    refine Integrable.mono' (g := fun _ ↦ max (μ.quantile q - t) 0) (integrableOn_const (by simp))
      (((Measure.measurable_quantile μ).sub_const t).max measurable_const).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    have huq : u ≤ q := hu.2.trans hpq.le
    exact max_le_max (sub_le_sub_right (Measure.monotoneOn_quantile μ
      ⟨hu.1, hu.2.trans_lt hp1⟩ ⟨hu.1.trans_le huq, hq1⟩ huq) t) le_rfl
  refine (hsmall.union hbig).mono_set fun u hu ↦ ?_
  exact (le_or_gt u p).imp (fun h ↦ ⟨hu.1, h⟩) fun h ↦ ⟨h, hu.2⟩

/-- For a probability measure and `p ∈ [0, 1]` such that the lower quantile function `Q` is
integrable on `(p, 1)`, `∫_(p,1) Q ≤ (1 - p) t + ∫ (x - t)⁺` for every `t`. Equality holds at
`t = Q(p)` for `p ∈ (0, 1)` (`TauCeti.integral_max_sub_quantile_eq`). -/
theorem setIntegral_quantile_le_add_integral_max_sub [IsProbabilityMeasure μ]
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hQ : IntegrableOn μ.quantile (Ioo p 1)) (t : ℝ) :
    ∫ u in Ioo p 1, μ.quantile u ≤ (1 - p) * t + ∫ x, max (x - t) 0 ∂μ := by
  rcases hp.2.eq_or_lt with rfl | hp1
  · simpa using integral_nonneg fun x ↦ le_max_right (x - t) 0
  have hsub : Ioo p 1 ⊆ Ioo 0 1 := Ioo_subset_Ioo_left hp.1
  have hM := integrableOn_max_quantile_sub hp1 hQ t
  calc ∫ u in Ioo p 1, μ.quantile u ≤ ∫ u in Ioo p 1, (t + max (μ.quantile u - t) 0) :=
        setIntegral_mono_on hQ
          ((integrableOn_const (by simp)).add (hM.mono_set hsub)) measurableSet_Ioo
          fun u _ ↦ by linarith [le_max_left (μ.quantile u - t) 0]
    _ = (1 - p) * t + ∫ u in Ioo p 1, max (μ.quantile u - t) 0 := by
        rw [integral_add (integrableOn_const (by simp)) (hM.mono_set hsub), setIntegral_const,
          Real.volume_real_Ioo_of_le hp.2, smul_eq_mul]
    _ ≤ (1 - p) * t + ∫ x, max (x - t) 0 ∂μ := by
        rw [← Measure.setIntegral_comp_quantile μ (f := fun x ↦ max (x - t) 0)
          ((measurable_id.sub_const t).max measurable_const).aestronglyMeasurable]
        exact (add_le_add_iff_left _).2 (setIntegral_mono_set hM
          (ae_of_all _ fun _ ↦ le_max_right _ _) (Eventually.of_forall hsub))

/-- For a probability measure whose lower quantile function `Q` is integrable on `(p, 1)`, with
`p ∈ [0, 1]`, if `Q ≤ t` on `(0, p]` and `Q ≥ t` on `(p, 1)`, then
`∫ (x - t)⁺ = ∫_(p,1) Q - (1 - p) t`. -/
theorem integral_max_sub_eq_setIntegral_quantile_sub [IsProbabilityMeasure μ]
    {p t : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hQ : IntegrableOn μ.quantile (Ioo p 1))
    (hle : ∀ u ∈ Ioo (0 : ℝ) 1, u ≤ p → μ.quantile u ≤ t)
    (hge : ∀ u ∈ Ioo (0 : ℝ) 1, p < u → t ≤ μ.quantile u) :
    ∫ x, max (x - t) 0 ∂μ = (∫ u in Ioo p 1, μ.quantile u) - (1 - p) * t := by
  have hind : ∀ u ∈ Ioo (0 : ℝ) 1,
      max (μ.quantile u - t) 0 = (Ioi p).indicator (fun u ↦ μ.quantile u - t) u := by
    intro u hu
    by_cases hpu : p < u
    · rw [indicator_of_mem hpu, max_eq_left (sub_nonneg.2 (hge u hu hpu))]
    · rw [indicator_of_notMem hpu, max_eq_right (sub_nonpos.2 (hle u hu (not_lt.1 hpu)))]
  have hset : Ioo (0 : ℝ) 1 ∩ Ioi p = Ioo p 1 := by
    ext u
    simp only [mem_inter_iff, mem_Ioo, mem_Ioi]
    exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨hp0.trans_lt h.1, h.2⟩, h.1⟩⟩
  rw [← Measure.setIntegral_comp_quantile μ (f := fun x ↦ max (x - t) 0)
    ((measurable_id.sub_const t).max measurable_const).aestronglyMeasurable,
    setIntegral_congr_fun measurableSet_Ioo hind,
    setIntegral_indicator measurableSet_Ioi, hset, integral_sub hQ (integrableOn_const (by simp)),
    setIntegral_const, Real.volume_real_Ioo_of_le hp1, smul_eq_mul]

/-- For a probability measure and `p ∈ (0, 1)` such that the lower quantile function `Q` is
integrable on `(p, 1)`, the bound `TauCeti.setIntegral_quantile_le_add_integral_max_sub` is attained
at `t = Q(p)`: `∫ (x - Q(p))⁺ = ∫_(p,1) Q - (1 - p) Q(p)`. -/
theorem integral_max_sub_quantile_eq [IsProbabilityMeasure μ] {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1)
    (hQ : IntegrableOn μ.quantile (Ioo p 1)) :
    ∫ x, max (x - μ.quantile p) 0 ∂μ =
      (∫ u in Ioo p 1, μ.quantile u) - (1 - p) * μ.quantile p := by
  have hmono := Measure.monotoneOn_quantile μ
  exact integral_max_sub_eq_setIntegral_quantile_sub hp.1.le hp.2.le hQ
    (fun _ hu hup ↦ hmono hu hp hup) (fun _ hu hpu ↦ hmono hp hu hpu.le)

/-- For a probability measure with distribution function `F` and lower quantile function `Q`, and
every `t` such that `Q` is integrable on `(F(t), 1)`,
`∫ (x - t)⁺ = ∫_(F(t),1) Q - (1 - F(t)) t`. -/
theorem integral_max_sub_eq_setIntegral_quantile_cdf_sub [IsProbabilityMeasure μ]
    {t : ℝ} (hQ : IntegrableOn μ.quantile (Ioo (cdf μ t) 1)) :
    ∫ x, max (x - t) 0 ∂μ = (∫ u in Ioo (cdf μ t) 1, μ.quantile u) - (1 - cdf μ t) * t :=
  integral_max_sub_eq_setIntegral_quantile_sub (cdf_nonneg μ t) (cdf_le_one μ t) hQ
    (fun _ hu hup ↦ (Measure.quantile_le_iff μ hu.1 hu.2).2 hup)
    (fun _ hu hpu ↦ (not_le.1 fun hle ↦
      hpu.not_ge ((Measure.quantile_le_iff μ hu.1 hu.2).1 hle)).le)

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
      exact ((increasingConvexOrderLE_iff_stopLoss).2 ⟨hμ, hν, h⟩).integral_le monotone_id
        (convexOn_id convex_univ) hμ hν
    rcases hp.2.eq_or_lt with rfl | hp1
    · simp
    -- For `p ∈ (0, 1)`, compare at `t = Q_ν(p)`, where the bound for `ν` is attained.
    calc ∫ u in Ioo p 1, μ.quantile u ≤ (1 - p) * ν.quantile p +
          ∫ x, max (x - ν.quantile p) 0 ∂μ := 
            setIntegral_quantile_le_add_integral_max_sub hp (hQ hμ hp.1) _
      _ ≤ (1 - p) * ν.quantile p + ∫ x, max (x - ν.quantile p) 0 ∂ν :=
          (add_le_add_iff_left _).2 (h _)
      _ = ∫ u in Ioo p 1, ν.quantile u := by
        rw [integral_max_sub_quantile_eq ⟨hp0, hp1⟩ (hQ hν hp.1)]
        ring
  · -- Compare at `p = F_μ(t)`, where the bound for `μ` is attained.
    have hp : cdf μ t ∈ Icc (0 : ℝ) 1 := ⟨cdf_nonneg μ t, cdf_le_one μ t⟩
    calc ∫ x, max (x - t) 0 ∂μ = (∫ u in Ioo (cdf μ t) 1, μ.quantile u) - (1 - cdf μ t) * t :=
          integral_max_sub_eq_setIntegral_quantile_cdf_sub (hQ hμ hp.1)
      _ ≤ (∫ u in Ioo (cdf μ t) 1, ν.quantile u) - (1 - cdf μ t) * t :=
          sub_le_sub_right (h _ hp) _
      _ ≤ ∫ x, max (x - t) 0 ∂ν := by
          linarith [setIntegral_quantile_le_add_integral_max_sub hp (hQ hν hp.1) t]

end Probability

end TauCeti
