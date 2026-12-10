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
form, `∫_(p,1) Q ≤ (1 - p) t + ∫ (x - t)⁺` for all `t`, with equality at `t = Q(p)`, and
`∫ (x - t)⁺ = ∫_(p,1) Q - (1 - p) t` for `p = F(t)`, where `F` is the distribution function.

## Main definitions

* `TauCeti.IncreasingConvexOrderLE μ ν`: `μ` is below `ν` in the increasing convex order.

## Main results

* `TauCeti.lintegral_comp_max_sub_le_of_lintegral_max_sub_le`: comparison of the stop-loss
  transforms, in `ℝ≥0∞`, implies comparison of `∫⁻ (φ (max x a) - φ a)` for every nondecreasing
  convex `φ`.
* `TauCeti.increasingConvexOrderLE_iff_stopLoss`: the stop-loss characterization.
* `TauCeti.increasingConvexOrderLE_iff_quantile`: the upper quantile-integral characterization.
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

/-- If the larger measure is finite, the increasing convex order compares the stop-loss
transforms `t ↦ ∫ (x - t)⁺`. -/
theorem IncreasingConvexOrderLE.integral_max_sub_le [IsFiniteMeasure ν]
    (h : IncreasingConvexOrderLE μ ν) (t : ℝ) :
    ∫ x, max (x - t) 0 ∂μ ≤ ∫ x, max (x - t) 0 ∂ν := by
  by_cases hi : Integrable (fun x ↦ max (x - t) 0) μ
  · exact h.integral_le (fun _ _ hxy ↦ max_le_max (sub_le_sub_right hxy t) le_rfl)
      (ConvexOn.sup (f := fun x ↦ x - t) ((convexOn_id convex_univ).sub
        (concaveOn_const t convex_univ)) (convexOn_const 0 convex_univ))
      hi (h.integrable_right.max_sub_zero (measure_ne_top _ _))
  · rw [integral_undef hi]
    exact integral_nonneg fun _ ↦ le_max_right _ _

end Basic

/-- **Layer-cake formula for the stop-loss transform**, in `ℝ≥0∞`:
`∫⁻ (x - t)⁺ dρ = ∫⁻ s in (0, ∞), ρ (Ioi (t + s))`, for every measure `ρ` on `ℝ`. -/
theorem lintegral_max_sub_zero_eq_lintegral_measure_Ioi (ρ : Measure ℝ) (t : ℝ) :
    ∫⁻ x, ENNReal.ofReal (max (x - t) 0) ∂ρ = ∫⁻ s in Ioi 0, ρ (Ioi (t + s)) := by
  rw [lintegral_eq_lintegral_meas_lt (f := fun x ↦ max (x - t) 0) ρ
    (ae_of_all _ fun _ ↦ le_max_right _ _)
    ((measurable_id.sub_const t).max measurable_const).aemeasurable]
  exact setLIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ by
    rw [setOf_lt_max_sub_zero hs.le]

/-- If the stop-loss transforms of `μ` are dominated by those of `ν`, then so are the tail
integrals `∫⁻_(0,∞) μ(x > a + t) g(t) dt` against a nondecreasing weight `g`: the layer-cake
formula in `g` reduces them to integrals over half-lines. -/
private theorem setLIntegral_measure_Ioi_mul_le {μ ν : Measure ℝ}
    (h : ∀ t, ∫⁻ x, ENNReal.ofReal (max (x - t) 0) ∂μ ≤ ∫⁻ x, ENNReal.ofReal (max (x - t) 0) ∂ν)
    {g : ℝ → ℝ} (hg : Monotone g) (a : ℝ) :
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
    have h₁ : Ioi (sInf V) ⊆ V := fun x hx ↦
      let ⟨_, hv, hvx⟩ := exists_lt_of_csInf_lt hne hx; hV hvx.le hv
    have hIci : volume.restrict (Ici (sInf V)) = volume.restrict (Ioi (sInf V)) :=
      (Measure.restrict_congr_set (Ioi_ae_eq_Ici' Real.volume_singleton)).symm
    calc ∫⁻ t in V, μ (Ioi (a + t)) ≤ ∫⁻ t in Ici (sInf V), μ (Ioi (a + t)) :=
          lintegral_mono_set fun x hx ↦ csInf_le hbdd hx
      _ ≤ ∫⁻ t in Ioi (sInf V), ν (Ioi (a + t)) := by rw [hIci, hshift, hshift]; exact h _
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
transforms `∫⁻ (x - t)⁺` of `μ` are dominated by those of `ν`, then for every nondecreasing
convex `φ` and every `a`, `∫⁻ (φ (max x a) - φ a) dμ ≤ ∫⁻ (φ (max x a) - φ a) dν`. No
finiteness or integrability is assumed. -/
theorem lintegral_comp_max_sub_le_of_lintegral_max_sub_le {μ ν : Measure ℝ}
    (h : ∀ t, ∫⁻ x, ENNReal.ofReal (max (x - t) 0) ∂μ ≤ ∫⁻ x, ENNReal.ofReal (max (x - t) 0) ∂ν)
    {φ : ℝ → ℝ} (hφ : Monotone φ) (hφc : ConvexOn ℝ univ φ) (a : ℝ) :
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
  exact setLIntegral_measure_Ioi_mul_le h hg a

section Probability

variable {μ ν ρ : Measure ℝ}

/-- For a nondecreasing `φ` integrable under a probability measure `ρ` and every `a`, the
truncation `x ↦ φ (max x a)` is integrable and `∫ φ (max x a) dρ = φ a + ∫⁻ (φ (max x a) - φ a)`. -/
private theorem integral_comp_max_eq [IsProbabilityMeasure ρ] {φ : ℝ → ℝ} (hφ : Monotone φ)
    (hφρ : Integrable φ ρ) (a : ℝ) :
    Integrable (fun x ↦ φ (max x a)) ρ ∧ ∫ x, φ (max x a) ∂ρ =
      φ a + (∫⁻ x, ENNReal.ofReal (φ (max x a) - φ a) ∂ρ).toReal := by
  have hm : AEStronglyMeasurable (fun x ↦ φ (max x a)) ρ :=
    (hφ.measurable.comp (measurable_id.max measurable_const)).aestronglyMeasurable
  have hi : Integrable (fun x ↦ φ (max x a)) ρ := by
    refine (hφρ.abs.add (integrable_const |φ a|)).mono' hm (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, Pi.add_apply]
    rcases le_total x a with hxa | hxa
    · rw [max_eq_right hxa]; linarith [abs_nonneg (φ x)]
    · rw [max_eq_left hxa]; linarith [abs_nonneg (φ a)]
  refine ⟨hi, ?_⟩
  rw [← integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun x ↦ sub_nonneg.2 (hφ (le_max_right x a))) (hm.sub aestronglyMeasurable_const),
    integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul, add_sub_cancel]

/-- For a nondecreasing `φ` integrable under a finite measure `ρ`,
`∫ φ (max x (-n)) dρ → ∫ φ dρ`, by dominated convergence with bound `|φ x| + |φ 0|`. -/
private theorem tendsto_integral_comp_max_neg [IsFiniteMeasure ρ] {φ : ℝ → ℝ}
    (hφ : Monotone φ) (hφρ : Integrable φ ρ) :
    Tendsto (fun n : ℕ ↦ ∫ x, φ (max x (-n)) ∂ρ) atTop (𝓝 (∫ x, φ x ∂ρ)) := by
  refine tendsto_integral_of_dominated_convergence (fun x ↦ |φ x| + |φ 0|)
    (fun n ↦ (hφ.measurable.comp (measurable_id.max measurable_const)).aestronglyMeasurable)
    (hφρ.abs.add (integrable_const _)) (fun n ↦ ae_of_all _ fun x ↦ ?_)
    (ae_of_all _ fun x ↦ tendsto_const_nhds.congr' ?_)
  · rw [Real.norm_eq_abs, abs_le]
    have hup : φ (max x (-n)) ≤ φ (max x 0) :=
      hφ (max_le_max le_rfl (neg_nonpos.2 (Nat.cast_nonneg n)))
    constructor
    · linarith [neg_abs_le (φ x), abs_nonneg (φ 0), hφ (le_max_left x (-n))]
    · rcases le_total x 0 with hx | hx
      · rw [max_eq_right hx] at hup; linarith [abs_nonneg (φ x), le_abs_self (φ 0)]
      · rw [max_eq_left hx] at hup; linarith [abs_nonneg (φ 0), le_abs_self (φ x)]
  · filter_upwards [eventually_ge_atTop ⌈-x⌉₊] with n hn
    rw [max_eq_left (neg_le.1 ((Nat.le_ceil _).trans (Nat.cast_le.2 hn)))]

/-- Between probability measures with finite first moment, comparison of the stop-loss transforms
`t ↦ ∫ (x - t)⁺` implies the increasing convex order. -/
theorem increasingConvexOrderLE_of_integral_max_sub_le [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : Integrable id μ) (hν : Integrable id ν)
    (h : ∀ t, ∫ x, max (x - t) 0 ∂μ ≤ ∫ x, max (x - t) 0 ∂ν) : IncreasingConvexOrderLE μ ν := by
  refine ⟨hμ, hν, fun φ hφ hφc hφμ hφν ↦ ?_⟩
  have hlin (t : ℝ) : ∫⁻ x, ENNReal.ofReal (max (x - t) 0) ∂μ ≤
      ∫⁻ x, ENNReal.ofReal (max (x - t) 0) ∂ν := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hμ.max_sub_zero (measure_ne_top _ _))
      (ae_of_all _ fun _ ↦ le_max_right _ _), ← ofReal_integral_eq_lintegral_ofReal
      (hν.max_sub_zero (measure_ne_top _ _)) (ae_of_all _ fun _ ↦ le_max_right _ _)]
    exact ENNReal.ofReal_le_ofReal (h t)
  refine le_of_tendsto_of_tendsto' (tendsto_integral_comp_max_neg hφ hφμ)
    (tendsto_integral_comp_max_neg hφ hφν) fun n ↦ ?_
  obtain ⟨-, hμeq⟩ := integral_comp_max_eq hφ hφμ (-n)
  obtain ⟨hνi, hνeq⟩ := integral_comp_max_eq hφ hφν (-n)
  have hfin : ∫⁻ x, ENNReal.ofReal (φ (max x (-n)) - φ (-n)) ∂ν ≠ ∞ :=
    (hνi.sub (integrable_const _)).lintegral_lt_top.ne
  rw [hμeq, hνeq]
  exact (add_le_add_iff_left _).2 (ENNReal.toReal_mono hfin
    (lintegral_comp_max_sub_le_of_lintegral_max_sub_le hlin hφ hφc _))

/-- **The stop-loss characterization of the increasing convex order.** For probability measures,
`μ ≤icx ν` exactly when both have a finite first moment and `∫ (x - t)⁺ dμ ≤ ∫ (x - t)⁺ dν` for
every `t`. -/
theorem increasingConvexOrderLE_iff_stopLoss [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IncreasingConvexOrderLE μ ν ↔ Integrable id μ ∧ Integrable id ν ∧
      ∀ t : ℝ, ∫ x, max (x - t) 0 ∂μ ≤ ∫ x, max (x - t) 0 ∂ν :=
  ⟨fun h ↦ ⟨h.integrable_left, h.integrable_right, h.integral_max_sub_le⟩,
    fun ⟨hμ, hν, h⟩ ↦ increasingConvexOrderLE_of_integral_max_sub_le hμ hν h⟩

/-- The increasing convex order is transitive on probability measures. -/
theorem IncreasingConvexOrderLE.trans [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ρ] (h₁ : IncreasingConvexOrderLE μ ν)
    (h₂ : IncreasingConvexOrderLE ν ρ) : IncreasingConvexOrderLE μ ρ :=
  increasingConvexOrderLE_of_integral_max_sub_le h₁.integrable_left h₂.integrable_right
    fun t ↦ (h₁.integral_max_sub_le t).trans (h₂.integral_max_sub_le t)

/-- The stop-loss transform of a probability measure as an integral of its quantile function:
`∫_(0,1) (Q(u) - t)⁺ du = ∫ (x - t)⁺`. -/
private theorem setIntegral_max_quantile_sub [IsProbabilityMeasure μ] (t : ℝ) :
    ∫ u in Ioo 0 1, max (μ.quantile u - t) 0 = ∫ x, max (x - t) 0 ∂μ := by
  rw [← integral_map (f := fun x ↦ max (x - t) 0) (Measure.measurable_quantile μ).aemeasurable
    ((measurable_id.sub_const t).max measurable_const).aestronglyMeasurable,
    Measure.map_quantile_volume_Ioo]

/-- For a probability measure with finite first moment, `∫_(p,1) Q ≤ (1 - p) t + ∫ (x - t)⁺`
for every `p ∈ [0, 1]` and every `t`. -/
private theorem setIntegral_quantile_le [IsProbabilityMeasure μ] (hμ : Integrable id μ) {p : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    ∫ u in Ioo p 1, μ.quantile u ≤ (1 - p) * t + ∫ x, max (x - t) 0 ∂μ := by
  have hQ : IntegrableOn μ.quantile (Ioo 0 1) := (Measure.integrableOn_quantile_iff μ).2 hμ
  have hsub : Ioo p 1 ⊆ Ioo 0 1 := Ioo_subset_Ioo_left hp.1
  have hM : IntegrableOn (fun u ↦ max (μ.quantile u - t) 0) (Ioo 0 1) :=
    (hQ.sub (integrableOn_const (by simp))).pos_part
  calc ∫ u in Ioo p 1, μ.quantile u ≤ ∫ u in Ioo p 1, (t + max (μ.quantile u - t) 0) :=
        setIntegral_mono_on (hQ.mono_set hsub)
          ((integrableOn_const (by simp)).add (hM.mono_set hsub)) measurableSet_Ioo
          fun u _ ↦ by linarith [le_max_left (μ.quantile u - t) 0]
    _ = (1 - p) * t + ∫ u in Ioo p 1, max (μ.quantile u - t) 0 := by
        rw [integral_add (integrableOn_const (by simp)) (hM.mono_set hsub), setIntegral_const,
          Real.volume_real_Ioo_of_le hp.2, smul_eq_mul]
    _ ≤ (1 - p) * t + ∫ x, max (x - t) 0 ∂μ := by
        rw [← setIntegral_max_quantile_sub]
        exact (add_le_add_iff_left _).2 (setIntegral_mono_set hM
          (ae_of_all _ fun _ ↦ le_max_right _ _) (Eventually.of_forall hsub))

/-- For a probability measure with finite first moment, if `Q ≤ t` on `(0, p]` and `Q ≥ t` on
`(p, 1)`, with `p ∈ [0, 1]`, then `∫ (x - t)⁺ = ∫_(p,1) Q - (1 - p) t`. -/
private theorem integral_max_sub_eq [IsProbabilityMeasure μ] (hμ : Integrable id μ) {p t : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hle : ∀ u ∈ Ioo (0 : ℝ) 1, u ≤ p → μ.quantile u ≤ t)
    (hge : ∀ u ∈ Ioo (0 : ℝ) 1, p < u → t ≤ μ.quantile u) :
    ∫ x, max (x - t) 0 ∂μ = (∫ u in Ioo p 1, μ.quantile u) - (1 - p) * t := by
  have hQ : IntegrableOn μ.quantile (Ioo p 1) :=
    ((Measure.integrableOn_quantile_iff μ).2 hμ).mono_set (Ioo_subset_Ioo_left hp0)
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
  rw [← setIntegral_max_quantile_sub, setIntegral_congr_fun measurableSet_Ioo hind,
    setIntegral_indicator measurableSet_Ioi, hset, integral_sub hQ (integrableOn_const (by simp)),
    setIntegral_const, Real.volume_real_Ioo_of_le hp1, smul_eq_mul]

/-- **The upper quantile-integral characterization of the increasing convex order.** For
probability measures, `μ ≤icx ν` exactly when both have a finite first moment and
`∫_(p,1) Q_μ ≤ ∫_(p,1) Q_ν` for every `p ∈ [0, 1]`, where `Q` is the lower quantile function. -/
theorem increasingConvexOrderLE_iff_quantile [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IncreasingConvexOrderLE μ ν ↔ Integrable id μ ∧ Integrable id ν ∧
      ∀ p ∈ Icc (0 : ℝ) 1, ∫ u in Ioo p 1, μ.quantile u ≤ ∫ u in Ioo p 1, ν.quantile u := by
  rw [increasingConvexOrderLE_iff_stopLoss]
  refine and_congr_right fun hμ ↦ and_congr_right fun hν ↦ ⟨fun h p hp ↦ ?_, fun h t ↦ ?_⟩
  · rcases hp.1.eq_or_lt with rfl | hp0
    · -- At `p = 0` both sides are the means.
      rw [Measure.setIntegral_quantile_eq_integral, Measure.setIntegral_quantile_eq_integral]
      exact (increasingConvexOrderLE_of_integral_max_sub_le hμ hν h).integral_le monotone_id
        (convexOn_id convex_univ) hμ hν
    rcases hp.2.eq_or_lt with rfl | hp1
    · simp
    -- For `p ∈ (0, 1)`, compare at `t = Q_ν(p)`, where the bound for `ν` is attained.
    have hmono := Measure.monotoneOn_quantile ν
    calc ∫ u in Ioo p 1, μ.quantile u ≤ (1 - p) * ν.quantile p +
          ∫ x, max (x - ν.quantile p) 0 ∂μ := setIntegral_quantile_le hμ hp _
      _ ≤ (1 - p) * ν.quantile p + ∫ x, max (x - ν.quantile p) 0 ∂ν :=
          (add_le_add_iff_left _).2 (h _)
      _ = ∫ u in Ioo p 1, ν.quantile u := by
        rw [integral_max_sub_eq hν hp.1 hp.2 (fun u hu hup ↦ hmono hu ⟨hp0, hp1⟩ hup)
          (fun u hu hpu ↦ hmono ⟨hp0, hp1⟩ hu hpu.le)]
        ring
  · -- Compare at `p = F_μ(t)`, where the bound for `μ` is attained.
    have hp : cdf μ t ∈ Icc (0 : ℝ) 1 := ⟨cdf_nonneg μ t, cdf_le_one μ t⟩
    calc ∫ x, max (x - t) 0 ∂μ = (∫ u in Ioo (cdf μ t) 1, μ.quantile u) - (1 - cdf μ t) * t :=
          integral_max_sub_eq hμ hp.1 hp.2
            (fun u hu hup ↦ (Measure.quantile_le_iff μ hu.1 hu.2).2 hup)
            (fun u hu hpu ↦ (not_le.1 fun hle ↦
              hpu.not_ge ((Measure.quantile_le_iff μ hu.1 hu.2).1 hle)).le)
      _ ≤ (∫ u in Ioo (cdf μ t) 1, ν.quantile u) - (1 - cdf μ t) * t :=
          sub_le_sub_right (h _ hp) _
      _ ≤ ∫ x, max (x - t) 0 ∂ν := by linarith [setIntegral_quantile_le hν hp t]

end Probability

end TauCeti
