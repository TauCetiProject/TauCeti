/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.CDF
public import TauCeti.Probability.Quantile
import Mathlib.Analysis.Convex.Continuous
import TauCeti.Algebra.Order.Group.MinMax
import TauCeti.Analysis.Convex.Function.Basic
import TauCeti.MeasureTheory.Group.Convolution.Integrable
import TauCeti.MeasureTheory.Integral.LayerCake
import TauCeti.MeasureTheory.Integral.StopLoss
import TauCeti.Probability.Quantile.StopLoss
import TauCeti.Probability.StochasticOrder.Integral

/-!
# The increasing convex order

For laws `μ, ν` on `ℝ` with finite first moment, `μ` is below `ν` in the increasing convex order,
`TauCeti.IncreasingConvexOrderLE μ ν`, when `∫ φ dμ ≤ ∫ φ dν` for every nondecreasing convex
`φ : ℝ → ℝ` integrable under both. It compares laws by size and variability at once, and it is
implied by the usual stochastic order.

The main result is the stop-loss characterisation `TauCeti.increasingConvexOrderLE_iff_stopLoss`:
for probability measures, the order holds exactly when both laws have finite first moment and the
stop-loss transforms are ordered, `∫ (x - t)⁺ dμ ≤ ∫ (x - t)⁺ dν` for every `t`. The test
functions `x ↦ (x - t)⁺` are nondecreasing and convex, which gives one direction. The other comes
from `TauCeti.integral_id_le_of_integral_max_sub_zero_le`, which orders the means, and
`ConvexOn.integral_le_integral_of_integral_max_sub_zero_le`, which approximates a convex function
by maxima of its tangent lines (both in `TauCeti.MeasureTheory.Integral.StopLoss`).

The order can equally be read off the quantile functions:
`TauCeti.increasingConvexOrderLE_iff_quantile` characterises it by the upper quantile integrals,
`∫ u in Ioo p 1, μ.quantile u ≤ ∫ u in Ioo p 1, ν.quantile u` for every level `p ∈ [0, 1]`. The
upper quantile integral at `p` is the least value of `t ↦ (1 - p) t + ∫ (x - t)⁺ dμ`, attained at
`t = μ.quantile p`, and the stop-loss transform at `t` is the greatest value of
`p ↦ ∫ u in Ioo p 1, μ.quantile u - (1 - p) t`, attained at `p = cdf μ t` (both in
`TauCeti.Probability.Quantile.StopLoss`), so the two families of inequalities imply each other.

The stop-loss transforms also give the order properties. Since they determine the law
(`TauCeti.eq_of_integral_max_sub_zero_eq`), the order is antisymmetric. The stop-loss transform of
a convolution `μ ∗ ρ` is the `μ`-integral of `x ↦ ∫ (x + y - t)⁺ dρ(y)`, which is again
nondecreasing and convex, so convolving both sides with `ρ` preserves the order, and
`TauCeti.IncreasingConvexOrderLE.conv` follows by convolving one factor at a time.

## Main results

* `TauCeti.IncreasingConvexOrderLE`: the increasing convex order.
* `TauCeti.increasingConvexOrderLE_iff_stopLoss`: the stop-loss characterisation.
* `TauCeti.increasingConvexOrderLE_iff_quantile`: the upper quantile integral characterisation.
* `TauCeti.increasingConvexOrderLE_of_cdf_le`: the usual stochastic order implies the increasing
  convex order for laws with finite first moment.
* `TauCeti.IncreasingConvexOrderLE.conv`: the increasing convex order is closed under
  convolution.
* Reflexivity, transitivity and antisymmetry of the increasing convex order.

## References

* M. Shaked and J. G. Shanthikumar, *Stochastic Orders*, Springer, 2007, (4.A.1), p. 181, and
  Theorems 4.A.2 and 4.A.3, p. 183, and Theorem 4.A.8(d), p. 186.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace TauCeti

/-- The increasing convex order `μ ≤icx ν` between laws with finite first moment: every
nondecreasing convex `φ` integrable under both laws has `∫ φ dμ ≤ ∫ φ dν`. -/
def IncreasingConvexOrderLE (μ ν : Measure ℝ) : Prop :=
  Integrable id μ ∧ Integrable id ν ∧
    ∀ φ : ℝ → ℝ, Monotone φ → ConvexOn ℝ univ φ → Integrable φ μ → Integrable φ ν →
      ∫ x, φ x ∂μ ≤ ∫ x, φ x ∂ν

variable {μ ν ρ : Measure ℝ}

/-- Unfolds the increasing convex order. -/
theorem increasingConvexOrderLE_def : IncreasingConvexOrderLE μ ν ↔
    Integrable id μ ∧ Integrable id ν ∧
      ∀ φ : ℝ → ℝ, Monotone φ → ConvexOn ℝ univ φ → Integrable φ μ → Integrable φ ν →
        ∫ x, φ x ∂μ ≤ ∫ x, φ x ∂ν :=
  Iff.rfl

/-- The left law in the increasing convex order has finite first moment. -/
theorem IncreasingConvexOrderLE.integrable_left (h : IncreasingConvexOrderLE μ ν) :
    Integrable id μ :=
  h.1

/-- The right law in the increasing convex order has finite first moment. -/
theorem IncreasingConvexOrderLE.integrable_right (h : IncreasingConvexOrderLE μ ν) :
    Integrable id ν :=
  h.2.1

/-- The comparison of expectations of a nondecreasing convex function defining the increasing
convex order. -/
theorem IncreasingConvexOrderLE.integral_le (h : IncreasingConvexOrderLE μ ν) {φ : ℝ → ℝ}
    (hmono : Monotone φ) (hconv : ConvexOn ℝ univ φ) (hφμ : Integrable φ μ)
    (hφν : Integrable φ ν) : ∫ x, φ x ∂μ ≤ ∫ x, φ x ∂ν :=
  h.2.2 φ hmono hconv hφμ hφν

/-- The increasing convex order orders the means. -/
theorem IncreasingConvexOrderLE.integral_id_le (h : IncreasingConvexOrderLE μ ν) :
    ∫ x, x ∂μ ≤ ∫ x, x ∂ν :=
  h.integral_le monotone_id (convexOn_id convex_univ) h.integrable_left h.integrable_right

/-- The increasing convex order orders the stop-loss transforms `∫ (x - t)⁺`, when the larger
law is a finite measure. -/
theorem IncreasingConvexOrderLE.integral_max_sub_zero_le [IsFiniteMeasure ν]
    (h : IncreasingConvexOrderLE μ ν) (t : ℝ) :
    ∫ x, max (x - t) 0 ∂μ ≤ ∫ x, max (x - t) 0 ∂ν := by
  by_cases hμt : Integrable (fun x ↦ max (x - t) 0) μ
  · exact h.integral_le (monotone_max_sub_zero t) (convexOn_max_sub_zero t) hμt
      (h.integrable_right.max_sub_zero (measure_ne_top _ _))
  · rw [integral_undef hμt]
    exact integral_nonneg fun _ ↦ le_max_right _ _

/-- The increasing convex order is reflexive on laws with finite first moment. -/
theorem increasingConvexOrderLE_refl (hμ : Integrable id μ) : IncreasingConvexOrderLE μ μ :=
  ⟨hμ, hμ, fun _ _ _ _ _ ↦ le_rfl⟩

/-- **Stop-loss characterisation of the increasing convex order.** Probability measures on `ℝ` are
in the increasing convex order exactly when both have finite first moment and their stop-loss
transforms are ordered, `∫ (x - t)⁺ dμ ≤ ∫ (x - t)⁺ dν` for every `t`. -/
theorem increasingConvexOrderLE_iff_stopLoss [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IncreasingConvexOrderLE μ ν ↔ Integrable id μ ∧ Integrable id ν ∧
      ∀ t : ℝ, ∫ x, max (x - t) 0 ∂μ ≤ ∫ x, max (x - t) 0 ∂ν := by
  refine ⟨fun h ↦ ⟨h.integrable_left, h.integrable_right, h.integral_max_sub_zero_le⟩, ?_⟩
  rintro ⟨hμ, hν, hstop⟩
  have hmean := integral_id_le_of_integral_max_sub_zero_le hμ hν hstop
  exact ⟨hμ, hν, fun φ hmono hconv hφμ hφν ↦
    hconv.integral_le_integral_of_integral_max_sub_zero_le hμ hν hstop
      (fun _ ↦ mul_le_mul_of_nonneg_left hmean (hmono.monotoneOn _).derivWithin_nonneg) hφμ hφν⟩

/-- The increasing convex order is transitive on probability measures. -/
theorem IncreasingConvexOrderLE.trans [IsProbabilityMeasure μ] [IsFiniteMeasure ν]
    [IsProbabilityMeasure ρ] (h₁ : IncreasingConvexOrderLE μ ν)
    (h₂ : IncreasingConvexOrderLE ν ρ) : IncreasingConvexOrderLE μ ρ :=
  increasingConvexOrderLE_iff_stopLoss.2 ⟨h₁.integrable_left, h₂.integrable_right, fun t ↦
    (h₁.integral_max_sub_zero_le t).trans (h₂.integral_max_sub_zero_le t)⟩

/-- The increasing convex order is antisymmetric on probability measures: laws below each other
have the same stop-loss transforms, which determine the law. -/
theorem IncreasingConvexOrderLE.antisymm [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h₁ : IncreasingConvexOrderLE μ ν) (h₂ : IncreasingConvexOrderLE ν μ) : μ = ν :=
  eq_of_integral_max_sub_zero_eq h₁.integrable_left h₁.integrable_right fun t ↦
    (h₁.integral_max_sub_zero_le t).antisymm (h₂.integral_max_sub_zero_le t)

/-- The usual stochastic order implies the increasing convex order between probability measures
with finite first moment. -/
theorem increasingConvexOrderLE_of_cdf_le [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ x, cdf ν x ≤ cdf μ x) (hμ : Integrable id μ) (hν : Integrable id ν) :
    IncreasingConvexOrderLE μ ν :=
  ⟨hμ, hν, fun φ hmono _ hφμ hφν ↦
    Measure.cdf_le_iff_integral_le_of_monotone.1 h φ hmono hφμ hφν⟩

/-- The increasing convex order between probability measures orders the upper quantile integrals:
`∫ u in Ioo p 1, μ.quantile u ≤ ∫ u in Ioo p 1, ν.quantile u` at every level `p`. -/
theorem IncreasingConvexOrderLE.setIntegral_quantile_le [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (h : IncreasingConvexOrderLE μ ν) (p : ℝ) :
    ∫ u in Ioo p 1, μ.quantile u ≤ ∫ u in Ioo p 1, ν.quantile u := by
  rcases le_or_gt p 0 with hp0 | hp0
  · -- The quantile functions vanish at the levels `u ≤ 0`, so both sides are the means.
    have h0 (ρ : Measure ℝ) : ∫ u in Ioo p 1, ρ.quantile u = ∫ u in Ioo 0 1, ρ.quantile u :=
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo
        (Ioo_subset_Ioo_left hp0) fun u hu ↦
          ρ.quantile_of_nonpos (not_lt.1 fun h ↦ hu.2 ⟨h, hu.1.2⟩)
    simpa only [h0, Measure.setIntegral_quantile_eq_integral] using h.integral_id_le
  rcases le_or_gt 1 p with hp1 | hp1
  · simp [hp1]
  -- At an interior level, compare both sides at the threshold `ν.quantile p`, where the bound for
  -- `ν` is attained.
  calc ∫ u in Ioo p 1, μ.quantile u
      ≤ (1 - p) * ν.quantile p + ∫ x, max (x - ν.quantile p) 0 ∂μ :=
        Measure.setIntegral_quantile_le_mul_add_integral_max_sub_zero h.integrable_left hp0.le
          hp1.le _
    _ ≤ (1 - p) * ν.quantile p + ∫ x, max (x - ν.quantile p) 0 ∂ν :=
        (add_le_add_iff_left _).2 (h.integral_max_sub_zero_le _)
    _ = ∫ u in Ioo p 1, ν.quantile u :=
        (Measure.setIntegral_quantile_eq_mul_quantile_add_integral_max_sub_zero
          h.integrable_right ⟨hp0, hp1⟩).symm

/-- **Upper quantile integral characterisation of the increasing convex order.** Probability
measures on `ℝ` are in the increasing convex order exactly when both have finite first moment and
their upper quantile integrals are ordered, `∫ u in Ioo p 1, μ.quantile u ≤ ∫ u in Ioo p 1,
ν.quantile u` for every level `p ∈ [0, 1]`. -/
theorem increasingConvexOrderLE_iff_quantile [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IncreasingConvexOrderLE μ ν ↔ Integrable id μ ∧ Integrable id ν ∧
      ∀ p ∈ Icc (0 : ℝ) 1, ∫ u in Ioo p 1, μ.quantile u ≤ ∫ u in Ioo p 1, ν.quantile u := by
  refine ⟨fun h ↦ ⟨h.integrable_left, h.integrable_right, fun p _ ↦ h.setIntegral_quantile_le p⟩,
    ?_⟩
  rintro ⟨hμ, hν, hq⟩
  refine increasingConvexOrderLE_iff_stopLoss.2 ⟨hμ, hν, fun t ↦ ?_⟩
  -- Compare both stop-loss transforms through the upper quantile integrals at `cdf μ t`, where the
  -- bound for `μ` is attained.
  have hp : cdf μ t ∈ Icc (0 : ℝ) 1 := ⟨cdf_nonneg μ t, cdf_le_one μ t⟩
  rw [Measure.integral_max_sub_zero_eq_setIntegral_quantile_sub hμ t, sub_le_iff_le_add,
    add_comm]
  exact (hq _ hp).trans
    (Measure.setIntegral_quantile_le_mul_add_integral_max_sub_zero hν hp.1 hp.2 t)

/-! ### Convolution -/

/-- Convolving two probability measures in the increasing convex order with a common probability
measure `ρ` with finite first moment preserves the order of their stop-loss transforms. -/
private theorem IncreasingConvexOrderLE.integral_max_sub_zero_conv_le [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (h : IncreasingConvexOrderLE μ ν) [IsProbabilityMeasure ρ]
    (hρ : Integrable id ρ) (t : ℝ) :
    ∫ z, max (z - t) 0 ∂(μ ∗ ρ) ≤ ∫ z, max (z - t) 0 ∂(ν ∗ ρ) := by
  -- The stop-loss transform of `ξ ∗ ρ` is the `ξ`-integral of `g x = ∫ (x + y - t)⁺ dρ(y)`.
  have hint (x : ℝ) : Integrable (fun y ↦ max (x + y - t) 0) ρ := by
    convert hρ.max_sub_zero (t := t - x) (measure_ne_top _ _) using 3; ring
  have hstop (ξ : Measure ℝ) [IsProbabilityMeasure ξ] (hξ : Integrable id ξ) :
      ∫ z, max (z - t) 0 ∂(ξ ∗ ρ) = ∫ x, ∫ y, max (x + y - t) 0 ∂ρ ∂ξ :=
    integral_conv (((Measure.integrable_id_conv_iff ξ ρ (IsProbabilityMeasure.ne_zero ξ)
      (IsProbabilityMeasure.ne_zero ρ)).2 ⟨hξ, hρ⟩).max_sub_zero (measure_ne_top _ _))
  -- `g` is nondecreasing and convex, as an average of translates of `x ↦ (x - t)⁺`.
  have hmono : Monotone fun x ↦ ∫ y, max (x + y - t) 0 ∂ρ := fun a b hab ↦
    integral_mono (hint a) (hint b) fun y ↦ monotone_max_sub_zero t (by linarith : a + y ≤ b + y)
  have hconv : ConvexOn ℝ univ fun x ↦ ∫ y, max (x + y - t) 0 ∂ρ := by
    refine ⟨convex_univ, fun a _ b _ s r hs hr hsr ↦ ?_⟩
    simp only [smul_eq_mul]
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hint a).const_mul s) ((hint b).const_mul r)]
    refine integral_mono (hint _) (((hint a).const_mul s).add ((hint b).const_mul r)) fun y ↦ ?_
    have := (convexOn_max_sub_zero t).2 (mem_univ (a + y)) (mem_univ (b + y)) hs hr hsr
    simp only [smul_eq_mul] at this
    convert this using 3
    linear_combination y * hsr.symm
  -- `g` is at most `(x - t)⁺ + ∫ y⁺ dρ`, so it is integrable under every law with a first moment.
  have hg (ξ : Measure ℝ) [IsProbabilityMeasure ξ] (hξ : Integrable id ξ) :
      Integrable (fun x ↦ ∫ y, max (x + y - t) 0 ∂ρ) ξ := by
    have hpos : Integrable (fun y : ℝ ↦ max y 0) ρ := hρ.pos_part
    refine ((hξ.max_sub_zero (t := t) (measure_ne_top _ _)).add
      (integrable_const (∫ y, max y 0 ∂ρ))).mono'
      (continuousOn_univ.1 (hconv.continuousOn isOpen_univ)).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Pi.add_apply, Real.norm_of_nonneg (integral_nonneg fun y ↦ le_max_right (x + y - t) 0)]
    calc ∫ y, max (x + y - t) 0 ∂ρ ≤ ∫ y, (max (x - t) 0 + max y 0) ∂ρ :=
          integral_mono (hint x) ((integrable_const _).add hpos) fun y ↦
            max_le (by linarith [le_max_left (x - t) 0, le_max_left y 0])
              (add_nonneg (le_max_right _ _) (le_max_right _ _))
      _ = max (x - t) 0 + ∫ y, max y 0 ∂ρ := by
          rw [integral_add (integrable_const _) hpos, integral_const, probReal_univ, one_smul]
  rw [hstop μ h.integrable_left, hstop ν h.integrable_right]
  exact h.integral_le hmono hconv (hg μ h.integrable_left) (hg ν h.integrable_right)

/-- **Closure of the increasing convex order under convolution.** If `μ₁ ≤icx ν₁` and
`μ₂ ≤icx ν₂` for probability measures, then `μ₁ ∗ μ₂ ≤icx ν₁ ∗ ν₂`: sums of independent
variables are ordered when the summands are. -/
theorem IncreasingConvexOrderLE.conv {μ₁ ν₁ μ₂ ν₂ : Measure ℝ} [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure μ₂] [IsProbabilityMeasure ν₂]
    (h₁ : IncreasingConvexOrderLE μ₁ ν₁) (h₂ : IncreasingConvexOrderLE μ₂ ν₂) :
    IncreasingConvexOrderLE (μ₁ ∗ μ₂) (ν₁ ∗ ν₂) := by
  refine increasingConvexOrderLE_iff_stopLoss.2
    ⟨(Measure.integrable_id_conv_iff _ _ (IsProbabilityMeasure.ne_zero _)
        (IsProbabilityMeasure.ne_zero _)).2 ⟨h₁.integrable_left, h₂.integrable_left⟩,
      (Measure.integrable_id_conv_iff _ _ (IsProbabilityMeasure.ne_zero _)
        (IsProbabilityMeasure.ne_zero _)).2 ⟨h₁.integrable_right, h₂.integrable_right⟩,
      fun t ↦ ?_⟩
  calc ∫ z, max (z - t) 0 ∂(μ₁ ∗ μ₂)
      ≤ ∫ z, max (z - t) 0 ∂(ν₁ ∗ μ₂) := h₁.integral_max_sub_zero_conv_le h₂.integrable_left t
    _ = ∫ z, max (z - t) 0 ∂(μ₂ ∗ ν₁) := by rw [Measure.conv_comm]
    _ ≤ ∫ z, max (z - t) 0 ∂(ν₂ ∗ ν₁) := h₂.integral_max_sub_zero_conv_le h₁.integrable_right t
    _ = ∫ z, max (z - t) 0 ∂(ν₁ ∗ ν₂) := by rw [Measure.conv_comm]

end TauCeti
