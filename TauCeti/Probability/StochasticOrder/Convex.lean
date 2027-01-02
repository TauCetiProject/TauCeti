/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.StochasticOrder.IncreasingConvex
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Integral
import TauCeti.MeasureTheory.Group.Convolution.Integrable
import TauCeti.MeasureTheory.Integral.StopLoss
import TauCeti.MeasureTheory.Integral.TruncatedMoment

/-!
# The convex order

For laws `μ, ν` on `ℝ` with finite first moment, `μ` is below `ν` in the convex order,
`TauCeti.ConvexOrderLE μ ν`, when `∫ φ dμ ≤ ∫ φ dν` for every convex `φ : ℝ → ℝ` integrable under
both. It compares laws with the same mean by their spread, and the Dirac mass at the mean is the
least law with that mean.

The main result is the stop-loss characterisation `TauCeti.convexOrderLE_iff_stopLoss`: for
probability measures, the order holds exactly when both laws have finite first moment, the same
mean, and ordered stop-loss transforms, `∫ (x - t)⁺ dμ ≤ ∫ (x - t)⁺ dν` for every `t`. One
direction tests the order with `x`, `-x` and the convex functions `x ↦ (x - t)⁺`; the other is
`ConvexOn.integral_le_integral_of_integral_max_sub_zero_le`, which approximates a convex function
by maxima of its tangent lines. The same approximation with Fatou's lemma gives the strong form
`TauCeti.ConvexOrderLE.integrable_and_integral_le`: a convex function integrable under the larger
law is integrable under the smaller one, so the two-sided integrability in the definition is no
restriction.

The convex order is the increasing convex order between laws with the same mean
(`TauCeti.convexOrderLE_iff_increasingConvexOrderLE_and_integral_id_eq`). With equal means the
lower quantile integral `∫ u in Ioo 0 p, μ.quantile u` is the mean less the upper one
(`MeasureTheory.Measure.setIntegral_quantile_add_setIntegral_quantile_eq_integral`), so the upper
quantile form of the increasing convex order turns into the lower quantile form
`TauCeti.convexOrderLE_iff_quantile`. Since the means of a convolution add up
(`MeasureTheory.Measure.integral_id_conv`), the closure of the increasing convex order under
convolution gives that of the convex order, `TauCeti.ConvexOrderLE.conv`.

## Main results

* `TauCeti.ConvexOrderLE`: the convex order.
* `TauCeti.convexOrderLE_iff_stopLoss`: the stop-loss characterisation.
* `TauCeti.convexOrderLE_iff_integral_abs_sub_le`: the absolute-deviation form, with
  `∫ |x - t| dμ ≤ ∫ |x - t| dν` for every `t` in place of the stop-loss transforms.
* `TauCeti.convexOrderLE_iff_quantile`: the lower quantile integral form,
  `∫ u in Ioo 0 p, ν.quantile u ≤ ∫ u in Ioo 0 p, μ.quantile u` for every level `p ∈ [0, 1]`.
* `TauCeti.ConvexOrderLE.integrable_and_integral_le`: the strong form.
* `TauCeti.ConvexOrderLE.measureReal_univ_eq`: finite measures in the convex order have the same
  total mass.
* `TauCeti.ConvexOrderLE.increasingConvexOrderLE`: the convex order implies the increasing convex
  order, and `TauCeti.convexOrderLE_iff_increasingConvexOrderLE_and_integral_id_eq` characterises
  it as the increasing convex order with equal means.
* `TauCeti.convexOrderLE_refl`, `TauCeti.ConvexOrderLE.trans`, `TauCeti.ConvexOrderLE.antisymm`:
  the convex order is a partial order on probability measures with finite first moment.
* `TauCeti.ConvexOrderLE.conv`: the convex order is closed under convolution.
* `TauCeti.convexOrderLE_dirac_iff`: the Dirac mass at `m` is below exactly the laws with finite
  first moment and mean `m`.

## References

* M. Shaked and J. G. Shanthikumar, *Stochastic Orders*, Springer, 2007, (3.A.1), p. 109,
  Theorem 3.A.1, p. 110, Theorem 3.A.2, p. 111, Theorem 3.A.5, p. 112, and Theorem 3.A.12(d),
  p. 120.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace TauCeti

/-- The convex order `μ ≤cx ν` between laws with finite first moment: every convex `φ` integrable
under both laws has `∫ φ dμ ≤ ∫ φ dν`. -/
def ConvexOrderLE (μ ν : Measure ℝ) : Prop :=
  Integrable id μ ∧ Integrable id ν ∧
    ∀ φ : ℝ → ℝ, ConvexOn ℝ univ φ → Integrable φ μ → Integrable φ ν →
      ∫ x, φ x ∂μ ≤ ∫ x, φ x ∂ν

variable {μ ν ρ : Measure ℝ}

/-- Unfolds the convex order. -/
theorem convexOrderLE_def : ConvexOrderLE μ ν ↔
    Integrable id μ ∧ Integrable id ν ∧
      ∀ φ : ℝ → ℝ, ConvexOn ℝ univ φ → Integrable φ μ → Integrable φ ν →
        ∫ x, φ x ∂μ ≤ ∫ x, φ x ∂ν :=
  Iff.rfl

/-- The left law in the convex order has finite first moment. -/
theorem ConvexOrderLE.integrable_left (h : ConvexOrderLE μ ν) : Integrable id μ :=
  h.1

/-- The right law in the convex order has finite first moment. -/
theorem ConvexOrderLE.integrable_right (h : ConvexOrderLE μ ν) : Integrable id ν :=
  h.2.1

/-- The comparison of expectations of a convex function defining the convex order. -/
theorem ConvexOrderLE.integral_le (h : ConvexOrderLE μ ν) {φ : ℝ → ℝ}
    (hconv : ConvexOn ℝ univ φ) (hφμ : Integrable φ μ) (hφν : Integrable φ ν) :
    ∫ x, φ x ∂μ ≤ ∫ x, φ x ∂ν :=
  h.2.2 φ hconv hφμ hφν

/-- Laws in the convex order have the same mean. -/
theorem ConvexOrderLE.integral_id_eq (h : ConvexOrderLE μ ν) : ∫ x, x ∂μ = ∫ x, x ∂ν := by
  refine le_antisymm (h.integral_le (convexOn_id convex_univ) h.integrable_left
    h.integrable_right) ?_
  have := h.integral_le (φ := fun x ↦ -x) (concaveOn_id convex_univ).neg h.integrable_left.neg
    h.integrable_right.neg
  rw [integral_neg, integral_neg] at this
  linarith

/-- Finite measures in the convex order have the same total mass. -/
theorem ConvexOrderLE.measureReal_univ_eq [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ConvexOrderLE μ ν) : μ.real univ = ν.real univ := by
  refine le_antisymm ?_ ?_
  · simpa using h.integral_le (convexOn_const 1 convex_univ) (integrable_const _)
      (integrable_const _)
  · simpa using h.integral_le (convexOn_const (-1) convex_univ) (integrable_const _)
      (integrable_const _)

/-- The convex order implies the increasing convex order. -/
theorem ConvexOrderLE.increasingConvexOrderLE (h : ConvexOrderLE μ ν) :
    IncreasingConvexOrderLE μ ν :=
  increasingConvexOrderLE_def.2
    ⟨h.integrable_left, h.integrable_right, fun _ _ hconv ↦ h.integral_le hconv⟩

/-- The convex order orders the stop-loss transforms `∫ (x - t)⁺`, when the larger law is a
finite measure. -/
theorem ConvexOrderLE.integral_max_sub_zero_le [IsFiniteMeasure ν] (h : ConvexOrderLE μ ν)
    (t : ℝ) : ∫ x, max (x - t) 0 ∂μ ≤ ∫ x, max (x - t) 0 ∂ν :=
  h.increasingConvexOrderLE.integral_max_sub_zero_le t

/-- The convex order orders the integrals of the convex functions `(|x| - K)⁺`, `K ≥ 0`. -/
theorem ConvexOrderLE.lintegral_abs_sub_le (h : ConvexOrderLE μ ν) {K : ℝ} (hK : 0 ≤ K) :
    ∫⁻ x, ENNReal.ofReal (max (|x| - K) 0) ∂μ ≤ ∫⁻ y, ENNReal.ofReal (max (|y| - K) 0) ∂ν := by
  have hconv : ConvexOn ℝ univ fun x : ℝ ↦ max (|x| - K) 0 :=
    ((convexOn_norm (E := ℝ) convex_univ).add_const (-K)).sup (convexOn_const 0 convex_univ)
  have h0 {ρ : Measure ℝ} : 0 ≤ᵐ[ρ] fun x ↦ max (|x| - K) 0 := ae_of_all _ fun _ ↦ le_max_right _ _
  have hμ := Integrable.max_abs_sub (g := fun x ↦ x) h.integrable_left hK
  have hν := Integrable.max_abs_sub (g := fun x ↦ x) h.integrable_right hK
  rw [← ofReal_integral_eq_lintegral_ofReal hμ h0, ← ofReal_integral_eq_lintegral_ofReal hν h0]
  exact ENNReal.ofReal_le_ofReal (h.integral_le hconv hμ hν)

/-- The convex order is reflexive on laws with finite first moment. -/
theorem convexOrderLE_refl (hμ : Integrable id μ) : ConvexOrderLE μ μ :=
  ⟨hμ, hμ, fun _ _ _ _ ↦ le_rfl⟩

/-- **Stop-loss characterisation of the convex order.** Probability measures on `ℝ` are in the
convex order exactly when both have finite first moment, their means agree, and their stop-loss
transforms are ordered, `∫ (x - t)⁺ dμ ≤ ∫ (x - t)⁺ dν` for every `t`. -/
theorem convexOrderLE_iff_stopLoss [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ConvexOrderLE μ ν ↔ Integrable id μ ∧ Integrable id ν ∧ ∫ x, x ∂μ = ∫ x, x ∂ν ∧
      ∀ t : ℝ, ∫ x, max (x - t) 0 ∂μ ≤ ∫ x, max (x - t) 0 ∂ν := by
  refine ⟨fun h ↦ ⟨h.integrable_left, h.integrable_right, h.integral_id_eq,
    h.integral_max_sub_zero_le⟩, ?_⟩
  rintro ⟨hμ, hν, hmean, hstop⟩
  exact ⟨hμ, hν, fun φ hconv hφμ hφν ↦
    hconv.integral_le_integral_of_integral_max_sub_zero_le hμ hν hstop
      (fun _ ↦ (congrArg _ hmean).le) hφμ hφν⟩

/-- The convex order is the increasing convex order between laws with the same mean. -/
theorem convexOrderLE_iff_increasingConvexOrderLE_and_integral_id_eq [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    ConvexOrderLE μ ν ↔ IncreasingConvexOrderLE μ ν ∧ ∫ x, x ∂μ = ∫ x, x ∂ν := by
  rw [convexOrderLE_iff_stopLoss, increasingConvexOrderLE_iff_stopLoss]
  tauto

/-- **Lower quantile integral characterisation of the convex order.** Probability measures on `ℝ`
are in the convex order exactly when both have finite first moment, their means agree, and their
lower quantile integrals are ordered the other way,
`∫ u in Ioo 0 p, ν.quantile u ≤ ∫ u in Ioo 0 p, μ.quantile u` for every level `p ∈ [0, 1]`: the
larger law puts more weight on its lower tail. -/
theorem convexOrderLE_iff_quantile [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ConvexOrderLE μ ν ↔ Integrable id μ ∧ Integrable id ν ∧ ∫ x, x ∂μ = ∫ x, x ∂ν ∧
      ∀ p ∈ Icc (0 : ℝ) 1, ∫ u in Ioo 0 p, ν.quantile u ≤ ∫ u in Ioo 0 p, μ.quantile u := by
  rw [convexOrderLE_iff_increasingConvexOrderLE_and_integral_id_eq,
    increasingConvexOrderLE_iff_quantile]
  -- The lower quantile integral at `p` is the mean less the upper one.
  open Measure in
  constructor
  · rintro ⟨⟨hμ, hν, hq⟩, hmean⟩
    refine ⟨hμ, hν, hmean, fun p hp ↦ ?_⟩
    linarith [hq p hp, setIntegral_quantile_add_setIntegral_quantile_eq_integral hμ p,
      setIntegral_quantile_add_setIntegral_quantile_eq_integral hν p]
  · rintro ⟨hμ, hν, hmean, hq⟩
    refine ⟨⟨hμ, hν, fun p hp ↦ ?_⟩, hmean⟩
    linarith [hq p hp, setIntegral_quantile_add_setIntegral_quantile_eq_integral hμ p,
      setIntegral_quantile_add_setIntegral_quantile_eq_integral hν p]

/-- **The strong form of the convex order.** If `μ ≤cx ν`, a convex function integrable under `ν`
is integrable under `μ`, and `∫ φ dμ ≤ ∫ φ dν`. -/
theorem ConvexOrderLE.integrable_and_integral_le [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (h : ConvexOrderLE μ ν) {φ : ℝ → ℝ} (hφ : ConvexOn ℝ univ φ)
    (hφν : Integrable φ ν) : Integrable φ μ ∧ ∫ x, φ x ∂μ ≤ ∫ x, φ x ∂ν := by
  have hφμ := hφ.integrable_of_integral_max_sub_zero_le h.integrable_left h.integrable_right
    h.integral_max_sub_zero_le (fun _ ↦ (congrArg _ h.integral_id_eq).le) hφν
  exact ⟨hφμ, h.integral_le hφ hφμ hφν⟩

/-- The convex order is transitive on probability measures. -/
theorem ConvexOrderLE.trans [IsProbabilityMeasure μ] [IsFiniteMeasure ν]
    [IsProbabilityMeasure ρ] (h₁ : ConvexOrderLE μ ν) (h₂ : ConvexOrderLE ν ρ) :
    ConvexOrderLE μ ρ :=
  convexOrderLE_iff_stopLoss.2 ⟨h₁.integrable_left, h₂.integrable_right,
    h₁.integral_id_eq.trans h₂.integral_id_eq, fun t ↦
      (h₁.integral_max_sub_zero_le t).trans (h₂.integral_max_sub_zero_le t)⟩

/-- The convex order is antisymmetric on probability measures. -/
theorem ConvexOrderLE.antisymm [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h₁ : ConvexOrderLE μ ν) (h₂ : ConvexOrderLE ν μ) : μ = ν :=
  h₁.increasingConvexOrderLE.antisymm h₂.increasingConvexOrderLE

/-- **Closure of the convex order under convolution.** If `μ₁ ≤cx ν₁` and `μ₂ ≤cx ν₂` for
probability measures, then `μ₁ ∗ μ₂ ≤cx ν₁ ∗ ν₂`: sums of independent variables are ordered when
the summands are. -/
theorem ConvexOrderLE.conv {μ₁ ν₁ μ₂ ν₂ : Measure ℝ} [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure μ₂] [IsProbabilityMeasure ν₂]
    (h₁ : ConvexOrderLE μ₁ ν₁) (h₂ : ConvexOrderLE μ₂ ν₂) : ConvexOrderLE (μ₁ ∗ μ₂) (ν₁ ∗ ν₂) :=
  convexOrderLE_iff_increasingConvexOrderLE_and_integral_id_eq.2
    ⟨h₁.increasingConvexOrderLE.conv h₂.increasingConvexOrderLE, by
      rw [Measure.integral_id_conv h₁.integrable_left h₂.integrable_left,
        Measure.integral_id_conv h₁.integrable_right h₂.integrable_right, h₁.integral_id_eq,
        h₂.integral_id_eq]⟩

/-- **Absolute-deviation form of the convex order.** Probability measures on `ℝ` are in the
convex order exactly when both have finite first moment, their means agree, and
`∫ |x - t| dμ ≤ ∫ |x - t| dν` for every `t`. -/
theorem convexOrderLE_iff_integral_abs_sub_le [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ConvexOrderLE μ ν ↔ Integrable id μ ∧ Integrable id ν ∧ ∫ x, x ∂μ = ∫ x, x ∂ν ∧
      ∀ t : ℝ, ∫ x, |x - t| ∂μ ≤ ∫ x, |x - t| ∂ν := by
  rw [convexOrderLE_iff_stopLoss]
  refine and_congr_right fun hμ ↦ and_congr_right fun hν ↦ and_congr_right fun hmean ↦
    forall_congr' fun t ↦ ?_
  rw [integral_abs_sub_eq hμ, integral_abs_sub_eq hν, hmean]
  constructor <;> intro h <;> linarith

/-- **The Dirac mass at the mean is the least law with that mean.** The Dirac mass at `m` is below
a probability measure `μ` in the convex order exactly when `μ` has finite first moment and mean
`m`; the inequality is Jensen's. -/
theorem convexOrderLE_dirac_iff [IsProbabilityMeasure μ] {m : ℝ} :
    ConvexOrderLE (Measure.dirac m) μ ↔ Integrable id μ ∧ ∫ x, x ∂μ = m := by
  refine ⟨fun h ↦ ⟨h.integrable_right, by simpa using h.integral_id_eq.symm⟩, ?_⟩
  rintro ⟨hμ, rfl⟩
  refine ⟨integrable_dirac eNorm_lt_top, hμ, fun φ hφ _ hφμ ↦ ?_⟩
  rw [integral_dirac]
  exact hφ.map_integral_le (ConvexOn.continuousOn isOpen_univ hφ)
    isClosed_univ (ae_of_all _ fun _ ↦ mem_univ _) hμ hφμ

end TauCeti
