/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.StochasticOrder.Integral
public import Mathlib.Order.UpperLower.Basic
import TauCeti.Topology.Order.OrderClosed
import Mathlib.MeasureTheory.Measure.Regular

/-!
# Stochastic order on preordered measurable spaces

`TauCeti.StochasticLE μ ν` compares the masses of all measurable upper sets. It is reflexive
and transitive on any preordered measurable space, and is preserved by measurable monotone maps.
An almost surely ordered coupling implies this comparison, without topological assumptions, and
so do almost surely ordered random variables on one space.

With a closed source order and an inner-regular left measure, `StochasticLE.map_of_forall_le`
compares pushforwards by two measurable maps that compare on ordered pairs; neither map needs
to be monotone.

For real probability laws, this order agrees with reversed pointwise comparison of their cdfs.
On general preordered measurable spaces, it is equivalent to comparison of the expectations of
all bounded measurable monotone real functions. In fact, it compares any measurable monotone
function integrable under both laws. These characterizations allow stochastic comparison to
be used for expectations as well as events.

## References

* M. Shaked and J. G. Shanthikumar, *Stochastic Orders*, Springer, 2007,
  (1.A.1) and (6.B.1)–(6.B.4).
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace TauCeti

/-- The usual stochastic order on a preordered measurable space: every measurable upper set
has at most as much mass under `μ` as under `ν`. -/
def StochasticLE {α : Type*} [MeasurableSpace α] [Preorder α] (μ ν : Measure α) : Prop :=
  ∀ s : Set α, MeasurableSet s → IsUpperSet s → μ s ≤ ν s

/-- Stochastic comparison holds exactly when every measurable upper set has ordered masses. -/
theorem stochasticLE_def {α : Type*} [MeasurableSpace α] [Preorder α] (μ ν : Measure α) :
    StochasticLE μ ν ↔ ∀ s : Set α, MeasurableSet s → IsUpperSet s → μ s ≤ ν s :=
  Iff.rfl

section Preorder

variable {α β : Type*} [MeasurableSpace α] [Preorder α]
  [MeasurableSpace β] [Preorder β] {μ ν ρ : Measure α}

/-- Stochastic comparison orders the masses of every measurable upper set. -/
theorem StochasticLE.measure_le (h : StochasticLE μ ν) {s : Set α}
    (hs : MeasurableSet s) (hu : IsUpperSet s) : μ s ≤ ν s :=
  h s hs hu

/-- Stochastic comparison is reflexive. -/
@[simp, refl]
theorem stochasticLE_refl (μ : Measure α) : StochasticLE μ μ :=
  fun _ _ _ ↦ le_rfl

/-- Stochastic comparison is transitive. -/
@[trans]
theorem StochasticLE.trans (hμν : StochasticLE μ ν) (hνρ : StochasticLE ν ρ) :
    StochasticLE μ ρ :=
  fun s hs hu ↦ (hμν s hs hu).trans (hνρ s hs hu)

/-- Measurable monotone maps preserve stochastic comparison. -/
theorem StochasticLE.map (h : StochasticLE μ ν) {f : α → β} (hf : Measurable f)
    (hmono : Monotone f) : StochasticLE (μ.map f) (ν.map f) := by
  intro s hs hu
  simpa only [Measure.map_apply hf hs] using h _ (hf hs) (hu.preimage hmono)

/-- Random variables on one space that are almost surely ordered have stochastically ordered
laws. -/
theorem stochasticLE_map_of_ae_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → α}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (h : ∀ᵐ ω ∂P, X ω ≤ Y ω) :
    StochasticLE (P.map X) (P.map Y) := by
  intro s hs hu
  rw [Measure.map_apply_of_aemeasurable hX hs, Measure.map_apply_of_aemeasurable hY hs]
  exact measure_mono_ae (h.mono fun _ hω hXs ↦ hu hω hXs)

/-- An almost surely ordered coupling implies stochastic comparison of its marginals. -/
theorem IsCoupling.stochasticLE_of_ae_fst_le_snd {π : Measure (α × α)} (hπ : IsCoupling π μ ν)
    (h : ∀ᵐ z ∂π, z.1 ≤ z.2) : StochasticLE μ ν := by
  rw [← hπ.measurePreserving_fst.map_eq, ← hπ.measurePreserving_snd.map_eq]
  exact stochasticLE_map_of_ae_le measurable_fst.aemeasurable measurable_snd.aemeasurable h

/-- Two measurable maps send stochastically ordered measures to stochastically ordered
measures if they compare on every ordered pair. The source order must be closed and the left
measure inner regular; the maps themselves need not be monotone. -/
theorem StochasticLE.map_of_forall_le [TopologicalSpace α] [OrderClosedTopology α]
    [OpensMeasurableSpace α] [μ.InnerRegular] (h : StochasticLE μ ν) {f g : α → β}
    (hf : Measurable f) (hg : Measurable g) (hfg : ∀ x y, x ≤ y → f x ≤ g y) :
    StochasticLE (μ.map f) (ν.map g) := by
  intro s hs hu
  rw [Measure.map_apply hf hs, Measure.map_apply hg hs,
    (hf hs).measure_eq_iSup_isCompact μ]
  refine iSup_le fun K ↦ iSup_le fun hKs ↦ iSup_le fun hK ↦ ?_
  refine (measure_mono (subset_upperClosure (s := K))).trans
    ((h.measure_le hK.isClosed_upperClosure.measurableSet (upperClosure K).upper).trans
      (measure_mono ?_))
  intro y hy
  obtain ⟨x, hx, hxy⟩ := mem_upperClosure.mp hy
  exact hu (hfg x y hxy) (hKs hx)

end Preorder

section Real

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- On the real line, stochastic comparison by upper sets is equivalent to reversed pointwise
comparison of cumulative distribution functions. -/
theorem stochasticLE_iff_cdf_le (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] : StochasticLE μ ν ↔ ∀ x, cdf ν x ≤ cdf μ x := by
  constructor
  · intro h x
    have htail := ENNReal.toReal_mono (measure_ne_top ν _)
      (h (Ioi x) measurableSet_Ioi (IsUpperSet.Ioi x))
    rw [← measureReal_def, ← measureReal_def, Measure.measureReal_Ioi_eq_one_sub_cdf,
      Measure.measureReal_Ioi_eq_one_sub_cdf] at htail
    exact (sub_le_sub_iff_left (1 : ℝ)).mp htail
  · intro h
    obtain ⟨π, hπ, hle⟩ := (Measure.exists_isCoupling_ae_fst_le_snd_iff_cdf_le μ ν).2 h
    exact hπ.stochasticLE_of_ae_fst_le_snd hle

/-- Stochastic comparison is antisymmetric for real probability laws. -/
theorem StochasticLE.antisymm (hμν : StochasticLE μ ν) (hνμ : StochasticLE ν μ) : μ = ν :=
  Measure.eq_of_cdf_le_cdf_le μ ν ((stochasticLE_iff_cdf_le μ ν).1 hμν)
    ((stochasticLE_iff_cdf_le ν μ).1 hνμ)

end Real

section Integral

variable {α : Type*} [MeasurableSpace α] [Preorder α] {μ ν : Measure α}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- Stochastic comparison orders the expectations of every measurable monotone real function
integrable under both laws. -/
theorem StochasticLE.integral_le (h : StochasticLE μ ν) {f : α → ℝ} (hmono : Monotone f)
    (hf : Measurable f) (hμ : Integrable f μ) (hν : Integrable f ν) :
    ∫ x, f x ∂μ ≤ ∫ x, f x ∂ν := by
  have hcdf := (stochasticLE_iff_cdf_le (μ.map f) (ν.map f)).1 (h.map hf hmono)
  have hμmap : Integrable (fun x : ℝ ↦ x) (μ.map f) :=
    (integrable_map_measure measurable_id.aestronglyMeasurable hf.aemeasurable).2 hμ
  have hνmap : Integrable (fun x : ℝ ↦ x) (ν.map f) :=
    (integrable_map_measure measurable_id.aestronglyMeasurable hf.aemeasurable).2 hν
  calc
    ∫ x, f x ∂μ = ∫ x, x ∂(μ.map f) :=
      (integral_map hf.aemeasurable aestronglyMeasurable_id).symm
    _ ≤ ∫ x, x ∂(ν.map f) :=
      Measure.cdf_le_iff_integral_le_of_monotone.1 hcdf (fun x ↦ x) monotone_id hμmap hνmap
    _ = ∫ x, f x ∂ν := integral_map hf.aemeasurable aestronglyMeasurable_id

/-- Stochastic comparison is equivalent to comparison of expectations of all bounded measurable
monotone real functions. -/
theorem stochasticLE_iff_integral_le (μ ν : Measure α) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    StochasticLE μ ν ↔
      ∀ f : α → ℝ, Monotone f → Measurable f → (∃ C, ∀ x, |f x| ≤ C) →
        ∫ x, f x ∂μ ≤ ∫ x, f x ∂ν := by
  constructor
  · rintro h f hmono hf ⟨C, hC⟩
    have hint (ρ : Measure α) [IsProbabilityMeasure ρ] : Integrable f ρ :=
      (integrable_const C).mono' hf.aestronglyMeasurable
        (ae_of_all _ fun x ↦ by simpa only [Real.norm_eq_abs] using hC x)
    exact h.integral_le hmono hf (hint μ) (hint ν)
  · intro h s hs hu
    classical
    have hmono : Monotone (s.indicator (fun _ ↦ (1 : ℝ))) := by
      intro a b hab
      by_cases ha : a ∈ s
      · simp [ha, hu hab ha]
      · simp [ha, indicator_nonneg]
    have hbound : ∃ C, ∀ x, |s.indicator (fun _ ↦ (1 : ℝ)) x| ≤ C := by
      refine ⟨1, fun x ↦ ?_⟩
      by_cases hx : x ∈ s <;> simp [hx]
    have hi := h _ hmono (measurable_const.indicator hs) hbound
    simp only [integral_indicator_const (1 : ℝ) hs, smul_eq_mul, mul_one] at hi
    exact (ENNReal.toReal_le_toReal (measure_ne_top μ _) (measure_ne_top ν _)).1 hi

end Integral

end TauCeti
