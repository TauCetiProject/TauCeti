/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Topology.Maps.Basic

/-!
# Positivity of integrals from positivity on a support

The integral of an integrable product `g * w` is positive when `w` is a nonnegative weight that is
not almost everywhere zero and `g` is positive almost everywhere on the support of `w`
(`TauCeti.integral_mul_pos_of_ae_pos`). In particular the integral of an integrable function that is
positive almost everywhere is positive, for a nonzero measure (`TauCeti.integral_pos_of_ae_pos`).

A continuous integrable function that is nonnegative almost everywhere has positive integral
if it is positive on the whole fiber over a point in the support of a closed pushforward.
Closedness extends positivity to all fibers over an open neighborhood of that point.

## References

* Riccardo Brasca, *ColdingMinicozziTheory*,
  [staged Grassmann-bundle barrier](https://github.com/riccardobrasca/ColdingMinicozziTheory/blob/25b939dc/ForTauCeti/Geometry/MeasureTheory/Varifold/BarrierBundle.lean).
  The integral test here generalizes the bundle-specific test in that formalization.
-/

public section

open MeasureTheory Set Topology

namespace TauCeti

/-- A continuous integrable function that is nonnegative almost everywhere has positive integral
if it is positive on every point of the fiber over a point in the support of a measurable closed
pushforward. -/
theorem integral_pos_of_mem_support_map {X Y : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [TopologicalSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] {μ : Measure X} {f : X → Y}
    (hf : Measurable f) (hfc : IsClosedMap f) {D : X → ℝ}
    (hD : Continuous D) (hi : Integrable D μ) (hn : 0 ≤ᵐ[μ] D)
    {a : Y} (ha : a ∈ (μ.map f).support) (hp : ∀ x, f x = a → 0 < D x) :
    0 < ∫ x, D x ∂μ := by
  let U := kernImage f {x | 0 < D x}
  have hU : IsOpen U := isClosedMap_iff_kernImage.mp hfc (isOpen_lt continuous_const hD)
  have haU : a ∈ U := fun _ hx ↦ hp _ hx
  have hmass : 0 < μ (f ⁻¹' U) := by
    have h := ((Measure.mem_support_iff_forall a).1 ha) U (hU.mem_nhds haU)
    rwa [Measure.map_apply hf hU.measurableSet] at h
  have hsub : f ⁻¹' U ⊆ Function.support D :=
    fun _ hx ↦ (subset_kernImage_iff.mp subset_rfl hx).ne'
  exact (integral_pos_iff_support_of_nonneg_ae hn hi).2
    (hmass.trans_le (measure_mono hsub))

/-- Let `w` be a weight that is nonnegative almost everywhere and not almost everywhere zero. If `g`
is positive almost everywhere on the support of `w` and `g * w` is integrable, then the integral of
`g * w` is positive. The weight `w` itself need not be integrable. -/
theorem integral_mul_pos_of_ae_pos {X : Type*} [MeasurableSpace X] {μ : Measure X} {g w : X → ℝ}
    (hw : 0 ≤ᵐ[μ] w) (hw0 : ¬ w =ᵐ[μ] 0) (hgw : Integrable (fun x ↦ g x * w x) μ)
    (hg : ∀ᵐ x ∂μ, w x ≠ 0 → 0 < g x) : 0 < ∫ x, g x * w x ∂μ := by
  have hnn : 0 ≤ᵐ[μ] fun x ↦ g x * w x := by
    filter_upwards [hw, hg] with x hwx hgx
    obtain h | h := eq_or_ne (w x) 0
    · simp [h]
    · exact mul_nonneg (hgx h).le hwx
  refine (integral_nonneg_of_ae hnn).lt_of_ne' fun h ↦ hw0 ?_
  -- If the integral vanishes, then `g * w = 0` almost everywhere, hence `w = 0` almost everywhere.
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hnn hgw).1 h, hg] with x hx hgx
  by_contra hwx
  exact mul_ne_zero (hgx hwx).ne' hwx hx

/-- For a nonzero measure, the integral of an integrable function that is positive almost everywhere
is positive. -/
theorem integral_pos_of_ae_pos {X : Type*} [MeasurableSpace X] {μ : Measure X} [NeZero μ]
    {f : X → ℝ} (hf : ∀ᵐ x ∂μ, 0 < f x) (hi : Integrable f μ) : 0 < ∫ x, f x ∂μ := by
  have h1 : ¬ (fun _ : X ↦ (1 : ℝ)) =ᵐ[μ] 0 := fun h ↦ by
    obtain ⟨_, hx⟩ := h.exists
    exact one_ne_zero hx
  simpa using integral_mul_pos_of_ae_pos (ae_of_all _ fun _ ↦ zero_le_one) h1
    (by simpa using hi) (hf.mono fun _ hx _ ↦ hx)

end TauCeti
