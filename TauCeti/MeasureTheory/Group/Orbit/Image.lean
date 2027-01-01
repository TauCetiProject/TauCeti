/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.LIntegral

/-!
# Measures of images under injective orbit maps

For a measure-preserving action with an open orbit map, we compare
the volumes of two injective charts. We integrate the volume of the
orbit image of `U ∩ (g * ·) ⁻¹' W` over the translation parameter `g`.
Integration in the opposite order measures the set of translations for each point.
-/

public section

open MeasureTheory Set
open scoped Topology ENNReal Pointwise

namespace MeasureTheory

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]
  [TopologicalSpace X] [SecondCountableTopologyEither G X]
  [MeasurableSpace X] [OpensMeasurableSpace X]
  (m : Measure G)
  [SFinite m] [m.IsMulRightInvariant]
  (μ : Measure X) [SFinite μ]
  {U W : Set G}

variable [MulAction G X] [SMulInvariantMeasure G X μ]

section

variable [m.IsMulLeftInvariant]

omit [m.IsMulRightInvariant] in
/-- Let `m` be left invariant and `μ` invariant under the action. Let `U` and `W` be open.
Suppose the orbit map is open and injective on `W`. Integrate the measure of translations
that send some representative in `U` of a given point into `W`. The integral is the
inverse measure of `U` times the measure of the orbit image of `W`. -/
theorem lintegral_measure_exists_smul_eq_mul_mem (x : X)
    (ho : IsOpenMap (fun h : G ↦ h • x)) (hU : IsOpen U) (hW : IsOpen W)
    (hi : InjOn (fun g : G ↦ g • x) W) :
    (∫⁻ y, m {g | ∃ u ∈ U, u • x = y ∧ g * u ∈ W} ∂μ) =
      m.inv U * μ ((fun g : G ↦ g • x) '' W) := by
  rw [← lintegral_measure_image_inter_preimage_mul_left_eq_lintegral m μ _ ho hU hW,
    ← lintegral_measure_image_inter_preimage_mul_left m.inv μ _ ho hW hU hi]
  rw [Measure.inv_def, ← MeasurableEquiv.inv_apply, lintegral_map_equiv]
  apply lintegral_congr
  intro g
  rw [← measure_smul μ g ((fun h : G ↦ h • x) '' (U ∩ (g * ·) ⁻¹' W))]
  congr 1
  have he : (g * ·) '' (U ∩ (g * ·) ⁻¹' W) = W ∩ (g⁻¹ * ·) ⁻¹' U := by
    rw [image_inter_preimage, image_mul_left, inter_comm]
  rw [MeasurableEquiv.inv_apply, ← he, ← image_smul, image_image, image_image]
  simp only [mul_smul]

end

variable [m.IsInvInvariant]

/-- Two injective orbit charts at the same point satisfy a cross-multiplied
volume identity. Each chart volume is multiplied by the parameter measure
of the other chart. -/
theorem mul_measure_image_smul_eq_mul_measure_image (x : X)
    (ho : IsOpenMap (fun g : G ↦ g • x)) (hU : IsOpen U) (hW : IsOpen W)
    (hi : InjOn (fun g : G ↦ g • x) U) (hj : InjOn (fun g : G ↦ g • x) W) :
    m W * μ ((fun g : G ↦ g • x) '' U) = m U * μ ((fun g : G ↦ g • x) '' W) := by
  rw [← lintegral_measure_image_inter_preimage_mul_left m μ _ ho hU hW hi,
    lintegral_measure_image_inter_preimage_mul_left_eq_lintegral m μ _ ho hU hW]
  simpa only [Measure.inv_inv, Measure.inv_eq_self] using
    lintegral_measure_exists_smul_eq_mul_mem m.inv μ x ho hU hW hj

/-- Let `m` be invariant under right translations and inversion. Suppose that the orbit map
at `x` is open and that `y` lies in its orbit. If both orbit maps are injective on an open set
`U` of positive finite `m`-measure, the images of `U` have equal measure. -/
theorem measure_image_smul_eq_of_injOn {x y : X}
    (ho : IsOpenMap (fun g : G ↦ g • x)) (hyx : y ∈ MulAction.orbit G x) (hU : IsOpen U)
    (h0 : m U ≠ 0) (ht : m U ≠ ∞)
    (hx : InjOn (fun g : G ↦ g • x) U) (hy : InjOn (fun g : G ↦ g • y) U) :
    μ ((fun g : G ↦ g • x) '' U) = μ ((fun g : G ↦ g • y) '' U) := by
  obtain ⟨a, rfl⟩ := hyx
  have hj : InjOn (fun g : G ↦ g • x) ((· * a) '' U) := by
    apply Set.InjOn.image_of_comp
    simpa only [Function.comp_def, mul_smul] using hy
  have he := mul_measure_image_smul_eq_mul_measure_image m μ x ho hU
    (isOpenMap_mul_right a _ hU) hx hj
  rw [image_image, image_mul_right, measure_preimage_mul_right,
    ENNReal.mul_right_inj h0 ht] at he
  simpa only [mul_smul] using he

end MeasureTheory
