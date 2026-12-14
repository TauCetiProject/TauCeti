/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.LIntegral
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.Algebra.MulAction

/-!
# Volumes of injective orbit charts

For a measure-preserving action with an open orbit map, we compare
the volumes of two injective charts. We integrate the overlap of
one chart with a translate of the other.
-/

public section

open MeasureTheory Set
open scoped Topology ENNReal Pointwise

namespace MeasureTheory

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]
  [TopologicalSpace X] [SecondCountableTopologyEither G X]
  [MeasurableSpace X] [BorelSpace X] [MulAction G X]
  (m : Measure G)
  [SFinite m] [m.IsMulRightInvariant] [m.IsInvInvariant]
  (μ : Measure X) [SFinite μ] [SMulInvariantMeasure G X μ]
  {U W : Set G}

omit [m.IsInvInvariant] [SMulInvariantMeasure G X μ] in
/-- Integrating chart overlaps against right Haar measure gives the product
of the two volumes. Only the chart on the domain must be injective. -/
theorem lintegral_chart_inter (x : X)
    (ho : IsOpenMap (fun g : G ↦ g • x)) (hU : IsOpen U) (hW : IsOpen W)
    (hi : InjOn (fun g : G ↦ g • x) U) :
    (∫⁻ g, μ ((fun h : G ↦ h • x) '' (U ∩ (g * ·) ⁻¹' W)) ∂m) =
      m W * μ ((fun h : G ↦ h • x) '' U) := by
  let S := {p : G × X | ∃ u ∈ U, u • x = p.2 ∧ p.1 * u ∈ W}
  have hS : IsOpen S := by
    have he : S = Prod.map id (fun h : G ↦ h • x) ''
        {p : G × G | p.2 ∈ U ∧ p.1 * p.2 ∈ W} := by
      ext ⟨g, y⟩
      constructor
      · rintro ⟨u, hu, rfl, hgu⟩
        exact ⟨(g, u), ⟨hu, hgu⟩, rfl⟩
      · rintro ⟨⟨g', u⟩, ⟨hu, hgu⟩, he⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (show (g', u • x) = (g, y) from he)
        exact ⟨u, hu, rfl, hgu⟩
    rw [he]
    exact IsOpenMap.id.prodMap ho _ ((hU.preimage continuous_snd).inter
      (hW.preimage (continuous_fst.mul continuous_snd)))
  have hsec (g : G) : Prod.mk g ⁻¹' S =
      (fun h : G ↦ h • x) '' (U ∩ (g * ·) ⁻¹' W) := by
    ext y
    exact ⟨fun ⟨u, hu, hux, hgu⟩ ↦ ⟨u, ⟨hu, hgu⟩, hux⟩,
      fun ⟨u, ⟨hu, hgu⟩, hux⟩ ↦ ⟨u, hu, hux, hgu⟩⟩
  simp_rw [← hsec]
  rw [← Measure.prod_apply hS.measurableSet, Measure.prod_apply_symm hS.measurableSet,
    ← setLIntegral_const, ← lintegral_indicator (ho U hU).measurableSet]
  apply lintegral_congr
  intro y
  by_cases hy : y ∈ (fun h : G ↦ h • x) '' U
  · rw [indicator_of_mem hy]
    obtain ⟨u, hu, rfl⟩ := hy
    have he : ((fun g : G ↦ (g, u • x)) ⁻¹' S) = (· * u) ⁻¹' W := by
      ext g
      constructor
      · rintro ⟨v, hv, h, hgv⟩
        exact hi hv hu h ▸ hgv
      · exact fun hg ↦ ⟨u, hu, rfl, hg⟩
    rw [he, measure_preimage_mul_right]
  rw [indicator_of_notMem hy]
  have he : (fun g : G ↦ (g, y)) ⁻¹' S = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro g ⟨u, hu, he, _⟩
    exact hy ⟨u, hu, he⟩
  rw [he, measure_empty]

/-- Two injective orbit charts based at the same point have the same ratio of
invariant volume to Haar volume. -/
theorem measure_chart_mul_eq (x : X)
    (ho : IsOpenMap (fun g : G ↦ g • x)) (hU : IsOpen U) (hW : IsOpen W)
    (hi : InjOn (fun g : G ↦ g • x) U) (hj : InjOn (fun g : G ↦ g • x) W) :
    m W * μ ((fun g : G ↦ g • x) '' U) = m U * μ ((fun g : G ↦ g • x) '' W) := by
  rw [← lintegral_chart_inter m μ x ho hU hW hi, ← lintegral_chart_inter m μ x ho hW hU hj,
    ← lintegral_inv_eq_self (μ := m)
      (fun g ↦ μ ((fun h : G ↦ h • x) '' (W ∩ (g * ·) ⁻¹' U)))]
  apply lintegral_congr
  intro g
  rw [← measure_smul μ g ((fun h : G ↦ h • x) '' (U ∩ (g * ·) ⁻¹' W))]
  congr 1
  ext y
  constructor
  · rintro ⟨_, ⟨u, ⟨hu, hgu⟩, rfl⟩, rfl⟩
    exact ⟨g * u, ⟨hgu, by simpa⟩, mul_smul ..⟩
  · rintro ⟨w, ⟨hw, hgw⟩, rfl⟩
    exact ⟨_, ⟨g⁻¹ * w, ⟨hgw, by simpa⟩, rfl⟩, by simp [mul_smul]⟩

/-- An open parameter set of positive finite Haar measure has the same volume
at two points of one orbit where the orbit charts are injective. -/
theorem measure_chart_eq_of_injOn {x y : X}
    (ho : IsOpenMap (fun g : G ↦ g • x)) (hyx : y ∈ MulAction.orbit G x) (hU : IsOpen U)
    (h0 : m U ≠ 0) (ht : m U ≠ ∞)
    (hx : InjOn (fun g : G ↦ g • x) U) (hy : InjOn (fun g : G ↦ g • y) U) :
    μ ((fun g : G ↦ g • x) '' U) = μ ((fun g : G ↦ g • y) '' U) := by
  obtain ⟨a, rfl⟩ := hyx
  have hj : InjOn (fun g : G ↦ g • x) ((· * a) '' U) := by
    rintro _ ⟨g, hg, rfl⟩ _ ⟨h, hh, rfl⟩ he
    exact congrArg (· * a) (hy hg hh (by simpa only [mul_smul] using he))
  have he := measure_chart_mul_eq m μ x ho hU (isOpenMap_mul_right a _ hU) hx hj
  rw [image_image, image_mul_right, measure_preimage_mul_right,
    ENNReal.mul_right_inj h0 ht] at he
  simpa only [mul_smul] using he

end MeasureTheory
