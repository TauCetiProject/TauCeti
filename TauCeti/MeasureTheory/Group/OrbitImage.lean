/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.LIntegral

/-!
# Measures of images under injective orbit maps

For a measure-preserving action with an open orbit map, we compare
the volumes of two injective charts. We integrate the volume of the
orbit image of `U ∩ (g * ·) ⁻¹' W` over the translation parameter `g`.
-/

public section

open MeasureTheory Set
open scoped Topology ENNReal Pointwise

/-- For an open map `f`, pairs `(g, f u)` with `u ∈ U` and `g * u ∈ W` form
an open set when `U` and `W` are open. -/
theorem IsOpenMap.isOpen_exists_mem_mul_mem {G X : Type*} [Mul G]
    [TopologicalSpace G] [ContinuousMul G] [TopologicalSpace X] {f : G → X}
    (ho : IsOpenMap f) {U W : Set G} (hU : IsOpen U) (hW : IsOpen W) :
    IsOpen {p : G × X | ∃ u ∈ U, f u = p.2 ∧ p.1 * u ∈ W} := by
  let S := {p : G × X | ∃ u ∈ U, f u = p.2 ∧ p.1 * u ∈ W}
  have he : S = Prod.map id f ''
      {p : G × G | p.2 ∈ U ∧ p.1 * p.2 ∈ W} := by
    ext ⟨g, y⟩
    constructor
    · rintro ⟨u, hu, rfl, hgu⟩
      exact ⟨(g, u), ⟨hu, hgu⟩, rfl⟩
    · rintro ⟨⟨g', u⟩, ⟨hu, hgu⟩, he⟩
      simp only [Prod.map_apply, id_eq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨u, hu, rfl, hgu⟩
  suffices IsOpen S from this
  rw [he]
  exact IsOpenMap.id.prodMap ho _ ((hU.preimage continuous_snd).inter
    (hW.preimage (continuous_fst.mul continuous_snd)))

namespace MeasureTheory

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]
  [TopologicalSpace X] [SecondCountableTopologyEither G X]
  [MeasurableSpace X] [OpensMeasurableSpace X]
  (m : Measure G)
  [SFinite m] [m.IsMulRightInvariant]
  (μ : Measure X) [SFinite μ]
  {U W : Set G}

/-- For an open map `f` injective on `U`, integrate the volume of
`f '' (U ∩ (g * ·) ⁻¹' W)` against a right invariant measure. The result is
the product of the volumes of `W` and `f '' U`. -/
theorem lintegral_measure_image_inter_preimage_mul_left (f : G → X)
    (ho : IsOpenMap f) (hU : IsOpen U) (hW : IsOpen W) (hi : InjOn f U) :
    (∫⁻ g, μ (f '' (U ∩ (g * ·) ⁻¹' W)) ∂m) = m W * μ (f '' U) := by
  let S := {p : G × X | ∃ u ∈ U, f u = p.2 ∧ p.1 * u ∈ W}
  have hS : IsOpen S := ho.isOpen_exists_mem_mul_mem hU hW
  have hsec (g : G) : Prod.mk g ⁻¹' S =
      f '' (U ∩ (g * ·) ⁻¹' W) := by
    ext y
    exact ⟨fun ⟨u, hu, hux, hgu⟩ ↦ ⟨u, ⟨hu, hgu⟩, hux⟩,
      fun ⟨u, ⟨hu, hgu⟩, hux⟩ ↦ ⟨u, hu, hux, hgu⟩⟩
  simp_rw [← hsec]
  rw [← Measure.prod_apply hS.measurableSet, Measure.prod_apply_symm hS.measurableSet,
    ← setLIntegral_const, ← lintegral_indicator (ho U hU).measurableSet]
  apply lintegral_congr
  intro y
  by_cases hy : y ∈ f '' U
  · rw [indicator_of_mem hy]
    obtain ⟨u, hu, rfl⟩ := hy
    have he : ((fun g : G ↦ (g, f u)) ⁻¹' S) = (· * u) ⁻¹' W := by
      ext g
      have h := Set.ext_iff.mp (hsec g) (f u)
      rw [hi.mem_image_iff inter_subset_left hu, mem_inter_iff, and_iff_right hu] at h
      simp only [mem_preimage] at h ⊢
      exact h
    rw [he, measure_preimage_mul_right]
  rw [indicator_of_notMem hy]
  have he : (fun g : G ↦ (g, y)) ⁻¹' S = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro g ⟨u, hu, he, _⟩
    exact hy ⟨u, hu, he⟩
  rw [he, measure_empty]

variable [MulAction G X] [m.IsInvInvariant] [SMulInvariantMeasure G X μ]

/-- Two injective orbit charts at the same point satisfy a cross-multiplied
volume identity. Each chart volume is multiplied by the parameter measure
of the other chart. -/
theorem mul_measure_image_smul_eq_mul_measure_image (x : X)
    (ho : IsOpenMap (fun g : G ↦ g • x)) (hU : IsOpen U) (hW : IsOpen W)
    (hi : InjOn (fun g : G ↦ g • x) U) (hj : InjOn (fun g : G ↦ g • x) W) :
    m W * μ ((fun g : G ↦ g • x) '' U) = m U * μ ((fun g : G ↦ g • x) '' W) := by
  rw [← lintegral_measure_image_inter_preimage_mul_left m μ _ ho hU hW hi,
    ← lintegral_measure_image_inter_preimage_mul_left m μ _ ho hW hU hj,
    ← lintegral_inv_eq_self (μ := m)
      (fun g ↦ μ ((fun h : G ↦ h • x) '' (W ∩ (g * ·) ⁻¹' U)))]
  apply lintegral_congr
  intro g
  rw [← measure_smul μ g ((fun h : G ↦ h • x) '' (U ∩ (g * ·) ⁻¹' W))]
  congr 1
  have he : (g * ·) '' (U ∩ (g * ·) ⁻¹' W) = W ∩ (g⁻¹ * ·) ⁻¹' U := by
    rw [image_inter_preimage, image_mul_left, inter_comm]
  rw [← he, ← image_smul, image_image, image_image]
  simp only [mul_smul]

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
