/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.Orbit.Image
public import TauCeti.MeasureTheory.Group.ModularCharacter
import TauCeti.Data.Set.Function

/-!
# The modular character and orbit charts

Let a σ-compact locally compact group `G` act on a space `X` with an s-finite
invariant measure. Assume that open subsets of `X` are measurable and that
at least one of `G` and `X` has a countable base.
For an open orbit map that is injective on both `U` and `U g⁻¹`, replacing
the open parameter set `U` by `U g⁻¹` multiplies the measure of its orbit image
by `Measure.modularCharacter g`. Here `U g⁻¹` is the preimage of `U` under
right multiplication by `g`.
-/

public section

open Set MulAction
open scoped Topology ENNReal Pointwise

namespace MeasureTheory

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SigmaCompactSpace G] [LocallyCompactSpace G]
  [TopologicalSpace X] [SecondCountableTopologyEither G X]
  [MeasurableSpace X] [OpensMeasurableSpace X] [MulAction G X]
  (μ : Measure X) [SFinite μ] [SMulInvariantMeasure G X μ] {U : Set G}

/-- Let a σ-compact locally compact group `G` act on a space `X` with an s-finite
invariant measure. Assume that open subsets of `X` are measurable and that
at least one of `G` and `X` has a countable base.
Suppose the orbit map is open and injective on both `U` and `U g⁻¹`.
Replacing the open set `U` by its preimage `U g⁻¹` under right multiplication
by `g` multiplies the measure of its orbit image by `Measure.modularCharacter g`. -/
theorem measure_image_smul_preimage_mul_right_eq_modularCharacter_mul {x : X}
    (g : G) (ho : IsOpenMap (fun a : G ↦ a • x)) (hU : IsOpen U)
    (hi : InjOn (fun a : G ↦ a • x) U)
    (hj : InjOn (fun a : G ↦ a • x) ((· * g) ⁻¹' U)) :
    μ ((fun a : G ↦ a • x) '' ((· * g) ⁻¹' U)) =
      Measure.modularCharacter g * μ ((fun a : G ↦ a • x) '' U) := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨u₀, hu₀⟩
  · simp
  borelize G
  let m : Measure G := Measure.haar
  obtain ⟨K, hK, hu, hKU⟩ := exists_compact_subset hU hu₀
  let V := interior K
  have h0 : m.inv V ≠ 0 := (isOpen_interior.measure_pos m.inv ⟨u₀, hu⟩).ne'
  have ht : m.inv V ≠ ∞ := measure_ne_top_of_subset interior_subset hK.measure_ne_top
  have hv : InjOn (fun a : G ↦ a • x) V := hi.mono (interior_subset.trans hKU)
  apply (ENNReal.mul_right_inj h0 ht).mp
  rw [mul_left_comm, ← lintegral_measure_exists_smul_eq_mul_mem m μ x ho isOpen_interior
    (hU.preimage (continuous_mul_const g)) hj,
    ← lintegral_measure_exists_smul_eq_mul_mem m μ x ho isOpen_interior hU hi,
    ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  apply lintegral_congr
  intro y
  by_cases hy : y ∈ (fun a : G ↦ a • x) '' V
  · obtain ⟨u, hu, rfl⟩ := hy
    have he (W : Set G) : {a : G | ∃ b ∈ V, b • x = u • x ∧ a * b ∈ W} =
        (· * u) ⁻¹' W :=
      hv.setOf_exists_mem_eq_apply hu (fun b ↦ (· * b) ⁻¹' W)
    rw [he, he]
    simp only [Measure.measure_preimage_mul_right_eq_modularCharacter_mul_of_regular m]
    exact mul_left_comm _ _ _
  have he (W : Set G) : {a : G | ∃ b ∈ V, b • x = y ∧ a * b ∈ W} = ∅ :=
    Set.setOf_exists_mem_eq_empty_of_notMem_image hy (fun b ↦ (· * b) ⁻¹' W)
  rw [he, he, measure_empty, mul_zero]

end MeasureTheory
