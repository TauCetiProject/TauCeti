/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.OrbitImage
public import TauCeti.MeasureTheory.Group.ModularCharacter
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# The modular character and orbit charts

Right translation of the domain of an injective orbit chart scales its image
measure by the modular character when the translated chart is also injective.
-/

public section

open Set MulAction
open scoped Topology ENNReal Pointwise

namespace MeasureTheory

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G]
  [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ContinuousSMul G X]
  [MulAction.IsPretransitive G X]
  (μ : Measure X) [SFinite μ] [SMulInvariantMeasure G X μ] {U : Set G}

/-- Right translation of the parameter set of a chart multiplies its
volume by the modular character, provided both charts are injective. -/
theorem measure_image_smul_preimage_mul_right_eq_modularCharacter_mul {x : X}
    (g : G) (hU : IsOpen U)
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
  have ht : m.inv V ≠ ∞ := (measure_mono interior_subset |>.trans_lt hK.measure_lt_top).ne
  have ho := isOpenMap_smul_of_sigmaCompact (G := G) x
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
        (· * u) ⁻¹' W := by
      ext a
      exact ⟨fun ⟨b, hb, h, hh⟩ ↦ hv hb hu h ▸ hh, fun h ↦ ⟨u, hu, rfl, h⟩⟩
    have hp : (· * u) ⁻¹' ((· * g) ⁻¹' U) = (· * (u * g)) ⁻¹' U := by
      ext a
      simp [mul_assoc]
    rw [he, he, hp,
      Measure.measure_preimage_mul_right_eq_modularCharacter_mul_of_regular m _ U,
      Measure.measure_preimage_mul_right_eq_modularCharacter_mul_of_regular m _ U]
    simp only [map_mul, ENNReal.coe_mul]
    ring
  have he (W : Set G) : {a : G | ∃ b ∈ V, b • x = y ∧ a * b ∈ W} = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro a ⟨b, hb, h, _⟩
    exact hy ⟨b, hb, h⟩
  rw [he, he, measure_empty, mul_zero]

end MeasureTheory
