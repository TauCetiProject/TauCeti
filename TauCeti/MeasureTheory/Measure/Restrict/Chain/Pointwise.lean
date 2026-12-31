/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Topology.Connected.Basic
import TauCeti.MeasureTheory.Measure.Restrict.Chain

/-!
# Chaining pointwise integral bounds on a compact connected space

The average-to-infimum bounds of `TauCeti.MeasureTheory.Measure.Restrict.Chain` hold almost
everywhere. On a compact connected space, bounds `∫_V u ≤ C (u x + N)` for every `x ∈ V`, with one
neighbourhood `V` of each point and one constant for a whole family of nonnegative functions, give
`∫ u ≤ C (u x + N)` over the whole space, for every `x`
(`TauCeti.exists_integral_le_mul_add_of_locally`). In particular the integrals of the members of
the family with `N ≤ 1` that vanish somewhere are uniformly bounded.
-/

public section

open MeasureTheory Set Topology

namespace TauCeti

variable {X ι : Type*} [TopologicalSpace X] [CompactSpace X] [PreconnectedSpace X]
  [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [μ.IsOpenPosMeasure]
  [IsLocallyFiniteMeasure μ]

/-- The chained bound at almost every point, for the integrable members of the family. -/
private theorem exists_ae_integral_le_mul_add_of_locally {u : ι → X → ℝ} {N : ι → ℝ}
    (hu₀ : ∀ i x, 0 ≤ u i x) (hN : ∀ i, 0 ≤ N i)
    (hloc : ∀ z, ∃ V ∈ 𝓝 z, ∃ C : ℝ, 0 ≤ C ∧
      ∀ i, ∀ x ∈ V, ∫ y in V, u i y ∂μ ≤ C * (u i x + N i)) :
    ∃ C : ℝ, 0 < C ∧ ∀ i, Integrable (u i) μ →
      ∀ᵐ x ∂μ, ∫ y, u i y ∂μ ≤ C * (u i x + N i) := by
  obtain ⟨C₀, hC₀, h₀⟩ :=
    isPreconnected_univ.exists_ae_setAverage_rpow_rpow_inv_le_mul_add_of_locally (μ := μ)
      (v := fun i : {i // Integrable (u i) μ} ↦ u i) (N := fun i ↦ N i) one_pos isCompact_univ
      Subset.rfl (fun i ↦ hN i) fun z _ ↦ by
        obtain ⟨V, hV, C, hC, h⟩ := hloc z
        refine ⟨interior V, interior_mem_nhds.2 hV, measure_ne_top μ _,
          (μ.real (interior V))⁻¹ * C, by positivity, fun i ↦ ⟨.of_forall (hu₀ i),
            by simpa using i.property.integrableOn, ?_⟩⟩
        filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with x hx
        simp only [Real.rpow_one, inv_one, setAverage_eq, smul_eq_mul, mul_assoc]
        gcongr
        exact (setIntegral_mono_set i.property.integrableOn (.of_forall (hu₀ i))
          interior_subset.eventuallySubset).trans (h i x (interior_subset hx))
  refine ⟨μ.real univ * C₀ + 1, by positivity, fun i hi ↦ ?_⟩
  have h := (h₀ ⟨i, hi⟩).2
  simp only [Real.rpow_one, inv_one, Measure.restrict_univ, average_eq, smul_eq_mul] at h
  filter_upwards [h] with x hx
  have : Nonempty X := ⟨x⟩
  have hμ : 0 < μ.real univ :=
    ENNReal.toReal_pos (isOpen_univ.measure_pos μ univ_nonempty).ne' (measure_ne_top μ _)
  rw [inv_mul_le_iff₀ hμ, ← mul_assoc] at hx
  exact hx.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (add_nonneg (hu₀ i x) (hN i)))

/-- **Average-to-infimum bounds near every point of a compact connected space give a global one.**
Let `μ` be locally finite and positive on nonempty open sets. Let `u i ≥ 0` be a family of
functions and let `N i ≥ 0`. Suppose that every point has a neighbourhood `V` and a constant
`C ≥ 0` such that `∫_V u i ≤ C (u i x + N i)` for every `i` and every `x ∈ V`. Then there is a
constant `C > 0` with `∫ u i ≤ C (u i x + N i)` for every `i` and every `x`. No measurability is
assumed: the integral of a function which is not integrable is zero. -/
theorem exists_integral_le_mul_add_of_locally {u : ι → X → ℝ} {N : ι → ℝ}
    (hu₀ : ∀ i x, 0 ≤ u i x) (hN : ∀ i, 0 ≤ N i)
    (hloc : ∀ z, ∃ V ∈ 𝓝 z, ∃ C : ℝ, 0 ≤ C ∧
      ∀ i, ∀ x ∈ V, ∫ y in V, u i y ∂μ ≤ C * (u i x + N i)) :
    ∃ C : ℝ, 0 < C ∧ ∀ i x, ∫ y, u i y ∂μ ≤ C * (u i x + N i) := by
  obtain ⟨C₀, hC₀, h₀⟩ := exists_ae_integral_le_mul_add_of_locally hu₀ hN hloc
  choose V hV C hC h using hloc
  -- Finitely many of the neighbourhoods cover the space.
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover (fun z ↦ interior (V z))
    fun z _ ↦ interior_mem_nhds.2 (hV z)
  let D (z : X) : ℝ := C₀ * (C z / μ.real (interior (V z)) + 1)
  have hD (z : X) : 0 ≤ D z := by have := hC z; positivity
  refine ⟨1 + ∑ z ∈ t, D z, add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun z _ ↦ hD z),
    fun i x ↦ ?_⟩
  have hx₀ : 0 ≤ u i x + N i := add_nonneg (hu₀ i x) (hN i)
  by_cases hi : Integrable (u i) μ
  swap
  · rw [integral_undef hi]
    exact mul_nonneg (add_nonneg zero_le_one (Finset.sum_nonneg fun z _ ↦ hD z)) hx₀
  obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.1 (ht (mem_univ x))
  suffices ∫ y, u i y ∂μ ≤ D z * (u i x + N i) from this.trans (mul_le_mul_of_nonneg_right
    ((Finset.single_le_sum (fun z _ ↦ hD z) hz).trans (le_add_of_nonneg_left zero_le_one)) hx₀)
  -- Average the almost everywhere bound over the neighbourhood containing `x`.
  set W := interior (V z) with hW_def
  have hWpos : 0 < μ.real W := ENNReal.toReal_pos (isOpen_interior.measure_pos μ ⟨x, hxz⟩).ne'
    (measure_ne_top μ W)
  have hW : ∫ y in W, u i y ∂μ ≤ C z * (u i x + N i) :=
    (setIntegral_mono_set hi.integrableOn (.of_forall (hu₀ i))
      interior_subset.eventuallySubset).trans (h z i x (interior_subset hxz))
  have hmean := integral_mono_ae (μ := μ.restrict W) (integrable_const _)
    ((hi.integrableOn.add (integrable_const (N i))).const_mul C₀) (ae_restrict_of_ae (h₀ i hi))
  rw [setIntegral_const, smul_eq_mul, integral_const_mul,
    integral_add' hi.integrableOn (integrable_const _), setIntegral_const, smul_eq_mul] at hmean
  rw [← mul_le_mul_iff_right₀ hWpos]
  calc μ.real W * ∫ y, u i y ∂μ ≤ C₀ * (∫ y in W, u i y ∂μ + μ.real W * N i) := hmean
    _ ≤ C₀ * (C z * (u i x + N i) + μ.real W * (u i x + N i)) := by
        gcongr
        exact le_add_of_nonneg_left (hu₀ i x)
    _ = μ.real W * (D z * (u i x + N i)) := by
        simp only [D, ← hW_def]
        field_simp

end TauCeti
