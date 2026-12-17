/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.Chart.Comparison
public import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Data.ENNReal.Pow

/-!
# Haar factors in a linear chart

Assume that Haar measure is invariant under inversion. A continuous chart covers
a neighborhood of the identity and controls translations near zero. If it
intertwines a contracting linear map and a group automorphism, their volume
factors agree. The inverse factor is the reciprocal determinant in the leaf
entropy bound of Margulis and Tomanov (1994), Proposition 9.6.
-/

public section

open MeasureTheory MeasureTheory.Measure Set Filter TopologicalSpace
open scoped Topology NNReal ENNReal

namespace MeasureTheory

variable {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {φ : V → G} {F : Module.End ℝ V} {D : G ≃ₜ* G}
  (m : Measure G) [m.IsHaarMeasure]

private theorem image_measure_pos (he : Function.Semiconj φ F D)
    (hF : ∀ x, Tendsto (fun n ↦ F^[n] x) atTop (𝓝 0))
    (ho : range φ ∈ 𝓝 1) {A : Set V} (ha : A ∈ 𝓝 0) : 0 < m (φ '' A) := by
  have hi : range φ ⊆ ⋃ n : ℕ, D^[n] ⁻¹' (φ '' A) := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨n, hn⟩ := ((hF x).eventually (eventually_mem_set.mpr ha)).exists
    exact mem_iUnion.mpr ⟨n, F^[n] x, hn, he.iterate_right n x⟩
  by_contra! hz
  refine (m.measure_pos_of_mem_nhds ho).ne' (measure_mono_null hi (measure_iUnion_null ?_))
  intro n
  induction n with
  | zero => exact nonpos_iff_eq_zero.mp hz
  | succ n ih =>
    rw [Function.iterate_succ, preimage_comp]
    have hs := mulEquivHaarChar_smul_preimage m (X := D^[n] ⁻¹' (φ '' A)) D
    rw [ih, ENNReal.smul_def, smul_eq_mul] at hs
    exact (mul_eq_zero.mp hs).resolve_left (by exact_mod_cast (mulEquivHaarChar_pos D).ne')

private theorem image_measure_iterate (he : Function.Semiconj φ F D) (A : Set V) (n : ℕ) :
    m (φ '' (F^[n] '' A)) = (mulEquivHaarChar D : ℝ≥0∞) ^ n * m (φ '' A) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hi : φ '' (F^[n + 1] '' A) = D '' (φ '' (F^[n] '' A)) := by
      rw [Function.iterate_succ', image_comp]
      exact he.set_image (F^[n] '' A)
    have hs := mulEquivHaarChar_smul_preimage m (X := D '' (φ '' (F^[n] '' A))) D
    rw [preimage_image_eq _ D.injective, ENNReal.smul_def, smul_eq_mul, ih] at hs
    rw [hi, ← hs, pow_succ', mul_assoc]

variable [FiniteDimensional ℝ V] [m.IsInvInvariant]

include m in
/-- Let `m` be a Haar measure invariant under inversion. Suppose the continuous
chart `φ` covers a neighborhood of `1` and satisfies `ControlsTranslations` near `0`.
If `φ` intertwines the contracting linear map `F` with the automorphism `D`,
the Haar factor of `D` is `|det F|`. -/
theorem mulEquivHaarChar_eq_abs_det (hφ : Continuous φ) (ho : range φ ∈ 𝓝 1)
    (he : Function.Semiconj φ F D)
    (hF : ∀ x, Tendsto (fun n ↦ F^[n] x) atTop (𝓝 0))
    {U : Set V} (hu : U ∈ 𝓝 0) {K : ℝ≥0} (hc : ControlsTranslations φ U K) :
    (mulEquivHaarChar D : ℝ≥0∞) = ENNReal.ofReal |LinearMap.det F| := by
  let := borel V
  let : BorelSpace V := ⟨rfl⟩
  let ν : Measure V := μH[Module.finrank ℝ V]
  let c := (K : ℝ≥0∞) ^ Module.finrank ℝ V
  let a : ℝ≥0∞ := mulEquivHaarChar D
  let b := ENNReal.ofReal |LinearMap.det F|
  have hp (n : ℕ) : a ^ n ≤ c * b ^ n ∧ b ^ n ≤ c * a ^ n := by
    have hcont : Continuous F^[n] := F.continuous_of_finiteDimensional.iterate n
    have h0 : F^[n] 0 = 0 := by rw [← FunLike.coe_pow_eq_iterate, map_zero]
    have ht : U ∩ F^[n] ⁻¹' U ∈ 𝓝 0 :=
      inter_mem hu (hcont.continuousAt.preimage_mem_nhds (by rw [h0]; exact hu))
    obtain ⟨A, ha, hn, has⟩ :=
      exists_compact_subset isOpen_interior (mem_interior_iff_mem_nhds.mpr ht)
    replace hn := mem_interior_iff_mem_nhds.mp hn
    replace has := has.trans interior_subset
    have hA : A ⊆ U := has.trans inter_subset_left
    have hB : F^[n] '' A ⊆ U := image_subset_iff.mpr (has.trans inter_subset_right)
    have hμ : m (φ '' (F^[n] '' A)) = a ^ n * m (φ '' A) := image_measure_iterate m he A n
    have hν : ν (F^[n] '' A) = b ^ n * ν A := by
      rw [← FunLike.coe_pow_eq_iterate, addHaar_image_linearMap, map_pow, abs_pow,
        ENNReal.ofReal_pow (abs_nonneg _)]
    have hp := (image_measure_pos m he hF ho hn).ne'
    have hq := (ν.measure_pos_of_mem_nhds hn).ne'
    have hm := (ha.image hφ).measure_lt_top (μ := m) |>.ne
    have hv := ha.measure_lt_top (μ := ν) |>.ne
    have h₁ : m (φ '' (F^[n] '' A)) * ν A ≤ c * (m (φ '' A) * ν (F^[n] '' A)) :=
      hc.measure_mul_le m hφ ha (ha.image hcont) hA hB
    have h₂ : m (φ '' A) * ν (F^[n] '' A) ≤ c * (m (φ '' (F^[n] '' A)) * ν A) :=
      hc.measure_mul_le m hφ (ha.image hcont) ha hB hA
    -- Both inequalities have the same positive finite factor m (φ '' A) * ν A.
    have ha' : m (φ '' (F^[n] '' A)) * ν A = a ^ n * (m (φ '' A) * ν A) := by
      rw [hμ, mul_assoc]
    have hb' : m (φ '' A) * ν (F^[n] '' A) = b ^ n * (m (φ '' A) * ν A) := by
      rw [hν, mul_left_comm]
    rw [ha', hb', ← mul_assoc c] at h₁ h₂
    have hpos := mul_ne_zero hp hq
    have hfin := ENNReal.mul_ne_top hm hv
    exact ⟨(ENNReal.mul_le_mul_iff_left hpos hfin).mp h₁,
      (ENNReal.mul_le_mul_iff_left hpos hfin).mp h₂⟩
  have hc' : c ≠ ∞ := ENNReal.pow_ne_top ENNReal.coe_ne_top
  exact le_antisymm (ENNReal.le_of_forall_pow_le_mul_pow hc' (fun n ↦ (hp n).1))
    (ENNReal.le_of_forall_pow_le_mul_pow hc' (fun n ↦ (hp n).2))

include m in
/-- Let `m` be a Haar measure invariant under inversion. Suppose the continuous
chart `φ` covers a neighborhood of `1` and satisfies `ControlsTranslations` near `0`.
If `φ` intertwines the contracting linear map `F` with the automorphism `D`,
the Haar factor of `D.symm` is the reciprocal of `|det F|`. -/
theorem mulEquivHaarChar_symm_eq_inv_abs_det (hφ : Continuous φ) (ho : range φ ∈ 𝓝 1)
    (he : Function.Semiconj φ F D)
    (hF : ∀ x, Tendsto (fun n ↦ F^[n] x) atTop (𝓝 0))
    {U : Set V} (hu : U ∈ 𝓝 0) {K : ℝ≥0} (hc : ControlsTranslations φ U K) :
    (mulEquivHaarChar D.symm : ℝ≥0∞) = (ENNReal.ofReal |LinearMap.det F|)⁻¹ := by
  rw [mulEquivHaarChar_symm, ENNReal.coe_inv (mulEquivHaarChar_pos _).ne',
    mulEquivHaarChar_eq_abs_det m hφ ho he hF hu hc]

end MeasureTheory
