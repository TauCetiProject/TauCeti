/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.Chart.Comparison
public import TauCeti.MeasureTheory.Measure.Haar.Iterate
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Data.ENNReal.Pow
import TauCeti.MeasureTheory.Measure.QuasiMeasurePreserving

/-!
# Haar factors in a linear chart

Let `m` be a regular s-finite Haar measure invariant under inversion. Suppose a chart has
range of positive measure, is continuous near zero and controls translations there. If it
intertwines a contracting linear map and a group automorphism, their volume
factors agree. The inverse factor is the reciprocal determinant in the leaf
entropy bound of Margulis and Tomanov (1994), Proposition 9.6.
-/

public section

open MeasureTheory MeasureTheory.Measure Set Filter TopologicalSpace
open scoped Topology NNReal ENNReal

namespace MeasureTheory

variable {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {φ : V → G} {F : Module.End ℝ V} {D : G ≃ₜ* G}
  (m : Measure G) [m.IsHaarMeasure] [m.Regular] [SFinite m]

variable [FiniteDimensional ℝ V] [m.IsInvInvariant]

include m in
/-- Let `m` be a regular s-finite Haar measure invariant under inversion.
Suppose that the range of `φ` has positive measure and that `φ` is continuous
with a uniform translation bound on a neighborhood of `0`.
If `φ` intertwines the contracting linear map `F` with the automorphism `D`,
the Haar factor of `D` is `|det F|`. -/
theorem mulEquivHaarChar_eq_abs_det {U : Set V}
    (hφ : ContinuousOn φ U) (ho : 0 < m (range φ))
    (he : Function.Semiconj φ F D)
    (hF : ∀ x, Tendsto (fun n ↦ F^[n] x) atTop (𝓝 0))
    (hu : U ∈ 𝓝 0) {K : ℝ≥0} (hc : ControlsTranslations φ U K) :
    (mulEquivHaarChar D : ℝ≥0∞) = ENNReal.ofReal |LinearMap.det F| := by
  borelize V
  let ν : Measure V := μH[Module.finrank ℝ V]
  have hd : 0 ≤ (Module.finrank ℝ V : ℝ) := Nat.cast_nonneg _
  let c := (K : ℝ≥0∞) ^ (Module.finrank ℝ V : ℝ)
  let a : ℝ≥0∞ := mulEquivHaarChar D
  let b := ENNReal.ofReal |LinearMap.det F|
  have hD : QuasiMeasurePreserving D m m := by
    refine ⟨D.continuous.measurable.aemeasurable, ?_⟩
    have ht := mulEquivHaarChar_smul_map m D
    rw [ENNReal.smul_def] at ht
    have hu := Measure.absolutelyContinuous_smul (μ := m.map D)
      (ENNReal.coe_ne_zero.mpr (mulEquivHaarChar_pos D).ne')
    rwa [ht] at hu
  have hp (n : ℕ) : a ^ n ≤ c * b ^ n ∧ b ^ n ≤ c * a ^ n := by
    have hcont : Continuous F^[n] := F.continuous_of_finiteDimensional.iterate n
    have h0 : F^[n] 0 = 0 := by rw [← FunLike.coe_pow_eq_iterate, map_zero]
    have ht : U ∩ F^[n] ⁻¹' U ∈ 𝓝 0 :=
      inter_mem hu (hcont.continuousAt.preimage_mem_nhds (by rw [h0]; exact hu))
    obtain ⟨A, hn, has, ha⟩ := local_compact_nhds ht
    have hA : A ⊆ U := has.trans inter_subset_left
    have hB : F^[n] '' A ⊆ U := image_subset_iff.mpr (has.trans inter_subset_right)
    have hμ : m (φ '' (F^[n] '' A)) = a ^ n * m (φ '' A) := by
      rw [(he.iterate_right n).set_image, measure_image_iterate_mulEquiv]
    have hν : ν (F^[n] '' A) = b ^ n * ν A := by
      rw [← FunLike.coe_pow_eq_iterate, addHaar_image_linearMap, map_pow, abs_pow,
        ENNReal.ofReal_pow (abs_nonneg _)]
    have hp := (measure_image_pos_of_semiconj_tendsto hD he hF ho hn).ne'
    have hq := (ν.measure_pos_of_mem_nhds hn).ne'
    have hm := (ha.image_of_continuousOn (hφ.mono hA)).measure_lt_top (μ := m) |>.ne
    have hv := ha.measure_lt_top (μ := ν) |>.ne
    have h₁ : m (φ '' (F^[n] '' A)) * ν A ≤ c * (m (φ '' A) * ν (F^[n] '' A)) :=
      hc.measure_mul_le m hd hφ ha (ha.image hcont) hA hB
    have h₂ : m (φ '' A) * ν (F^[n] '' A) ≤ c * (m (φ '' (F^[n] '' A)) * ν A) :=
      hc.measure_mul_le m hd hφ (ha.image hcont) ha hB hA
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
  have hc' : c ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hd ENNReal.coe_ne_top
  exact le_antisymm (ENNReal.le_of_forall_pow_le_mul_pow hc' (fun n ↦ (hp n).1))
    (ENNReal.le_of_forall_pow_le_mul_pow hc' (fun n ↦ (hp n).2))

include m in
/-- Let `m` be a regular s-finite Haar measure invariant under inversion.
Suppose that the range of `φ` has positive measure and that `φ` is continuous
with a uniform translation bound on a neighborhood of `0`.
If `φ` intertwines the contracting linear map `F` with the automorphism `D`,
the Haar factor of `D.symm` is the reciprocal of `|det F|`. -/
theorem mulEquivHaarChar_symm_eq_inv_abs_det {U : Set V}
    (hφ : ContinuousOn φ U) (ho : 0 < m (range φ))
    (he : Function.Semiconj φ F D)
    (hF : ∀ x, Tendsto (fun n ↦ F^[n] x) atTop (𝓝 0))
    (hu : U ∈ 𝓝 0) {K : ℝ≥0} (hc : ControlsTranslations φ U K) :
    (mulEquivHaarChar D.symm : ℝ≥0∞) = (ENNReal.ofReal |LinearMap.det F|)⁻¹ := by
  rw [mulEquivHaarChar_symm, ENNReal.coe_inv (mulEquivHaarChar_pos _).ne',
    mulEquivHaarChar_eq_abs_det m hφ ho he hF hu hc]

end MeasureTheory
