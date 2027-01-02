/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.FixedPointFree
public import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.GroupTheory.FixedSubgroup.Lang

/-!
# The commutator map scales Haar measure

Let `φ` be an endomorphism of a unimodular locally compact group `G`. The commutator map
`c : g ↦ g / φ g` satisfies `c (x * y) = x * c y * (φ x)⁻¹`, so if it is a homeomorphism, then the
pullback of a Haar measure along it is left invariant. By uniqueness of Haar measure the map scales
regular Haar measures by a constant, which can be read off from any single set
(`MeasureTheory.Measure.map_commutatorMap_eq_inv_smul`). If `G` is a Lie group, the constant is
computed from the differential at `1`; see `TauCeti.Geometry.Lie.Haar.CommutatorMap`.
-/

public section

open MonoidHom Set
open scoped ENNReal

namespace MeasureTheory.Measure

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
  [BorelSpace G] [LocallyCompactSpace G]

/-- **The commutator map scales Haar measure by a constant.** Let `φ` be an endomorphism of a
unimodular group whose commutator map `g ↦ g / φ g` is a homeomorphism. If the map multiplies the
measure of one set `V` with `0 < μ V < ∞` by `c`, then the image of `μ` under the map is `c⁻¹ • μ`.
Here `μ` is a regular Haar measure. -/
theorem map_commutatorMap_eq_inv_smul (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    [μ.IsMulRightInvariant] {φ : G →* G} (h : IsHomeomorph (commutatorMap φ)) {V : Set G}
    (hV₀ : μ V ≠ 0) (hV : μ V ≠ ∞) {c : ℝ≥0∞} (hc : μ (commutatorMap φ '' V) = c * μ V) :
    μ.map (commutatorMap φ) = c⁻¹ • μ := by
  let e : G ≃ₜ G := h.homeomorph
  have he : ⇑e = commutatorMap φ := funext h.homeomorph_apply
  have happ (s : Set G) : μ.map e.symm s = μ (commutatorMap φ '' s) := by
    rw [← he, e.image_eq_preimage_symm, ← e.symm.toMeasurableEquiv_coe, MeasurableEquiv.map_apply]
  have hinv : (μ.map e.symm).IsMulLeftInvariant := ⟨fun x ↦ by
    ext s -
    have hx : commutatorMap φ '' ((x * ·) ⁻¹' s) =
        (x * ·) ⁻¹' ((· * (φ x)⁻¹) ⁻¹' (commutatorMap φ '' s)) := by
      ext y
      obtain ⟨y, rfl⟩ := h.surjective y
      simp only [mem_preimage, ← commutatorMap_mul, h.injective.mem_set_image]
    rw [← Homeomorph.coe_mulLeft, ← Homeomorph.toMeasurableEquiv_coe, MeasurableEquiv.map_apply,
      Homeomorph.toMeasurableEquiv_coe, Homeomorph.coe_mulLeft, happ, happ, hx,
      measure_preimage_mul, measure_preimage_mul_right]⟩
  have : (μ.map e.symm).Regular := Regular.map e.symm
  have hk := isMulLeftInvariant_eq_smul_of_regular (μ.map e.symm) μ
  have hkc : (haarScalarFactor (μ.map e.symm) μ : ℝ≥0∞) = c := by
    have := congrArg (· V) hk
    simp only [happ, hc, smul_apply, ENNReal.smul_def, smul_eq_mul] at this
    exact ((ENNReal.mul_left_inj hV₀ hV).1 this).symm
  have hc₀ : c ≠ 0 := by
    rintro rfl
    have := congrArg (· univ) hk
    simp only [happ, image_univ, h.surjective.range_eq, ENNReal.smul_def, hkc, zero_smul] at this
    exact NeZero.ne μ (measure_univ_eq_zero.1 this)
  have hc_top : c ≠ ∞ := hkc ▸ ENNReal.coe_ne_top
  have key : μ = c • μ.map e := by
    have := congrArg (·.map e) hk
    rw [map_map e.measurable e.symm.measurable, e.self_comp_symm, map_id] at this
    rw [← hkc]
    exact this.trans (Measure.map_smul _ e.measurable.aemeasurable)
  rw [← he]
  conv_rhs => rw [key]
  rw [smul_smul, ENNReal.inv_mul_cancel hc₀ hc_top, one_smul]

end MeasureTheory.Measure
