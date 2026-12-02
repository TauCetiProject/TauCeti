/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Right invariant Haar measures

On a second countable locally compact group whose left Haar measure `μ` is also right invariant,
every s-finite right invariant measure is a multiple of `μ`
(`MeasureTheory.Measure.exists_eq_smul_of_isMulRightInvariant`). On any measurable group, an
s-finite measure that is left and right invariant, such as this `μ`, is invariant under inversion
(`MeasureTheory.Measure.isInvInvariant_of_isMulRightInvariant`). Mathlib's uniqueness
theorem for Haar measures on second countable groups (`MeasureTheory.Measure.haarMeasure_unique`)
asks for a σ-finite left invariant measure; the first statement weakens σ-finiteness to
s-finiteness and is about right invariant measures.

## References

The first statement and its proof are adapted from grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC),
`src/Lib/Adelic/QuotientMeasure/Basic.lean` (`New.exists_eq_smul_haar`). The second statement
generalises the instance there for `IsInvInvariant` of a right invariant Haar measure, with a
different proof.
-/

public section

open Set

open scoped ENNReal Pointwise

namespace MeasureTheory.Measure

/-- An s-finite measure on a group that is left and right invariant is invariant under inversion.
No topology on the group is needed. On a commutative group, right invariance follows from left
invariance. -/
@[to_additive /-- An s-finite measure on an additive group that is left and right invariant is
invariant under negation. No topology on the group is needed. On a commutative group, right
invariance follows from left invariance. -/]
theorem isInvInvariant_of_isMulRightInvariant {G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul₂ G] [MeasurableInv G] (μ : Measure G) [SFinite μ] [μ.IsMulLeftInvariant]
    [μ.IsMulRightInvariant] : μ.IsInvInvariant := by
  -- Fubini's theorem compares the masses of `s` and `s⁻¹`; this decides every `s` whose mass is
  -- neither `0` nor `∞`, and null sets are preserved by inversion.
  have key {s : Set G} (hs : MeasurableSet s) : μ s * μ s⁻¹ = μ s * μ s := by
    let f : G → ℝ≥0∞ := s.indicator 1
    have hf : Measurable f := measurable_one.indicator hs
    have h := lintegral_lintegral_mul_inv μ μ (fun x y ↦ f x * f y) (by fun_prop)
    have hμ : ∫⁻ x, f x ∂μ = μ s := lintegral_indicator_one hs
    have hμ' : ∫⁻ x, f x⁻¹ ∂μ = μ s⁻¹ := lintegral_indicator_one hs.inv
    have hy (x : G) : ∫⁻ y, f (y * x) * f x⁻¹ ∂μ = μ s * f x⁻¹ := by
      rw [lintegral_mul_const _ (by fun_prop), lintegral_mul_right_eq_self f x, hμ]
    simp_rw [hy, lintegral_const_mul _ hf, hμ] at h
    rwa [lintegral_const_mul _ (by fun_prop), lintegral_mul_const _ hf, hμ, hμ'] at h
  refine ⟨Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.inv_apply]
  by_cases h0 : μ s = 0
  · rw [h0, measure_inv_null, h0]
  have h0' : μ s⁻¹ ≠ 0 := mt (measure_inv_null μ).1 h0
  by_cases htop : μ s = ∞
  · by_contra h
    have h' := (ENNReal.mul_right_inj h0' (htop ▸ h)).1 (key hs.inv)
    rw [inv_inv] at h'
    exact h h'.symm
  · exact (ENNReal.mul_right_inj h0 htop).1 (key hs)

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]

/-- On a group with a right invariant left Haar measure `μ`, every s-finite right invariant measure
is `d • μ` for some `d ∈ [0, ∞]`. -/
theorem exists_eq_smul_of_isMulRightInvariant [SecondCountableTopology G] [μ.IsMulRightInvariant]
    {ν : Measure G} [SFinite ν] [ν.IsMulRightInvariant] : ∃ d : ℝ≥0∞, ν = d • μ := by
  -- Compare `ν.inv` with `(μ V)⁻¹ • μ` for a set `V` of finite positive measure, by
  -- `measure_mul_lintegral_eq`; right invariance of `μ` makes the weight there one.
  obtain ⟨V, hV_meas, -, hV_pos, hV_fin⟩ :
      ∃ V : Set G, MeasurableSet V ∧ V ⊆ univ ∧ 0 < μ V ∧ μ V < ∞ :=
    μ.exists_subset_measure_lt_top .univ (NeZero.pos _)
  refine ⟨ν.inv V * (μ V)⁻¹, Eq.symm (ext_of_lintegral _ fun f hf ↦ ?_)⟩
  have h_compare : ν.inv V * ∫⁻ y, f y ∂(μ V)⁻¹ • μ =
      ∫⁻ x, ((μ V)⁻¹ • μ) ((· * x) ⁻¹' V) * f x⁻¹ ∂ν.inv :=
    measure_mul_lintegral_eq ν.inv ((μ V)⁻¹ • μ) hV_meas f hf
  have h_weight (x : G) : ((μ V)⁻¹ • μ) ((· * x) ⁻¹' V) = 1 := by
    simp [measure_preimage_mul_right, ENNReal.inv_mul_cancel hV_pos.ne' hV_fin.ne]
  simpa [h_weight, mul_assoc, measurableEmbedding_inv.lintegral_map, inv_def] using h_compare

end MeasureTheory.Measure
