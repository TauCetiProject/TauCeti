/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Integral.Average.ChangeOfVariables

/-!
# Right invariant Haar measures

On a second countable locally compact group whose left Haar measure `μ` is also right invariant,
every s-finite right invariant measure is a multiple of `μ`
(`MeasureTheory.Measure.exists_eq_smul_of_isMulRightInvariant`). So it has the same averages as `μ`
over every set to which it gives finite nonzero mass
(`MeasureTheory.Measure.setAverage_eq_of_isMulRightInvariant`). On any measurable group, an
s-finite measure that is left and right invariant, such as this `μ`, is invariant under inversion
(`MeasureTheory.Measure.isInvInvariant_of_isMulRightInvariant`), and every s-finite left invariant
measure `η` satisfies `η K • μ = μ K • η.inv` and `η K • μ = μ K • η` for each set `K`
(`MeasureTheory.Measure.measure_smul_eq_smul_inv`,
`MeasureTheory.Measure.measure_smul_eq_smul`), by the computation
`MeasureTheory.measure_mul_lintegral_eq` of Halmos. Mathlib's uniqueness
theorem for Haar measures on second countable groups (`MeasureTheory.Measure.haarMeasure_unique`)
asks for a σ-finite left invariant measure; the first statement weakens σ-finiteness to
s-finiteness and is about right invariant measures.

## References

The first statement and its proof are adapted from grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC),
`src/Lib/Adelic/QuotientMeasure/Basic.lean` (`New.exists_eq_smul_haar`). The second statement
generalises the instance there for `IsInvInvariant` of a right invariant Haar measure, with a
different proof. The comparisons with `η` are adapted from
`New.measure_smul_map_restrict_eq_smul_inv` in `src/Lib/General/Measure/HaarModulus.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean), which states the first for a restricted
pushforward.
-/

public section

open Set

open scoped ENNReal Pointwise

namespace MeasureTheory.Measure

section Comparison

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
  (η ν : Measure G) [SFinite η] [η.IsMulLeftInvariant] [SFinite ν] [ν.IsMulLeftInvariant]
  [ν.IsMulRightInvariant]

/-- Let `η` be an s-finite left invariant measure and `ν` an s-finite left and right invariant
measure on a group, and `K` any set. Then `η K • ν = ν K • η.inv`, where `η.inv` is the image of
`η` under inversion. -/
@[to_additive measure_smul_eq_smul_neg /-- Let `η` be an s-finite left invariant measure and `ν`
an s-finite left and right invariant measure on an additive group, and `K` any set. Then
`η K • ν = ν K • η.neg`, where `η.neg` is the image of `η` under negation. -/]
theorem measure_smul_eq_smul_inv (K : Set G) : η K • ν = ν K • η.inv := by
  -- Pass to a measurable superset `T` of `K` with the same masses, then run Halmos'
  -- computation, in which right invariance of `ν` makes the weight constant.
  obtain ⟨T, -, hT, hηT, hνT⟩ := exists_measurable_superset₂ η ν K
  rw [← hηT, ← hνT]
  refine ext_of_lintegral _ fun f hf ↦ ?_
  have h_int : η T * ∫⁻ y, f y ∂ν = ∫⁻ x, ν ((fun z : G ↦ z * x) ⁻¹' T) * f x⁻¹ ∂η :=
    measure_mul_lintegral_eq η ν hT f hf
  simpa (disch := fun_prop) [inv_def, lintegral_map, measure_preimage_mul_right] using h_int

/-- An s-finite measure on a group that is left and right invariant is invariant under inversion.
No topology on the group is needed. On a commutative group, right invariance follows from left
invariance. -/
@[to_additive /-- An s-finite measure on an additive group that is left and right invariant is
invariant under negation. No topology on the group is needed. On a commutative group, right
invariance follows from left invariance. -/]
theorem isInvInvariant_of_isMulRightInvariant : ν.IsInvInvariant := by
  -- `measure_smul_eq_smul_inv` for `η = ν` compares the masses of `s` and `s⁻¹`; this decides
  -- every `s` whose mass is neither `0` nor `∞`, and null sets are preserved by inversion.
  have key (s : Set G) : ν s * ν s⁻¹ = ν s * ν s := by
    have h := congrArg (fun m : Measure G ↦ m s) (measure_smul_eq_smul_inv ν ν s)
    simp only [smul_apply, smul_eq_mul, inv_apply] at h
    exact h.symm
  refine ⟨Measure.ext fun s _ ↦ ?_⟩
  rw [Measure.inv_apply]
  by_cases h0 : ν s = 0
  · rw [h0, measure_inv_null, h0]
  have h0' : ν s⁻¹ ≠ 0 := mt (measure_inv_null ν).1 h0
  by_cases htop : ν s = ∞
  · by_contra h
    have h' := (ENNReal.mul_right_inj h0' (htop ▸ h)).1 (key s⁻¹)
    rw [inv_inv] at h'
    exact h h'.symm
  · exact (ENNReal.mul_right_inj h0 htop).1 (key s)

/-- Let `η` be an s-finite left invariant measure and `ν` an s-finite left and right invariant
measure on a group, and `K` any set. Then `η K • ν = ν K • η`. -/
@[to_additive addMeasure_smul_eq_smul /-- Let `η` be an s-finite left
invariant measure and `ν` an s-finite left and right invariant measure on an additive group, and
`K` any set. Then `η K • ν = ν K • η`. -/]
theorem measure_smul_eq_smul (K : Set G) : η K • ν = ν K • η := by
  -- `ν` is inversion invariant; evaluate `measure_smul_eq_smul_inv` on inverses.
  have h_eq := measure_smul_eq_smul_inv η ν K
  have : ν.IsInvInvariant := isInvInvariant_of_isMulRightInvariant ν
  ext S -
  have h_S := congrArg (fun m : Measure G ↦ m S⁻¹) h_eq
  simpa only [smul_apply, smul_eq_mul, inv_apply, inv_inv, measure_inv] using h_S

end Comparison

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]

/-- On a group with a right invariant left Haar measure `μ`, every s-finite right invariant measure
is `d • μ` for some `d ∈ [0, ∞]`. -/
theorem exists_eq_smul_of_isMulRightInvariant [SecondCountableTopology G] [μ.IsMulRightInvariant]
    {ν : Measure G} [SFinite ν] [ν.IsMulRightInvariant] : ∃ d : ℝ≥0∞, ν = d • μ := by
  -- Compare `ν.inv` with `μ` on a set `V` of finite positive measure.
  obtain ⟨V, -, -, hV_pos, hV_fin⟩ :
      ∃ V : Set G, MeasurableSet V ∧ V ⊆ univ ∧ 0 < μ V ∧ μ V < ∞ :=
    μ.exists_subset_measure_lt_top .univ (NeZero.pos _)
  have h_eq := measure_smul_eq_smul_inv ν.inv μ V
  rw [Measure.inv_inv] at h_eq
  refine ⟨(μ V)⁻¹ * ν.inv V, ?_⟩
  rw [← smul_smul, h_eq, smul_smul, ENNReal.inv_mul_cancel hV_pos.ne' hV_fin.ne, one_smul]

/-- On a group with a right invariant left Haar measure `μ`, an s-finite right invariant measure has
the same averages as `μ` over every set to which it gives finite nonzero mass. -/
theorem setAverage_eq_of_isMulRightInvariant [SecondCountableTopology G] [μ.IsMulRightInvariant]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (ρ : Measure G) [SFinite ρ]
    [ρ.IsMulRightInvariant] {s : Set G} (h0 : ρ s ≠ 0) (h1 : ρ s ≠ ∞) (f : G → E) :
    ⨍ u in s, f u ∂ρ = ⨍ u in s, f u ∂μ := by
  obtain ⟨d, rfl⟩ := exists_eq_smul_of_isMulRightInvariant μ (ν := ρ)
  rw [smul_apply, smul_eq_mul] at h0 h1
  exact TauCeti.setAverage_smul_measure (left_ne_zero_of_mul h0)
    (fun hd ↦ h1 (hd ▸ ENNReal.top_mul (right_ne_zero_of_mul h0))) f s

end MeasureTheory.Measure
