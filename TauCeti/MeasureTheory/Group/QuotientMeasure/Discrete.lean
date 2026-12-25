/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.Quotient
public import TauCeti.MeasureTheory.Group.OrbitCutoff.Quotient.Measure
public import TauCeti.MeasureTheory.Group.QuotientMeasure.Subgroup
public import TauCeti.Topology.Algebra.Group.Quotient.RightRel
import TauCeti.MeasureTheory.Group.FundamentalDomain.Discrete
import TauCeti.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.MeasureTheory.Measure.Haar.Unimodular
import TauCeti.Topology.MetricSpace.Polish.LocallyCompact

/-!
# Quotient measures by discrete subgroups, and inversion

Let `Γ` be a discrete subgroup of a second countable locally compact Hausdorff group `G`, with
counting measure, and let `μ` be a Haar measure on `G`. Mathlib characterizes the quotient measure
of `μ` by fundamental domains (`MeasureTheory.QuotientMeasureEqMeasurePreimage`). This file shows
that `Measure.count.quotientMeasure μ`, Weil's quotient measure on the space `Γ \ G` of right
cosets, has that property for the action of `Γ` on `G` by left multiplication.

Mathlib's coset space `G ⧸ Γ` is the space of left cosets, the orbit space of the action of `Γ.op`
by right multiplication. If `G` is unimodular, then the homeomorphism `Γ \ G ≃ₜ G ⧸ Γ`,
`Γ g ↦ g⁻¹ Γ` (`QuotientGroup.quotientRightRelHomeomorphQuotientLeftRel`), carries the quotient
measure on `Γ \ G` to the one on `G ⧸ Γ`, and the unfolding
`∫_{Γ \ G} ∑_γ f(γ g) = ∫_G f` to Mathlib's unfolding by
`QuotientGroup.automorphize`.

## Main results

* `Subgroup.quotientMeasure_count_eq`: agreement with Mathlib's quotient measure on `Γ \ G`.
* `Subgroup.integral_quotientMeasure_count_tsum`: the unfolding formula on `Γ \ G`.
* `Subgroup.quotientMeasureEqMeasurePreimage_map_inv`: inversion carries the quotient measure on
  `Γ \ G` to that on `G ⧸ Γ`.
* `QuotientGroup.automorphize_quotientRightRelHomeomorphQuotientLeftRel`,
  `Subgroup.integral_automorphize_map_inv`: inversion carries the unfolding formula on `Γ \ G` to
  that on `G ⧸ Γ`.

## References

* N. Bourbaki, *Intégration*, chapitre VII, Hermann, 1963.
-/

public section

open MeasureTheory Measure MulAction Set

open scoped ENNReal NNReal

/-- Under `Γ g ↦ g⁻¹ Γ`, Mathlib's sum `∑_γ f(x γ)` over a left coset `x Γ` becomes the sum of
`f((γ g)⁻¹)` over the right coset `Γ g`. -/
theorem QuotientGroup.automorphize_quotientRightRelHomeomorphQuotientLeftRel {G M : Type*}
    [Group G] [TopologicalSpace G] [ContinuousInv G] [AddCommMonoid M] [TopologicalSpace M]
    (Γ : Subgroup G) (f : G → M) (g : G) :
    automorphize f (quotientRightRelHomeomorphQuotientLeftRel Γ (Quotient.mk _ g)) =
      ∑' γ : Γ, f (γ * g)⁻¹ := by
  rw [quotientRightRelHomeomorphQuotientLeftRel_mk]
  -- `automorphize f` at the coset of `x` is by definition the sum over `γ ∈ Γ.op` of `f (γ • x)`.
  change ∑' γ : Γ.op, f (γ • g⁻¹) = _
  rw [← ((Equiv.inv Γ).trans Γ.equivOp).tsum_eq]
  refine tsum_congr fun γ ↦ congrArg f ?_
  simp [Subgroup.smul_def]

namespace Subgroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  (Γ : Subgroup G) [DiscreteTopology Γ] (μ : Measure G)

/-- **Agreement with Mathlib's quotient measure**: for a left invariant `μ` and a discrete subgroup
`Γ` with counting measure, the only measure `ρ` on `Γ \ G` satisfying
`MeasureTheory.QuotientMeasureEqMeasurePreimage μ ρ` is `Measure.count.quotientMeasure μ`. -/
theorem quotientMeasure_count_eq [μ.IsMulLeftInvariant] (ρ : Measure (orbitRel.Quotient Γ G))
    [QuotientMeasureEqMeasurePreimage μ ρ] : (count : Measure Γ).quotientMeasure μ = ρ := by
  rw [quotientMeasure_def]
  exact (Γ.measurePreserving_quotient_mk_cutoffMeasure ρ).map_eq

/-- For a left invariant `μ` and a discrete subgroup `Γ` with counting measure, the quotient measure
of a set `U` of cosets is the measure of the part of a fundamental domain over `U`. -/
instance quotientMeasureEqMeasurePreimage_quotientMeasure_count [μ.IsMulLeftInvariant] :
    QuotientMeasureEqMeasurePreimage μ ((count : Measure Γ).quotientMeasure μ) := by
  have : Countable Γ := Γ.countable_of_discreteTopology
  obtain ⟨s, hs⟩ := (Γ.hasFundamentalDomain_mul_left μ).ExistsIsFundamentalDomain
  have h := hs.quotientMeasureEqMeasurePreimage_quotientMeasure
  rwa [Γ.quotientMeasure_count_eq μ ((μ.restrict s).map (Quotient.mk (orbitRel Γ G)))]

variable [μ.IsHaarMeasure] [μ.IsMulRightInvariant]

include μ in
omit [SecondCountableTopology G] [T2Space G] in
/-- A discrete subgroup of a unimodular group satisfies the condition on modular characters under
which the quotient measure exists: both characters are trivial on it. -/
theorem modularCharacter_coe_eq_of_discreteTopology (γ : Γ) :
    modularCharacter (γ : G) = modularCharacter γ := by
  rw [modularCharacter_eq_one_of_isMulRightInvariant μ, one_apply,
    TauCeti.modularCharacter_eq_one_of_discreteTopology]

/-- **Unfolding over a discrete subgroup of a unimodular group**, on `Γ \ G`:
`∫_{Γ \ G} ∑_γ f(γ g) = ∫_G f` for integrable `f`. -/
theorem integral_quotientMeasure_count_tsum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : G → E} (hf : Integrable f μ) :
    ∫ q, ∑' γ : Γ, f (γ * q.out) ∂(count : Measure Γ).quotientMeasure μ = ∫ g, f g ∂μ := by
  by_cases hE : CompleteSpace E; swap; · simp [integral_of_not_completeSpace hE]
  have : Countable Γ := Γ.countable_of_discreteTopology
  have : IsClosed (Γ : Set G) := Γ.isClosed_of_discreteTopology
  obtain ⟨h_ae, -, h_eq⟩ := integral_quotientMeasure (ν := (count : Measure Γ))
    (Γ.modularCharacter_coe_eq_of_discreteTopology μ) hf
  rw [← h_eq]
  exact integral_congr_ae (h_ae.mono fun q hq ↦ (integral_count_eq_tsum hq).symm)

/-- **Inversion exchanges the two quotient conventions.** For a discrete subgroup `Γ` of a
unimodular group `G`, the homeomorphism `Γ \ G ≃ₜ G ⧸ Γ`, `Γ g ↦ g⁻¹ Γ`, carries the quotient
measure for left multiplication by `Γ` to Mathlib's quotient measure on `G ⧸ Γ`, for right
multiplication by `Γ`. -/
theorem quotientMeasureEqMeasurePreimage_map_inv :
    QuotientMeasureEqMeasurePreimage (G := Γ.op) μ
      (((count : Measure Γ).quotientMeasure μ).map
        (QuotientGroup.quotientRightRelHomeomorphQuotientLeftRel Γ)) := by
  refine ⟨fun t ht ↦ ?_⟩
  have : μ.IsInvInvariant := isInvInvariant_of_isMulRightInvariant μ
  have h_inv := measurePreserving_inv μ
  -- The inverse of a fundamental domain for right multiplication is one for left multiplication.
  have ht_inv : IsFundamentalDomain Γ (Inv.inv ⁻¹' t) μ := by
    refine ht.preimage_of_equiv h_inv.quasiMeasurePreserving
      (Γ.equivOp.symm.trans (Equiv.inv Γ)).bijective fun γ g ↦ ?_
    obtain ⟨γ, rfl⟩ := Γ.equivOp.surjective γ
    simp [Subgroup.smul_def]
  have h_restrict := h_inv.restrict_preimage_emb (MeasurableEquiv.inv G).measurableEmbedding t
  have h_mk : Measurable (Quotient.mk (orbitRel Γ G)) := measurable_quotient_mk''
  have h_mk_op : Measurable (Quotient.mk (orbitRel Γ.op G)) := measurable_quotient_mk''
  have h_homeo : Measurable (QuotientGroup.quotientRightRelHomeomorphQuotientLeftRel Γ) :=
    measurable_from_quotient.2 <| by
      convert h_mk_op.comp measurable_inv using 1
      exact funext (QuotientGroup.quotientRightRelHomeomorphQuotientLeftRel_mk Γ)
  rw [ht_inv.projection_respects_measure ((count : Measure Γ).quotientMeasure μ),
    Measure.map_map h_homeo h_mk, ← h_restrict.map_eq, Measure.map_map h_mk_op measurable_inv]
  exact congrArg (Measure.map · _)
    (funext (QuotientGroup.quotientRightRelHomeomorphQuotientLeftRel_mk Γ))

/-- **Inversion carries the unfolding over `Γ \ G` to that over `G ⧸ Γ`**: the integral over
`G ⧸ Γ`, for the image of the quotient measure on `Γ \ G`, of Mathlib's
`QuotientGroup.automorphize f`, whose value at `x Γ` is `∑_γ f(x γ)`, is `∫_G f`. -/
theorem integral_automorphize_map_inv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : G → E} (hf : Integrable f μ) :
    ∫ q : G ⧸ Γ, QuotientGroup.automorphize f q ∂((count : Measure Γ).quotientMeasure μ).map
      (QuotientGroup.quotientRightRelHomeomorphQuotientLeftRel Γ) = ∫ g, f g ∂μ := by
  by_cases hE : CompleteSpace E; swap; · simp [integral_of_not_completeSpace hE]
  have : IsClosed (Γ : Set G) := Γ.isClosed_of_discreteTopology
  have := TauCeti.polishSpace_of_weaklyLocallyCompactSpace G
  have : SecondCountableTopology (G ⧸ Γ) :=
    Topology.IsOpenQuotientMap.secondCountableTopology QuotientGroup.isOpenQuotientMap_mk
  have : BorelSpace (Quotient (QuotientGroup.rightRel Γ)) :=
    inferInstanceAs (BorelSpace (orbitRel.Quotient Γ G))
  have : μ.IsInvInvariant := isInvInvariant_of_isMulRightInvariant μ
  have h_mk (q : orbitRel.Quotient Γ G) :
      QuotientGroup.automorphize f (QuotientGroup.quotientRightRelHomeomorphQuotientLeftRel Γ q) =
        ∑' γ : Γ, f (γ * q.out)⁻¹ := by
    rw [← QuotientGroup.automorphize_quotientRightRelHomeomorphQuotientLeftRel]
    exact congrArg _ (congrArg _ q.out_eq.symm)
  rw [(QuotientGroup.quotientRightRelHomeomorphQuotientLeftRel Γ).measurableEmbedding.integral_map,
    ← integral_inv_eq_self f μ, ← Γ.integral_quotientMeasure_count_tsum μ hf.comp_inv]
  exact integral_congr_ae (.of_forall h_mk)

end Subgroup
