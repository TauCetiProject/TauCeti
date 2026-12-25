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
public import TauCeti.Topology.Algebra.InfiniteSum.Automorphize
import TauCeti.GroupTheory.Coset.Basic
import TauCeti.MeasureTheory.Group.FundamentalDomain.Discrete
import TauCeti.MeasureTheory.Group.Lattice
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
* `Subgroup.quotientMeasureEqMeasurePreimage_map_quotientRightRelHomeomorphQuotientLeftRel`:
  inversion carries the quotient measure on `Γ \ G` to that on `G ⧸ Γ`.
* `Subgroup.integral_automorphize_map_quotientRightRelHomeomorphQuotientLeftRel`: inversion carries
  the unfolding formula on `Γ \ G` to that on `G ⧸ Γ`.

## References

* N. Bourbaki, *Intégration*, chapitre VII, Hermann, 1963.
-/

public section

open MeasureTheory Measure MulAction Set

open scoped ENNReal NNReal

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

/-- **Unfolding over a discrete subgroup**, on `Γ \ G`: `∫_{Γ \ G} ∑_γ f(γ g) = ∫_G f` for
integrable `f`, for any s-finite `μ` preserved by left multiplication by `Γ`. -/
theorem integral_quotientMeasure_count_tsum [SMulInvariantMeasure Γ G μ] [SFinite μ]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : G → E} (hf : Integrable f μ) :
    ∫ q, ∑' γ : Γ, f (γ * q.out) ∂(count : Measure Γ).quotientMeasure μ = ∫ g, f g ∂μ := by
  by_cases hE : CompleteSpace E; swap; · simp [integral_of_not_completeSpace hE]
  have : Countable Γ := Γ.countable_of_discreteTopology
  have : IsClosed (Γ : Set G) := Γ.isClosed_of_discreteTopology
  have hμ := measurePreserving_cutoffMeasure (ν := (count : Measure Γ)) (μ := μ)
  rw [← Measure.integral_quotientMeasure_integral hμ hf]
  refine integral_congr_ae ((Measure.ae_integrable_smul_out hμ hf).mono fun q hq ↦ ?_)
  simpa only [Subgroup.smul_def, smul_eq_mul] using (integral_count_eq_tsum hq).symm

variable [μ.IsHaarMeasure] [μ.IsMulRightInvariant]

/-- **Inversion exchanges the two quotient conventions.** For a discrete subgroup `Γ` of a
unimodular group `G`, the homeomorphism `Γ \ G ≃ₜ G ⧸ Γ`, `Γ g ↦ g⁻¹ Γ`, carries the quotient
measure for left multiplication by `Γ` to Mathlib's quotient measure on `G ⧸ Γ`, for right
multiplication by `Γ`. -/
theorem quotientMeasureEqMeasurePreimage_map_quotientRightRelHomeomorphQuotientLeftRel :
    QuotientMeasureEqMeasurePreimage (G := Γ.op) μ
      (((count : Measure Γ).quotientMeasure μ).map
        (QuotientGroup.quotientRightRelHomeomorphQuotientLeftRel Γ)) := by
  have : Countable Γ := Γ.countable_of_discreteTopology
  have : μ.IsInvInvariant := isInvInvariant_of_isMulRightInvariant μ
  -- The inverse of a fundamental domain for left multiplication is one for right multiplication.
  obtain ⟨s, hs⟩ := (Γ.hasFundamentalDomain_mul_left μ).ExistsIsFundamentalDomain
  refine hs.preimage_inv_op.quotientMeasureEqMeasurePreimage ?_
  have h_restrict := (measurePreserving_inv μ).restrict_preimage_emb
    (MeasurableEquiv.inv G).measurableEmbedding s
  have h_mk : Measurable (Quotient.mk (orbitRel Γ G)) := measurable_quotient_mk''
  -- Two definitional equalities are used from here on. The domain `Quotient (rightRel Γ)` of the
  -- homeomorphism is `orbitRel.Quotient Γ G`, because `QuotientGroup.rightRel Γ` is by definition
  -- `orbitRel Γ G`. Its codomain `G ⧸ Γ` is `orbitRel.Quotient Γ.op G`, because
  -- `QuotientGroup.leftRel Γ` is by definition `orbitRel Γ.op G`, so the coset map
  -- `g ↦ (g : G ⧸ Γ)` is `Quotient.mk (orbitRel Γ.op G)`.
  have h_mk_op : Measurable (Quotient.mk (orbitRel Γ.op G)) := measurable_quotient_mk''
  have h_homeo : Measurable (QuotientGroup.quotientRightRelHomeomorphQuotientLeftRel Γ) :=
    measurable_from_quotient.2 <| by
      convert h_mk_op.comp measurable_inv using 1
      exact funext (QuotientGroup.quotientRightRelHomeomorphQuotientLeftRel_mk Γ)
  rw [hs.projection_respects_measure ((count : Measure Γ).quotientMeasure μ),
    Measure.map_map h_homeo h_mk, ← h_restrict.map_eq,
    Measure.map_map (h_homeo.comp h_mk) measurable_inv]
  -- Both sides are images under maps `G → G ⧸ Γ`, one written with `leftRel Γ` and the other with
  -- `orbitRel Γ.op G`.
  exact congrArg (Measure.map · _) (funext fun g ↦
    (QuotientGroup.quotientRightRelHomeomorphQuotientLeftRel_mk Γ g⁻¹).trans
      (congrArg _ (inv_inv g)))

/-- **Inversion carries the unfolding over `Γ \ G` to that over `G ⧸ Γ`**: the integral over
`G ⧸ Γ`, for the image of the quotient measure on `Γ \ G`, of Mathlib's
`QuotientGroup.automorphize f`, whose value at `x Γ` is `∑_γ f(x γ)`, is `∫_G f`. -/
theorem integral_automorphize_map_quotientRightRelHomeomorphQuotientLeftRel
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : G → E} (hf : Integrable f μ) :
    ∫ q : G ⧸ Γ, QuotientGroup.automorphize f q ∂((count : Measure Γ).quotientMeasure μ).map
      (QuotientGroup.quotientRightRelHomeomorphQuotientLeftRel Γ) = ∫ g, f g ∂μ := by
  by_cases hE : CompleteSpace E; swap; · simp [integral_of_not_completeSpace hE]
  have : IsClosed (Γ : Set G) := Γ.isClosed_of_discreteTopology
  have := TauCeti.polishSpace_of_weaklyLocallyCompactSpace G
  have : SecondCountableTopology (G ⧸ Γ) :=
    Topology.IsOpenQuotientMap.secondCountableTopology QuotientGroup.isOpenQuotientMap_mk
  -- `QuotientGroup.rightRel Γ` is `orbitRel Γ G` by definition. The domain of the homeomorphism is
  -- stated with `rightRel`, and the instance for the orbit space with `orbitRel`.
  have : BorelSpace (Quotient (QuotientGroup.rightRel Γ)) :=
    inferInstanceAs (BorelSpace (orbitRel.Quotient Γ G))
  have : μ.IsInvInvariant := isInvInvariant_of_isMulRightInvariant μ
  have h_mk (q : orbitRel.Quotient Γ G) :
      QuotientGroup.automorphize f (QuotientGroup.quotientRightRelHomeomorphQuotientLeftRel Γ q) =
        ∑' γ : Γ, f (γ * q.out)⁻¹ := by
    rw [← QuotientGroup.automorphize_quotientRightRelEquivQuotientLeftRel, ← Quotient.mk''_eq_mk,
      QuotientGroup.quotientRightRelEquivQuotientLeftRel_mk,
      ← QuotientGroup.quotientRightRelHomeomorphQuotientLeftRel_mk]
    exact congrArg _ (congrArg _ q.out_eq.symm)
  rw [(QuotientGroup.quotientRightRelHomeomorphQuotientLeftRel Γ).measurableEmbedding.integral_map,
    ← integral_inv_eq_self f μ, ← Γ.integral_quotientMeasure_count_tsum μ hf.comp_inv]
  exact integral_congr_ae (.of_forall h_mk)

end Subgroup
