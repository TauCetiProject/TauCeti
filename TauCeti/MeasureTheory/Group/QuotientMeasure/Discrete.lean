/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.Quotient
public import TauCeti.MeasureTheory.Group.OrbitCutoff.Quotient.Measure
public import TauCeti.MeasureTheory.Group.QuotientMeasure.Proper
public import TauCeti.Topology.Algebra.Group.Quotient.RightRel
public import TauCeti.Topology.Algebra.InfiniteSum.Automorphize
import TauCeti.GroupTheory.Coset.Basic
import TauCeti.MeasureTheory.Group.FundamentalDomain.Discrete
import TauCeti.MeasureTheory.Group.Lattice
import TauCeti.MeasureTheory.Group.ModularCharacter.FiniteCovolume
import TauCeti.MeasureTheory.Group.QuotientMeasure.Subgroup
import TauCeti.MeasureTheory.Group.Subgroup
import TauCeti.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.MeasureTheory.Integral.PeakFunction
import TauCeti.Topology.MetricSpace.Polish.LocallyCompact

/-!
# Quotient measures by discrete subgroups, and inversion

Let `Γ` be a discrete subgroup of a second countable locally compact Hausdorff group `G`, with
counting measure, and let `μ` be a Haar measure on `G`. Mathlib characterizes the quotient measure
of `μ` by fundamental domains (`MeasureTheory.QuotientMeasureEqMeasurePreimage`). This file shows
that `Measure.count.quotientMeasure μ`, Weil's quotient measure on the space `Γ \ G` of right
cosets, has that property for the action of `Γ` on `G` by left multiplication.

Mathlib's coset space `G ⧸ Γ` is the space of left cosets, the orbit space of the action of `Γ.op`
by right multiplication. If `μ` is also invariant under inversion, as is a Haar measure of a
unimodular group (`MeasureTheory.Measure.isInvInvariant_of_isMulRightInvariant`), then the
homeomorphism `Γ \ G ≃ₜ G ⧸ Γ`, `Γ g ↦ g⁻¹ Γ`
(`QuotientGroup.quotientRightRelHomeomorphQuotientLeftRel`), carries the quotient measure on `Γ \ G`
to the one on `G ⧸ Γ`, and the unfolding `∫_{Γ \ G} ∑_γ f(γ g) = ∫_G f` to Mathlib's unfolding by
`QuotientGroup.automorphize`.

Agreement and unfolding are proved for a countable group acting on a measurable space `X`, with
counting measure and an invariant measure on `X`, and then specialized to `Γ` acting on `G`. These
results have additive versions; for example they apply to `ℤ ≤ ℝ`.

Every nonzero finite right invariant measure on `Γ \ G` is the quotient measure of a Haar measure of
`G`. The quotient need not be compact.

## Main results

* `MeasureTheory.Measure.quotientMeasure_count_eq`, `Subgroup.quotientMeasure_count_eq`: agreement
  with Mathlib's quotient measure on `H \ X` and on `Γ \ G`.
* `MeasureTheory.Measure.integral_quotientMeasure_count_tsum`,
  `Subgroup.integral_quotientMeasure_count_tsum`: the unfolding formula on `H \ X` and on `Γ \ G`.
* `Subgroup.quotientMeasure_count_count_singleton`: for a subgroup of a countable group, both with
  counting measure, every right coset has mass `1`.
* `Subgroup.exists_smulInvariantMeasure_isFiniteMeasure_ne_zero`: if `Γ \ G` is compact, it carries
  a nonzero finite right invariant measure.
* `Subgroup.exists_isHaarMeasure_quotientMeasureEqMeasurePreimage`: every nonzero finite right
  invariant measure on `Γ \ G` is the quotient measure of a Haar measure of `G`.
* `Subgroup.measurePreserving_quotientMk_mul`: if `Γ \ G` has finite volume, the invariant measure
  on `Γ \ G` is reproduced by left multiplication by a random element of `G` whose law is
  compatible with `Γ`.
* `Subgroup.isFiniteMeasureOnCompacts_quotientMeasure_count`: the quotient measure on `Γ \ G` of a
  measure on `G`, finite on compact sets and invariant under left multiplication by `Γ`, is finite
  on compact sets.
* `Subgroup.smulInvariantMeasure_quotientMeasure_count`: if the measure on `G` is s-finite, right
  invariant and invariant under left multiplication by `Γ`, then the quotient measure is right
  invariant.
* `Subgroup.exists_unique_quotientMeasure_count`: for each right invariant measure on `G`, finite on
  compact sets and invariant under left multiplication by `Γ`, there is a unique right invariant
  measure on `Γ \ G`, finite on compact sets, for which the unfolding formula holds.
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

/-! ### Countable groups -/

namespace MeasureTheory.Measure

variable {H X : Type*} [Group H] [MulAction H X] [MeasurableSpace H] [MeasurableSpace X]
  [Countable H] [MeasurableSingletonClass H] [MeasurableConstSMul H X]
  [HasOrbitCutoff (count : Measure H) X] (μ : Measure X) [SMulInvariantMeasure H X μ]

/-- **Agreement with Mathlib's quotient measure**: for a countable group `H` with counting measure
whose action on `X` has an orbit cutoff, and an `H`-invariant measure `μ` with a fundamental domain,
the only measure `ρ` on `H \ X` satisfying `MeasureTheory.QuotientMeasureEqMeasurePreimage μ ρ` is
`Measure.count.quotientMeasure μ`. -/
@[to_additive /-- **Agreement with Mathlib's quotient measure**: for a countable additive group `H`
with counting measure whose additive action on `X` has an additive orbit cutoff, and an
`H`-invariant measure `μ` with a fundamental domain, the only measure `ρ` on `H \ X` satisfying
`MeasureTheory.AddQuotientMeasureEqMeasurePreimage μ ρ` is `Measure.count.addQuotientMeasure μ`. -/]
theorem quotientMeasure_count_eq [HasFundamentalDomain H X μ] (ρ : Measure (orbitRel.Quotient H X))
    [QuotientMeasureEqMeasurePreimage μ ρ] : (count : Measure H).quotientMeasure μ = ρ := by
  rw [quotientMeasure_def]
  exact (measurePreserving_quotient_mk_cutoffMeasure ρ).map_eq

/-- For a countable group `H` with counting measure and an `H`-invariant measure `μ` on `X`, the
quotient measure of a set `U` of orbits is the measure of the part of a fundamental domain over
`U`. -/
@[to_additive /-- For a countable additive group `H` with counting measure and an `H`-invariant
measure `μ` on `X`, the quotient measure of a set `U` of orbits is the measure of the part of a
fundamental domain over `U`. -/]
instance quotientMeasureEqMeasurePreimage_quotientMeasure_count [HasFundamentalDomain H X μ] :
    QuotientMeasureEqMeasurePreimage μ ((count : Measure H).quotientMeasure μ) := by
  obtain ⟨s, hs⟩ := HasFundamentalDomain.ExistsIsFundamentalDomain (G := H) (ν := μ)
  have h := hs.quotientMeasureEqMeasurePreimage_quotientMeasure
  rwa [quotientMeasure_count_eq μ ((μ.restrict s).map (Quotient.mk (orbitRel H X)))]

/-- **Unfolding over a countable group**: `∫_{H \ X} ∑_h f(h • x) = ∫_X f dμ` for integrable `f`,
for any s-finite `H`-invariant measure `μ` on `X`. -/
@[to_additive /-- **Unfolding over a countable additive group**:
`∫_{H \ X} ∑_h f(h +ᵥ x) = ∫_X f dμ` for integrable `f`, for any s-finite `H`-invariant measure `μ`
on `X`. -/]
theorem integral_quotientMeasure_count_tsum [SFinite μ]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X → E} (hf : Integrable f μ) :
    ∫ q, ∑' h : H, f (h • q.out) ∂(count : Measure H).quotientMeasure μ = ∫ x, f x ∂μ := by
  by_cases hE : CompleteSpace E; swap; · simp [integral_of_not_completeSpace hE]
  have : MeasurableSMul₂ H X := measurableSMul₂_of_countable
  have hμ := measurePreserving_cutoffMeasure (ν := (count : Measure H)) (μ := μ)
  rw [← integral_quotientMeasure_integral hμ hf]
  exact integral_congr_ae ((ae_integrable_smul_out hμ hf).mono fun q hq ↦
    (integral_count_eq_tsum hq).symm)

end MeasureTheory.Measure

namespace Subgroup

/-! ### Subgroups of a countable group -/

section Countable

variable {G : Type*} [Group G] [Countable G] [MeasurableSpace G] [MeasurableSingletonClass G]
  (H : Subgroup G)

/-- In a countable group with counting measure, every right coset of a subgroup with counting
measure has mass `1`. -/
@[to_additive /-- In a countable additive group with counting measure, every right coset of an
additive subgroup with counting measure has mass `1`. -/]
theorem quotientMeasure_count_count_singleton (q : orbitRel.Quotient H G) :
    (count : Measure H).quotientMeasure (count : Measure G) {q} = 1 := by
  classical
  have hq : MeasurableSet {q} := measurableSet_quotient.2 (.of_discrete)
  -- Apply Weil's formula to the indicator of a representative of `q`.
  have h_sum (q' : orbitRel.Quotient H G) :
      ∫⁻ h : H, ({q.out} : Set G).indicator 1 (h • q'.out) ∂count =
        ({q} : Set (orbitRel.Quotient H G)).indicator (1 : orbitRel.Quotient H G → ℝ≥0∞) q' := by
    have h_mk (h : H) : Quotient.mk (orbitRel H G) (h • q'.out) = q' :=
      (Quotient.sound (mem_orbit q'.out h)).trans q'.out_eq
    rw [lintegral_count]
    by_cases hq' : q' = q
    · subst hq'
      rw [tsum_eq_single 1 fun h hh ↦ indicator_of_notMem (fun h_eq ↦ hh ?_) _]
      · simp
      · simpa [Subgroup.smul_def] using h_eq
    · rw [indicator_of_notMem (by simpa using hq')]
      refine tsum_eq_zero_iff.2 fun h ↦ indicator_of_notMem (fun h_eq ↦ hq' ?_) _
      rw [← h_mk h, mem_singleton_iff.1 h_eq]
      exact q.out_eq
  have : MeasurableSMul₂ H G := measurableSMul₂_of_countable
  have h := Measure.lintegral_quotientMeasure_lintegral
    (measurePreserving_cutoffMeasure (ν := (count : Measure H)) (μ := (count : Measure G)))
    (f := ({q.out} : Set G).indicator 1) (measurable_of_countable _).aemeasurable
  simpa only [h_sum, lintegral_indicator_one hq,
    lintegral_indicator_one (measurableSet_singleton q.out), count_singleton] using h

end Countable

/-! ### Discrete subgroups -/

section SigmaCompact

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SigmaCompactSpace G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] (Γ : Subgroup G) [DiscreteTopology Γ]
  (μ : Measure G) [SMulInvariantMeasure Γ G μ]

/-- For a discrete subgroup `Γ` with counting measure and a measure `μ` on `G`, finite on compact
sets and preserved by left multiplication by `Γ`, the quotient measure on `Γ \ G` is finite on
compact sets. -/
@[to_additive /-- For a discrete additive subgroup `Γ` with counting measure and a measure `μ` on
`G`, finite on compact sets and preserved by left addition by `Γ`, the quotient measure on `Γ \ G`
is finite on compact sets. -/]
instance isFiniteMeasureOnCompacts_quotientMeasure_count [LocallyCompactSpace G]
    [IsFiniteMeasureOnCompacts μ] :
    IsFiniteMeasureOnCompacts ((count : Measure Γ).quotientMeasure μ) :=
  have : Countable Γ := Γ.countable_of_discreteTopology
  have : IsClosed (Γ : Set G) := Γ.isClosed_of_discreteTopology
  have : MeasurableSMul₂ Γ G := measurableSMul₂_of_countable
  Measure.isFiniteMeasureOnCompacts_quotientMeasure measurePreserving_cutoffMeasure

/-- For a discrete subgroup `Γ` with counting measure and an s-finite right invariant measure `μ` on
`G` preserved by left multiplication by `Γ`, the quotient measure on `Γ \ G` is right invariant. -/
@[to_additive /-- For a discrete additive subgroup `Γ` with counting measure and an s-finite right
invariant measure `μ` on `G` preserved by left addition by `Γ`, the quotient measure on `Γ \ G` is
right invariant. -/]
instance smulInvariantMeasure_quotientMeasure_count [SFinite μ] [μ.IsMulRightInvariant] :
    SMulInvariantMeasure Gᵐᵒᵖ (orbitRel.Quotient Γ G) ((count : Measure Γ).quotientMeasure μ) :=
  have : Countable Γ := Γ.countable_of_discreteTopology
  have : IsClosed (Γ : Set G) := Γ.isClosed_of_discreteTopology
  have : MeasurableSMul₂ Γ G := measurableSMul₂_of_countable
  Measure.smulInvariantMeasure_quotientMeasure measurePreserving_cutoffMeasure _

end SigmaCompact

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  (Γ : Subgroup G) [DiscreteTopology Γ] (μ : Measure G)

section Invariant

variable [SMulInvariantMeasure Γ G μ]

/-- **Agreement with Mathlib's quotient measure**: for a discrete subgroup `Γ` with counting measure
and a measure `μ` preserved by left multiplication by `Γ`, the only measure `ρ` on `Γ \ G`
satisfying `MeasureTheory.QuotientMeasureEqMeasurePreimage μ ρ` is
`Measure.count.quotientMeasure μ`. -/
@[to_additive /-- **Agreement with Mathlib's quotient measure**: for a discrete additive subgroup
`Γ` with counting measure and a measure `μ` preserved by left addition by `Γ`, the only measure `ρ`
on `Γ \ G` satisfying `MeasureTheory.AddQuotientMeasureEqMeasurePreimage μ ρ` is
`Measure.count.addQuotientMeasure μ`. -/]
theorem quotientMeasure_count_eq (ρ : Measure (orbitRel.Quotient Γ G))
    [QuotientMeasureEqMeasurePreimage μ ρ] : (count : Measure Γ).quotientMeasure μ = ρ := by
  have : Countable Γ := Γ.countable_of_discreteTopology
  have : IsClosed (Γ : Set G) := Γ.isClosed_of_discreteTopology
  have := Γ.hasFundamentalDomain_mul_left μ
  exact Measure.quotientMeasure_count_eq μ ρ

/-- For a discrete subgroup `Γ` with counting measure and a measure `μ` preserved by left
multiplication by `Γ`, the quotient measure of a set `U` of cosets is the measure of the part of a
fundamental domain over `U`. -/
@[to_additive /-- For a discrete additive subgroup `Γ` with counting measure and a measure `μ`
preserved by left addition by `Γ`, the quotient measure of a set `U` of cosets is the measure of the
part of a fundamental domain over `U`. -/]
instance quotientMeasureEqMeasurePreimage_quotientMeasure_count :
    QuotientMeasureEqMeasurePreimage μ ((count : Measure Γ).quotientMeasure μ) := by
  have : Countable Γ := Γ.countable_of_discreteTopology
  have : IsClosed (Γ : Set G) := Γ.isClosed_of_discreteTopology
  have := Γ.hasFundamentalDomain_mul_left μ
  exact Measure.quotientMeasureEqMeasurePreimage_quotientMeasure_count μ

/-- **Unfolding over a discrete subgroup**, on `Γ \ G`: `∫_{Γ \ G} ∑_γ f(γ g) = ∫_G f` for
integrable `f`, for any s-finite `μ` preserved by left multiplication by `Γ`. -/
@[to_additive /-- **Unfolding over a discrete additive subgroup**, on `Γ \ G`:
`∫_{Γ \ G} ∑_γ f(γ + g) = ∫_G f` for integrable `f`, for any s-finite `μ` preserved by left addition
by `Γ`. -/]
theorem integral_quotientMeasure_count_tsum [SFinite μ]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : G → E} (hf : Integrable f μ) :
    ∫ q, ∑' γ : Γ, f (γ * q.out) ∂(count : Measure Γ).quotientMeasure μ = ∫ g, f g ∂μ := by
  have : Countable Γ := Γ.countable_of_discreteTopology
  have : IsClosed (Γ : Set G) := Γ.isClosed_of_discreteTopology
  simpa only [Subgroup.smul_def, smul_eq_mul] using
    Measure.integral_quotientMeasure_count_tsum (H := Γ) μ hf

/-- **The invariant measure on `Γ \ G`.** Let `Γ` be a discrete subgroup of `G`, and `μ` a right
invariant measure on `G`, finite on compact sets and preserved by left multiplication by `Γ`. There
is exactly one right invariant measure `ρ` on `Γ \ G`, finite on compact sets, with
`∫_G f dμ = ∫_{Γ \ G} ∑_γ f(γ g) dρ` for every compactly supported continuous `f`. It is
`Measure.count.quotientMeasure μ`. If the modular character of `G` is trivial on `Γ`, every right
Haar measure on `G` is preserved by left multiplication by `Γ`
(`Subgroup.smulInvariantMeasure_of_le_ker_modularCharacter`). -/
@[to_additive /-- **The invariant measure on `Γ \ G`.** Let `Γ` be a discrete additive subgroup of
`G`, and `μ` a right invariant measure on `G`, finite on compact sets and preserved by left addition
by `Γ`. There is exactly one right invariant measure `ρ` on `Γ \ G`, finite on compact sets, with
`∫_G f dμ = ∫_{Γ \ G} ∑_γ f(γ + g) dρ` for every compactly supported continuous `f`. It is
`Measure.count.addQuotientMeasure μ`. -/]
theorem exists_unique_quotientMeasure_count [μ.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μ] :
    ∃! ρ : Measure (orbitRel.Quotient Γ G), IsFiniteMeasureOnCompacts ρ ∧
      SMulInvariantMeasure Gᵐᵒᵖ (orbitRel.Quotient Γ G) ρ ∧
      ∀ f : G → ℝ, Continuous f → HasCompactSupport f →
        ∫ g, f g ∂μ = ∫ q, ∑' γ : Γ, f (γ * q.out) ∂ρ := by
  have : Countable Γ := Γ.countable_of_discreteTopology
  have : IsClosed (Γ : Set G) := Γ.isClosed_of_discreteTopology
  refine ⟨(count : Measure Γ).quotientMeasure μ, ⟨inferInstance, inferInstance, fun f hf hfc ↦
    (Γ.integral_quotientMeasure_count_tsum μ (hf.integrable_of_hasCompactSupport hfc)).symm⟩,
    fun ρ ⟨_, _, hρ⟩ ↦ eq_quotientMeasure_of_integral_eq fun f hf hfc ↦ ?_⟩
  rw [hρ f hf hfc]
  simp only [Subgroup.smul_def, smul_eq_mul]
  refine integral_congr_ae <| .of_forall fun q ↦ integral_count_eq_tsum ?_
  -- `γ ↦ f (γ q)` is continuous with compact support on the closed subgroup `Γ`.
  have h_emb : Topology.IsClosedEmbedding ((↑) : Γ → G) := this.isClosedEmbedding_subtypeVal
  have h_supp : HasCompactSupport fun γ : Γ ↦ f (γ * q.out) := by
    simpa only [Function.comp_def, Homeomorph.coe_mulRight] using
      (hfc.comp_homeomorph (Homeomorph.mulRight q.out)).comp_isClosedEmbedding h_emb
  exact (by fun_prop : Continuous fun γ : Γ ↦ f (γ * q.out)).integrable_of_hasCompactSupport h_supp

end Invariant

/-- If `Γ` is a discrete subgroup of `G` with `Γ \ G` compact, then `Γ \ G` carries a nonzero finite
right invariant measure. -/
theorem exists_smulInvariantMeasure_isFiniteMeasure_ne_zero
    [CompactSpace (orbitRel.Quotient Γ G)] :
    ∃ ν : Measure (orbitRel.Quotient Γ G), SMulInvariantMeasure Gᵐᵒᵖ (orbitRel.Quotient Γ G) ν ∧
      IsFiniteMeasure ν ∧ ν ≠ 0 := by
  have : IsClosed (Γ : Set G) := Γ.isClosed_of_discreteTopology
  have : Countable Γ := Γ.countable_of_discreteTopology
  have hG := Γ.modularCharacter_eq_one_of_compactSpace
  have : (Measure.haar : Measure G).IsMulRightInvariant :=
    Measure.isMulRightInvariant_of_modularCharacter_eq_one _ <| DFunLike.congr_fun hG
  have hmod (γ : Γ) : modularCharacter (γ : G) = modularCharacter γ := by
    rw [hG, TauCeti.modularCharacter_eq_one_of_discreteTopology, one_apply]
  obtain ⟨ν, ⟨_, hν, h⟩, -⟩ := Γ.exists_unique_quotientMeasure (Measure.haar : Measure G)
    (Measure.count : Measure Γ) hmod
  refine ⟨ν, hν, inferInstance, ?_⟩
  rintro rfl
  obtain ⟨f, -, -, hf⟩ := TauCeti.exists_nonneg_tsupport_subset_integral_eq_one
    (Measure.haar : Measure G) (Filter.univ_mem (f := nhds 1))
  simpa [hf] using h f f.continuous f.hasCompactSupport

/-- Let `Γ` be a discrete subgroup of `G`. Every nonzero finite right invariant measure on `Γ \ G`
is the quotient measure of a Haar measure of `G`. -/
theorem exists_isHaarMeasure_quotientMeasureEqMeasurePreimage
    (ν : Measure (orbitRel.Quotient Γ G)) [SMulInvariantMeasure Gᵐᵒᵖ (orbitRel.Quotient Γ G) ν]
    [IsFiniteMeasure ν] [NeZero ν] :
    ∃ μ : Measure G, μ.IsHaarMeasure ∧ QuotientMeasureEqMeasurePreimage μ ν := by
  have : IsClosed (Γ : Set G) := Γ.isClosed_of_discreteTopology
  have : Countable Γ := Γ.countable_of_discreteTopology
  -- The modular character of `G` is trivial on `Γ`, hence trivial, as `ν` is finite.
  have : (Measure.haar : Measure G).IsMulRightInvariant :=
    Measure.isMulRightInvariant_of_modularCharacter_eq_one _ <| DFunLike.congr_fun <|
      MonoidHom.eq_one_of_le_ker_of_isFiniteMeasure
        TauCeti.continuous_modularCharacter.measurable (Λ := Γ) (fun γ hγ ↦ by
          rw [MonoidHom.mem_ker, Γ.modularCharacter_coe_eq_of_smulInvariantMeasure (ρ := ν) ⟨γ, hγ⟩,
            TauCeti.modularCharacter_eq_one_of_discreteTopology]) ν
  obtain ⟨c, hc⟩ := Γ.exists_eq_smul_quotientMeasure (μ := (Measure.haar : Measure G))
    (ν := (Measure.count : Measure Γ)) (ρ := ν)
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact NeZero.ne ν (by simpa using hc)
  rw [← Measure.quotientMeasure_smul_right] at hc
  refine ⟨c • Measure.haar, .smul _ (by simpa using hc0) (by simp), ?_⟩
  rw [hc]
  exact Γ.quotientMeasureEqMeasurePreimage_quotientMeasure_count _

/-- **Averaging over left translations.** Let `Γ \ G` have finite volume, let `φ : X → G` be
measurable, and let `ρ` be a probability measure on `X` such that the mass of the `t` with
`Γ φ(t) x` in a measurable set `s` is left `Γ`-invariant in `x`. Then `(t, x) ↦ Γ φ(t) x` carries
the product of `ρ` and the cutoff measure `Γ.cutoffMeasure μ` on `G`, which computes integrals over
`Γ \ G`, to the invariant measure `Measure.count.quotientMeasure μ` of `Γ \ G`. For fixed `t`, the
function `x ↦ Γ φ(t) x` need not be left `Γ`-invariant. -/
theorem measurePreserving_quotientMk_mul [μ.IsHaarMeasure] [IsFiniteMeasure (Γ.cutoffMeasure μ)]
    {X : Type*} [MeasurableSpace X] {φ : X → G} (hφ : Measurable φ) (ρ : Measure X)
    [IsProbabilityMeasure ρ]
    (hρ : ∀ s : Set (orbitRel.Quotient Γ G), MeasurableSet s → ∀ γ ∈ Γ, ∀ x : G,
      ρ {t | Quotient.mk (orbitRel Γ G) (φ t * (γ * x)) ∈ s} =
        ρ {t | Quotient.mk (orbitRel Γ G) (φ t * x) ∈ s}) :
    MeasurePreserving (fun p : X × G ↦ Quotient.mk (orbitRel Γ G) (φ p.1 * p.2))
      (ρ.prod (Γ.cutoffMeasure μ)) ((count : Measure Γ).quotientMeasure μ) := by
  have : Countable Γ := Γ.countable_of_discreteTopology
  have : IsClosed (Γ : Set G) := Γ.isClosed_of_discreteTopology
  have : MeasurableSMul₂ Γ G := measurableSMul₂_of_countable
  have := Γ.isMulRightInvariant_of_isFiniteMeasure_cutoffMeasure (μ := μ)
  let σ := Γ.cutoffMeasure μ
  let q : G → orbitRel.Quotient Γ G := Quotient.mk (orbitRel Γ G)
  have hmul : Measurable fun p : X × G ↦ q (φ p.1 * p.2) :=
    measurable_quotient_mk''.comp (by fun_prop)
  let κ : Measure (orbitRel.Quotient Γ G) := (ρ.prod σ).map fun p ↦ q (φ p.1 * p.2)
  have hκ {s} (hs : MeasurableSet s) : κ s = ∫⁻ x, ρ {t | q (φ t * x) ∈ s} ∂σ :=
    (Measure.map_apply hmul hs).trans (Measure.prod_apply_symm (hmul hs))
  -- `κ` is right invariant, because `σ` is so on left `Γ`-invariant functions
  have : SMulInvariantMeasure Gᵐᵒᵖ (orbitRel.Quotient Γ G) κ := by
    refine ⟨fun u s hs ↦ ?_⟩
    have hu (t : X) (x : G) : u • q (φ t * x) = q (φ t * (x * u.unop)) := by
      rw [orbitRel.Quotient.smul_mk, MulOpposite.smul_eq_mul_unop, mul_assoc]
    have hs' : Measurable fun x : G ↦ ρ {t | q (φ t * x) ∈ s} :=
      measurable_measure_prodMk_right (hmul hs)
    have h := (identDistrib_cutoffMeasure_mul_right (ν := (count : Measure Γ)) (μ := μ) u.unop hs'
      fun γ x ↦ hρ s hs γ γ.property x).lintegral_eq
    simpa only [hκ hs, hκ (measurable_const_smul u hs), mem_preimage, hu] using h
  -- so it is a multiple of the invariant measure, and the two measures have the same mass
  obtain ⟨c, hc⟩ := Γ.exists_eq_smul_quotientMeasure (μ := μ) (ν := count) (ρ := κ)
  have h : σ univ = c * σ univ := by
    simpa only [hκ .univ, mem_univ, ofPred_true, measure_univ, lintegral_one, smul_apply,
      quotientMeasure_apply _ _ .univ, preimage_univ, ENNReal.smul_def, smul_eq_mul] using
      congrArg (· univ) hc
  have hc1 : (c : ℝ≥0∞) = 1 :=
    (ENNReal.mul_eq_right (NeZero.ne _) (measure_ne_top σ _)).mp h.symm
  exact ⟨hmul, hc.trans (by rw [ENNReal.coe_eq_one.mp hc1, one_smul])⟩

variable [SMulInvariantMeasure Γ G μ] [μ.IsInvInvariant]

/-- **Inversion exchanges the two quotient conventions.** For a discrete subgroup `Γ` of `G` and a
measure `μ` preserved by left multiplication by `Γ` and by inversion, the homeomorphism
`Γ \ G ≃ₜ G ⧸ Γ`, `Γ g ↦ g⁻¹ Γ`, carries the quotient measure for left multiplication by `Γ` to
Mathlib's quotient measure on `G ⧸ Γ`, for right multiplication by `Γ`. -/
@[to_additive /--
**Negation exchanges the two quotient conventions.** For a discrete additive subgroup `Γ` of
`G` and a measure `μ` preserved by left addition by `Γ` and by negation, the homeomorphism
`Γ \ G ≃ₜ G ⧸ Γ`, `Γ + g ↦ -g + Γ`, carries the quotient measure for left addition by `Γ` to
Mathlib's quotient measure on `G ⧸ Γ`, for right addition by `Γ`. -/]
theorem quotientMeasureEqMeasurePreimage_map_quotientRightRelHomeomorphQuotientLeftRel :
    QuotientMeasureEqMeasurePreimage (G := Γ.op) μ
      (((count : Measure Γ).quotientMeasure μ).map
        (QuotientGroup.quotientRightRelHomeomorphQuotientLeftRel Γ)) := by
  have : Countable Γ := Γ.countable_of_discreteTopology
  have := Γ.smulInvariantMeasure_op_of_isInvInvariant μ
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
`QuotientGroup.automorphize f`, whose value at `x Γ` is `∑_γ f(x γ)`, is `∫_G f`. Here `μ` is any
s-finite measure preserved by left multiplication by `Γ` and by inversion. -/
@[to_additive /-- **Negation carries the unfolding over `Γ \ G` to that over `G ⧸ Γ`**: the integral
over `G ⧸ Γ`, for the image of the quotient measure on `Γ \ G`, of Mathlib's
`QuotientAddGroup.automorphize f`, whose value at `x + Γ` is `∑_γ f(x + γ)`, is `∫_G f`. Here `μ` is
any s-finite measure preserved by left addition by `Γ` and by negation. -/]
theorem integral_automorphize_map_quotientRightRelHomeomorphQuotientLeftRel [SFinite μ]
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
