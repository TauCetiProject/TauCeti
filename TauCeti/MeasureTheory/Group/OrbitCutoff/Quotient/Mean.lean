/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Average
public import TauCeti.MeasureTheory.Group.OrbitCutoff.Discrete
public import TauCeti.MeasureTheory.Measure.Haar.Quotient
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Group.Action
import TauCeti.MeasureTheory.Group.FundamentalDomain.Discrete
import TauCeti.MeasureTheory.Group.Measure
import TauCeti.MeasureTheory.Group.QuotientGroup
import TauCeti.MeasureTheory.Measure.Count.Basic

/-!
# Periodic means via orbit cutoffs

Let `G` be a second countable locally compact Hausdorff topological group with its Borel σ-algebra,
`Γ` a discrete normal subgroup with compact quotient `G ⧸ Γ`, and `μ` a left Haar measure on `G`.
The cutoff measure `Γ.cutoffMeasure μ` is finite and nonzero, and pushing it forward along the
quotient map `G → G ⧸ Γ` yields a left invariant finite measure on the compact group `G ⧸ Γ`, hence
the Haar probability measure scaled by the covolume `(Γ.cutoffMeasure μ) Set.univ`
(`Subgroup.map_mk_cutoffMeasure_eq_smul_haar`, which infers compactness of `G ⧸ Γ` from any Haar
probability measure `ν`).

Consequently, for any left `Γ`-invariant function `F : G → E` into a real normed space (with no
continuity, measurability, or completeness assumptions), the average of `F` against
`Γ.cutoffMeasure μ` agrees with the Haar mean `Γ.quotientMean F` over `G ⧸ Γ`
(`Subgroup.average_cutoffMeasure_eq_quotientMean`). Combining this with unfolding
(`Subgroup.integral_cutoffMeasure_tsum`), if `f : G → E` is `μ`-integrable with
`∑' γ : Γ, f (γ * x) = F x` everywhere (which automatically makes `F` left `Γ`-invariant), then
`Γ.quotientMean F = ((Γ.cutoffMeasure μ).real Set.univ)⁻¹ • ∫ x, f x ∂μ`
(`Subgroup.quotientMean_eq_inv_cutoffMeasure_smul_integral`), and equivalently
`Γ.quotientMean F = (MeasureTheory.covolume Γ G μ).toReal⁻¹ • ∫ x, f x ∂μ`
(`Subgroup.quotientMean_eq_inv_covolume_smul_integral`).

Every result has an additive version (`AddSubgroup.map_mk_cutoffMeasure_eq_smul_addHaar`,
`AddSubgroup.integral_cutoffMeasure_eq_measureReal_smul_quotientMean`,
`AddSubgroup.average_cutoffMeasure_eq_quotientMean`,
`AddSubgroup.quotientMean_eq_inv_cutoffMeasure_smul_integral`,
`AddSubgroup.quotientMean_eq_inv_addCovolume_smul_integral`), which gives the periodic-mean formula
for a discrete cocompact subgroup of a second countable locally compact abelian group.

## Main results

* `Subgroup.map_mk_cutoffMeasure_eq_smul_haar`: pushing `Γ.cutoffMeasure μ` to `G ⧸ Γ` gives
  `Γ.cutoffMeasure μ Set.univ • ν` for any Haar probability measure `ν` on `G ⧸ Γ`.
* `Subgroup.integral_cutoffMeasure_eq_measureReal_smul_quotientMean` and
  `Subgroup.average_cutoffMeasure_eq_quotientMean`: the integral and average of any
  `Γ`-invariant function against `Γ.cutoffMeasure μ` recover `Γ.quotientMean F`.
* `Subgroup.quotientMean_eq_inv_cutoffMeasure_smul_integral` and
  `Subgroup.quotientMean_eq_inv_covolume_smul_integral`: the periodic-mean formula for the
  periodisation `F x = ∑' γ : Γ, f (γ * x)` of an integrable function `f`.

## Attribution

Adapted from `New.average_quotMeasure_eq_quotMean` and `New.quotMean_tsum_eq_integral` in
`src/Lib/Adelic/QuotientMeasure/Basic.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) (commit `72fead1`, Apache 2.0,
Copyright 2026 Anthropic, PBC), generalized here from continuous `ℂ`-valued functions on abelian
groups to arbitrary normed-space-valued functions (without continuity, measurability, or
completeness assumptions) on arbitrary second countable locally compact groups with a discrete
normal cocompact subgroup, with additive versions via `@[to_additive]`.
-/

public section

open MeasureTheory Measure Set TopologicalSpace
open scoped Pointwise

namespace Subgroup

section MapMk

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  (Γ : Subgroup G) [DiscreteTopology Γ] [Γ.Normal]
  (μ : Measure G) [μ.IsHaarMeasure]

/-- **Pushing the cutoff measure to the compact quotient recovers Haar measure.** For a discrete
normal subgroup `Γ` and any Haar probability measure `ν` on `G ⧸ Γ` (which forces `G ⧸ Γ` to be
compact), the pushforward of `Γ.cutoffMeasure μ` along `QuotientGroup.mk` is
`Γ.cutoffMeasure μ Set.univ • ν`. -/
@[to_additive map_mk_cutoffMeasure_eq_smul_addHaar /-- **Pushing the cutoff measure to the compact
quotient recovers additive Haar measure.** For a discrete normal additive subgroup `Γ` and any
additive Haar probability measure `ν` on `G ⧸ Γ` (which forces `G ⧸ Γ` to be compact), the
pushforward of `Γ.cutoffMeasure μ` along `QuotientAddGroup.mk` is
`Γ.cutoffMeasure μ Set.univ • ν`. -/]
theorem map_mk_cutoffMeasure_eq_smul_haar [MeasurableSpace (G ⧸ Γ)] [BorelSpace (G ⧸ Γ)]
    (ν : Measure (G ⧸ Γ)) [ν.IsHaarMeasure] [IsProbabilityMeasure ν] :
    (Γ.cutoffMeasure μ).map (QuotientGroup.mk : G → G ⧸ Γ) = Γ.cutoffMeasure μ Set.univ • ν := by
  have : CompactSpace (G ⧸ Γ) := ν.compactSpace_of_isMulLeftInvariant_of_isFiniteMeasure
  have : Countable Γ := Γ.countable_of_discreteTopology
  have : MeasurableSMul₂ Γ G := measurableSMul₂_of_countable
  have hmk : Measurable (QuotientGroup.mk : G → G ⧸ Γ) := QuotientGroup.continuous_mk.measurable
  set m : Measure (G ⧸ Γ) := (Γ.cutoffMeasure μ).map QuotientGroup.mk with hm
  have htranslate (a : G) :
      (Γ.cutoffMeasure μ).map (fun x : G ↦ (QuotientGroup.mk (a * x) : G ⧸ Γ)) = m := by
    let e : Γ ≃* Γ :=
      ((MulAut.conj a).subgroupMap Γ).trans (.subgroupCongr (Subgroup.Normal.map_conj_eq Γ a))
    have hequiv (γ : Γ) (x : G) : a * (γ • x) = e γ • (a * x) := by
      simp [Subgroup.smul_def, e, mul_assoc]
    have hinv (γ : Γ) (x : G) :
        (QuotientGroup.mk (γ • x) : G ⧸ Γ) = QuotientGroup.mk x := by
      rw [QuotientGroup.eq]
      simpa [Subgroup.smul_def, mul_assoc] using
        Subgroup.Normal.conj_mem _ (Γ.inv_mem γ.property) x⁻¹
    exact (identDistrib_cutoffMeasure_comp e.toEquiv.measurePreserving_count
      (measurePreserving_mul_left μ a) hequiv hmk hinv).map_eq
  have hm_inv : m.IsMulLeftInvariant :=
    ⟨QuotientGroup.mk_surjective.forall.2 fun a ↦
      (Measure.map_map (measurable_const_mul _) hmk).trans (htranslate a)⟩
  have : IsFiniteMeasure m := Measure.isFiniteMeasure_map _ _
  have hm_univ : m Set.univ = Γ.cutoffMeasure μ Set.univ := by
    rw [hm, Measure.map_apply hmk MeasurableSet.univ, Set.preimage_univ]
  have hm_eq : m = m Set.univ • haarMeasure ⊤ := by
    simpa [haarMeasure_self] using haarMeasure_unique m ⊤
  rw [hm_eq, hm_univ, isHaarMeasure_eq_of_isProbabilityMeasure ν (haarMeasure ⊤)]

end MapMk

section QuotientMean

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  (Γ : Subgroup G) [DiscreteTopology Γ] [CompactSpace (G ⧸ Γ)] [Γ.Normal]
  (μ : Measure G) [μ.IsHaarMeasure]

/-- **The integral against the cutoff measure is the covolume times the quotient mean.** For any
left `Γ`-invariant function `F` into a real normed space,
`∫ x, F x ∂Γ.cutoffMeasure μ = (Γ.cutoffMeasure μ).real Set.univ • Γ.quotientMean F`. -/
@[to_additive integral_cutoffMeasure_eq_measureReal_smul_quotientMean /-- **The integral against the
cutoff measure is the covolume times the quotient mean.** For any left `Γ`-invariant function `F`
into a real normed space,
`∫ x, F x ∂Γ.cutoffMeasure μ = (Γ.cutoffMeasure μ).real Set.univ • Γ.quotientMean F`. -/]
theorem integral_cutoffMeasure_eq_measureReal_smul_quotientMean
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : G → E}
    (hF_inv : ∀ γ ∈ Γ, ∀ x, F (γ * x) = F x) :
    ∫ x, F x ∂Γ.cutoffMeasure μ = (Γ.cutoffMeasure μ).real Set.univ • Γ.quotientMean F := by
  let _ : MeasurableSpace (G ⧸ Γ) := borel (G ⧸ Γ)
  have : BorelSpace (G ⧸ Γ) := ⟨rfl⟩
  have : Countable Γ := Γ.countable_of_discreteTopology
  have hmk : Measurable (QuotientGroup.mk : G → G ⧸ Γ) := QuotientGroup.continuous_mk.measurable
  have hF_right : ∀ x, ∀ γ ∈ Γ, F (x * γ) = F x := fun x γ hγ ↦ by
    have hconj : x * γ * x⁻¹ ∈ Γ := Subgroup.Normal.conj_mem _ hγ x
    simpa [mul_assoc] using hF_inv (x * γ * x⁻¹) hconj x
  have hF_eq : F = (fun q : G ⧸ Γ ↦ F q.out) ∘ QuotientGroup.mk :=
    funext fun x ↦ (QuotientGroup.apply_out_mk hF_right x).symm
  have hmap := Γ.map_mk_cutoffMeasure_eq_smul_haar μ (haarMeasure (⊤ : PositiveCompacts (G ⧸ Γ)))
  by_cases hF_meas : AEStronglyMeasurable F (Γ.cutoffMeasure μ)
  · have hg_meas : AEStronglyMeasurable (fun q : G ⧸ Γ ↦ F q.out)
        ((Γ.cutoffMeasure μ).map QuotientGroup.mk) :=
      QuotientGroup.aestronglyMeasurable_of_comp_mk Γ (hF_eq ▸ hF_meas)
    rw [Γ.quotientMean_eq_integral_out (haarMeasure (⊤ : PositiveCompacts (G ⧸ Γ))),
      Measure.real_def, ← integral_smul_measure, ← hmap, integral_map hmk.aemeasurable hg_meas]
    exact integral_congr_ae (.of_forall fun x ↦ (QuotientGroup.apply_out_mk hF_right x).symm)
  · have hg_not : ¬ AEStronglyMeasurable (fun q : G ⧸ Γ ↦ F q.out)
        (haarMeasure (⊤ : PositiveCompacts (G ⧸ Γ))) := fun hg ↦
      hF_meas (hF_eq ▸ hg.comp_quasiMeasurePreserving
        ⟨hmk.aemeasurable, hmap ▸ Measure.AbsolutelyContinuous.rfl.smul_left _⟩)
    rw [Γ.quotientMean_eq_integral_out (haarMeasure (⊤ : PositiveCompacts (G ⧸ Γ))),
      integral_undef (mt Integrable.aestronglyMeasurable hF_meas),
      integral_undef (mt Integrable.aestronglyMeasurable hg_not), smul_zero]

/-- **The average against the cutoff measure is the quotient mean.** For any left `Γ`-invariant
function `F` into a real normed space, `⨍ x, F x ∂Γ.cutoffMeasure μ = Γ.quotientMean F`. -/
@[to_additive /-- **The average against the cutoff measure is
the quotient mean.** For any left `Γ`-invariant function `F` into a real normed space,
`⨍ x, F x ∂Γ.cutoffMeasure μ = Γ.quotientMean F`. -/]
theorem average_cutoffMeasure_eq_quotientMean
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : G → E}
    (hF_inv : ∀ γ ∈ Γ, ∀ x, F (γ * x) = F x) :
    ⨍ x, F x ∂Γ.cutoffMeasure μ = Γ.quotientMean F := by
  have huniv_ne : (Γ.cutoffMeasure μ).real Set.univ ≠ 0 := by
    rw [Measure.real_def]
    exact ENNReal.toReal_ne_zero.mpr ⟨measure_univ_ne_zero.mpr (NeZero.ne _), measure_ne_top _ _⟩
  rw [average_eq, Γ.integral_cutoffMeasure_eq_measureReal_smul_quotientMean μ hF_inv,
    inv_smul_smul₀ huniv_ne]

/-- **Periodic mean formula in terms of the cutoff measure.** If `f : G → E` is `μ`-integrable and
`∑' γ : Γ, f (γ * x) = F x` for every `x : G`, then
`Γ.quotientMean F = ((Γ.cutoffMeasure μ).real Set.univ)⁻¹ • ∫ x, f x ∂μ`. -/
@[to_additive quotientMean_eq_inv_cutoffMeasure_smul_integral /-- **Periodic mean formula in terms
of the cutoff measure.** If `f : G → E` is `μ`-integrable and `∑' γ : Γ, f (γ + x) = F x` for
every `x : G`, then `Γ.quotientMean F = ((Γ.cutoffMeasure μ).real Set.univ)⁻¹ • ∫ x, f x ∂μ`. -/]
theorem quotientMean_eq_inv_cutoffMeasure_smul_integral
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f F : G → E}
    (hf : Integrable f μ) (hsum : ∀ x, ∑' γ : Γ, f (γ * x) = F x) :
    Γ.quotientMean F = ((Γ.cutoffMeasure μ).real Set.univ)⁻¹ • ∫ x, f x ∂μ := by
  by_cases hE : CompleteSpace E
  · have hF_inv : ∀ γ ∈ Γ, ∀ x, F (γ * x) = F x := fun γ hγ x ↦ by
      rw [← hsum (γ * x), ← hsum x]
      simpa [mul_assoc] using (Equiv.mulRight (⟨γ, hγ⟩ : Γ)).tsum_eq (fun δ : Γ ↦ f (δ * x))
    rw [← Γ.average_cutoffMeasure_eq_quotientMean μ hF_inv, average_eq]
    congr 1
    simpa [hsum] using (Γ.integral_cutoffMeasure_tsum hf).2
  · rw [Γ.quotientMean_def, integral_of_not_completeSpace hE, integral_of_not_completeSpace hE,
      smul_zero]

/-- **Periodic mean formula in terms of the covolume.** If `f : G → E` is `μ`-integrable and
`∑' γ : Γ, f (γ * x) = F x` for every `x : G`, then
`Γ.quotientMean F = (MeasureTheory.covolume Γ G μ).toReal⁻¹ • ∫ x, f x ∂μ`. -/
@[to_additive quotientMean_eq_inv_addCovolume_smul_integral /-- **Periodic mean formula in terms of
the additive covolume.** If `f : G → E` is `μ`-integrable and `∑' γ : Γ, f (γ + x) = F x` for
every `x : G`, then
`Γ.quotientMean F = (MeasureTheory.addCovolume Γ G μ).toReal⁻¹ • ∫ x, f x ∂μ`. -/]
theorem quotientMean_eq_inv_covolume_smul_integral
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f F : G → E}
    (hf : Integrable f μ) (hsum : ∀ x, ∑' γ : Γ, f (γ * x) = F x) :
    Γ.quotientMean F = (MeasureTheory.covolume Γ G μ).toReal⁻¹ • ∫ x, f x ∂μ := by
  have : Countable Γ := Γ.countable_of_discreteTopology
  have : MeasurableSMul₂ Γ G := measurableSMul₂_of_countable
  have : HasFundamentalDomain Γ G μ := Γ.hasFundamentalDomain_mul_left μ
  rw [Γ.quotientMean_eq_inv_cutoffMeasure_smul_integral μ hf hsum, Measure.real_def,
    Subgroup.cutoffMeasure, MeasureTheory.cutoffMeasure_univ_eq_covolume]

end QuotientMean

end Subgroup
