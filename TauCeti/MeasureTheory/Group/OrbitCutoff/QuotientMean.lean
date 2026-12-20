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
import TauCeti.MeasureTheory.Measure.Count.Basic
import TauCeti.Topology.Algebra.GroupAction.Quotient

/-!
# Periodic means via orbit cutoffs

Let `G` be a second countable locally compact Hausdorff topological group with its Borel σ-algebra,
`Γ` a discrete normal subgroup with compact quotient `G ⧸ Γ`, and `μ` a left Haar measure on `G`.
The cutoff measure `Γ.cutoffMeasure μ` is finite and nonzero, and pushing it forward along the
quotient map `G → G ⧸ Γ` yields a left invariant finite measure on the compact group `G ⧸ Γ`, hence
the Haar probability measure scaled by the covolume `(Γ.cutoffMeasure μ) Set.univ`
(`Subgroup.map_mk_cutoffMeasure_eq_smul_haar`).

Consequently, for any continuous left `Γ`-invariant function `F : G → E` into a real normed space,
the average of `F` against `Γ.cutoffMeasure μ` agrees with the Haar mean `Γ.quotientMean F` over
`G ⧸ Γ` (`Subgroup.average_cutoffMeasure_eq_quotientMean`). Combining this with unfolding
(`Subgroup.integral_cutoffMeasure_tsum`), if `f : G → E` is `μ`-integrable and `F` is continuous
with `∑' γ : Γ, f (γ * x) = F x` everywhere (which automatically makes `F` left `Γ`-invariant),
then `Γ.quotientMean F = ((Γ.cutoffMeasure μ).real Set.univ)⁻¹ • ∫ x, f x ∂μ`
(`Subgroup.quotientMean_eq_inv_cutoffMeasure_smul_integral`), and equivalently
`Γ.quotientMean F = (MeasureTheory.covolume Γ G μ).toReal⁻¹ • ∫ x, f x ∂μ`
(`Subgroup.quotientMean_eq_inv_covolume_smul_integral`).

Every result has an additive version (`AddSubgroup.average_cutoffMeasure_eq_quotientMean`,
`AddSubgroup.quotientMean_eq_inv_cutoffMeasure_smul_integral`,
`AddSubgroup.quotientMean_eq_inv_addCovolume_smul_integral`), which gives the periodic-mean formula
for a discrete cocompact subgroup of a second countable locally compact abelian group.

## Main results

* `Subgroup.isFiniteMeasure_cutoffMeasure_of_compactSpace`: a discrete subgroup with compact
  quotient has finite cutoff measure.
* `Subgroup.map_mk_cutoffMeasure_eq_smul_haar`: pushing `Γ.cutoffMeasure μ` to `G ⧸ Γ` gives
  `Γ.cutoffMeasure μ Set.univ • ν` for any Haar probability measure `ν` on `G ⧸ Γ`.
* `Subgroup.integral_cutoffMeasure_eq_measureReal_smul_quotientMean` and
  `Subgroup.average_cutoffMeasure_eq_quotientMean`: the integral and average of a continuous
  `Γ`-invariant function against `Γ.cutoffMeasure μ` recover `Γ.quotientMean F`.
* `Subgroup.quotientMean_eq_inv_cutoffMeasure_smul_integral` and
  `Subgroup.quotientMean_eq_inv_covolume_smul_integral`: the periodic-mean formula for the
  periodisation `F x = ∑' γ : Γ, f (γ * x)` of an integrable function `f`.

## Attribution

Adapted from `New.average_quotMeasure_eq_quotMean` and `New.quotMean_tsum_eq_integral` in
`src/Lib/Adelic/QuotientMeasure/Basic.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) (commit `72fead1`, Apache 2.0,
Copyright 2026 Anthropic, PBC), generalized here from `ℂ`-valued functions on abelian groups to
normed-space-valued functions on arbitrary second countable locally compact groups with a discrete
normal cocompact subgroup, with additive versions via `@[to_additive]`.
-/

public section

open MeasureTheory Measure Set
open scoped Pointwise

namespace Subgroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  (Γ : Subgroup G) [DiscreteTopology Γ] [CompactSpace (G ⧸ Γ)]
  (μ : Measure G) [μ.IsHaarMeasure]

/-- **A discrete subgroup with compact quotient has finite cutoff measure.** -/
@[to_additive /-- **A discrete additive subgroup with compact quotient has finite cutoff
measure.** -/]
theorem isFiniteMeasure_cutoffMeasure_of_compactSpace : IsFiniteMeasure (Γ.cutoffMeasure μ) := by
  obtain ⟨K, hK, hKΓ⟩ :=
    (QuotientGroup.compactSpace_iff_exists_isCompact_mul_eq_univ (Γ := Γ)).mp inferInstance
  refine Γ.isFiniteMeasure_cutoffMeasure_of_isCompact hK.inv (eq_univ_of_forall fun x ↦ ?_)
  obtain ⟨k, hk, γ, hγ, hkx⟩ := hKΓ.ge (mem_univ x⁻¹)
  refine ⟨γ⁻¹, Γ.inv_mem hγ, k⁻¹, Set.inv_mem_inv.mpr hk, ?_⟩
  dsimp only at hkx ⊢
  rw [← mul_inv_rev, hkx, inv_inv]

variable [Γ.Normal]

/-- **Pushing the cutoff measure to the compact quotient recovers Haar measure.** For a discrete
normal subgroup `Γ` with compact quotient `G ⧸ Γ` and any Haar probability measure `ν` on `G ⧸ Γ`,
the pushforward of `Γ.cutoffMeasure μ` along `QuotientGroup.mk` is
`Γ.cutoffMeasure μ Set.univ • ν`. -/
@[to_additive map_mk_cutoffMeasure_eq_smul_haar /-- **Pushing the cutoff measure to the compact
quotient recovers additive Haar measure.** For a discrete normal additive subgroup `Γ` with compact
quotient `G ⧸ Γ` and any additive Haar probability measure `ν` on `G ⧸ Γ`, the pushforward of
`Γ.cutoffMeasure μ` along `QuotientAddGroup.mk` is `Γ.cutoffMeasure μ Set.univ • ν`. -/]
theorem map_mk_cutoffMeasure_eq_smul_haar [MeasurableSpace (G ⧸ Γ)] [BorelSpace (G ⧸ Γ)]
    (ν : Measure (G ⧸ Γ)) [ν.IsHaarMeasure] [IsProbabilityMeasure ν] :
    (Γ.cutoffMeasure μ).map (QuotientGroup.mk : G → G ⧸ Γ) = Γ.cutoffMeasure μ Set.univ • ν := by
  have : Countable Γ := Γ.countable_of_discreteTopology
  have : MeasurableSMul₂ Γ G := measurableSMul₂_of_countable
  have hmk : Measurable (QuotientGroup.mk : G → G ⧸ Γ) := QuotientGroup.continuous_mk.measurable
  set m : Measure (G ⧸ Γ) := (Γ.cutoffMeasure μ).map QuotientGroup.mk with hm
  have htranslate (a : G) :
      (Γ.cutoffMeasure μ).map (fun x : G ↦ (QuotientGroup.mk (a * x) : G ⧸ Γ)) = m := by
    let e : Γ ≃ Γ :=
      { toFun := fun γ ↦ ⟨a * γ * a⁻¹, Subgroup.Normal.conj_mem _ γ.property a⟩
        invFun := fun γ ↦ ⟨a⁻¹ * γ * a, by
          simpa using Subgroup.Normal.conj_mem _ γ.property a⁻¹⟩
        left_inv := fun γ ↦ Subtype.ext (by simp [mul_assoc])
        right_inv := fun γ ↦ Subtype.ext (by simp [mul_assoc]) }
    have hequiv (γ : Γ) (x : G) : a * (γ • x) = e γ • (a * x) := by
      simp only [Subgroup.smul_def, smul_eq_mul, e, Equiv.coe_fn_mk, mul_assoc, inv_mul_cancel_left]
    have hinv (γ : Γ) (x : G) :
        (QuotientGroup.mk (γ • x) : G ⧸ Γ) = QuotientGroup.mk x := by
      rw [QuotientGroup.eq]
      simpa [Subgroup.smul_def, mul_assoc] using
        Subgroup.Normal.conj_mem _ (Γ.inv_mem γ.property) x⁻¹
    exact (identDistrib_cutoffMeasure_comp e.measurePreserving_count
      (measurePreserving_mul_left μ a) hequiv hmk hinv).map_eq
  have hm_inv : m.IsMulLeftInvariant :=
    ⟨QuotientGroup.mk_surjective.forall.2 fun a ↦
      (Measure.map_map (measurable_const_mul _) hmk).trans (htranslate a)⟩
  have : IsFiniteMeasure (Γ.cutoffMeasure μ) := Γ.isFiniteMeasure_cutoffMeasure_of_compactSpace μ
  have : IsFiniteMeasure m := Measure.isFiniteMeasure_map _ _
  have hm_univ : m Set.univ = Γ.cutoffMeasure μ Set.univ := by
    rw [hm, Measure.map_apply hmk MeasurableSet.univ, Set.preimage_univ]
  have hm_eq : m = m Set.univ • haarMeasure ⊤ := by
    simpa [haarMeasure_self] using haarMeasure_unique m ⊤
  rw [hm_eq, hm_univ, isHaarMeasure_eq_of_isProbabilityMeasure ν (haarMeasure ⊤)]

/-- **The integral against the cutoff measure is the covolume times the quotient mean.** For a
continuous left `Γ`-invariant function `F` into a real normed space,
`∫ x, F x ∂Γ.cutoffMeasure μ = (Γ.cutoffMeasure μ).real Set.univ • Γ.quotientMean F`. -/
@[to_additive integral_cutoffMeasure_eq_measureReal_smul_quotientMean /-- **The integral against the
cutoff measure is the covolume times the quotient mean.** For a continuous left `Γ`-invariant
function `F` into a real normed space,
`∫ x, F x ∂Γ.cutoffMeasure μ = (Γ.cutoffMeasure μ).real Set.univ • Γ.quotientMean F`. -/]
theorem integral_cutoffMeasure_eq_measureReal_smul_quotientMean
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : G → E}
    (hF : Continuous F) (hF_inv : ∀ γ ∈ Γ, ∀ x, F (γ * x) = F x) :
    ∫ x, F x ∂Γ.cutoffMeasure μ = (Γ.cutoffMeasure μ).real Set.univ • Γ.quotientMean F := by
  let : MeasurableSpace (G ⧸ Γ) := borel _
  have : BorelSpace (G ⧸ Γ) := ⟨rfl⟩
  have hmk : Measurable (QuotientGroup.mk : G → G ⧸ Γ) := QuotientGroup.continuous_mk.measurable
  have hF_right (x : G) (γ : G) (hγ : γ ∈ Γ) : F (x * γ) = F x := by
    have hconj : x * γ * x⁻¹ ∈ Γ := Subgroup.Normal.conj_mem γ hγ x
    simpa [mul_assoc] using hF_inv (x * γ * x⁻¹) hconj x
  have hout : Continuous fun q : G ⧸ Γ ↦ F q.out := QuotientGroup.continuous_apply_out hF hF_right
  calc ∫ x, F x ∂Γ.cutoffMeasure μ
      = ∫ x, F (QuotientGroup.mk x : G ⧸ Γ).out ∂Γ.cutoffMeasure μ := by
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        obtain ⟨⟨γ, hγ⟩, hmk_out⟩ := QuotientGroup.mk_out_eq_mul Γ x
        dsimp only
        rw [hmk_out, hF_right x γ hγ]
    _ = ∫ q : G ⧸ Γ, F q.out ∂(Γ.cutoffMeasure μ).map QuotientGroup.mk :=
        (integral_map hmk.aemeasurable hout.aestronglyMeasurable).symm
    _ = (Γ.cutoffMeasure μ).real Set.univ • Γ.quotientMean F := by
        rw [Γ.map_mk_cutoffMeasure_eq_smul_haar μ (haarMeasure ⊤), integral_smul_measure,
          ← Measure.real_def, Γ.quotientMean_eq_integral_out (haarMeasure ⊤)]

/-- **The average against the cutoff measure is the quotient mean.** For a continuous left
`Γ`-invariant function `F` into a real normed space,
`⨍ x, F x ∂Γ.cutoffMeasure μ = Γ.quotientMean F`. -/
@[to_additive /-- **The average against the cutoff measure is the quotient mean.** For a continuous
left `Γ`-invariant function `F` into a real normed space,
`⨍ x, F x ∂Γ.cutoffMeasure μ = Γ.quotientMean F`. -/]
theorem average_cutoffMeasure_eq_quotientMean
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : G → E}
    (hF : Continuous F) (hF_inv : ∀ γ ∈ Γ, ∀ x, F (γ * x) = F x) :
    ⨍ x, F x ∂Γ.cutoffMeasure μ = Γ.quotientMean F := by
  have : IsFiniteMeasure (Γ.cutoffMeasure μ) := Γ.isFiniteMeasure_cutoffMeasure_of_compactSpace μ
  rw [average_eq, Γ.integral_cutoffMeasure_eq_measureReal_smul_quotientMean μ hF hF_inv,
    inv_smul_smul₀ (measureReal_univ_ne_zero)]

/-- **Periodic means via orbit cutoffs.** If `f : G → E` is integrable for a left Haar measure `μ`
and `F : G → E` is continuous with `∑' γ : Γ, f (γ * x) = F x` everywhere, then the Haar mean of
`F` over `G ⧸ Γ` is `((Γ.cutoffMeasure μ).real Set.univ)⁻¹ • ∫ x, f x ∂μ`. -/
@[to_additive quotientMean_eq_inv_cutoffMeasure_smul_integral /-- **Periodic means via additive
orbit cutoffs.** If `f : G → E` is integrable for a left additive Haar measure `μ` and `F : G → E`
is continuous with `∑' γ : Γ, f (γ + x) = F x` everywhere, then the Haar mean of `F` over `G ⧸ Γ`
is `((Γ.cutoffMeasure μ).real Set.univ)⁻¹ • ∫ x, f x ∂μ`. -/]
theorem quotientMean_eq_inv_cutoffMeasure_smul_integral
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {f F : G → E}
    (hf : Integrable f μ) (hF : Continuous F) (hsum : ∀ x : G, ∑' γ : Γ, f (γ * x) = F x) :
    Γ.quotientMean F = ((Γ.cutoffMeasure μ).real Set.univ)⁻¹ • ∫ x, f x ∂μ := by
  have hF_inv (γ : G) (hγ : γ ∈ Γ) (x : G) : F (γ * x) = F x := by
    rw [← hsum (γ * x), ← hsum x]
    simpa only [Equiv.coe_mulRight, Subgroup.coe_mul, mul_assoc] using
      (Equiv.mulRight (⟨γ, hγ⟩ : Γ)).tsum_eq (fun δ : Γ ↦ f ((δ : G) * x))
  have hunfold : ∫ x, F x ∂Γ.cutoffMeasure μ = ∫ x, f x ∂μ := by
    simpa only [hsum] using (Γ.integral_cutoffMeasure_tsum hf).2
  rw [← Γ.average_cutoffMeasure_eq_quotientMean μ hF hF_inv, average_eq, hunfold]

/-- **Periodic means via covolume.** Under the hypotheses of
`Subgroup.quotientMean_eq_inv_cutoffMeasure_smul_integral`, if `Γ` has a fundamental domain for `μ`
(automatic for left multiplication via `Subgroup.hasFundamentalDomain_mul_left`), then
`Γ.quotientMean F = (MeasureTheory.covolume Γ G μ).toReal⁻¹ • ∫ x, f x ∂μ`. -/
@[to_additive quotientMean_eq_inv_addCovolume_smul_integral /-- **Periodic means via additive
covolume.** Under the hypotheses of `AddSubgroup.quotientMean_eq_inv_cutoffMeasure_smul_integral`,
if `Γ` has an additive fundamental domain for `μ`, then
`Γ.quotientMean F = (MeasureTheory.addCovolume Γ G μ).toReal⁻¹ • ∫ x, f x ∂μ`. -/]
theorem quotientMean_eq_inv_covolume_smul_integral [HasFundamentalDomain Γ G μ]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {f F : G → E}
    (hf : Integrable f μ) (hF : Continuous F) (hsum : ∀ x : G, ∑' γ : Γ, f (γ * x) = F x) :
    Γ.quotientMean F = (MeasureTheory.covolume Γ G μ).toReal⁻¹ • ∫ x, f x ∂μ := by
  have : Countable Γ := Γ.countable_of_discreteTopology
  have : MeasurableSMul₂ Γ G := measurableSMul₂_of_countable
  rw [Γ.quotientMean_eq_inv_cutoffMeasure_smul_integral μ hf hF hsum, Measure.real_def,
    Subgroup.cutoffMeasure, cutoffMeasure_univ_eq_covolume]

end Subgroup
