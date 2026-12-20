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
import TauCeti.MeasureTheory.Constructions.BorelSpace.Basic
import TauCeti.MeasureTheory.Group.Action
import TauCeti.MeasureTheory.Group.FundamentalDomain.Discrete
import TauCeti.MeasureTheory.Group.Measure
import TauCeti.MeasureTheory.Measure.Count.Basic
import TauCeti.Topology.Algebra.Group.Quotient.Covering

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

Every result has an additive version (`AddSubgroup.map_mk_cutoffMeasure_eq_smul_haar`,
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
@[to_additive map_mk_cutoffMeasure_eq_smul_haar /-- **Pushing the cutoff measure to the compact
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
  have : IsFiniteMeasure (Γ.cutoffMeasure μ) := Γ.isFiniteMeasure_cutoffMeasure_of_compactSpace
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

/-- The quotient map `G → G ⧸ Γ` by a discrete subgroup is a local homeomorphism. -/
@[to_additive]
private theorem isLocalHomeomorph_mk
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (Γ : Subgroup G) [DiscreteTopology Γ] :
    IsLocalHomeomorph (QuotientGroup.mk : G → G ⧸ Γ) := by
  have hbot_inj : Function.Injective (QuotientGroup.mk : G → G ⧸ (⊥ : Subgroup G)) :=
    fun x y h ↦ by simpa [QuotientGroup.eq, inv_mul_eq_one] using h
  have hbot_loc : IsLocalHomeomorph (QuotientGroup.mk : G → G ⧸ (⊥ : Subgroup G)) :=
    (Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap QuotientGroup.continuous_mk hbot_inj
      (QuotientGroup.isOpenMap_coe (N := ⊥))).isLocalHomeomorph
  exact (Subgroup.isLocalHomeomorph_quotientMapOfLE (bot_le : (⊥ : Subgroup G) ≤ Γ)
    (isOpen_discrete _)).comp hbot_loc

omit [CompactSpace (G ⧸ Γ)] in
/-- Descent of `AEStronglyMeasurable` along `QuotientGroup.mk` for a countable discrete normal
subgroup, using a Borel section of the local homeomorphism `QuotientGroup.mk` and countable
left-shift covering of the complement of the `Γ`-invariant core of a null exceptional set. -/
@[to_additive]
private theorem aestronglyMeasurable_of_comp_mk {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace (G ⧸ Γ)] [BorelSpace (G ⧸ Γ)] {σ : Measure G} {g : G ⧸ Γ → E}
    (hg : AEStronglyMeasurable (g ∘ (QuotientGroup.mk : G → G ⧸ Γ)) σ) :
    AEStronglyMeasurable g (σ.map (QuotientGroup.mk : G → G ⧸ Γ)) := by
  classical
  have : Countable Γ := Γ.countable_of_discreteTopology
  set π : G → G ⧸ Γ := QuotientGroup.mk
  have hπ_meas : Measurable π := QuotientGroup.continuous_mk.measurable
  obtain ⟨s, hs_meas, hs_ri⟩ :=
    (Γ.isLocalHomeomorph_mk).exists_measurable_rightInverse QuotientGroup.mk_surjective
  obtain ⟨h, hh_meas, hh_ae⟩ := hg
  obtain ⟨S, hSN, hS_meas, hS_null⟩ := exists_measurable_superset_of_null (ae_iff.mp hh_ae)
  set S₀ : Set G := ⋂ γ : Γ, (fun x : G ↦ (γ : G) * x) ⁻¹' S
  have hS₀_meas : MeasurableSet S₀ :=
    MeasurableSet.iInter fun γ ↦ hS_meas.preimage (measurable_const_mul (γ : G))
  have hS₀_inv (γ : Γ) (x : G) : (γ : G) * x ∈ S₀ ↔ x ∈ S₀ := by
    simp only [S₀, Set.mem_iInter, Set.mem_preimage]
    exact ⟨fun hx δ ↦ by simpa [mul_assoc] using hx (δ * γ⁻¹),
      fun hx δ ↦ by simpa [mul_assoc] using hx (δ * γ)⟩
  obtain ⟨e, he⟩ := exists_surjective_nat Γ
  have hP (x : G) : ∃ n : ℕ, x ∈ S₀ ∨ (e n : G) * x ∉ S := by
    by_cases hx : x ∈ S₀
    · exact ⟨0, Or.inl hx⟩
    · simp only [S₀, Set.mem_iInter, Set.mem_preimage, not_forall] at hx
      obtain ⟨γ, hγ⟩ := hx
      obtain ⟨n, rfl⟩ := he γ
      exact ⟨n, Or.inr hγ⟩
  let f : G → G := fun x ↦ (e (Nat.find (hP x)) : G) * x
  have hf_meas : Measurable f :=
    Measurable.find (fun n ↦ measurable_const_mul (e n : G))
      (fun n ↦ hS₀_meas.union (hS_meas.preimage (measurable_const_mul (e n : G))).compl) hP
  refine ⟨h ∘ f ∘ s, hh_meas.comp_measurable (hf_meas.comp hs_meas), ?_⟩
  have hpre : π ⁻¹' (s ⁻¹' S₀) ⊆ S₀ := fun x hx ↦ by
    have hmem : s (π x) * x⁻¹ ∈ Γ := by
      have hq : x⁻¹ * s (π x) ∈ Γ := QuotientGroup.eq.mp (hs_ri (π x)).symm
      simpa [mul_assoc] using Subgroup.Normal.conj_mem _ hq x
    have hmul : (⟨s (π x) * x⁻¹, hmem⟩ : Γ) * x = s (π x) := by simp
    exact (hS₀_inv ⟨s (π x) * x⁻¹, hmem⟩ x).mp (by simpa [hmul] using hx)
  have hnull : (σ.map π) (s ⁻¹' S₀) = 0 := by
    rw [Measure.map_apply hπ_meas (hs_meas hS₀_meas)]
    exact measure_mono_null hpre
      (measure_mono_null (Set.iInter_subset_of_subset 1 (by simp)) hS_null)
  filter_upwards [compl_mem_ae_iff.mpr hnull] with q hq
  have hf_notS : f (s q) ∉ S := (Nat.find_spec (hP (s q))).resolve_left hq
  have hfg : g (π (f (s q))) = h (f (s q)) := by_contra fun hne ↦ hf_notS (hSN hne)
  have hπf : π (f (s q)) = q := by
    refine (QuotientGroup.eq.mpr ?_).trans (hs_ri q)
    simpa [f, mul_assoc] using
      Subgroup.Normal.conj_mem _ (Γ.inv_mem (e (Nat.find (hP (s q)))).property) (s q)⁻¹
  simpa [Function.comp_apply, hπf] using hfg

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
  have : IsFiniteMeasure (Γ.cutoffMeasure μ) := Γ.isFiniteMeasure_cutoffMeasure_of_compactSpace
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
      Γ.aestronglyMeasurable_of_comp_mk (hF_eq ▸ hF_meas)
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
  have : IsFiniteMeasure (Γ.cutoffMeasure μ) := Γ.isFiniteMeasure_cutoffMeasure_of_compactSpace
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
  · have : IsFiniteMeasure (Γ.cutoffMeasure μ) := Γ.isFiniteMeasure_cutoffMeasure_of_compactSpace
    have hF_inv : ∀ γ ∈ Γ, ∀ x, F (γ * x) = F x := fun γ hγ x ↦ by
      rw [← hsum (γ * x), ← hsum x]
      simpa [mul_assoc] using (Equiv.mulRight (⟨γ, hγ⟩ : Γ)).tsum_eq (fun δ : Γ ↦ f (δ * x))
    rw [← Γ.average_cutoffMeasure_eq_quotientMean μ hF_inv, average_eq]
    congr 1
    simpa [hsum] using (Γ.integral_cutoffMeasure_tsum hf).2
  · rw [Γ.quotientMean_def, integral_of_not_completeSpace hE, integral_of_not_completeSpace hE,
      smul_zero]

end QuotientMean

end Subgroup

namespace AddSubgroup

private theorem hasAddFundamentalDomain_left_aux
    {A : Type*} [AddGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A] [LocallyCompactSpace A]
    [SecondCountableTopology A] [T2Space A] [MeasurableSpace A] [BorelSpace A]
    (Λ : AddSubgroup A) [DiscreteTopology Λ] (ν : Measure A) :
    HasAddFundamentalDomain Λ A ν := by
  let : TopologicalSpace (Multiplicative A) := ‹TopologicalSpace A›
  let : MeasurableSpace (Multiplicative A) := ‹MeasurableSpace A›
  have : T2Space (Multiplicative A) := ‹T2Space A›
  have : LocallyCompactSpace (Multiplicative A) := ‹LocallyCompactSpace A›
  have : SecondCountableTopology (Multiplicative A) := ‹SecondCountableTopology A›
  have : IsTopologicalGroup (Multiplicative A) :=
    { continuous_mul := continuous_add (M := A)
      continuous_inv := continuous_neg (G := A) }
  have : OpensMeasurableSpace (Multiplicative A) := inferInstanceAs (OpensMeasurableSpace A)
  have : DiscreteTopology Λ.toSubgroup := ‹DiscreteTopology Λ›
  obtain ⟨s, hs⟩ := (Λ.toSubgroup.hasFundamentalDomain_mul_left
    (ν : Measure (Multiplicative A))).ExistsIsFundamentalDomain
  exact ⟨s, hs.nullMeasurableSet, hs.ae_covers, hs.aedisjoint⟩

end AddSubgroup

namespace Subgroup

private theorem hasFundamentalDomain_left_aux
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (Γ : Subgroup G) [DiscreteTopology Γ] (μ : Measure G) :
    HasFundamentalDomain Γ G μ :=
  Γ.hasFundamentalDomain_mul_left μ

attribute [to_additive existing] hasFundamentalDomain_left_aux

section Covolume

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  (Γ : Subgroup G) [DiscreteTopology Γ] [CompactSpace (G ⧸ Γ)] [Γ.Normal]
  (μ : Measure G) [μ.IsHaarMeasure]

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
  have : HasFundamentalDomain Γ G μ := Γ.hasFundamentalDomain_left_aux μ
  rw [Γ.quotientMean_eq_inv_cutoffMeasure_smul_integral μ hf hsum, Measure.real_def,
    Subgroup.cutoffMeasure, MeasureTheory.cutoffMeasure_univ_eq_covolume]

end Covolume

end Subgroup
