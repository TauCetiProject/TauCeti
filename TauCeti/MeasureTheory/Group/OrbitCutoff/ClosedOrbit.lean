/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.OrbitCutoff.OrbitalIntegral
public import TauCeti.MeasureTheory.Group.OrbitCutoff.Stages
import TauCeti.Topology.Algebra.Group.ConjAct
import TauCeti.Topology.Algebra.GroupAction.LocallyClosedOrbit

/-!
# Orbital measures of closed conjugacy classes

Let `G` be a second countable locally compact group, `γ ∈ G`, and `H` a closed subgroup of the
centralizer of `γ`. When the conjugacy class of `γ` is closed and `H` is cocompact in the
centralizer, the orbital measure of `H \ G` is finite on compact sets, so orbital integrals of
continuous functions with compact support converge. When `H` contains a discrete subgroup `Γ`, the
orbital measure of `Γ \ G` is `vol(Γ \ H)` times that of `H \ G`.

## Main results

* `MeasureTheory.Subgroup.cutoffMeasure_lt_top_of_subset_mul`: a set contained in `H * C`, with `C`
  compact, has finite volume in `H \ G`.
* `MeasureTheory.Measure.isFiniteMeasureOnCompacts_orbitalMeasure`: orbital measures of closed
  conjugacy classes are finite on compact sets.
* `MeasureTheory.Measure.orbitalMeasure_count_eq_smul`: passage from a discrete subgroup `Γ` of the
  centralizer to a larger subgroup `H`.

## References

* R. Ranga Rao, *Orbital integrals in reductive groups*, Annals of Mathematics 96 (1972), 505–510.
-/

public section

open MeasureTheory Measure Set Topology

open scoped ENNReal Pointwise

namespace MeasureTheory

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

/-- **Compact sets have finite volume in `H \ G`.** For a closed subgroup `H` of `G`, a set that is
contained in `H * C` with `C` compact has finite mass for the measure on `G` which computes
integrals over `H \ G`. -/
theorem Subgroup.cutoffMeasure_lt_top_of_subset_mul {H : Subgroup G} [IsClosed (H : Set G)]
    (μ : Measure G) [μ.IsHaarMeasure] (ν : Measure H) [ν.IsHaarMeasure] [ν.IsMulRightInvariant]
    {C S : Set G} (hC : IsCompact C) (hS : S ⊆ (H : Set G) * C) :
    ν.cutoffMeasure μ S < ∞ := by
  have : LocallyCompactSpace H := ‹IsClosed (H : Set G)›.locallyCompactSpace
  have : ν.IsInvInvariant := isInvInvariant_of_isMulRightInvariant ν
  have : HasOrbitCutoff ν G := Subgroup.hasOrbitCutoff_of_isClosed ν
  obtain ⟨K, hK, hK1⟩ := exists_compact_mem_nhds (1 : H)
  -- The orbit through any point of `H * C` spends at least the time `ν K` in the compact set `K C`.
  let D : Set G := ((↑) '' K : Set G) * C
  have hD : IsCompact D := (hK.image continuous_subtypeVal).mul hC
  have hf : Measurable (D.indicator (1 : G → ℝ≥0∞)) :=
    measurable_one.indicator hD.measurableSet
  have hle : S ⊆ {x | ν K ≤ ∫⁻ h : H, D.indicator 1 (h • x) ∂ν} := by
    intro x hx
    obtain ⟨h₀, hh₀, c, hc, rfl⟩ := hS hx
    have hsub : (· * (⟨h₀, hh₀⟩ : H)) ⁻¹' K ⊆ {h : H | h • (h₀ * c) ∈ D} := fun h hh ↦
      ⟨_, mem_image_of_mem _ hh, c, hc, by simp [Subgroup.smul_def, mul_assoc]⟩
    have hmeas : MeasurableSet {h : H | h • (h₀ * c) ∈ D} :=
      (by fun_prop : Measurable fun h : H ↦ h • (h₀ * c)) hD.measurableSet
    rw [mem_ofPred_eq, ← measure_preimage_mul_right ν ⟨h₀, hh₀⟩ K]
    refine (measure_mono hsub).trans_eq ((lintegral_indicator_one hmeas).symm.trans ?_)
    exact lintegral_congr fun h ↦ by simp [indicator]
  have hK0 : ν K ≠ 0 := (measure_pos_of_mem_nhds ν hK1).ne'
  have key := (mul_meas_ge_le_lintegral (μ := ν.cutoffMeasure μ)
    (f := fun x ↦ ∫⁻ h : H, D.indicator 1 (h • x) ∂ν) (by fun_prop) (ν K)).trans_eq
      (lintegral_cutoffMeasure_lintegral hf)
  rw [lintegral_indicator_one hD.measurableSet] at key
  refine (measure_mono hle).trans_lt ((ENNReal.mul_lt_top_iff.1
    (key.trans_lt hD.measure_lt_top)).elim And.right ?_)
  rintro (h | h)
  · exact absurd h hK0
  · exact h ▸ ENNReal.zero_lt_top

namespace Measure

variable {γ : G} (μ : Measure G) [μ.IsHaarMeasure]

/-- **Orbital integrals over a closed conjugacy class converge.** If the conjugacy class of `γ` is
closed and `H` is a closed cocompact subgroup of the centralizer of `γ`, the orbital measure of
`H \ G` is finite on compact sets. -/
theorem isFiniteMeasureOnCompacts_orbitalMeasure {H : Subgroup G} [IsClosed (H : Set G)]
    (ν : Measure H) [ν.IsHaarMeasure] [ν.IsMulRightInvariant]
    (hH : H ≤ Subgroup.centralizer {γ}) (hγ : IsClosed (conjugatesOf γ)) {C : Set G}
    (hC : IsCompact C) (hHC : (Subgroup.centralizer {γ} : Set G) ⊆ H * C) :
    IsFiniteMeasureOnCompacts (μ.orbitalMeasure ν hH) := by
  refine ⟨fun Ω hΩ ↦ ?_⟩
  have horb : MulAction.orbit (ConjAct G) γ = conjugatesOf γ := by
    ext x
    exact ConjAct.mem_orbit_conjAct.trans isConj_comm
  -- The topology of `ConjAct G` is by definition that of `G`.
  have hof : Continuous (ConjAct.ofConjAct : ConjAct G → G) := continuous_id
  have : LocallyCompactSpace (ConjAct G) := inferInstanceAs (LocallyCompactSpace G)
  have : SecondCountableTopology (ConjAct G) := inferInstanceAs (SecondCountableTopology G)
  have : ContinuousSMul (ConjAct G) G := ⟨by
    simp only [ConjAct.smul_def]
    fun_prop⟩
  obtain ⟨D, hD, hΩD⟩ := TauCeti.exists_isCompact_subset_image_smul_of_isLocallyClosed
    (G := ConjAct G) (x := γ) (horb ▸ hγ.isLocallyClosed) (K := Ω ∩ conjugatesOf γ)
    (hΩ.inter_right hγ) (horb ▸ inter_subset_right)
  rw [orbitalMeasure_apply _ _ _ hΩ.measurableSet]
  refine Subgroup.cutoffMeasure_lt_top_of_subset_mul μ ν (hC.mul (hD.image hof).inv) fun x hx ↦ ?_
  obtain ⟨d, hd, hdx⟩ := hΩD ⟨hx, isConj_iff.2 ⟨x⁻¹, by simp⟩⟩
  simp only [ConjAct.smul_def] at hdx
  -- `x` and `d⁻¹` conjugate `γ` to the same element, so `x d` centralizes `γ`.
  have hcent : x * ConjAct.ofConjAct d ∈ Subgroup.centralizer {γ} := by
    rw [Subgroup.mem_centralizer_singleton_iff]
    calc x * ConjAct.ofConjAct d * γ
        = x * (ConjAct.ofConjAct d * γ * (ConjAct.ofConjAct d)⁻¹) * ConjAct.ofConjAct d := by group
      _ = γ * (x * ConjAct.ofConjAct d) := by rw [hdx]; group
  rw [← mul_assoc]
  exact ⟨_, hHC hcent, _, inv_mem_inv.2 (mem_image_of_mem _ hd), by simp⟩

/-- **From a discrete subgroup of the centralizer to a larger one.** Let `H` be a closed unimodular
subgroup of the centralizer of `γ`, and let `Γ ≤ H` be discrete. The orbital measure of `Γ \ G` is
`vol(Γ \ H)` times that of `H \ G`. -/
theorem orbitalMeasure_count_eq_smul {H Γ : Subgroup G} [IsClosed (H : Set G)]
    [DiscreteTopology Γ] (ν : Measure H) [ν.IsHaarMeasure] [ν.IsMulRightInvariant]
    (hH : H ≤ Subgroup.centralizer {γ}) (hΓ : Γ ≤ H) :
    μ.orbitalMeasure (count : Measure Γ) (hΓ.trans hH) =
      (Γ.subgroupOf H).cutoffMeasure ν univ • μ.orbitalMeasure ν hH := by
  have : LocallyCompactSpace H := ‹IsClosed (H : Set G)›.locallyCompactSpace
  have : DiscreteTopology (Γ.subgroupOf H) := Subgroup.discreteTopology_subgroupOf Γ H
  have hmap : (Γ.subgroupOf H).map H.subtype = Γ := by simpa using hΓ
  ext s hs
  have hs' : MeasurableSet ((fun x : G ↦ x⁻¹ * γ * x) ⁻¹' s) :=
    (by fun_prop : Measurable fun x : G ↦ x⁻¹ * γ * x) hs
  let F : G → ℝ≥0∞ := ((fun x : G ↦ x⁻¹ * γ * x) ⁻¹' s).indicator 1
  have hF (h : H) (x : G) : F (H.subtype h * x) = F x := by
    have := Subgroup.conj_smul_eq_of_le_centralizer hH h x
    simp only [Subgroup.smul_def, smul_eq_mul] at this
    exact indicator_eq_indicator (by simp only [mem_preimage, Subgroup.subtype_apply, this]) rfl
  have key := (Γ.subgroupOf H).lintegral_cutoffMeasure_eq_lintegral_cosetMeasure μ ν
    (i := H.subtype) ‹IsClosed (H : Set G)›.isClosedEmbedding_subtypeVal
    (F := F) (measurable_one.indicator hs') fun l x ↦ hF l x
  simp only [hF, lintegral_const] at key
  rw [lintegral_mul_const _ (measurable_one.indicator hs'), hmap, lintegral_indicator_one hs',
    lintegral_indicator_one hs', cosetMeasure_def] at key
  rw [orbitalMeasure_apply _ _ _ hs, smul_apply, orbitalMeasure_apply _ _ _ hs, smul_eq_mul,
    mul_comm]
  -- The action of `H` on `G` through `H.subtype` is by definition the action by multiplication.
  exact key

end Measure

end MeasureTheory
