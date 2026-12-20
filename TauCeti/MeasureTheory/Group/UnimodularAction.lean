/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.ThickPart
public import TauCeti.MeasureTheory.Group.ModularCharacter
import TauCeti.Dynamics.Ergodic.Action.Recurrence
import TauCeti.Topology.Algebra.GroupAction.Stabilizer
import TauCeti.MeasureTheory.Measure.Haar.Unimodular
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Unimodularity from finite invariant volume

We compare two injective orbit charts by integration. Right translation of a
chart by a stabilizer element leaves its image unchanged. Thus the modular
character equals one on the stabilizer. Recurrence gives the same equality
on the entire group.
-/

public section

open MeasureTheory Set Filter MulAction
open scoped Topology ENNReal NNReal Pointwise

namespace MeasureTheory

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [SecondCountableTopology G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ContinuousSMul G X]
  [MulAction.IsPretransitive G X] (m : Measure G) [m.IsHaarMeasure]
  (μ : Measure X) [IsProbabilityMeasure μ] [SMulInvariantMeasure G X μ]
  {U W : Set G}

omit [T2Space G] in
private theorem lintegral_chart_section (x : X) (hU : IsOpen U) (hW : IsOpen W)
    (hi : InjOn (fun g : G ↦ g • x) W) :
    (∫⁻ y, m {g | ∃ u ∈ U, u • x = y ∧ g * u ∈ W} ∂μ) =
      m.inv U * μ ((fun g : G ↦ g • x) '' W) := by
  let S := {p : G × X | ∃ u ∈ U, u • x = p.2 ∧ p.1 * u ∈ W}
  have ho : IsOpenMap (fun h : G ↦ h • x) := isOpenMap_smul_of_sigmaCompact x
  have hS : IsOpen S := by
    have he : S = Prod.map id (fun h : G ↦ h • x) ''
        {p : G × G | p.2 ∈ U ∧ p.1 * p.2 ∈ W} := by
      ext ⟨g, y⟩
      constructor
      · rintro ⟨u, hu, rfl, hgu⟩
        exact ⟨(g, u), ⟨hu, hgu⟩, rfl⟩
      · rintro ⟨⟨g', u⟩, ⟨hu, hgu⟩, he⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (show (g', u • x) = (g, y) from he)
        exact ⟨u, hu, rfl, hgu⟩
    rw [he]
    exact IsOpenMap.id.prodMap ho _ ((hU.preimage continuous_snd).inter
      (hW.preimage (continuous_fst.mul continuous_snd)))
  change (∫⁻ y, m ((fun g ↦ (g, y)) ⁻¹' S) ∂μ) = _
  rw [← Measure.prod_apply_symm hS.measurableSet, Measure.prod_apply hS.measurableSet,
    ← lintegral_measure_image_inter_preimage_mul_left m.inv μ _ ho hW hU hi]
  change _ = ∫⁻ g, _ ∂(m.map (MeasurableEquiv.inv G))
  rw [lintegral_map_equiv]
  apply lintegral_congr
  intro g
  rw [← measure_smul μ g (Prod.mk g ⁻¹' S)]
  congr 1
  ext y
  constructor
  · rintro ⟨_, ⟨u, hu, rfl, hgu⟩, rfl⟩
    exact ⟨g * u, ⟨hgu, by simpa⟩, mul_smul ..⟩
  · rintro ⟨w, ⟨hw, hgw⟩, rfl⟩
    exact ⟨_, ⟨g⁻¹ * w, hgw, rfl, by simpa⟩, by simp [mul_smul]⟩

private theorem preimage_mul_right_modular (g : G) (hU : IsOpen U) :
    m ((· * g) ⁻¹' U) = Measure.modularCharacter g * m U := by
  rw [← Measure.map_apply (measurable_mul_const g) hU.measurableSet,
    Measure.map_right_mul_eq_modularCharacterFun_smul, smul_apply]
  rfl

/-- Right translation of the parameter set of a chart multiplies its
volume by the modular character, provided both charts are injective. -/
theorem measure_chart_right_translate {x : X} (g : G) (hU : IsOpen U)
    (h0 : m.inv U ≠ 0) (ht : m.inv U ≠ ∞)
    (hi : InjOn (fun a : G ↦ a • x) U)
    (hj : InjOn (fun a : G ↦ a • x) ((· * g) ⁻¹' U)) :
    μ ((fun a : G ↦ a • x) '' ((· * g) ⁻¹' U)) =
      Measure.modularCharacter g * μ ((fun a : G ↦ a • x) '' U) := by
  apply (ENNReal.mul_right_inj h0 ht).mp
  rw [mul_left_comm, ← lintegral_chart_section m μ x hU
    (hU.preimage (continuous_mul_const g)) hj, ← lintegral_chart_section m μ x hU hU hi,
    ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  apply lintegral_congr
  intro y
  by_cases hy : y ∈ (fun a : G ↦ a • x) '' U
  · obtain ⟨u, hu, rfl⟩ := hy
    have he (W : Set G) : {a : G | ∃ b ∈ U, b • x = u • x ∧ a * b ∈ W} =
        (· * u) ⁻¹' W := by
      ext a
      exact ⟨fun ⟨b, hb, h, hh⟩ ↦ hi hb hu h ▸ hh, fun h ↦ ⟨u, hu, rfl, h⟩⟩
    have hp : (· * u) ⁻¹' ((· * g) ⁻¹' U) = (· * (u * g)) ⁻¹' U := by
      ext a
      simp [mul_assoc]
    rw [he, he, hp, preimage_mul_right_modular m _ hU, preimage_mul_right_modular m _ hU,
      map_mul, ENNReal.coe_mul, mul_comm (Measure.modularCharacter u : ℝ≥0∞), mul_assoc]
  have he (W : Set G) : {a : G | ∃ b ∈ U, b • x = y ∧ a * b ∈ W} = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro a ⟨b, hb, h, _⟩
    exact hy ⟨b, hb, h⟩
  rw [he, he, measure_empty, mul_zero]

include m μ in
/-- The modular character is trivial on a discrete stabilizer when the
transitive space carries a finite invariant probability. -/
theorem modularCharacter_eq_one_of_mem_stabilizer {x : X}
    [DiscreteTopology (MulAction.stabilizer G x)] {g : G} (hg : g • x = x) :
    Measure.modularCharacter g = 1 := by
  have hd : IsDiscrete (MulAction.stabilizer G x : Set G) :=
    isDiscrete_iff_discreteTopology.mpr inferInstance
  obtain ⟨O, ho, he⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp hd 1 (Subgroup.one_mem _)
  have h1 : (1 : G) ∈ O := (show 1 ∈ O ∩ (MulAction.stabilizer G x : Set G) by rw [he]; simp).1
  obtain ⟨V, hv, _, hv', hsub⟩ := exists_closed_nhds_one_inv_eq_mul_subset (ho.mem_nhds h1)
  obtain ⟨K, hk, h1k, hkv⟩ := exists_compact_subset isOpen_interior
    (mem_interior_iff_mem_nhds.mpr hv)
  let U := interior K
  have hU : IsOpen U := isOpen_interior
  have hu : U ⊆ V := interior_subset.trans (hkv.trans interior_subset)
  have hi : InjOn (fun a : G ↦ a • x) U := by
    intro a ha b hb hab
    have hb' : b⁻¹ ∈ V := by rw [← hv']; exact inv_mem_inv.mpr (hu hb)
    have hba : b⁻¹ * a ∈ O ∩ (MulAction.stabilizer G x : Set G) :=
      ⟨hsub (mul_mem_mul hb' (hu ha)), show (b⁻¹ * a) • x = x by
        rw [mul_smul, show a • x = b • x from hab, inv_smul_smul]⟩
    rw [he, mem_singleton_iff, inv_mul_eq_one] at hba
    exact hba.symm
  have hj : InjOn (fun a : G ↦ a • x) ((· * g) ⁻¹' U) := by
    intro a ha b hb hab
    exact mul_right_cancel (hi ha hb (by simpa only [mul_smul, hg] using hab))
  have him : (fun a : G ↦ a • x) '' ((· * g) ⁻¹' U) = (fun a : G ↦ a • x) '' U := by
    ext y
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a * g, ha, by simp [mul_smul, hg]⟩
    rintro ⟨a, ha, rfl⟩
    have hinv : g⁻¹ • x = x := by rw [inv_smul_eq_iff, hg]
    exact ⟨a * g⁻¹, by simpa, by simp [mul_smul, hinv]⟩
  have h0 : m.inv U ≠ 0 := (hU.measure_pos m.inv ⟨1, h1k⟩).ne'
  have ht : m.inv U ≠ ∞ := (measure_mono interior_subset |>.trans_lt hk.measure_lt_top).ne
  have hA : (fun a : G ↦ a • x) '' U ∈ 𝓝 x := by
    simpa only [one_smul] using (isOpenMap_smul_of_sigmaCompact x (G := G)).image_mem_nhds
      (hU.mem_nhds h1k)
  have hpos : 0 < μ ((fun a : G ↦ a • x) '' U) :=
    (measure_isOpen_pos_of_smulInvariant_of_ne_zero G (NeZero.ne μ) isOpen_interior
      ⟨x, mem_interior_iff_mem_nhds.mpr hA⟩).trans_le (measure_mono interior_subset)
  have h := measure_chart_right_translate m μ g hU h0 ht hi hj
  rw [him] at h
  apply ENNReal.coe_eq_one.mp
  apply (ENNReal.mul_left_inj hpos.ne' (measure_ne_top μ _)).mp
  rw [one_mul]
  exact h.symm

include μ in
omit [T2Space G] [MeasurableSpace G] [BorelSpace G] in
/-- A continuous positive character trivial on the stabilizers is trivial
on the group. A recurrent point returns near itself, and a character
larger than one would increase strictly at each return. -/
theorem character_eq_one_of_invariant_probability (χ : G →* ℝ≥0) (hc : Continuous χ)
    (hker : ∀ y : X, ∀ h : G, h • y = y → χ h = 1) (g : G) : χ g = 1 := by
  have hle (a : G) : χ a ≤ 1 := by
    by_contra! ha
    have hv : {b : G | χ b < χ a} ∈ 𝓝 (1 : G) :=
      (isOpen_lt hc continuous_const).mem_nhds (by simpa)
    obtain ⟨y, hy⟩ := ((measurePreserving_smul a μ).conservative.ae_frequently_smul_return
      G MeasurableSet.univ.nullMeasurableSet).exists
    have hr := hy (mem_univ y) (isOpenMap_smul_of_sigmaCompact y) _ hv
    obtain ⟨n, ⟨_, b, hb, he⟩, hn⟩ := (hr.and_eventually
      (eventually_gt_atTop 0)).exists
    rw [smul_iterate] at he
    have hstab : χ (b⁻¹ * a ^ n) = 1 := hker y _ (by
      rw [mul_smul, ← show b • y = a ^ n • y from he, inv_smul_smul])
    have heq : χ a ^ n = χ b := by
      rw [← map_pow, ← mul_inv_cancel_left b (a ^ n), map_mul, hstab, mul_one]
    exact (show χ b < χ a from hb).not_ge (heq ▸ le_self_pow₀ ha.le hn.ne')
  apply le_antisymm (hle g)
  calc
    1 = χ g * χ g⁻¹ := by rw [← map_mul, mul_inv_cancel, map_one]
    _ ≤ χ g := mul_le_of_le_one_right zero_le (hle g⁻¹)

include μ in
/-- A group acting transitively with discrete stabilizers on a space of
finite invariant volume is unimodular. -/
theorem isMulRightInvariant_of_discrete_stabilizer (x : X)
    [DiscreteTopology (MulAction.stabilizer G x)] : m.IsMulRightInvariant := by
  have := TauCeti.discreteTopology_stabilizer_of_isPretransitive (G := G) x
  have hm := character_eq_one_of_invariant_probability μ Measure.modularCharacter
    TauCeti.continuous_modularCharacter
    (fun y _ hy ↦ modularCharacter_eq_one_of_mem_stabilizer m μ hy)
  constructor
  intro g
  rw [Measure.map_right_mul_eq_modularCharacter_smul_of_regular m, hm, one_smul]

include μ in
omit [MeasurableSpace G] [BorelSpace G] in
/-- A probability and a single discrete stabilizer suffice for compactness
of every closed thick part. -/
theorem isCompact_compl_thinPart_of_discrete_stabilizer
    (x : X) [DiscreteTopology (MulAction.stabilizer G x)]
    (ho : IsOpen U) (h1 : 1 ∈ U) : IsCompact (thinPart X U)ᶜ := by
  let _ := borel G
  have : BorelSpace G := ⟨rfl⟩
  let ν : Measure G := Measure.haar
  have : ν.IsMulRightInvariant := isMulRightInvariant_of_discrete_stabilizer ν μ x
  have := Measure.isInvInvariant_of_isMulRightInvariant ν
  exact isCompact_compl_thinPart μ ν ho h1

end MeasureTheory
