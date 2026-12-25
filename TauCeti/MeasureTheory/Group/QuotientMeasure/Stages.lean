/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.QuotientMeasure.Subgroup
public import Mathlib.Topology.Algebra.IsUniformGroup.DiscreteSubgroup
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Quotient
import TauCeti.MeasureTheory.Group.Measure
import TauCeti.MeasureTheory.Group.Subgroup
import TauCeti.Topology.Algebra.Group.Subgroup

/-!
# Integration over `H₁ \ G` in stages

Let `H₁ ≤ H₂` be closed subgroups of a second countable locally compact Hausdorff group `G`, with
right Haar measures `ν₁`, `ν₂` and `μ`, such that the modular character of `G` agrees with that of
`H₁` on `H₁` and with that of `H₂` on `H₂`. Then the modular characters of `H₂` and `H₁` agree on
`H₁`, so all three quotient measures of `TauCeti/MeasureTheory/Group/QuotientMeasure/Subgroup.lean`
are defined, and
`∫_{H₁ \ G} F = ∫_{H₂ \ G} ∫_{H₁ \ H₂} F(H₁ h g)`.

In the statements `H₁` is viewed as the subgroup `H₁.subgroupOf H₂` of `H₂`, and
`Subgroup.measureSubgroupOf` transports `ν₁` to it.

## Main definitions

* `Subgroup.measureSubgroupOf h ν₁`: the measure `ν₁` on `H₁` as a measure on `H₁.subgroupOf H₂`.

## Main results

* `Subgroup.lintegral_quotientMeasure_stages`, `Subgroup.integral_quotientMeasure_stages`:
  integration in stages for nonnegative measurable and for integrable functions.

## References

* G. B. Folland, *A Course in Abstract Harmonic Analysis*, CRC Press, 1995, §2.6.
* N. Bourbaki, *Intégration*, chapitre VII, Hermann, 1963.
-/

public section

open MeasureTheory Measure MulAction Set

open scoped ENNReal NNReal

namespace Subgroup

variable {G : Type*} [Group G] {H₁ H₂ : Subgroup G}

section Cosets

/-- The coset `H₁ b g` depends on `b ∈ H₂` only through `H₁ b`. -/
private theorem quotientMk_out_mul (b : H₂) (g : G) :
    Quotient.mk (orbitRel H₁ G)
        ((Quotient.mk (orbitRel (H₁.subgroupOf H₂) H₂) b).out * g) =
      Quotient.mk (orbitRel H₁ G) (b * g) := by
  obtain ⟨a, ha⟩ := TauCeti.MulAction.exists_smul_out_eq (G := H₁.subgroupOf H₂) (y := b) rfl
  refine (Quotient.sound (mem_orbit_iff.2 ⟨⟨(a : H₂), mem_subgroupOf.1 a.property⟩, ?_⟩)).symm
  conv_rhs => rw [← ha]
  simp [Subgroup.smul_def, mul_assoc]

private theorem measurable_quotientMk_out_mul [MeasurableSpace G] [MeasurableMul G] (g : G) :
    Measurable fun p : orbitRel.Quotient (H₁.subgroupOf H₂) H₂ ↦
      Quotient.mk (orbitRel H₁ G) (p.out * g) := by
  refine measurable_from_quotient.2 ?_
  simp only [Function.comp_def, Quotient.mk''_eq_mk, quotientMk_out_mul]
  exact measurable_quotient_mk''.comp (measurable_subtypeVal.mul_const g)

end Cosets

section Transport

variable [MeasurableSpace G]

/-- A measure on `H₁`, viewed as a measure on `H₁` as a subgroup of `H₂`, for `H₁ ≤ H₂`. -/
noncomputable def measureSubgroupOf (h : H₁ ≤ H₂) (ν₁ : Measure H₁) :
    Measure (H₁.subgroupOf H₂) :=
  ν₁.map (subgroupOfEquivOfLe h).symm

theorem measureSubgroupOf_def (h : H₁ ≤ H₂) (ν₁ : Measure H₁) :
    measureSubgroupOf h ν₁ = ν₁.map (subgroupOfEquivOfLe h).symm :=
  (rfl)

/-- The inclusion of `H₁` into `H₂` carries `ν₁` to `Subgroup.measureSubgroupOf h ν₁`. -/
theorem measurePreserving_subgroupOfEquivOfLe_symm (h : H₁ ≤ H₂) (ν₁ : Measure H₁) :
    MeasurePreserving (subgroupOfEquivOfLe h).symm ν₁ (measureSubgroupOf h ν₁) :=
  ⟨measurable_subgroupOfEquivOfLe_symm h, (measureSubgroupOf_def h ν₁).symm⟩

variable [TopologicalSpace G]

variable [BorelSpace G]

instance isMulRightInvariant_measureSubgroupOf [IsTopologicalGroup G] (h : H₁ ≤ H₂)
    (ν₁ : Measure H₁) [ν₁.IsMulRightInvariant] : (measureSubgroupOf h ν₁).IsMulRightInvariant := by
  rw [measureSubgroupOf_def]
  exact isMulRightInvariant_map (subgroupOfEquivOfLe h).symm.toMulHom
    (measurable_subgroupOfEquivOfLe_symm h) (subgroupOfEquivOfLe h).symm.surjective

instance isFiniteMeasureOnCompacts_measureSubgroupOf (h : H₁ ≤ H₂) (ν₁ : Measure H₁)
    [IsFiniteMeasureOnCompacts ν₁] : IsFiniteMeasureOnCompacts (measureSubgroupOf h ν₁) :=
  IsFiniteMeasureOnCompacts.map ν₁ (subgroupOfContinuousMulEquivOfLe h).symm.toHomeomorph

instance isOpenPosMeasure_measureSubgroupOf (h : H₁ ≤ H₂) (ν₁ : Measure H₁)
    [ν₁.IsOpenPosMeasure] : (measureSubgroupOf h ν₁).IsOpenPosMeasure :=
  (subgroupOfContinuousMulEquivOfLe h).symm.toHomeomorph.continuous.isOpenPosMeasure_map
    (subgroupOfContinuousMulEquivOfLe h).symm.toHomeomorph.surjective

end Transport

variable [TopologicalSpace G]

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [LocallyCompactSpace H₁]
  [LocallyCompactSpace H₂] [LocallyCompactSpace (H₁.subgroupOf H₂)]

/-- If the modular character of `G` agrees with those of `H₁ ≤ H₂` on both subgroups, then the
modular characters of `H₂` and `H₁` agree on `H₁`. -/
theorem modularCharacter_coe_eq_of_le (h : H₁ ≤ H₂)
    (hmod₁ : ∀ a : H₁, modularCharacter (a : G) = modularCharacter a)
    (hmod₂ : ∀ a : H₂, modularCharacter (a : G) = modularCharacter a) (a : H₁.subgroupOf H₂) :
    modularCharacter (a : H₂) = modularCharacter a := by
  rw [← hmod₂, ← (subgroupOfContinuousMulEquivOfLe h).modularCharacter_apply a, ← hmod₁,
    subgroupOfContinuousMulEquivOfLe_apply, subgroupOfEquivOfLe_apply_coe]

variable [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [IsClosed (H₁ : Set G)] [IsClosed (H₂ : Set G)]
  {μ : Measure G} [μ.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μ]
  {ν₁ : Measure H₁} [ν₁.IsMulRightInvariant] [IsFiniteMeasureOnCompacts ν₁] [ν₁.IsOpenPosMeasure]
  {ν₂ : Measure H₂} [ν₂.IsMulRightInvariant] [IsFiniteMeasureOnCompacts ν₂] [ν₂.IsOpenPosMeasure]

/-- `(g, b) ↦ H₁ b g` carries the product of cutoff measures for `H₂ \ G` and `H₁ \ H₂` to the
quotient measure on `H₁ \ G`. -/
private theorem measurePreserving_quotientMk_mul (h : H₁ ≤ H₂)
    (hmod₁ : ∀ a : H₁, modularCharacter (a : G) = modularCharacter a)
    (hmod₂ : ∀ a : H₂, modularCharacter (a : G) = modularCharacter a) :
    MeasurePreserving (fun p : G × H₂ ↦ Quotient.mk (orbitRel H₁ G) (p.2 * p.1))
      ((ν₂.cutoffMeasure μ).prod ((measureSubgroupOf h ν₁).cutoffMeasure ν₂))
      (ν₁.quotientMeasure μ) := by
  have : SecondCountableTopology H₁ :=
    TopologicalSpace.Subtype.secondCountableTopology (H₁ : Set G)
  have : SecondCountableTopology H₂ :=
    TopologicalSpace.Subtype.secondCountableTopology (H₂ : Set G)
  -- Unfold `H₂` along `H₁`, then `G` along `H₂`.
  have h_H₂ : MeasurePreserving (fun p : H₂ × H₁ ↦ (subgroupOfEquivOfLe h).symm p.2 • p.1)
      (((measureSubgroupOf h ν₁).cutoffMeasure ν₂).prod ν₁) ν₂ :=
    (measurePreserving_smul_cutoffMeasure (modularCharacter_coe_eq_of_le h hmod₁ hmod₂)).comp
      ((MeasurePreserving.id _).prod (measurePreserving_subgroupOfEquivOfLe_symm h ν₁))
  have h_unfold : MeasurePreserving (fun p : (G × H₂) × H₁ ↦ p.2 • ((p.1.2 : G) * p.1.1))
      (((ν₂.cutoffMeasure μ).prod ((measureSubgroupOf h ν₁).cutoffMeasure ν₂)).prod ν₁) μ := by
    convert ((measurePreserving_smul_cutoffMeasure hmod₂).comp
      ((MeasurePreserving.id (ν₂.cutoffMeasure μ)).prod h_H₂)).comp
      (measurePreserving_prodAssoc _ _ _) using 1
    funext ⟨⟨g, b⟩, a⟩
    exact (mul_assoc (a : G) b g).symm
  have hT : Measurable fun p : G × H₂ ↦ (p.2 : G) * p.1 := by fun_prop
  have h_mk : Measurable (Quotient.mk (orbitRel H₁ G)) := measurable_quotient_mk''
  have h_dist := identDistrib_cutoffMeasure_of_measurePreserving (.id ν₁) h_unfold h_mk hT
    fun a x ↦ Quotient.sound (mem_orbit x a)
  exact ⟨h_mk.comp hT, by
    simp only [quotientMeasure_def, h_dist.map_eq, Function.comp_def]⟩

omit [IsClosed (H₂ : Set G)] [ν₂.IsOpenPosMeasure] in
/-- The integrals over `H₁ \ H₂` in `lintegral_quotientMeasure_stages` and
`integral_quotientMeasure_stages`: right translation by the element of `H₂` relating `g` to the
representative of `H₂ g` preserves the quotient measure on `H₁ \ H₂`. -/
private theorem exists_measurePreserving_quotientMk_out (h : H₁ ≤ H₂)
    (hmod₁ : ∀ a : H₁, modularCharacter (a : G) = modularCharacter a)
    (hmod₂ : ∀ a : H₂, modularCharacter (a : G) = modularCharacter a) (g : G) :
    ∃ T : H₂ → orbitRel.Quotient (H₁.subgroupOf H₂) H₂,
      MeasurePreserving T ((measureSubgroupOf h ν₁).cutoffMeasure ν₂)
        ((measureSubgroupOf h ν₁).quotientMeasure ν₂) ∧
      ∀ b : H₂, Quotient.mk (orbitRel H₁ G)
        ((T b).out * (Quotient.mk (orbitRel H₂ G) g).out) =
          Quotient.mk (orbitRel H₁ G) (b * g) := by
  have : SecondCountableTopology H₂ :=
    TopologicalSpace.Subtype.secondCountableTopology (H₂ : Set G)
  obtain ⟨a, ha⟩ := TauCeti.MulAction.exists_smul_out_eq (G := H₂) (y := g) rfl
  have := smulInvariantMeasure_quotientMeasure (μ := ν₂) (ν := measureSubgroupOf h ν₁)
    (modularCharacter_coe_eq_of_le h hmod₁ hmod₂)
  refine ⟨_, (measurePreserving_smul (MulOpposite.op a) _).comp
    (measurePreserving_quotientMk_quotientMeasure _ ν₂), fun b ↦ ?_⟩
  rw [Function.comp_apply, orbitRel.Quotient.smul_mk, quotientMk_out_mul]
  conv_rhs => rw [← ha]
  simp [Subgroup.smul_def, mul_assoc]

omit [IsClosed (H₂ : Set G)] [ν₂.IsOpenPosMeasure] in
private theorem lintegral_quotientMk_out_mul (h : H₁ ≤ H₂)
    (hmod₁ : ∀ a : H₁, modularCharacter (a : G) = modularCharacter a)
    (hmod₂ : ∀ a : H₂, modularCharacter (a : G) = modularCharacter a)
    {F : orbitRel.Quotient H₁ G → ℝ≥0∞} (hF : Measurable F) (g : G) :
    ∫⁻ p, F (Quotient.mk (orbitRel H₁ G) (p.out * (Quotient.mk (orbitRel H₂ G) g).out))
        ∂(measureSubgroupOf h ν₁).quotientMeasure ν₂ =
      ∫⁻ b : H₂, F (Quotient.mk (orbitRel H₁ G) (b * g))
        ∂(measureSubgroupOf h ν₁).cutoffMeasure ν₂ := by
  obtain ⟨T, hT, hT_mk⟩ :=
    exists_measurePreserving_quotientMk_out (ν₁ := ν₁) (ν₂ := ν₂) h hmod₁ hmod₂ g
  have h_meas (g : G) : Measurable fun p : orbitRel.Quotient (H₁.subgroupOf H₂) H₂ ↦
      F (Quotient.mk (orbitRel H₁ G) (p.out * g)) := hF.comp (measurable_quotientMk_out_mul g)
  rw [← hT.map_eq, lintegral_map (h_meas _) hT.measurable]
  simp only [hT_mk]

omit [IsClosed (H₂ : Set G)] [ν₂.IsOpenPosMeasure] in
private theorem integral_quotientMk_out_mul (h : H₁ ≤ H₂)
    (hmod₁ : ∀ a : H₁, modularCharacter (a : G) = modularCharacter a)
    (hmod₂ : ∀ a : H₂, modularCharacter (a : G) = modularCharacter a)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : orbitRel.Quotient H₁ G → E} (hK : StronglyMeasurable K) (g : G) :
    ∫ p, K (Quotient.mk (orbitRel H₁ G) (p.out * (Quotient.mk (orbitRel H₂ G) g).out))
        ∂(measureSubgroupOf h ν₁).quotientMeasure ν₂ =
      ∫ b : H₂, K (Quotient.mk (orbitRel H₁ G) (b * g))
        ∂(measureSubgroupOf h ν₁).cutoffMeasure ν₂ := by
  obtain ⟨T, hT, hT_mk⟩ :=
    exists_measurePreserving_quotientMk_out (ν₁ := ν₁) (ν₂ := ν₂) h hmod₁ hmod₂ g
  have h_meas (g : G) : StronglyMeasurable fun p : orbitRel.Quotient (H₁.subgroupOf H₂) H₂ ↦
      K (Quotient.mk (orbitRel H₁ G) (p.out * g)) :=
    hK.comp_measurable (measurable_quotientMk_out_mul g)
  rw [← hT.map_eq, integral_map hT.measurable.aemeasurable (h_meas _).aestronglyMeasurable]
  simp only [hT_mk]

omit [IsClosed (H₂ : Set G)] [ν₂.IsOpenPosMeasure] in
private theorem measurable_lintegral_quotientMk_out_mul (h : H₁ ≤ H₂)
    (hmod₁ : ∀ a : H₁, modularCharacter (a : G) = modularCharacter a)
    (hmod₂ : ∀ a : H₂, modularCharacter (a : G) = modularCharacter a)
    {F : orbitRel.Quotient H₁ G → ℝ≥0∞} (hF : Measurable F) :
    Measurable fun q : orbitRel.Quotient H₂ G ↦
      ∫⁻ p, F (Quotient.mk (orbitRel H₁ G) (p.out * q.out))
        ∂(measureSubgroupOf h ν₁).quotientMeasure ν₂ := by
  have : SecondCountableTopology H₂ :=
    TopologicalSpace.Subtype.secondCountableTopology (H₂ : Set G)
  refine measurable_from_quotient.2 ?_
  simp only [Function.comp_def, Quotient.mk''_eq_mk, lintegral_quotientMk_out_mul h hmod₁ hmod₂ hF]
  have h_mk : Measurable fun p : G × H₂ ↦ Quotient.mk (orbitRel H₁ G) (p.2 * p.1) :=
    measurable_quotient_mk''.comp (by fun_prop)
  exact (hF.comp h_mk).lintegral_prod_right'

/-- **Integration in stages for nonnegative functions**: for closed subgroups `H₁ ≤ H₂` of `G`
whose modular characters are restrictions of that of `G`, and measurable `F` on `H₁ \ G` with values
in `[0, ∞]`, `∫_{H₁ \ G} F = ∫_{H₂ \ G} ∫_{H₁ \ H₂} F(H₁ b g)`. -/
theorem lintegral_quotientMeasure_stages (h : H₁ ≤ H₂)
    (hmod₁ : ∀ a : H₁, modularCharacter (a : G) = modularCharacter a)
    (hmod₂ : ∀ a : H₂, modularCharacter (a : G) = modularCharacter a)
    {F : orbitRel.Quotient H₁ G → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ q, F q ∂ν₁.quotientMeasure μ =
      ∫⁻ q, ∫⁻ p, F (Quotient.mk (orbitRel H₁ G) (p.out * q.out))
        ∂(measureSubgroupOf h ν₁).quotientMeasure ν₂ ∂ν₂.quotientMeasure μ := by
  have : SecondCountableTopology H₂ :=
    TopologicalSpace.Subtype.secondCountableTopology (H₂ : Set G)
  have hπ := measurePreserving_quotientMk_mul (μ := μ) (ν₁ := ν₁) (ν₂ := ν₂) h hmod₁ hmod₂
  have h_meas : Measurable fun p : G × H₂ ↦ F (Quotient.mk (orbitRel H₁ G) (p.2 * p.1)) :=
    hF.comp hπ.measurable
  rw [Measure.lintegral_quotientMeasure (measurable_lintegral_quotientMk_out_mul h hmod₁ hmod₂ hF),
    ← hπ.map_eq, lintegral_map hF hπ.measurable, lintegral_prod _ h_meas.aemeasurable]
  simp only [lintegral_quotientMk_out_mul h hmod₁ hmod₂ hF]

/-- A property that holds almost everywhere on `H₁ \ G` holds, for almost every coset `H₂ g`, at
`H₁ b g` for almost every coset `H₁ b` in `H₁ \ H₂`. -/
theorem ae_ae_quotientMeasure_stages (h : H₁ ≤ H₂)
    (hmod₁ : ∀ a : H₁, modularCharacter (a : G) = modularCharacter a)
    (hmod₂ : ∀ a : H₂, modularCharacter (a : G) = modularCharacter a)
    {P : orbitRel.Quotient H₁ G → Prop} (hP : ∀ᵐ q ∂ν₁.quotientMeasure μ, P q) :
    ∀ᵐ q ∂ν₂.quotientMeasure μ, ∀ᵐ p ∂(measureSubgroupOf h ν₁).quotientMeasure ν₂,
      P (Quotient.mk (orbitRel H₁ G) (p.out * q.out)) := by
  -- Integrate the indicator of a measurable null set containing the exceptional points.
  obtain ⟨s, hs_sub, hs, hs_null⟩ := exists_measurable_superset_of_null hP
  have h_ind : Measurable (s.indicator (1 : orbitRel.Quotient H₁ G → ℝ≥0∞)) :=
    measurable_one.indicator hs
  have h_int := lintegral_quotientMeasure_stages (μ := μ) (ν₁ := ν₁) (ν₂ := ν₂) h hmod₁ hmod₂ h_ind
  rw [lintegral_indicator_one hs, hs_null] at h_int
  filter_upwards [(lintegral_eq_zero_iff
    (measurable_lintegral_quotientMk_out_mul h hmod₁ hmod₂ h_ind)).1 h_int.symm] with q hq
  filter_upwards [(lintegral_eq_zero_iff
    (h_ind.comp (measurable_quotientMk_out_mul q.out))).1 hq] with p hp
  by_contra h_not
  have h_mem : Quotient.mk (orbitRel H₁ G) (p.out * q.out) ∈ s := hs_sub h_not
  simp [h_mem] at hp

/-- **Integration in stages for integrable functions**: for closed subgroups `H₁ ≤ H₂` of `G` whose
modular characters are restrictions of that of `G`, and `F` integrable on `H₁ \ G`,
`∫_{H₁ \ G} F = ∫_{H₂ \ G} ∫_{H₁ \ H₂} F(H₁ b g)`. -/
theorem integral_quotientMeasure_stages (h : H₁ ≤ H₂)
    (hmod₁ : ∀ a : H₁, modularCharacter (a : G) = modularCharacter a)
    (hmod₂ : ∀ a : H₂, modularCharacter (a : G) = modularCharacter a)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : orbitRel.Quotient H₁ G → E} (hF : Integrable F (ν₁.quotientMeasure μ)) :
    ∫ q, F q ∂ν₁.quotientMeasure μ =
      ∫ q, ∫ p, F (Quotient.mk (orbitRel H₁ G) (p.out * q.out))
        ∂(measureSubgroupOf h ν₁).quotientMeasure ν₂ ∂ν₂.quotientMeasure μ := by
  have : SecondCountableTopology H₂ :=
    TopologicalSpace.Subtype.secondCountableTopology (H₂ : Set G)
  -- Replace `F` by a strongly measurable function `K`.
  obtain ⟨K, hK, hFK⟩ := hF.aestronglyMeasurable
  have hK_int : Integrable K (ν₁.quotientMeasure μ) := (integrable_congr hFK).1 hF
  rw [integral_congr_ae hFK, integral_congr_ae
    ((ae_ae_quotientMeasure_stages (ν₂ := ν₂) h hmod₁ hmod₂ hFK).mono fun q hq ↦
      integral_congr_ae hq)]
  have hπ := measurePreserving_quotientMk_mul (μ := μ) (ν₁ := ν₁) (ν₂ := ν₂) h hmod₁ hmod₂
  have h_outer : StronglyMeasurable fun q : orbitRel.Quotient H₂ G ↦
      ∫ p, K (Quotient.mk (orbitRel H₁ G) (p.out * q.out))
        ∂(measureSubgroupOf h ν₁).quotientMeasure ν₂ := by
    refine stronglyMeasurable_from_quotient.2 ?_
    simp only [Function.comp_def, Quotient.mk''_eq_mk,
      integral_quotientMk_out_mul h hmod₁ hmod₂ hK]
    exact (hK.comp_measurable hπ.measurable).integral_prod_right'
  have h_prod : Integrable (fun p : G × H₂ ↦ K (Quotient.mk (orbitRel H₁ G) (p.2 * p.1)))
      ((ν₂.cutoffMeasure μ).prod ((measureSubgroupOf h ν₁).cutoffMeasure ν₂)) :=
    hπ.integrable_comp_of_integrable hK_int
  rw [quotientMeasure_def ν₂, integral_map measurable_quotient_mk''.aemeasurable
    h_outer.aestronglyMeasurable, ← hπ.map_eq,
    integral_map hπ.measurable.aemeasurable hK.aestronglyMeasurable, integral_prod _ h_prod]
  simp only [integral_quotientMk_out_mul h hmod₁ hmod₂ hK]

end Subgroup
