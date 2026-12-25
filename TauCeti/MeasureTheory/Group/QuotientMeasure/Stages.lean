/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.QuotientMeasure.Subgroup
public import TauCeti.MeasureTheory.Group.Subgroup
import TauCeti.GroupTheory.Coset.SubgroupOf
import TauCeti.MeasureTheory.Integral.Bind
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

## Main results

* `Subgroup.lintegral_quotientMeasure_stages`, `Subgroup.integral_quotientMeasure_stages`:
  integration in stages for nonnegative measurable and for integrable functions.
* `Subgroup.ae_integrable_quotientMeasure_stages`,
  `Subgroup.integrable_integral_quotientMeasure_stages`: for an integrable function, the inner
  integral of the formula exists almost everywhere and is integrable.

## References

* G. B. Folland, *A Course in Abstract Harmonic Analysis*, CRC Press, 1995, §2.6.
* N. Bourbaki, *Intégration*, chapitre VII, Hermann, 1963.
-/

public section

open MeasureTheory Measure MulAction Set

open scoped ENNReal NNReal

namespace Subgroup

variable {G : Type*} [Group G] {H₁ H₂ : Subgroup G}

variable [TopologicalSpace G]

/-- For `H₁ ≤ H₂`, the group `H₁` as a subgroup of `H₂` is locally compact if `H₁` is. -/
private theorem locallyCompactSpace_subgroupOf [LocallyCompactSpace H₁] (h : H₁ ≤ H₂) :
    LocallyCompactSpace (H₁.subgroupOf H₂) :=
  (subgroupOfContinuousMulEquivOfLe h).toHomeomorph.locallyCompactSpace_iff.2 inferInstance

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [LocallyCompactSpace H₁]
  [LocallyCompactSpace H₂] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G]
  [BorelSpace G]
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
  have := locallyCompactSpace_subgroupOf h
  -- Unfold `H₂` along `H₁`, then `G` along `H₂`.
  have h_H₂ : MeasurePreserving (fun p : H₂ × H₁ ↦ (subgroupOfEquivOfLe h).symm p.2 • p.1)
      (((measureSubgroupOf h ν₁).cutoffMeasure ν₂).prod ν₁) ν₂ :=
    ((H₁.subgroupOf H₂).measurePreserving_smul_cutoffMeasure
      (modularCharacter_coe_eq_of_le h hmod₁ hmod₂)).comp
      ((MeasurePreserving.id _).prod (measurePreserving_subgroupOfEquivOfLe_symm h ν₁))
  have h_unfold : MeasurePreserving (fun p : (G × H₂) × H₁ ↦ p.2 • ((p.1.2 : G) * p.1.1))
      (((ν₂.cutoffMeasure μ).prod ((measureSubgroupOf h ν₁).cutoffMeasure ν₂)).prod ν₁) μ := by
    convert ((H₂.measurePreserving_smul_cutoffMeasure hmod₂).comp
      ((MeasurePreserving.id (ν₂.cutoffMeasure μ)).prod h_H₂)).comp
      (measurePreserving_prodAssoc _ _ _) using 1
    funext ⟨⟨g, b⟩, a⟩
    simp [MeasurableEquiv.prodAssoc, Subgroup.smul_def, mul_assoc]
  have hT : Measurable fun p : G × H₂ ↦ (p.2 : G) * p.1 := by fun_prop
  have h_mk : Measurable (Quotient.mk (orbitRel H₁ G)) := measurable_quotient_mk''
  have h_dist := identDistrib_cutoffMeasure_of_measurePreserving (.id ν₁) h_unfold h_mk hT
    fun a x ↦ Quotient.sound (mem_orbit x a)
  exact ⟨h_mk.comp hT, by
    simp only [quotientMeasure_def, h_dist.map_eq, Function.comp_def]⟩

omit [IsClosed (H₂ : Set G)] [ν₂.IsOpenPosMeasure] in
/-- The integrals over `H₁ \ H₂` in `lintegral_quotientMeasure_stages`: right translation by the
element of `H₂` relating `g` to the representative of `H₂ g` preserves the quotient measure on
`H₁ \ H₂`. -/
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
  have := locallyCompactSpace_subgroupOf h
  obtain ⟨a, ha⟩ := TauCeti.MulAction.exists_smul_out_eq (G := H₂) (y := g) rfl
  have := (H₁.subgroupOf H₂).smulInvariantMeasure_quotientMeasure (μ := ν₂)
    (ν := measureSubgroupOf h ν₁) (modularCharacter_coe_eq_of_le h hmod₁ hmod₂)
  refine ⟨_, (measurePreserving_smul (MulOpposite.op a) _).comp
    (measurePreserving_quotient_mk_quotientMeasure _ ν₂), fun b ↦ ?_⟩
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

omit [IsClosed (H₂ : Set G)] [ν₂.IsOpenPosMeasure] in
private theorem measurable_map_quotientMk_out_mul (h : H₁ ≤ H₂)
    (hmod₁ : ∀ a : H₁, modularCharacter (a : G) = modularCharacter a)
    (hmod₂ : ∀ a : H₂, modularCharacter (a : G) = modularCharacter a) :
    Measurable fun q : orbitRel.Quotient H₂ G ↦
      ((measureSubgroupOf h ν₁).quotientMeasure ν₂).map
        fun p ↦ Quotient.mk (orbitRel H₁ G) (p.out * q.out) := by
  refine measurable_of_measurable_coe _ fun s hs ↦ ?_
  have h_ind : Measurable (s.indicator (1 : orbitRel.Quotient H₁ G → ℝ≥0∞)) :=
    measurable_one.indicator hs
  simpa only [← lintegral_map h_ind (measurable_quotientMk_out_mul _),
    lintegral_indicator_one hs] using
    measurable_lintegral_quotientMk_out_mul (ν₁ := ν₁) (ν₂ := ν₂) h hmod₁ hmod₂ h_ind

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

/-- By integration in stages, the quotient measure on `H₁ \ G` is the mixture, over `H₂ \ G`, of the
images in it of the quotient measure on `H₁ \ H₂`. -/
private theorem quotientMeasure_eq_bind (h : H₁ ≤ H₂)
    (hmod₁ : ∀ a : H₁, modularCharacter (a : G) = modularCharacter a)
    (hmod₂ : ∀ a : H₂, modularCharacter (a : G) = modularCharacter a) :
    ν₁.quotientMeasure μ = (ν₂.quotientMeasure μ).bind fun q ↦
      ((measureSubgroupOf h ν₁).quotientMeasure ν₂).map
        fun p ↦ Quotient.mk (orbitRel H₁ G) (p.out * q.out) := by
  refine ext_of_lintegral _ fun F hF ↦ ?_
  rw [lintegral_bind (measurable_map_quotientMk_out_mul h hmod₁ hmod₂).aemeasurable hF.aemeasurable,
    lintegral_quotientMeasure_stages (ν₂ := ν₂) h hmod₁ hmod₂ hF]
  exact lintegral_congr fun q ↦ (lintegral_map hF (measurable_quotientMk_out_mul q.out)).symm

/-- A property that holds almost everywhere on `H₁ \ G` holds, for almost every coset `H₂ g`, at
`H₁ b g` for almost every coset `H₁ b` in `H₁ \ H₂`. -/
theorem ae_ae_quotientMeasure_stages (h : H₁ ≤ H₂)
    (hmod₁ : ∀ a : H₁, modularCharacter (a : G) = modularCharacter a)
    (hmod₂ : ∀ a : H₂, modularCharacter (a : G) = modularCharacter a)
    {P : orbitRel.Quotient H₁ G → Prop} (hP : ∀ᵐ q ∂ν₁.quotientMeasure μ, P q) :
    ∀ᵐ q ∂ν₂.quotientMeasure μ, ∀ᵐ p ∂(measureSubgroupOf h ν₁).quotientMeasure ν₂,
      P (Quotient.mk (orbitRel H₁ G) (p.out * q.out)) := by
  rw [quotientMeasure_eq_bind (ν₂ := ν₂) h hmod₁ hmod₂] at hP
  exact (ae_ae_of_ae_bind (measurable_map_quotientMk_out_mul h hmod₁ hmod₂).aemeasurable hP).mono
    fun q hq ↦ ae_of_ae_map (measurable_quotientMk_out_mul q.out).aemeasurable hq

variable {E : Type*} [NormedAddCommGroup E] {F : orbitRel.Quotient H₁ G → E}

/-- For `F` integrable on `H₁ \ G` and almost every coset `H₂ g`, the function `H₁ b ↦ F(H₁ b g)` is
integrable on `H₁ \ H₂`. -/
theorem ae_integrable_quotientMeasure_stages (h : H₁ ≤ H₂)
    (hmod₁ : ∀ a : H₁, modularCharacter (a : G) = modularCharacter a)
    (hmod₂ : ∀ a : H₂, modularCharacter (a : G) = modularCharacter a)
    (hF : Integrable F (ν₁.quotientMeasure μ)) :
    ∀ᵐ q ∂ν₂.quotientMeasure μ,
      Integrable (fun p ↦ F (Quotient.mk (orbitRel H₁ G) (p.out * q.out)))
        ((measureSubgroupOf h ν₁).quotientMeasure ν₂) := by
  rw [quotientMeasure_eq_bind (ν₂ := ν₂) h hmod₁ hmod₂] at hF
  exact ((integrable_bind_iff (measurable_map_quotientMk_out_mul h hmod₁ hmod₂).aemeasurable
    hF.aestronglyMeasurable).1 hF).1.mono
      fun q hq ↦ hq.comp_measurable (measurable_quotientMk_out_mul q.out)

variable [NormedSpace ℝ E]

private theorem ae_integral_map_quotientMk_out_mul (h : H₁ ≤ H₂)
    (hmod₁ : ∀ a : H₁, modularCharacter (a : G) = modularCharacter a)
    (hmod₂ : ∀ a : H₂, modularCharacter (a : G) = modularCharacter a)
    (hF : Integrable F (ν₁.quotientMeasure μ)) :
    ∀ᵐ q ∂ν₂.quotientMeasure μ,
      ∫ x, F x ∂((measureSubgroupOf h ν₁).quotientMeasure ν₂).map
          (fun p ↦ Quotient.mk (orbitRel H₁ G) (p.out * q.out)) =
        ∫ p, F (Quotient.mk (orbitRel H₁ G) (p.out * q.out))
          ∂(measureSubgroupOf h ν₁).quotientMeasure ν₂ := by
  rw [quotientMeasure_eq_bind (ν₂ := ν₂) h hmod₁ hmod₂] at hF
  exact (ae_aestronglyMeasurable_bind
    (measurable_map_quotientMk_out_mul h hmod₁ hmod₂).aemeasurable hF.aestronglyMeasurable).mono
      fun q hq ↦ integral_map (measurable_quotientMk_out_mul q.out).aemeasurable hq

/-- For `F` integrable on `H₁ \ G`, the integral `∫_{H₁ \ H₂} F(H₁ b g)` is integrable over
`H₂ \ G`. -/
theorem integrable_integral_quotientMeasure_stages (h : H₁ ≤ H₂)
    (hmod₁ : ∀ a : H₁, modularCharacter (a : G) = modularCharacter a)
    (hmod₂ : ∀ a : H₂, modularCharacter (a : G) = modularCharacter a)
    (hF : Integrable F (ν₁.quotientMeasure μ)) :
    Integrable (fun q ↦ ∫ p, F (Quotient.mk (orbitRel H₁ G) (p.out * q.out))
      ∂(measureSubgroupOf h ν₁).quotientMeasure ν₂) (ν₂.quotientMeasure μ) := by
  refine (integrable_congr (ae_integral_map_quotientMk_out_mul h hmod₁ hmod₂ hF)).1 ?_
  rw [quotientMeasure_eq_bind (ν₂ := ν₂) h hmod₁ hmod₂] at hF
  exact integrable_integral_bind
    (measurable_map_quotientMk_out_mul h hmod₁ hmod₂).aemeasurable hF

/-- **Integration in stages for integrable functions**: for closed subgroups `H₁ ≤ H₂` of `G` whose
modular characters are restrictions of that of `G`, and `F` integrable on `H₁ \ G`,
`∫_{H₁ \ G} F = ∫_{H₂ \ G} ∫_{H₁ \ H₂} F(H₁ b g)`. The inner integral exists for almost every coset
`H₂ g` (`Subgroup.ae_integrable_quotientMeasure_stages`) and is integrable over `H₂ \ G`
(`Subgroup.integrable_integral_quotientMeasure_stages`). -/
theorem integral_quotientMeasure_stages (h : H₁ ≤ H₂)
    (hmod₁ : ∀ a : H₁, modularCharacter (a : G) = modularCharacter a)
    (hmod₂ : ∀ a : H₂, modularCharacter (a : G) = modularCharacter a)
    (hF : Integrable F (ν₁.quotientMeasure μ)) :
    ∫ q, F q ∂ν₁.quotientMeasure μ =
      ∫ q, ∫ p, F (Quotient.mk (orbitRel H₁ G) (p.out * q.out))
        ∂(measureSubgroupOf h ν₁).quotientMeasure ν₂ ∂ν₂.quotientMeasure μ := by
  rw [← integral_congr_ae (ae_integral_map_quotientMk_out_mul h hmod₁ hmod₂ hF)]
  have h_bind := quotientMeasure_eq_bind (μ := μ) (ν₁ := ν₁) (ν₂ := ν₂) h hmod₁ hmod₂
  rw [h_bind] at hF ⊢
  exact integral_bind (measurable_map_quotientMk_out_mul h hmod₁ hmod₂).aemeasurable hF

end Subgroup
