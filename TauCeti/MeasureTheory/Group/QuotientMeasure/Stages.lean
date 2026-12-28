/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.QuotientMeasure.Subgroup
public import TauCeti.MeasureTheory.Group.Subgroup
import TauCeti.GroupTheory.Coset.SubgroupOf
import TauCeti.MeasureTheory.Group.Arithmetic
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Topology.Algebra.Group.Subgroup

/-!
# Integration over `H₁ \ G` in stages

Let `H₁ ≤ H₂` be subgroups of a measurable group `G`, with right invariant measures `ν₁`, `ν₂` and a
measure `μ` on `G`, such that the actions of `H₁` on `H₂` and on `G` have orbit cutoffs. If the
unfolding hypothesis of `TauCeti/MeasureTheory/Group/QuotientMeasure/Basic.lean` holds for `H₂`
acting on `G` and for `H₁` acting on `H₂`, then
`∫_{H₁ \ G} F = ∫_{H₂ \ G} ∫_{H₁ \ H₂} F(H₁ h g)`.
These results have additive versions.

For closed subgroups of a second countable locally compact Hausdorff group and right Haar measures,
the unfolding hypotheses hold if the modular character of `G` agrees with that of `H₁` on `H₁` and
with that of `H₂` on `H₂`. Then the modular characters of `H₂` and `H₁` agree on `H₁`, so the
three quotient measures `ν₁.quotientMeasure μ`, `ν₂.quotientMeasure μ` and
`(measureSubgroupOf h ν₁).quotientMeasure ν₂`, for `h : H₁ ≤ H₂`, all satisfy Weil's integration
formula.

In the statements `H₁` is viewed as the subgroup `H₁.subgroupOf H₂` of `H₂`, and
`Subgroup.measureSubgroupOf` transports `ν₁` to it.

## Main results

* `MeasureTheory.Measure.lintegral_quotientMeasure_stages`,
  `MeasureTheory.Measure.integral_quotientMeasure_stages`: integration in stages for nonnegative
  measurable and for integrable functions.
* `MeasureTheory.Measure.measurable_lintegral_quotientMeasure_stages`: the inner integral for a
  nonnegative measurable function is measurable, so that the formula can be iterated.
* `MeasureTheory.Measure.ae_integrable_quotientMeasure_stages`,
  `MeasureTheory.Measure.integrable_integral_quotientMeasure_stages`: for an integrable function,
  the inner integral of the formula exists almost everywhere and is integrable.
* `Subgroup.measurePreserving_smul_cutoffMeasure_subgroupOf`: the unfolding hypothesis for `H₁`
  acting on `H₂`, if the modular characters of `H₁` and `H₂` agree on `H₁`.
* `Subgroup.lintegral_quotientMeasure_stages`, `Subgroup.integral_quotientMeasure_stages`, and the
  other results in the namespace `Subgroup`: the same for closed subgroups, under the condition on
  the modular characters.

## References

* G. B. Folland, *A Course in Abstract Harmonic Analysis*, CRC Press, 1995, §2.6.
* N. Bourbaki, *Intégration*, chapitre VII, Hermann, 1963.
-/

public section

open MeasureTheory Measure MulAction Set Subgroup

open scoped ENNReal NNReal

/-! ### Stages from the unfolding hypotheses -/

namespace MeasureTheory.Measure

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] {H₁ H₂ : Subgroup G}
  {μ : Measure G} {ν₁ : Measure H₁} {ν₂ : Measure H₂} [SFinite ν₁] [ν₂.IsMulRightInvariant]
  [SFinite ν₂]

omit [ν₂.IsMulRightInvariant] in
/-- `(g, b) ↦ H₁ b g` carries the product of cutoff measures for `H₂ \ G` and `H₁ \ H₂` to the
quotient measure on `H₁ \ G`. -/
@[to_additive]
private theorem measurePreserving_quotientMk_mul [SFinite μ] [HasOrbitCutoff ν₁ G] (h : H₁ ≤ H₂)
    (hν₂ : MeasurePreserving (fun p : H₂ × H₁.subgroupOf H₂ ↦ p.2 • p.1)
      (((measureSubgroupOf h ν₁).cutoffMeasure ν₂).prod (measureSubgroupOf h ν₁)) ν₂)
    (hμ : MeasurePreserving (fun p : G × H₂ ↦ p.2 • p.1) ((ν₂.cutoffMeasure μ).prod ν₂) μ) :
    MeasurePreserving (fun p : G × H₂ ↦ Quotient.mk (orbitRel H₁ G) (p.2 * p.1))
      ((ν₂.cutoffMeasure μ).prod ((measureSubgroupOf h ν₁).cutoffMeasure ν₂))
      (ν₁.quotientMeasure μ) := by
  -- Unfold `H₂` along `H₁`, then `G` along `H₂`.
  have h_H₂ : MeasurePreserving (fun p : H₂ × H₁ ↦ (subgroupOfEquivOfLe h).symm p.2 • p.1)
      (((measureSubgroupOf h ν₁).cutoffMeasure ν₂).prod ν₁) ν₂ :=
    hν₂.comp ((MeasurePreserving.id _).prod (measurePreserving_subgroupOfEquivOfLe_symm h ν₁))
  have h_unfold : MeasurePreserving (fun p : (G × H₂) × H₁ ↦ p.2 • ((p.1.2 : G) * p.1.1))
      (((ν₂.cutoffMeasure μ).prod ((measureSubgroupOf h ν₁).cutoffMeasure ν₂)).prod ν₁) μ := by
    convert (hμ.comp ((MeasurePreserving.id (ν₂.cutoffMeasure μ)).prod h_H₂)).comp
      (measurePreserving_prodAssoc _ _ _) using 1
    funext ⟨⟨g, b⟩, a⟩
    simp [MeasurableEquiv.prodAssoc, Subgroup.smul_def, mul_assoc]
  have hT : Measurable fun p : G × H₂ ↦ (p.2 : G) * p.1 := by fun_prop
  have h_mk : Measurable (Quotient.mk (orbitRel H₁ G)) := measurable_quotient_mk''
  have h_dist := identDistrib_cutoffMeasure_of_measurePreserving (.id ν₁) h_unfold h_mk hT
    fun a x ↦ Quotient.sound (mem_orbit x a)
  exact ⟨h_mk.comp hT, by
    simp only [quotientMeasure_def, h_dist.map_eq, Function.comp_def]⟩

omit [SFinite ν₂] in
/-- The integrals over `H₁ \ H₂` in `lintegral_quotientMeasure_stages`: right translation by the
element of `H₂` relating `g` to the representative of `H₂ g` preserves the quotient measure on
`H₁ \ H₂`. -/
@[to_additive]
private theorem exists_measurePreserving_quotientMk_out_mul (h : H₁ ≤ H₂)
    [HasOrbitCutoff (measureSubgroupOf h ν₁) H₂]
    (hν₂ : MeasurePreserving (fun p : H₂ × H₁.subgroupOf H₂ ↦ p.2 • p.1)
      (((measureSubgroupOf h ν₁).cutoffMeasure ν₂).prod (measureSubgroupOf h ν₁)) ν₂) (g : G) :
    ∃ T : H₂ → orbitRel.Quotient (H₁.subgroupOf H₂) H₂,
      MeasurePreserving T ((measureSubgroupOf h ν₁).cutoffMeasure ν₂)
        ((measureSubgroupOf h ν₁).quotientMeasure ν₂) ∧
      ∀ b : H₂, Quotient.mk (orbitRel H₁ G)
        ((T b).out * (Quotient.mk (orbitRel H₂ G) g).out) =
          Quotient.mk (orbitRel H₁ G) (b * g) := by
  obtain ⟨a, ha⟩ := TauCeti.MulAction.exists_smul_out_eq (G := H₂) (y := g) rfl
  have := smulInvariantMeasure_quotientMeasure hν₂ H₂ᵐᵒᵖ
  refine ⟨_, (measurePreserving_smul (MulOpposite.op a) _).comp
    (measurePreserving_quotient_mk_quotientMeasure _ ν₂), fun b ↦ ?_⟩
  rw [Function.comp_apply, orbitRel.Quotient.smul_mk, quotientMk_out_mul]
  conv_rhs => rw [← ha]
  simp [Subgroup.smul_def, mul_assoc]

omit [SFinite ν₂] in
@[to_additive]
private theorem lintegral_quotientMk_out_mul (h : H₁ ≤ H₂)
    [HasOrbitCutoff (measureSubgroupOf h ν₁) H₂]
    (hν₂ : MeasurePreserving (fun p : H₂ × H₁.subgroupOf H₂ ↦ p.2 • p.1)
      (((measureSubgroupOf h ν₁).cutoffMeasure ν₂).prod (measureSubgroupOf h ν₁)) ν₂)
    {F : orbitRel.Quotient H₁ G → ℝ≥0∞} (hF : Measurable F) (g : G) :
    ∫⁻ p, F (Quotient.mk (orbitRel H₁ G) (p.out * (Quotient.mk (orbitRel H₂ G) g).out))
        ∂(measureSubgroupOf h ν₁).quotientMeasure ν₂ =
      ∫⁻ b : H₂, F (Quotient.mk (orbitRel H₁ G) (b * g))
        ∂(measureSubgroupOf h ν₁).cutoffMeasure ν₂ := by
  obtain ⟨T, hT, hT_mk⟩ := exists_measurePreserving_quotientMk_out_mul h hν₂ g
  have h_meas (g : G) : Measurable fun p : orbitRel.Quotient (H₁.subgroupOf H₂) H₂ ↦
      F (Quotient.mk (orbitRel H₁ G) (p.out * g)) := hF.comp (measurable_quotientMk_out_mul g)
  rw [← hT.map_eq, lintegral_map (h_meas _) hT.measurable]
  simp only [hT_mk]

/-- The inner integral `H₂ g ↦ ∫_{H₁ \ H₂} F(H₁ b g)` of integration in stages is a measurable
function on `H₂ \ G`, for measurable `F` on `H₁ \ G` with values in `[0, ∞]`. -/
@[to_additive /-- The inner integral `H₂ + g ↦ ∫_{H₁ \ H₂} F(H₁ + b + g)` of integration in stages
is a measurable function on `H₂ \ G`, for measurable `F` on `H₁ \ G` with values in `[0, ∞]`. -/]
theorem measurable_lintegral_quotientMeasure_stages (h : H₁ ≤ H₂)
    [HasOrbitCutoff (measureSubgroupOf h ν₁) H₂]
    (hν₂ : MeasurePreserving (fun p : H₂ × H₁.subgroupOf H₂ ↦ p.2 • p.1)
      (((measureSubgroupOf h ν₁).cutoffMeasure ν₂).prod (measureSubgroupOf h ν₁)) ν₂)
    {F : orbitRel.Quotient H₁ G → ℝ≥0∞} (hF : Measurable F) :
    Measurable fun q : orbitRel.Quotient H₂ G ↦
      ∫⁻ p, F (Quotient.mk (orbitRel H₁ G) (p.out * q.out))
        ∂(measureSubgroupOf h ν₁).quotientMeasure ν₂ := by
  refine measurable_from_quotient.2 ?_
  simp only [Function.comp_def, Quotient.mk''_eq_mk, lintegral_quotientMk_out_mul h hν₂ hF]
  have h_mk : Measurable fun p : G × H₂ ↦ Quotient.mk (orbitRel H₁ G) (p.2 * p.1) :=
    measurable_quotient_mk''.comp (by fun_prop)
  exact (hF.comp h_mk).lintegral_prod_right'

@[to_additive]
private theorem measurable_map_quotientMk_out_mul (h : H₁ ≤ H₂)
    [HasOrbitCutoff (measureSubgroupOf h ν₁) H₂]
    (hν₂ : MeasurePreserving (fun p : H₂ × H₁.subgroupOf H₂ ↦ p.2 • p.1)
      (((measureSubgroupOf h ν₁).cutoffMeasure ν₂).prod (measureSubgroupOf h ν₁)) ν₂) :
    Measurable fun q : orbitRel.Quotient H₂ G ↦
      ((measureSubgroupOf h ν₁).quotientMeasure ν₂).map
        fun p ↦ Quotient.mk (orbitRel H₁ G) (p.out * q.out) := by
  refine measurable_of_measurable_coe _ fun s hs ↦ ?_
  have h_ind : Measurable (s.indicator (1 : orbitRel.Quotient H₁ G → ℝ≥0∞)) :=
    measurable_one.indicator hs
  simpa only [← lintegral_map h_ind (measurable_quotientMk_out_mul _),
    lintegral_indicator_one hs] using measurable_lintegral_quotientMeasure_stages h hν₂ h_ind

variable [SFinite μ] [HasOrbitCutoff ν₁ G] (h : H₁ ≤ H₂)
  [HasOrbitCutoff (measureSubgroupOf h ν₁) H₂]

/-- The quotient measure on `H₁ \ G` is the mixture, over `H₂ \ G`, of the
images in it of the quotient measure on `H₁ \ H₂`. -/
@[to_additive]
private theorem quotientMeasure_eq_bind
    (hν₂ : MeasurePreserving (fun p : H₂ × H₁.subgroupOf H₂ ↦ p.2 • p.1)
      (((measureSubgroupOf h ν₁).cutoffMeasure ν₂).prod (measureSubgroupOf h ν₁)) ν₂)
    (hμ : MeasurePreserving (fun p : G × H₂ ↦ p.2 • p.1) ((ν₂.cutoffMeasure μ).prod ν₂) μ) :
    ν₁.quotientMeasure μ = (ν₂.quotientMeasure μ).bind fun q ↦
      ((measureSubgroupOf h ν₁).quotientMeasure ν₂).map
        fun p ↦ Quotient.mk (orbitRel H₁ G) (p.out * q.out) := by
  have hπ := measurePreserving_quotientMk_mul h hν₂ hμ
  refine ext_of_lintegral _ fun F hF ↦ ?_
  have h_meas : Measurable fun p : G × H₂ ↦ F (Quotient.mk (orbitRel H₁ G) (p.2 * p.1)) :=
    hF.comp hπ.measurable
  rw [lintegral_bind_map (measurable_map_quotientMk_out_mul h hν₂).aemeasurable
      (.of_forall fun q ↦ (measurable_quotientMk_out_mul q.out).aemeasurable) hF.aemeasurable,
    lintegral_quotientMeasure (measurable_lintegral_quotientMeasure_stages h hν₂ hF).aemeasurable,
    ← hπ.map_eq, lintegral_map hF hπ.measurable, lintegral_prod _ h_meas.aemeasurable]
  simp only [lintegral_quotientMk_out_mul h hν₂ hF]

/-- **Integration in stages for nonnegative functions**: for subgroups `H₁ ≤ H₂` of `G` such that
`(b, a) ↦ a b` unfolds `ν₂` along `H₁` and `(g, b) ↦ b g` unfolds `μ` along `H₂`, and almost
everywhere measurable `F` on `H₁ \ G` with values in `[0, ∞]`,
`∫_{H₁ \ G} F = ∫_{H₂ \ G} ∫_{H₁ \ H₂} F(H₁ b g)`. For the hypotheses see
`MeasureTheory.measurePreserving_cutoffMeasure` and
`Subgroup.measurePreserving_smul_cutoffMeasure`. For measurable `F` the inner integral is a
measurable function on `H₂ \ G`
(`MeasureTheory.Measure.measurable_lintegral_quotientMeasure_stages`). -/
@[to_additive /-- **Integration in stages for nonnegative functions**: for additive subgroups
`H₁ ≤ H₂` of `G` such that `(b, a) ↦ a + b` unfolds `ν₂` along `H₁` and `(g, b) ↦ b + g` unfolds `μ`
along `H₂`, and almost everywhere measurable `F` on `H₁ \ G` with values in `[0, ∞]`,
`∫_{H₁ \ G} F = ∫_{H₂ \ G} ∫_{H₁ \ H₂} F(H₁ + b + g)`. For the hypotheses see
`MeasureTheory.measurePreserving_addCutoffMeasure`. For measurable `F` the inner integral is
a measurable function on `H₂ \ G`
(`MeasureTheory.Measure.measurable_lintegral_addQuotientMeasure_stages`). -/]
theorem lintegral_quotientMeasure_stages
    (hν₂ : MeasurePreserving (fun p : H₂ × H₁.subgroupOf H₂ ↦ p.2 • p.1)
      (((measureSubgroupOf h ν₁).cutoffMeasure ν₂).prod (measureSubgroupOf h ν₁)) ν₂)
    (hμ : MeasurePreserving (fun p : G × H₂ ↦ p.2 • p.1) ((ν₂.cutoffMeasure μ).prod ν₂) μ)
    {F : orbitRel.Quotient H₁ G → ℝ≥0∞} (hF : AEMeasurable F (ν₁.quotientMeasure μ)) :
    ∫⁻ q, F q ∂ν₁.quotientMeasure μ =
      ∫⁻ q, ∫⁻ p, F (Quotient.mk (orbitRel H₁ G) (p.out * q.out))
        ∂(measureSubgroupOf h ν₁).quotientMeasure ν₂ ∂ν₂.quotientMeasure μ := by
  have h_bind := quotientMeasure_eq_bind h hν₂ hμ
  rw [h_bind] at hF ⊢
  exact lintegral_bind_map (measurable_map_quotientMk_out_mul h hν₂).aemeasurable
    (.of_forall fun q ↦ (measurable_quotientMk_out_mul q.out).aemeasurable) hF

/-- A property that holds almost everywhere on `H₁ \ G` holds, for almost every coset `H₂ g`, at
`H₁ b g` for almost every coset `H₁ b` in `H₁ \ H₂`. -/
@[to_additive /-- A property that holds almost everywhere on `H₁ \ G` holds, for almost every coset
`H₂ + g`, at `H₁ + b + g` for almost every coset `H₁ + b` in `H₁ \ H₂`. -/]
theorem ae_ae_quotientMeasure_stages
    (hν₂ : MeasurePreserving (fun p : H₂ × H₁.subgroupOf H₂ ↦ p.2 • p.1)
      (((measureSubgroupOf h ν₁).cutoffMeasure ν₂).prod (measureSubgroupOf h ν₁)) ν₂)
    (hμ : MeasurePreserving (fun p : G × H₂ ↦ p.2 • p.1) ((ν₂.cutoffMeasure μ).prod ν₂) μ)
    {P : orbitRel.Quotient H₁ G → Prop} (hP : ∀ᵐ q ∂ν₁.quotientMeasure μ, P q) :
    ∀ᵐ q ∂ν₂.quotientMeasure μ, ∀ᵐ p ∂(measureSubgroupOf h ν₁).quotientMeasure ν₂,
      P (Quotient.mk (orbitRel H₁ G) (p.out * q.out)) := by
  rw [quotientMeasure_eq_bind h hν₂ hμ] at hP
  exact ae_ae_comp_of_ae_bind_map (measurable_map_quotientMk_out_mul h hν₂).aemeasurable
    (.of_forall fun q ↦ (measurable_quotientMk_out_mul q.out).aemeasurable) hP

variable {E : Type*} [NormedAddCommGroup E] {F : orbitRel.Quotient H₁ G → E}

/-- For `F` integrable on `H₁ \ G` and almost every coset `H₂ g`, the function `H₁ b ↦ F(H₁ b g)` is
integrable on `H₁ \ H₂`. -/
@[to_additive /-- For `F` integrable on `H₁ \ G` and almost every coset `H₂ + g`, the function
`H₁ + b ↦ F(H₁ + b + g)` is integrable on `H₁ \ H₂`. -/]
theorem ae_integrable_quotientMeasure_stages
    (hν₂ : MeasurePreserving (fun p : H₂ × H₁.subgroupOf H₂ ↦ p.2 • p.1)
      (((measureSubgroupOf h ν₁).cutoffMeasure ν₂).prod (measureSubgroupOf h ν₁)) ν₂)
    (hμ : MeasurePreserving (fun p : G × H₂ ↦ p.2 • p.1) ((ν₂.cutoffMeasure μ).prod ν₂) μ)
    (hF : Integrable F (ν₁.quotientMeasure μ)) :
    ∀ᵐ q ∂ν₂.quotientMeasure μ,
      Integrable (fun p ↦ F (Quotient.mk (orbitRel H₁ G) (p.out * q.out)))
        ((measureSubgroupOf h ν₁).quotientMeasure ν₂) := by
  rw [quotientMeasure_eq_bind h hν₂ hμ] at hF
  exact ae_integrable_comp_of_bind_map (measurable_map_quotientMk_out_mul h hν₂).aemeasurable
    (.of_forall fun q ↦ (measurable_quotientMk_out_mul q.out).aemeasurable) hF

variable [NormedSpace ℝ E]

/-- For `F` integrable on `H₁ \ G`, the integral `∫_{H₁ \ H₂} F(H₁ b g)` is integrable over
`H₂ \ G`. -/
@[to_additive /-- For `F` integrable on `H₁ \ G`, the integral `∫_{H₁ \ H₂} F(H₁ + b + g)` is
integrable over `H₂ \ G`. -/]
theorem integrable_integral_quotientMeasure_stages
    (hν₂ : MeasurePreserving (fun p : H₂ × H₁.subgroupOf H₂ ↦ p.2 • p.1)
      (((measureSubgroupOf h ν₁).cutoffMeasure ν₂).prod (measureSubgroupOf h ν₁)) ν₂)
    (hμ : MeasurePreserving (fun p : G × H₂ ↦ p.2 • p.1) ((ν₂.cutoffMeasure μ).prod ν₂) μ)
    (hF : Integrable F (ν₁.quotientMeasure μ)) :
    Integrable (fun q ↦ ∫ p, F (Quotient.mk (orbitRel H₁ G) (p.out * q.out))
      ∂(measureSubgroupOf h ν₁).quotientMeasure ν₂) (ν₂.quotientMeasure μ) := by
  rw [quotientMeasure_eq_bind h hν₂ hμ] at hF
  exact integrable_integral_comp_of_bind_map
    (measurable_map_quotientMk_out_mul h hν₂).aemeasurable
    (.of_forall fun q ↦ (measurable_quotientMk_out_mul q.out).aemeasurable) hF

/-- **Integration in stages for integrable functions**: for subgroups `H₁ ≤ H₂` of `G` such that
`(b, a) ↦ a b` unfolds `ν₂` along `H₁` and `(g, b) ↦ b g` unfolds `μ` along `H₂`, and `F` integrable
on `H₁ \ G`, `∫_{H₁ \ G} F = ∫_{H₂ \ G} ∫_{H₁ \ H₂} F(H₁ b g)`. The inner integral exists for almost
every coset `H₂ g` (`MeasureTheory.Measure.ae_integrable_quotientMeasure_stages`) and is integrable
over `H₂ \ G` (`MeasureTheory.Measure.integrable_integral_quotientMeasure_stages`). -/
@[to_additive /-- **Integration in stages for integrable functions**: for additive subgroups
`H₁ ≤ H₂` of `G` such that `(b, a) ↦ a + b` unfolds `ν₂` along `H₁` and `(g, b) ↦ b + g` unfolds `μ`
along `H₂`, and `F` integrable on `H₁ \ G`,
`∫_{H₁ \ G} F = ∫_{H₂ \ G} ∫_{H₁ \ H₂} F(H₁ + b + g)`. The inner integral exists for almost every
coset `H₂ + g` (`MeasureTheory.Measure.ae_integrable_addQuotientMeasure_stages`) and is integrable
over `H₂ \ G` (`MeasureTheory.Measure.integrable_integral_addQuotientMeasure_stages`). -/]
theorem integral_quotientMeasure_stages
    (hν₂ : MeasurePreserving (fun p : H₂ × H₁.subgroupOf H₂ ↦ p.2 • p.1)
      (((measureSubgroupOf h ν₁).cutoffMeasure ν₂).prod (measureSubgroupOf h ν₁)) ν₂)
    (hμ : MeasurePreserving (fun p : G × H₂ ↦ p.2 • p.1) ((ν₂.cutoffMeasure μ).prod ν₂) μ)
    (hF : Integrable F (ν₁.quotientMeasure μ)) :
    ∫ q, F q ∂ν₁.quotientMeasure μ =
      ∫ q, ∫ p, F (Quotient.mk (orbitRel H₁ G) (p.out * q.out))
        ∂(measureSubgroupOf h ν₁).quotientMeasure ν₂ ∂ν₂.quotientMeasure μ := by
  have h_bind := quotientMeasure_eq_bind h hν₂ hμ
  rw [h_bind] at hF ⊢
  exact integral_bind_map (measurable_map_quotientMk_out_mul h hν₂).aemeasurable
    (.of_forall fun q ↦ (measurable_quotientMk_out_mul q.out).aemeasurable) hF

end MeasureTheory.Measure

/-! ### Closed subgroups with matching modular characters -/

namespace Subgroup

variable {G : Type*} [Group G] {H₁ H₂ : Subgroup G}
  [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [LocallyCompactSpace H₁]
  [LocallyCompactSpace H₂] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G]
  [BorelSpace G]
  [IsClosed (H₁ : Set G)] [IsClosed (H₂ : Set G)]
  {μ : Measure G} [μ.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μ]
  {ν₁ : Measure H₁} [ν₁.IsMulRightInvariant] [IsFiniteMeasureOnCompacts ν₁] [ν₁.IsOpenPosMeasure]
  {ν₂ : Measure H₂} [ν₂.IsMulRightInvariant] [IsFiniteMeasureOnCompacts ν₂] [ν₂.IsOpenPosMeasure]

omit [LocallyCompactSpace G] [IsClosed (H₂ : Set G)] [ν₂.IsOpenPosMeasure] in
/-- **Unfolding for `H₁` acting on `H₂`.** If the modular characters of `H₁ ≤ H₂` agree on `H₁`,
then `(b, a) ↦ a b` carries the product of the cutoff measure of `ν₂` for `H₁` and of `ν₁` to `ν₂`.
Here `H₁` is read inside `H₂` as `H₁.subgroupOf H₂`. -/
theorem measurePreserving_smul_cutoffMeasure_subgroupOf (h : H₁ ≤ H₂)
    (hmod : ∀ a : H₁, modularCharacter (⟨a, h a.property⟩ : H₂) = modularCharacter a) :
    MeasurePreserving (fun p : H₂ × H₁.subgroupOf H₂ ↦ p.2 • p.1)
      (((measureSubgroupOf h ν₁).cutoffMeasure ν₂).prod (measureSubgroupOf h ν₁)) ν₂ := by
  have := locallyCompactSpace_subgroupOf h
  exact (H₁.subgroupOf H₂).measurePreserving_smul_cutoffMeasure
    (modularCharacter_coe_subgroupOf h hmod)

omit [LocallyCompactSpace G] [IsClosed (H₂ : Set G)] [ν₂.IsOpenPosMeasure] in
/-- The inner integral `H₂ g ↦ ∫_{H₁ \ H₂} F(H₁ b g)` of integration in stages is a measurable
function on `H₂ \ G`, for measurable `F` on `H₁ \ G` with values in `[0, ∞]`. Only the modular
characters of `H₁` and `H₂` need to match. -/
theorem measurable_lintegral_quotientMeasure_stages (h : H₁ ≤ H₂)
    (hmod : ∀ a : H₁, modularCharacter (⟨a, h a.property⟩ : H₂) = modularCharacter a)
    {F : orbitRel.Quotient H₁ G → ℝ≥0∞} (hF : Measurable F) :
    Measurable fun q : orbitRel.Quotient H₂ G ↦
      ∫⁻ p, F (Quotient.mk (orbitRel H₁ G) (p.out * q.out))
        ∂(measureSubgroupOf h ν₁).quotientMeasure ν₂ :=
  Measure.measurable_lintegral_quotientMeasure_stages h
    (measurePreserving_smul_cutoffMeasure_subgroupOf h hmod) hF

/-- **Integration in stages for nonnegative functions**: for closed subgroups `H₁ ≤ H₂` of `G`
whose modular characters are restrictions of that of `G`, and almost everywhere measurable `F` on
`H₁ \ G` with values in `[0, ∞]`, `∫_{H₁ \ G} F = ∫_{H₂ \ G} ∫_{H₁ \ H₂} F(H₁ b g)`. For measurable
`F` the inner integral is a measurable function on `H₂ \ G`
(`Subgroup.measurable_lintegral_quotientMeasure_stages`). -/
theorem lintegral_quotientMeasure_stages (h : H₁ ≤ H₂)
    (hmod₁ : ∀ a : H₁, modularCharacter (a : G) = modularCharacter a)
    (hmod₂ : ∀ a : H₂, modularCharacter (a : G) = modularCharacter a)
    {F : orbitRel.Quotient H₁ G → ℝ≥0∞} (hF : AEMeasurable F (ν₁.quotientMeasure μ)) :
    ∫⁻ q, F q ∂ν₁.quotientMeasure μ =
      ∫⁻ q, ∫⁻ p, F (Quotient.mk (orbitRel H₁ G) (p.out * q.out))
        ∂(measureSubgroupOf h ν₁).quotientMeasure ν₂ ∂ν₂.quotientMeasure μ :=
  Measure.lintegral_quotientMeasure_stages h
    (measurePreserving_smul_cutoffMeasure_subgroupOf h (modularCharacter_mk_eq_of_le h hmod₁ hmod₂))
    (H₂.measurePreserving_smul_cutoffMeasure hmod₂) hF

/-- A property that holds almost everywhere on `H₁ \ G` holds, for almost every coset `H₂ g`, at
`H₁ b g` for almost every coset `H₁ b` in `H₁ \ H₂`. -/
theorem ae_ae_quotientMeasure_stages (h : H₁ ≤ H₂)
    (hmod₁ : ∀ a : H₁, modularCharacter (a : G) = modularCharacter a)
    (hmod₂ : ∀ a : H₂, modularCharacter (a : G) = modularCharacter a)
    {P : orbitRel.Quotient H₁ G → Prop} (hP : ∀ᵐ q ∂ν₁.quotientMeasure μ, P q) :
    ∀ᵐ q ∂ν₂.quotientMeasure μ, ∀ᵐ p ∂(measureSubgroupOf h ν₁).quotientMeasure ν₂,
      P (Quotient.mk (orbitRel H₁ G) (p.out * q.out)) :=
  Measure.ae_ae_quotientMeasure_stages h
    (measurePreserving_smul_cutoffMeasure_subgroupOf h (modularCharacter_mk_eq_of_le h hmod₁ hmod₂))
    (H₂.measurePreserving_smul_cutoffMeasure hmod₂) hP

variable {E : Type*} [NormedAddCommGroup E] {F : orbitRel.Quotient H₁ G → E}

/-- For `F` integrable on `H₁ \ G` and almost every coset `H₂ g`, the function `H₁ b ↦ F(H₁ b g)` is
integrable on `H₁ \ H₂`. -/
theorem ae_integrable_quotientMeasure_stages (h : H₁ ≤ H₂)
    (hmod₁ : ∀ a : H₁, modularCharacter (a : G) = modularCharacter a)
    (hmod₂ : ∀ a : H₂, modularCharacter (a : G) = modularCharacter a)
    (hF : Integrable F (ν₁.quotientMeasure μ)) :
    ∀ᵐ q ∂ν₂.quotientMeasure μ,
      Integrable (fun p ↦ F (Quotient.mk (orbitRel H₁ G) (p.out * q.out)))
        ((measureSubgroupOf h ν₁).quotientMeasure ν₂) :=
  Measure.ae_integrable_quotientMeasure_stages h
    (measurePreserving_smul_cutoffMeasure_subgroupOf h (modularCharacter_mk_eq_of_le h hmod₁ hmod₂))
    (H₂.measurePreserving_smul_cutoffMeasure hmod₂) hF

variable [NormedSpace ℝ E]

/-- For `F` integrable on `H₁ \ G`, the integral `∫_{H₁ \ H₂} F(H₁ b g)` is integrable over
`H₂ \ G`. -/
theorem integrable_integral_quotientMeasure_stages (h : H₁ ≤ H₂)
    (hmod₁ : ∀ a : H₁, modularCharacter (a : G) = modularCharacter a)
    (hmod₂ : ∀ a : H₂, modularCharacter (a : G) = modularCharacter a)
    (hF : Integrable F (ν₁.quotientMeasure μ)) :
    Integrable (fun q ↦ ∫ p, F (Quotient.mk (orbitRel H₁ G) (p.out * q.out))
      ∂(measureSubgroupOf h ν₁).quotientMeasure ν₂) (ν₂.quotientMeasure μ) :=
  Measure.integrable_integral_quotientMeasure_stages h
    (measurePreserving_smul_cutoffMeasure_subgroupOf h (modularCharacter_mk_eq_of_le h hmod₁ hmod₂))
    (H₂.measurePreserving_smul_cutoffMeasure hmod₂) hF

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
        ∂(measureSubgroupOf h ν₁).quotientMeasure ν₂ ∂ν₂.quotientMeasure μ :=
  Measure.integral_quotientMeasure_stages h
    (measurePreserving_smul_cutoffMeasure_subgroupOf h (modularCharacter_mk_eq_of_le h hmod₁ hmod₂))
    (H₂.measurePreserving_smul_cutoffMeasure hmod₂) hF

end Subgroup
