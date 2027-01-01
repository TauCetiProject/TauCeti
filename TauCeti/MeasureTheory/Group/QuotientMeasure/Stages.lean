/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.QuotientMeasure.Subgroup
public import TauCeti.MeasureTheory.Group.Subgroup
import TauCeti.Algebra.GroupAction.OrbitRelQuotient.InvariantFunction
import TauCeti.GroupTheory.Coset.SubgroupOf
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Quotient
import TauCeti.MeasureTheory.Group.Arithmetic
import TauCeti.MeasureTheory.Group.FundamentalDomain
import TauCeti.MeasureTheory.Group.QuotientMeasure.Discrete
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.MeasureTheory.Measure.Count.Basic
import TauCeti.MeasureTheory.Measure.Haar.Unimodular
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
* `MeasureTheory.Measure.lintegral_quotientMeasure_count_stages`,
  `MeasureTheory.Measure.integral_quotientMeasure_count_stages`: for countable `H₁`, the integral
  over `H₁ \ G` is the iterated integral over `H₂ \ G` and over a fundamental domain for `H₁` in
  `H₂`.
* `MeasureTheory.Measure.integral_tsum_quotientMeasure_count_eq`: unfolding along two subgroups. For
  a countable subgroup `Γ` and a second subgroup `H₂`, both containing `H₁`, the integral over
  `Γ \ G` of a sum over `H₁ \ Γ` is an iterated integral over `H₂ \ G` and `H₁ \ H₂`.
* `Subgroup.integral_tsum_quotientMeasure_count_eq`: the same for a discrete subgroup `Γ` and a
  closed unimodular subgroup of a locally compact group.

The results along a countable or discrete subgroup have additive versions too.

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

/-! ### Stages along a countable subgroup, with fundamental domains -/

namespace MeasureTheory.Measure

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableSingletonClass G]
  {H₁ H₂ : Subgroup G} [Countable H₁] {μ : Measure G} {ν₂ : Measure H₂} [ν₂.IsMulRightInvariant]
  [SFinite ν₂] [HasOrbitCutoff (count : Measure (H₁.subgroupOf H₂)) H₂]
  [SMulInvariantMeasure (H₁.subgroupOf H₂) H₂ ν₂] {D : Set H₂}

omit [ν₂.IsMulRightInvariant] [SFinite ν₂] in
/-- The quotient measure on `H₁ \ H₂` is the image of `ν₂` restricted to a fundamental domain. -/
@[to_additive measurePreserving_mk_restrict_add]
private theorem measurePreserving_mk_restrict (h : H₁ ≤ H₂)
    (hD : IsFundamentalDomain (H₁.subgroupOf H₂) D ν₂) :
    MeasurePreserving (Quotient.mk (orbitRel (H₁.subgroupOf H₂) H₂)) (ν₂.restrict D)
      ((measureSubgroupOf h (count : Measure H₁)).quotientMeasure ν₂) := by
  have : Countable (H₁.subgroupOf H₂) := (subgroupOfEquivOfLe h).injective.countable
  have : HasFundamentalDomain (H₁.subgroupOf H₂) H₂ ν₂ := ⟨D, hD⟩
  rw [measureSubgroupOf_count]
  exact hD.measurePreserving_quotient_mk _

omit [ν₂.IsMulRightInvariant] in
/-- The unfolding hypothesis for a countable group `H₁` acting on `H₂`. -/
@[to_additive]
private theorem measurePreserving_smul_cutoffMeasure_count (h : H₁ ≤ H₂) :
    MeasurePreserving (fun p : H₂ × H₁.subgroupOf H₂ ↦ p.2 • p.1)
      (((measureSubgroupOf h (count : Measure H₁)).cutoffMeasure ν₂).prod
        (measureSubgroupOf h count)) ν₂ := by
  have : Countable (H₁.subgroupOf H₂) := (subgroupOfEquivOfLe h).injective.countable
  rw [measureSubgroupOf_count]
  exact measurePreserving_cutoffMeasure

variable [SFinite μ] [HasOrbitCutoff (count : Measure H₁) G]

/-- **Integration in stages along a countable subgroup, for nonnegative functions.** Let `H₁ ≤ H₂`
be subgroups of `G` with `H₁` countable, such that `(g, b) ↦ b g` unfolds `μ` along `H₂`, and let
`D` be a fundamental domain for `H₁` in `H₂`. Then `∫_{H₁ \ G} F = ∫_{H₂ \ G} ∫_D F(H₁ b g) db` for
almost everywhere measurable `F` with values in `[0, ∞]`, for the quotient measures of `μ` by
counting measure on `H₁` and by `ν₂`. For the unfolding hypothesis see
`MeasureTheory.measurePreserving_cutoffMeasure` and
`Subgroup.measurePreserving_smul_cutoffMeasure`. -/
@[to_additive /-- **Integration in stages along a countable additive subgroup, for nonnegative
functions.** Let `H₁ ≤ H₂` be additive subgroups of `G` with `H₁` countable, such that
`(g, b) ↦ b + g` unfolds `μ` along `H₂`, and let `D` be a fundamental domain for `H₁` in `H₂`. Then
`∫_{H₁ \ G} F = ∫_{H₂ \ G} ∫_D F(H₁ + b + g) db` for almost everywhere measurable `F` with values in
`[0, ∞]`, for the quotient measures of `μ` by counting measure on `H₁` and by `ν₂`. For the
unfolding hypothesis see `MeasureTheory.measurePreserving_addCutoffMeasure`. -/]
theorem lintegral_quotientMeasure_count_stages (h : H₁ ≤ H₂)
    (hD : IsFundamentalDomain (H₁.subgroupOf H₂) D ν₂)
    (hμ : MeasurePreserving (fun p : G × H₂ ↦ p.2 • p.1) ((ν₂.cutoffMeasure μ).prod ν₂) μ)
    {F : orbitRel.Quotient H₁ G → ℝ≥0∞}
    (hF : AEMeasurable F ((count : Measure H₁).quotientMeasure μ)) :
    ∫⁻ q, F q ∂(count : Measure H₁).quotientMeasure μ =
      ∫⁻ q, ∫⁻ b in D, F (Quotient.mk (orbitRel H₁ G) (b * q.out)) ∂ν₂ ∂ν₂.quotientMeasure μ := by
  have : HasOrbitCutoff (measureSubgroupOf h (count : Measure H₁)) H₂ := by
    rwa [measureSubgroupOf_count]
  have hν₂ := measurePreserving_smul_cutoffMeasure_count (ν₂ := ν₂) h
  have hmk := measurePreserving_mk_restrict h hD
  rw [lintegral_quotientMeasure_stages h hν₂ hμ hF]
  refine lintegral_congr_ae
    ((ae_ae_quotientMeasure_stages h hν₂ hμ hF.ae_eq_mk).mono fun q hq ↦ ?_)
  have hFq := (hF.measurable_mk.comp (measurable_quotientMk_out_mul q.out)).aemeasurable.congr
    (Filter.EventuallyEq.symm hq)
  dsimp only
  rw [← hmk.map_eq, lintegral_map' (hmk.map_eq ▸ hFq) hmk.aemeasurable]
  simp only [quotientMk_out_mul]

variable {E : Type*} [NormedAddCommGroup E] {F : orbitRel.Quotient H₁ G → E}

/-- For `F` integrable on `H₁ \ G`, with `H₁ ≤ H₂` countable and `(g, b) ↦ b g` unfolding `μ` along
`H₂`, and for almost every coset `H₂ g`, the function `b ↦ F(H₁ b g)` is integrable on a fundamental
domain for `H₁` in `H₂`. For the unfolding hypothesis see
`MeasureTheory.measurePreserving_cutoffMeasure` and
`Subgroup.measurePreserving_smul_cutoffMeasure`. -/
@[to_additive /-- For `F` integrable on `H₁ \ G`, with `H₁ ≤ H₂` countable and `(g, b) ↦ b + g`
unfolding `μ` along `H₂`, and for almost every coset `H₂ + g`, the function `b ↦ F(H₁ + b + g)` is
integrable on a fundamental domain for `H₁` in `H₂`. For the unfolding hypothesis see
`MeasureTheory.measurePreserving_addCutoffMeasure`. -/]
theorem ae_integrableOn_quotientMeasure_count_stages (h : H₁ ≤ H₂)
    (hD : IsFundamentalDomain (H₁.subgroupOf H₂) D ν₂)
    (hμ : MeasurePreserving (fun p : G × H₂ ↦ p.2 • p.1) ((ν₂.cutoffMeasure μ).prod ν₂) μ)
    (hF : Integrable F ((count : Measure H₁).quotientMeasure μ)) :
    ∀ᵐ q ∂ν₂.quotientMeasure μ,
      IntegrableOn (fun b : H₂ ↦ F (Quotient.mk (orbitRel H₁ G) (b * q.out))) D ν₂ := by
  have : HasOrbitCutoff (measureSubgroupOf h (count : Measure H₁)) H₂ := by
    rwa [measureSubgroupOf_count]
  filter_upwards [ae_integrable_quotientMeasure_stages h
    (measurePreserving_smul_cutoffMeasure_count h) hμ hF] with q hq
  simpa only [IntegrableOn, Function.comp_def, quotientMk_out_mul] using
    (measurePreserving_mk_restrict h hD).integrable_comp_of_integrable hq

/-- **Integration in stages along a countable subgroup.** Let `H₁ ≤ H₂` be subgroups of `G` with
`H₁` countable, such that `(g, b) ↦ b g` unfolds `μ` along `H₂`, and let `D` be a fundamental domain
for `H₁` in `H₂`. Then `∫_{H₁ \ G} F = ∫_{H₂ \ G} ∫_D F(H₁ b g) db` for integrable `F`, for the
quotient measures of `μ` by counting measure on `H₁` and by `ν₂`. For the unfolding hypothesis see
`MeasureTheory.measurePreserving_cutoffMeasure` and
`Subgroup.measurePreserving_smul_cutoffMeasure`. -/
@[to_additive /-- **Integration in stages along a countable additive subgroup.** Let `H₁ ≤ H₂` be
additive subgroups of `G` with `H₁` countable, such that `(g, b) ↦ b + g` unfolds `μ` along `H₂`,
and let `D` be a fundamental domain for `H₁` in `H₂`. Then
`∫_{H₁ \ G} F = ∫_{H₂ \ G} ∫_D F(H₁ + b + g) db` for integrable `F`, for the quotient measures of
`μ` by counting measure on `H₁` and by `ν₂`. For the unfolding hypothesis see
`MeasureTheory.measurePreserving_addCutoffMeasure`. -/]
theorem integral_quotientMeasure_count_stages [NormedSpace ℝ E] (h : H₁ ≤ H₂)
    (hD : IsFundamentalDomain (H₁.subgroupOf H₂) D ν₂)
    (hμ : MeasurePreserving (fun p : G × H₂ ↦ p.2 • p.1) ((ν₂.cutoffMeasure μ).prod ν₂) μ)
    (hF : Integrable F ((count : Measure H₁).quotientMeasure μ)) :
    ∫ q, F q ∂(count : Measure H₁).quotientMeasure μ =
      ∫ q, ∫ b in D, F (Quotient.mk (orbitRel H₁ G) (b * q.out)) ∂ν₂ ∂ν₂.quotientMeasure μ := by
  have : HasOrbitCutoff (measureSubgroupOf h (count : Measure H₁)) H₂ := by
    rwa [measureSubgroupOf_count]
  have hν₂ := measurePreserving_smul_cutoffMeasure_count (ν₂ := ν₂) h
  have hmk := measurePreserving_mk_restrict h hD
  rw [integral_quotientMeasure_stages h hν₂ hμ hF]
  refine integral_congr_ae ((ae_integrable_quotientMeasure_stages h hν₂ hμ hF).mono fun q hq ↦ ?_)
  dsimp only
  rw [← hmk.map_eq, integral_map hmk.aemeasurable (hmk.map_eq ▸ hq.aestronglyMeasurable)]
  simp only [quotientMk_out_mul]

/-! ### Unfolding along two subgroups -/

section TwoSubgroups

variable {Γ : Subgroup G} [Countable Γ] [SMulInvariantMeasure Γ G μ]
  [HasOrbitCutoff (count : Measure Γ) G] {ι : Type*} {r : ι → Γ}

omit [MeasurableMul₂ G] [Countable H₁] [HasOrbitCutoff (count : Measure H₁) G]
  [HasOrbitCutoff (count : Measure Γ) G] in
/-- The range of representatives of `H₁ \ Γ` is a fundamental domain for `H₁` in the countable
group `Γ`, with counting measure. -/
@[to_additive isAddFundamentalDomain_range]
private theorem isFundamentalDomain_range (hr : ∀ γ : Γ, ∃! i, (γ * (r i)⁻¹ : G) ∈ H₁) :
    IsFundamentalDomain (H₁.subgroupOf Γ) (range r) (count : Measure Γ) :=
  .range_of_existsUnique
    (Set.to_countable _).measurableSet.nullMeasurableSet (by simpa [mem_subgroupOf] using hr)

omit [MeasurableMul₂ G] [Countable H₁] [HasOrbitCutoff (count : Measure H₁) G]
  [HasOrbitCutoff (count : Measure Γ) G] in
/-- Representatives of `H₁ \ Γ` embed their index type, with the discrete measurable structure, in
the countable group `Γ`. -/
@[to_additive measurableEmbedding_of_existsUnique_add]
private theorem measurableEmbedding_of_existsUnique [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    (hr : ∀ γ : Γ, ∃! i, (γ * (r i)⁻¹ : G) ∈ H₁) : MeasurableEmbedding r :=
  ⟨fun i j hij ↦ (hr (r i)).unique (by simp) (by simp [hij]), .of_discrete,
    fun _ _ ↦ (Set.to_countable _).measurableSet⟩

variable {f : G → E}

/-- A left `H₁`-invariant function `f` on `G` is integrable on `H₁ \ G` if the iterated integral of
its norm over `H₂ \ G` and over a fundamental domain for `H₁` in `H₂` is finite. -/
@[to_additive integrable_comp_out_add]
private theorem integrable_comp_out (h : H₁ ≤ H₂) (hD : IsFundamentalDomain (H₁.subgroupOf H₂) D ν₂)
    (hμ : MeasurePreserving (fun p : G × H₂ ↦ p.2 • p.1) ((ν₂.cutoffMeasure μ).prod ν₂) μ)
    (hf : StronglyMeasurable f) (hf₁ : ∀ a ∈ H₁, ∀ g, f (a * g) = f g)
    (hfin : ∫⁻ q, ∫⁻ b in D, ‖f (b * q.out)‖ₑ ∂ν₂ ∂ν₂.quotientMeasure μ ≠ ∞) :
    Integrable (fun q : orbitRel.Quotient H₁ G ↦ f q.out)
      ((count : Measure H₁).quotientMeasure μ) := by
  have hF := hf.comp_out_of_smul_invariant (H := H₁) fun a g ↦ hf₁ a a.property g
  refine ⟨hF.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm,
    lintegral_quotientMeasure_count_stages h hD hμ hF.eNorm.aemeasurable]
  simpa only [TauCeti.MulAction.apply_out_mk_of_smul_invariant (G := H₁) (F := f)
    fun a g ↦ hf₁ a a.property g] using hfin.lt_top

/-- **Unfolding, absolute convergence.** Let `Γ` and `H₂` be subgroups of `G` with a common subgroup
`H₁`, such that `(g, b) ↦ b g` unfolds `μ` along `H₂`. Let `Γ` be countable and `r` a system of
representatives of `H₁ \ Γ`, and let `D` be a fundamental domain for `H₁` in `H₂`. Let `f` be
strongly measurable and left `H₁`-invariant. If the integral of `‖f (b g)‖` over `b ∈ D` and
`H₂ g ∈ H₂ \ G` is finite, then `∑ i, f (r i * g)` converges absolutely for almost every coset
`Γ g`. For the unfolding hypothesis see `MeasureTheory.measurePreserving_cutoffMeasure` and
`Subgroup.measurePreserving_smul_cutoffMeasure`. -/
@[to_additive /-- **Unfolding, absolute convergence.** Let `Γ` and `H₂` be additive subgroups of `G`
with a common subgroup `H₁`, such that `(g, b) ↦ b + g` unfolds `μ` along `H₂`. Let `Γ` be countable
and `r` a system of representatives of `H₁ \ Γ`, and let `D` be a fundamental domain for `H₁` in
`H₂`. Let `f` be strongly measurable and left `H₁`-invariant. If the integral of `‖f (b + g)‖` over
`b ∈ D` and `H₂ + g ∈ H₂ \ G` is finite, then `∑ i, f (r i + g)` converges absolutely for almost
every coset `Γ + g`. For the unfolding hypothesis see
`MeasureTheory.measurePreserving_addCutoffMeasure`. -/]
theorem ae_summable_norm_quotientMeasure_count (hΓ : H₁ ≤ Γ) (h : H₁ ≤ H₂)
    (hr : ∀ γ : Γ, ∃! i, (γ * (r i)⁻¹ : G) ∈ H₁)
    (hD : IsFundamentalDomain (H₁.subgroupOf H₂) D ν₂)
    (hμ : MeasurePreserving (fun p : G × H₂ ↦ p.2 • p.1) ((ν₂.cutoffMeasure μ).prod ν₂) μ)
    (hf : StronglyMeasurable f) (hf₁ : ∀ a ∈ H₁, ∀ g, f (a * g) = f g)
    (hfin : ∫⁻ q, ∫⁻ b in D, ‖f (b * q.out)‖ₑ ∂ν₂ ∂ν₂.quotientMeasure μ ≠ ∞) :
    ∀ᵐ q ∂(count : Measure Γ).quotientMeasure μ, Summable fun i ↦ ‖f (r i * q.out)‖ := by
  filter_upwards [ae_integrableOn_quotientMeasure_count_stages hΓ (isFundamentalDomain_range hr)
    measurePreserving_cutoffMeasure (integrable_comp_out h hD hμ hf hf₁ hfin)] with q hq
  simp only [TauCeti.MulAction.apply_out_mk_of_smul_invariant (G := H₁) (F := f)
    fun a g ↦ hf₁ a a.property g] at hq
  let _ : MeasurableSpace ι := ⊤
  exact integrable_count_iff.1
    ((measurableEmbedding_of_existsUnique hr).measurePreserving_count.integrable_comp_of_integrable
      hq)

/-- **Unfolding along two subgroups.** Let `Γ` and `H₂` be subgroups of `G` with a common subgroup
`H₁`, such that `(g, b) ↦ b g` unfolds `μ` along `H₂`. Let `Γ` be countable and `r` a system of
representatives of `H₁ \ Γ`, and let `D` be a fundamental domain for `H₁` in `H₂`. Then
`∫_{Γ \ G} ∑ i, f (r i * g) = ∫_{H₂ \ G} ∫_D f (b g) db`
for every strongly measurable left `H₁`-invariant `f` for which the right side converges absolutely.
Both sides are the integral of `f` over `H₁ \ G`. For the unfolding hypothesis see
`MeasureTheory.measurePreserving_cutoffMeasure` and
`Subgroup.measurePreserving_smul_cutoffMeasure`. -/
@[to_additive /-- **Unfolding along two additive subgroups.** Let `Γ` and `H₂` be additive subgroups
of `G` with a common subgroup `H₁`, such that `(g, b) ↦ b + g` unfolds `μ` along `H₂`. Let `Γ` be
countable and `r` a system of representatives of `H₁ \ Γ`, and let `D` be a fundamental domain for
`H₁` in `H₂`. Then `∫_{Γ \ G} ∑ i, f (r i + g) = ∫_{H₂ \ G} ∫_D f (b + g) db`
for every strongly measurable left `H₁`-invariant `f` for which the right side converges absolutely.
Both sides are the integral of `f` over `H₁ \ G`. For the unfolding hypothesis see
`MeasureTheory.measurePreserving_addCutoffMeasure`. -/]
theorem integral_tsum_quotientMeasure_count_eq [NormedSpace ℝ E] (hΓ : H₁ ≤ Γ) (h : H₁ ≤ H₂)
    (hr : ∀ γ : Γ, ∃! i, (γ * (r i)⁻¹ : G) ∈ H₁)
    (hD : IsFundamentalDomain (H₁.subgroupOf H₂) D ν₂)
    (hμ : MeasurePreserving (fun p : G × H₂ ↦ p.2 • p.1) ((ν₂.cutoffMeasure μ).prod ν₂) μ)
    (hf : StronglyMeasurable f) (hf₁ : ∀ a ∈ H₁, ∀ g, f (a * g) = f g)
    (hfin : ∫⁻ q, ∫⁻ b in D, ‖f (b * q.out)‖ₑ ∂ν₂ ∂ν₂.quotientMeasure μ ≠ ∞) :
    ∫ q, ∑' i, f (r i * q.out) ∂(count : Measure Γ).quotientMeasure μ =
      ∫ q, ∫ b in D, f (b * q.out) ∂ν₂ ∂ν₂.quotientMeasure μ := by
  by_cases hE : CompleteSpace E; swap; · simp [integral_of_not_completeSpace hE]
  have hint := integrable_comp_out h hD hμ hf hf₁ hfin
  have h₂ := integral_quotientMeasure_count_stages h hD hμ hint
  have hΓ' := integral_quotientMeasure_count_stages hΓ (isFundamentalDomain_range hr)
    measurePreserving_cutoffMeasure hint
  simp only [TauCeti.MulAction.apply_out_mk_of_smul_invariant (G := H₁) (F := f)
    fun a g ↦ hf₁ a a.property g] at h₂ hΓ'
  rw [← h₂, hΓ']
  let _ : MeasurableSpace ι := ⊤
  have hemb := measurableEmbedding_of_existsUnique hr
  have : Countable ι := hemb.injective.countable
  refine integral_congr_ae ((ae_summable_norm_quotientMeasure_count hΓ h hr hD hμ hf hf₁
    hfin).mono fun q hq ↦ ?_)
  dsimp only
  rw [← integral_count_eq_tsum (integrable_count_iff.2 hq)]
  exact (hemb.measurePreserving_count.integral_comp hemb fun γ : Γ ↦ f (γ * q.out))

end TwoSubgroups

end MeasureTheory.Measure

/-! ### Unfolding along a discrete and a closed subgroup -/

namespace Subgroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  {Γ H : Subgroup G} [DiscreteTopology Γ] [IsClosed (H : Set G)] {Λ : Subgroup H}
  {μ : Measure G} [μ.IsMulLeftInvariant] [SFinite μ]
  {ν : Measure H} [ν.IsHaarMeasure] [ν.IsMulRightInvariant] {D : Set H}

/-- The hypotheses of `MeasureTheory.Measure.integral_tsum_quotientMeasure_count_eq` hold for a
discrete subgroup `Γ`, a closed unimodular subgroup `H` and a subgroup `Λ` of `H` contained in
`Γ`. -/
@[to_additive add_unfolding_hypotheses]
private theorem unfolding_hypotheses {X : Type*} {f : G → X} (hΛ : Λ.map H.subtype ≤ Γ)
    (hD : IsFundamentalDomain Λ D ν) (hfΛ : ∀ a ∈ Λ, ∀ g, f (a * g) = f g) :
    SFinite ν ∧ Countable Γ ∧ HasOrbitCutoff (count : Measure Γ) G ∧
      Countable (Λ.map H.subtype) ∧
      HasOrbitCutoff (count : Measure (Λ.map H.subtype)) G ∧
      HasOrbitCutoff (count : Measure ((Λ.map H.subtype).subgroupOf H)) H ∧
      IsFundamentalDomain ((Λ.map H.subtype).subgroupOf H) D ν ∧
      MeasurePreserving (fun p : G × H ↦ p.2 • p.1) ((ν.cutoffMeasure μ).prod ν) μ ∧
      ∀ a ∈ Λ.map H.subtype, ∀ g, f (a * g) = f g := by
  have := Γ.countable_of_discreteTopology
  have := Γ.isClosed_of_discreteTopology
  have : DiscreteTopology (Λ.map H.subtype) := .of_subset ‹DiscreteTopology Γ› hΛ
  have := (Λ.map H.subtype).isClosed_of_discreteTopology
  have : DiscreteTopology ((Λ.map H.subtype).subgroupOf H) :=
    (subgroupOfContinuousMulEquivOfLe (map_subtype_le Λ)).toHomeomorph.symm.discreteTopology
  have : LocallyCompactSpace H :=
    (IsClosed.isClosedEmbedding_subtypeVal ‹IsClosed (H : Set G)›).locallyCompactSpace
  have := (Λ.map H.subtype).countable_of_discreteTopology
  have := ((Λ.map H.subtype).subgroupOf H).countable_of_discreteTopology
  have := ((Λ.map H.subtype).subgroupOf H).isClosed_of_discreteTopology
  have := isInvInvariant_of_isMulRightInvariant ν
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, ?_, measurePreserving_cutoffMeasure, ?_⟩
  · rwa [subgroupOf, comap_map_eq_self_of_injective H.subtype_injective]
  · rintro _ ⟨a, ha, rfl⟩ g
    exact hfΛ a ha g

variable {ι : Type*} {r : ι → Γ} {E : Type*} [NormedAddCommGroup E] {f : G → E}

/-- **Unfolding along a discrete and a closed subgroup, absolute convergence.** Under the hypotheses
of `Subgroup.integral_tsum_quotientMeasure_count_eq`, the sum `∑ i, f (r i * g)` converges
absolutely for almost every coset `Γ g`. -/
@[to_additive /-- **Unfolding along a discrete and a closed additive subgroup, absolute
convergence.** Under the hypotheses of `AddSubgroup.integral_tsum_addQuotientMeasure_count_eq`, the
sum `∑ i, f (r i + g)` converges absolutely for almost every coset `Γ + g`. -/]
theorem ae_summable_norm_quotientMeasure_count (hΛ : Λ.map H.subtype ≤ Γ)
    (hr : ∀ γ : Γ, ∃! i, (γ * (r i)⁻¹ : G) ∈ Λ.map H.subtype) (hD : IsFundamentalDomain Λ D ν)
    (hf : StronglyMeasurable f) (hfΛ : ∀ a ∈ Λ, ∀ g, f (a * g) = f g)
    (hfin : ∫⁻ q, ∫⁻ b in D, ‖f (b * q.out)‖ₑ ∂ν ∂ν.quotientMeasure μ ≠ ∞) :
    ∀ᵐ q ∂(count : Measure Γ).quotientMeasure μ, Summable fun i ↦ ‖f (r i * q.out)‖ := by
  obtain ⟨_, _, _, _, _, _, hD', hμ, hf'⟩ := unfolding_hypotheses (μ := μ) hΛ hD hfΛ
  exact Measure.ae_summable_norm_quotientMeasure_count hΛ (map_subtype_le Λ) hr hD' hμ hf hf' hfin

/-- **Unfolding along a discrete and a closed subgroup.** Let `Γ` be a discrete and `H` a closed
unimodular subgroup of `G`, with an s-finite left invariant measure `μ` on `G` and a Haar measure
`ν` on `H`. Let `Λ` be a subgroup of `H` contained in `Γ`, with a fundamental domain `D` in `H` and
a system `r` of representatives of `Λ \ Γ`. Then
`∫_{Γ \ G} ∑ i, f (r i * g) = ∫_{H \ G} ∫_D f (b g) dν(b)`
for every strongly measurable left `Λ`-invariant `f` for which the right side converges
absolutely. -/
@[to_additive /-- **Unfolding along a discrete and a closed additive subgroup.** Let `Γ` be a
discrete and `H` a closed unimodular additive subgroup of `G`, with an s-finite left invariant
measure `μ` on `G` and a Haar measure `ν` on `H`. Let `Λ` be a subgroup of `H` contained in `Γ`,
with a fundamental domain `D` in `H` and a system `r` of representatives of `Λ \ Γ`. Then
`∫_{Γ \ G} ∑ i, f (r i + g) = ∫_{H \ G} ∫_D f (b + g) dν(b)`
for every strongly measurable left `Λ`-invariant `f` for which the right side converges
absolutely. -/]
theorem integral_tsum_quotientMeasure_count_eq [NormedSpace ℝ E] (hΛ : Λ.map H.subtype ≤ Γ)
    (hr : ∀ γ : Γ, ∃! i, (γ * (r i)⁻¹ : G) ∈ Λ.map H.subtype) (hD : IsFundamentalDomain Λ D ν)
    (hf : StronglyMeasurable f) (hfΛ : ∀ a ∈ Λ, ∀ g, f (a * g) = f g)
    (hfin : ∫⁻ q, ∫⁻ b in D, ‖f (b * q.out)‖ₑ ∂ν ∂ν.quotientMeasure μ ≠ ∞) :
    ∫ q, ∑' i, f (r i * q.out) ∂(count : Measure Γ).quotientMeasure μ =
      ∫ q, ∫ b in D, f (b * q.out) ∂ν ∂ν.quotientMeasure μ := by
  obtain ⟨_, _, _, _, _, _, hD', hμ, hf'⟩ := unfolding_hypotheses (μ := μ) hΛ hD hfΛ
  exact Measure.integral_tsum_quotientMeasure_count_eq hΛ (map_subtype_le Λ) hr hD' hμ hf hf' hfin

end Subgroup
