/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import TauCeti.Probability.ConditionalProbability
public import TauCeti.NumberTheory.SatoTate.IdentityComponent

/-!
# Haar measure on the components of a closed subgroup of `U(d)`

A closed subgroup `G` of `U(d)` has finitely many connected components, the cosets of its
identity component `G⁰`, indexed by the component group `G / G⁰`. Each component `C` carries
the **component measure** `μ_C`, the normalized Haar measure `μ_G` of `G` conditioned on `C`
(`ProbabilityTheory.cond`). Every component has Haar mass `1 / c`, where `c = [G : G⁰]` is the
number of components, so `μ_C = c · (μ_G)|_C` is a probability measure carried by `C`, and `μ_G` is
the average `c⁻¹ ∑_C μ_C` of the component measures.

The rationality axiom for Sato–Tate groups asks for the moments of the coefficients of the
characteristic polynomial to be integers with respect to every `μ_C`, not just with respect to
`μ_G`, and Serre's component-counting theorem computes event probabilities as averages over the
components; both are statements about these measures. Moments are computed on a component `gG⁰`
by translating back to `G⁰`: the component measure of `G⁰` is the normalized Haar measure of the
compact group `G⁰`, left translation by `g` carries it to the component measure of `gG⁰`, and it
is invariant under conjugation by every element of `G`.

## Main definitions

* `TauCeti.SatoTate.componentCoset G C`: the component of `G` indexed by `C : G / G⁰`, as a
  subset of `G`.
* `TauCeti.SatoTate.componentMeasure G C`: the normalized Haar measure of `G` conditioned on that
  component, equal to `c · (μ_G)|_C`.

## Main results

* `TauCeti.SatoTate.componentCoset_mk`: the component indexed by the class of `g` is `g • G⁰`,
  whichever representative `g` is chosen; `TauCeti.SatoTate.componentCoset_mk_eq_connectedComponent`
  identifies it with the connected component of `g`.
* `TauCeti.SatoTate.haarProb_componentCoset`: every component has Haar mass `c⁻¹`.
* `TauCeti.SatoTate.isProbabilityMeasure_componentMeasure`: each component measure has total
  mass one, and it is carried by its component (`TauCeti.SatoTate.ae_mem_componentCoset`).
* `TauCeti.SatoTate.haarProb_eq_inv_smul_sum_componentMeasure` and
  `TauCeti.SatoTate.integral_haarProb_eq_inv_smul_sum_integral_componentMeasure`: normalized Haar
  measure, and the Haar average of an integrable function, are the averages over the
  components.
* `TauCeti.SatoTate.map_mul_left_componentMeasure`,
  `TauCeti.SatoTate.map_mul_right_componentMeasure` and
  `TauCeti.SatoTate.map_conj_componentMeasure`: translation and conjugation by `g ∈ G` permute
  the component measures as they permute the components.
* `ContinuousMulEquiv.map_componentMeasure_mk`: an isomorphism of topological groups between
  closed subgroups of unitary groups carries component measures to component measures.
* `TauCeti.SatoTate.componentMeasure_one`: the component measure of `G⁰` is the normalized Haar
  measure of `G⁰`, and `TauCeti.SatoTate.componentMeasure_mk` writes the component measure of
  `gG⁰` as its left translate by `g`.
* `TauCeti.SatoTate.componentMeasure_eq_haarProb`: for connected `G` the only component measure
  is normalized Haar measure; `TauCeti.SatoTate.componentMeasure_mk_eq_dirac`: for finite `G` the
  component measures are the Dirac masses.

## References

* F. Fité, K. S. Kedlaya, V. Rotger, A. V. Sutherland, *Sato–Tate distributions and Galois
  endomorphism modules in genus 2*, Compositio Math. 148 (2012), §2.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal Pointwise ProbabilityTheory

namespace TauCeti.SatoTate

variable {d : ℕ} (G : ClosedSubgroup (U d))

/-! ### The components -/

/-- The component of a closed subgroup `G` of `U(d)` indexed by `C : G / G⁰`: the set of elements
of `G` whose class in the component group is `C`. For `C` the class of `g` it is the coset `g • G⁰`
(`TauCeti.SatoTate.componentCoset_mk`), the connected component of `g`. -/
def componentCoset (C : componentGroup G) : Set G.toSubgroup :=
  QuotientGroup.mk ⁻¹' {C}

variable {G} in
@[simp]
theorem mem_componentCoset {C : componentGroup G} {g : G.toSubgroup} :
    g ∈ componentCoset G C ↔ (g : componentGroup G) = C := by
  rw [componentCoset, mem_preimage, mem_singleton_iff]

/-- The component indexed by the class of `g` is the coset `g • G⁰`; in particular it does not
depend on the representative `g`. -/
theorem componentCoset_mk (g : G.toSubgroup) :
    componentCoset G g = g • (identityComponent G : Set G.toSubgroup) := by
  ext x
  rw [mem_componentCoset, mem_smul_set_iff_inv_smul_mem, smul_eq_mul, SetLike.mem_coe,
    QuotientGroup.eq, ← inv_mem_iff, mul_inv_rev, inv_inv]

/-- The component indexed by the class of `g` is the connected component of `g` in `G`. -/
theorem componentCoset_mk_eq_connectedComponent (g : G.toSubgroup) :
    componentCoset G g = connectedComponent g := by
  rw [componentCoset_mk, Subgroup.smul_connectedComponentOfOne]

/-- The component indexed by the identity of `G / G⁰` is the identity component `G⁰`. -/
@[simp]
theorem componentCoset_one : componentCoset G 1 = (identityComponent G : Set G.toSubgroup) := by
  rw [← QuotientGroup.mk_one, componentCoset_mk, one_smul]

/-- Every component of `G` is open and closed. -/
theorem isClopen_componentCoset (C : componentGroup G) : IsClopen (componentCoset G C) := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective C
  rw [componentCoset_mk_eq_connectedComponent]
  exact isClopen_connectedComponent

/-- Every component of `G` is measurable. -/
theorem measurableSet_componentCoset (C : componentGroup G) :
    MeasurableSet (componentCoset G C) :=
  (isClopen_componentCoset G C).isClosed.measurableSet

/-- Distinct components are disjoint. -/
theorem pairwise_disjoint_componentCoset : Pairwise (Function.onFun Disjoint (componentCoset G)) :=
  pairwise_disjoint_fiber _

/-- The components cover `G`. -/
@[simp]
theorem iUnion_componentCoset : ⋃ C, componentCoset G C = univ := by
  simp only [componentCoset, ← preimage_iUnion, iUnion_of_singleton, preimage_univ]

/-- Left translation by `g` carries the component indexed by `C` onto the component indexed by
`g C`. -/
theorem smul_componentCoset (g : G.toSubgroup) (C : componentGroup G) :
    g • componentCoset G C = componentCoset G (g * C) := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective C
  rw [← QuotientGroup.mk_mul, componentCoset_mk, componentCoset_mk, smul_smul]

/-- The preimage of a component under left translation by `g` is the component indexed by
`g⁻¹ C`. -/
theorem preimage_mul_left_componentCoset (g : G.toSubgroup) (C : componentGroup G) :
    (g * ·) ⁻¹' componentCoset G C = componentCoset G (g⁻¹ * C) := by
  ext x
  simp only [mem_preimage, mem_componentCoset, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
    eq_inv_mul_iff_mul_eq]

/-- The preimage of a component under right translation by `g` is the component indexed by
`C g⁻¹`. -/
theorem preimage_mul_right_componentCoset (g : G.toSubgroup) (C : componentGroup G) :
    (· * g) ⁻¹' componentCoset G C = componentCoset G (C * g⁻¹) := by
  ext x
  simp only [mem_preimage, mem_componentCoset, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
    eq_mul_inv_iff_mul_eq]

/-- Every component of `G` has normalized Haar mass `c⁻¹`, where `c` is the number of
components. -/
@[simp]
theorem haarProb_componentCoset (C : componentGroup G) :
    haarProb G.toSubgroup (componentCoset G C) = (numComponents G : ℝ≥0∞)⁻¹ := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective C
  have : (identityComponent G).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  rw [componentCoset_mk, measure_smul, numComponents_eq_index,
    Subgroup.measure_eq_inv_index _ (measurableSet_identityComponent G)]

/-! ### The component measures -/

/-- The component measure of the component of `G` indexed by `C : G / G⁰`: the normalized Haar
measure of `G` conditioned on that component, `μ_G[|C] = μ_G(C)⁻¹ • (μ_G)|_C`. Since every component
has Haar mass `c⁻¹`, it is `c • (μ_G)|_C` (`TauCeti.SatoTate.componentMeasure_eq_smul_restrict`),
a probability measure carried by the component. -/
def componentMeasure (C : componentGroup G) : Measure G.toSubgroup :=
  (haarProb G.toSubgroup)[|componentCoset G C]

theorem componentMeasure_def (C : componentGroup G) :
    componentMeasure G C = (haarProb G.toSubgroup)[|componentCoset G C] := by
  rw [componentMeasure]

/-- The component measure of `C` is `c` times the restriction of normalized Haar measure to the
component. -/
theorem componentMeasure_eq_smul_restrict (C : componentGroup G) :
    componentMeasure G C =
      (numComponents G : ℝ≥0∞) • (haarProb G.toSubgroup).restrict (componentCoset G C) := by
  rw [componentMeasure_def, ProbabilityTheory.cond, haarProb_componentCoset, inv_inv]

/-- The component measure of a set `s` is `c` times the Haar measure of its intersection with the
component. -/
theorem componentMeasure_apply (C : componentGroup G) (s : Set G.toSubgroup) :
    componentMeasure G C s = numComponents G * haarProb G.toSubgroup (s ∩ componentCoset G C) := by
  rw [componentMeasure_eq_smul_restrict, smul_apply, smul_eq_mul,
    Measure.restrict_apply' (measurableSet_componentCoset G C)]

/-- Integrating against a component measure is `c` times integrating against normalized Haar
measure over the component. -/
theorem integral_componentMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : componentGroup G) (f : G.toSubgroup → E) :
    ∫ g, f g ∂componentMeasure G C =
      (numComponents G : ℝ) • ∫ g in componentCoset G C, f g ∂haarProb G.toSubgroup := by
  rw [componentMeasure_eq_smul_restrict, integral_smul_measure, ENNReal.toReal_natCast]

/-- Each component measure is a probability measure. -/
instance isProbabilityMeasure_componentMeasure (C : componentGroup G) :
    IsProbabilityMeasure (componentMeasure G C) := by
  rw [componentMeasure_def]
  exact ProbabilityTheory.cond_isProbabilityMeasure (by simp)

/-- A component measure gives its own component mass one. -/
@[simp]
theorem componentMeasure_componentCoset (C : componentGroup G) :
    componentMeasure G C (componentCoset G C) = 1 := by
  rw [componentMeasure_apply, inter_self, haarProb_componentCoset,
    ENNReal.mul_inv_cancel (by simp)
      (ENNReal.natCast_ne_top _)]

/-- A component measure is carried by its component: almost every point lies in it. -/
theorem ae_mem_componentCoset (C : componentGroup G) :
    ∀ᵐ g ∂componentMeasure G C, g ∈ componentCoset G C := by
  rw [componentMeasure_def]
  exact ProbabilityTheory.ae_cond_mem (measurableSet_componentCoset G C)

/-- **Averaging the component measures recovers Haar measure.** The normalized Haar measure of
`G` is `c⁻¹ ∑_C μ_C`, the average of the component measures over the `c` components. -/
theorem haarProb_eq_inv_smul_sum_componentMeasure [Fintype (componentGroup G)] :
    haarProb G.toSubgroup = (numComponents G : ℝ≥0∞)⁻¹ • ∑ C, componentMeasure G C := by
  have hc : (numComponents G : ℝ≥0∞) ≠ 0 := by simp
  simp only [componentMeasure_eq_smul_restrict, ← Finset.smul_sum, smul_smul,
    ENNReal.inv_mul_cancel hc (ENNReal.natCast_ne_top _), one_smul]
  rw [← Measure.sum_fintype, ← Measure.restrict_iUnion (pairwise_disjoint_componentCoset G)
    (measurableSet_componentCoset G), iUnion_componentCoset, Measure.restrict_univ]

/-- **Haar averages are averages over the components.** For an integrable function `f` on `G`,
its normalized Haar integral is `c⁻¹ ∑_C ∫ f dμ_C`. -/
theorem integral_haarProb_eq_inv_smul_sum_integral_componentMeasure [Fintype (componentGroup G)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : G.toSubgroup → E}
    (hf : Integrable f (haarProb G.toSubgroup)) :
    ∫ g, f g ∂haarProb G.toSubgroup =
      (numComponents G : ℝ)⁻¹ • ∑ C, ∫ g, f g ∂componentMeasure G C := by
  have hc : (numComponents G : ℝ) ≠ 0 := by simp
  simp only [integral_componentMeasure, ← Finset.smul_sum, smul_smul, inv_mul_cancel₀ hc,
    one_smul]
  rw [← integral_iUnion_fintype (measurableSet_componentCoset G)
    (pairwise_disjoint_componentCoset G) fun _ ↦ hf.integrableOn, iUnion_componentCoset,
    setIntegral_univ]

/-! ### Translation and conjugation -/

/-- **Left translation permutes the component measures.** Left translation by `g ∈ G` carries the
component measure of `C` to the component measure of `g C`. -/
theorem map_mul_left_componentMeasure (g : G.toSubgroup) (C : componentGroup G) :
    (componentMeasure G C).map (g * ·) = componentMeasure G (g * C) := by
  have hC := preimage_mul_left_componentCoset G g (g * C)
  rw [QuotientGroup.mk_inv, inv_mul_cancel_left] at hC
  rw [componentMeasure_def, componentMeasure_def, ← hC,
    ProbabilityTheory.map_cond_preimage (measurable_const_mul g).aemeasurable
      (measurableSet_componentCoset G _).nullMeasurableSet,
    map_mul_left_eq_self]

/-- **Right translation permutes the component measures.** Right translation by `g ∈ G` carries
the component measure of `C` to the component measure of `C g`. -/
theorem map_mul_right_componentMeasure (g : G.toSubgroup) (C : componentGroup G) :
    (componentMeasure G C).map (· * g) = componentMeasure G (C * g) := by
  have hC := preimage_mul_right_componentCoset G g (C * g)
  rw [QuotientGroup.mk_inv, mul_inv_cancel_right] at hC
  rw [componentMeasure_def, componentMeasure_def, ← hC,
    ProbabilityTheory.map_cond_preimage (measurable_mul_const g).aemeasurable
      (measurableSet_componentCoset G _).nullMeasurableSet,
    map_mul_right_eq_self]

/-- **Conjugation permutes the component measures.** Conjugation by `g ∈ G` carries the component
measure of `C` to the component measure of `g C g⁻¹`. -/
theorem map_conj_componentMeasure (g : G.toSubgroup) (C : componentGroup G) :
    (componentMeasure G C).map (fun x ↦ g * x * g⁻¹) =
      componentMeasure G (g * C * (g⁻¹ : G.toSubgroup)) := by
  rw [← map_mul_right_componentMeasure, ← map_mul_left_componentMeasure,
    Measure.map_map (measurable_mul_const _) (measurable_const_mul _), Function.comp_def]

/-- The component measure of the identity component is invariant under conjugation by every
element of `G`. -/
theorem map_conj_componentMeasure_one (g : G.toSubgroup) :
    (componentMeasure G 1).map (fun x ↦ g * x * g⁻¹) = componentMeasure G 1 := by
  rw [map_conj_componentMeasure, mul_one, ← QuotientGroup.mk_mul, mul_inv_cancel,
    QuotientGroup.mk_one]

/-! ### Isomorphisms -/

section Isomorphism

variable {G} {d' : ℕ} {K : ClosedSubgroup (U d')}

/-- An isomorphism of topological groups `e : G ≃ₜ* K` between closed subgroups of unitary groups
pulls the component of `e g` back to the component of `g`, since it maps `G⁰` onto `K⁰`. -/
theorem _root_.ContinuousMulEquiv.preimage_componentCoset_mk (e : G.toSubgroup ≃ₜ* K.toSubgroup)
    (g : G.toSubgroup) : e ⁻¹' componentCoset K (e g) = componentCoset G g := by
  ext x
  simp only [mem_preimage, mem_componentCoset, QuotientGroup.eq, ← map_inv, ← map_mul,
    identityComponent, ← e.map_connectedComponentOfOne]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ e.injective hyx ▸ hy, fun h ↦ ⟨_, h, rfl⟩⟩

/-- **Isomorphisms carry component measures to component measures.** An isomorphism of
topological groups `e : G ≃ₜ* K` between closed subgroups of unitary groups carries the component
measure of the component of `g` to the component measure of the component of `e g`. -/
theorem _root_.ContinuousMulEquiv.map_componentMeasure_mk (e : G.toSubgroup ≃ₜ* K.toSubgroup)
    (g : G.toSubgroup) : (componentMeasure G g).map e = componentMeasure K (e g) := by
  rw [componentMeasure_def, componentMeasure_def, ← e.preimage_componentCoset_mk g,
    ProbabilityTheory.map_cond_preimage (map_continuous e).measurable.aemeasurable
      (measurableSet_componentCoset K _).nullMeasurableSet,
    Measure.isHaarMeasure_eq_of_isProbabilityMeasure ((haarProb G.toSubgroup).map e)
      (haarProb K.toSubgroup)]

/-- Integrating against the component measure of the component of `e g` is integrating the
pullback along `e` against the component measure of the component of `g`. -/
theorem _root_.ContinuousMulEquiv.integral_componentMeasure_mk {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (e : G.toSubgroup ≃ₜ* K.toSubgroup) (g : G.toSubgroup)
    (f : K.toSubgroup → E) :
    ∫ x, f x ∂componentMeasure K (e g) = ∫ x, f (e x) ∂componentMeasure G g := by
  have he : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  rw [← e.map_componentMeasure_mk, he.integral_map]

end Isomorphism

/-! ### The identity component and special cases -/

/-- **The component measure of `G⁰` is Haar measure on `G⁰`.** It is the pushforward to `G` of the
normalized Haar measure of the compact group `G⁰`. -/
theorem componentMeasure_one :
    componentMeasure G 1 =
      (haarProb (identityComponent G)).map (identityComponent G).subtype := by
  have hemb : MeasurableEmbedding (identityComponent G).subtype :=
    .subtypeVal (measurableSet_identityComponent G)
  rw [haarProb_identityComponent, Measure.map_smul, hemb.map_comap, Subgroup.coe_subtype,
    Subtype.range_coe, componentMeasure_eq_smul_restrict, componentCoset_one]
  exact hemb.measurable.aemeasurable

/-- **The component measure of `gG⁰` is the left translate of Haar measure on `G⁰`.** -/
theorem componentMeasure_mk (g : G.toSubgroup) :
    componentMeasure G g =
      (haarProb (identityComponent G)).map
        fun x : identityComponent G ↦ g * (x : G.toSubgroup) := by
  rw [← mul_one (g : componentGroup G), ← map_mul_left_componentMeasure, componentMeasure_one,
    Measure.map_map (measurable_const_mul g) (f := (identityComponent G).subtype)
      measurable_subtypeVal, Function.comp_def, Subgroup.coe_subtype]

/-- Integrating against the component measure of `gG⁰` is integrating the translate `x ↦ f (g x)`
against the normalized Haar measure of `G⁰`. -/
theorem integral_componentMeasure_mk {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : G.toSubgroup) (f : G.toSubgroup → E) :
    ∫ x, f x ∂componentMeasure G g =
      ∫ x, f (g * (x : G.toSubgroup)) ∂haarProb (identityComponent G) := by
  have hemb : MeasurableEmbedding fun x : identityComponent G ↦ g * (x : G.toSubgroup) :=
    (MeasurableEquiv.mulLeft g).measurableEmbedding.comp
      (.subtypeVal (measurableSet_identityComponent G))
  rw [componentMeasure_mk, hemb.integral_map]

/-- **Connected groups.** If `G` is connected, its unique component measure is its normalized Haar
measure. -/
theorem componentMeasure_eq_haarProb [PreconnectedSpace G.toSubgroup] (C : componentGroup G) :
    componentMeasure G C = haarProb G.toSubgroup := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective C
  rw [componentMeasure_def, componentCoset_mk_eq_connectedComponent,
    PreconnectedSpace.connectedComponent_eq_univ, ProbabilityTheory.cond_univ]

/-- **Finite groups.** If `G` is finite, its components are its points and the component measure
of the class of `g` is the Dirac mass at `g`. -/
theorem componentMeasure_mk_eq_dirac [Finite G.toSubgroup] (g : G.toSubgroup) :
    componentMeasure G g = Measure.dirac g := by
  have hC : componentCoset G g = {g} := by
    rw [componentCoset_mk, identityComponent, Subgroup.connectedComponentOfOne_eq_bot,
      Subgroup.coe_bot, smul_set_singleton, smul_eq_mul, mul_one]
  have hg := haarProb_componentCoset G g
  rw [hC] at hg
  rw [componentMeasure_eq_smul_restrict, hC, Measure.restrict_singleton, hg, smul_smul,
    ENNReal.mul_inv_cancel (by simp)
      (ENNReal.natCast_ne_top _), one_smul]

end TauCeti.SatoTate

end
