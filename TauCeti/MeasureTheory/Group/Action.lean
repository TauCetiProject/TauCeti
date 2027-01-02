/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Additive.CovBySMul
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Group.Action
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.Topology.MetricSpace.IsometricSMul
public import Mathlib.Probability.ConditionalProbability
public import TauCeti.Algebra.GroupAction.OrbitRelQuotient
public import TauCeti.Algebra.GroupAction.OrbitRelQuotient.Normalizer
public import TauCeti.Algebra.GroupAction.Prod
import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov
import TauCeti.GroupTheory.GroupAction.Orbit.Basic

/-!
# Invariant measures of a scalar multiplication

General facts about `SMulInvariantMeasure`, Mathlib's class of measures invariant under a scalar
multiplication, that do not concern ergodicity: the restriction of an invariant measure to a
measurable set that is invariant up to null sets is again invariant
(`SMulInvariantMeasure.restrict`), and so is the conditioned measure
(`SMulInvariantMeasure.cond`); for a measure-preserving action, invariance up to null sets
passes to every set almost everywhere equal to an almost invariant one
(`preimage_smul_ae_eq_self_of_ae_eq`); for a transitive isometric action all balls of one radius
have the same invariant measure (`measure_ball_eq_measure_ball`); a set covered by at
most `K` translates of a set `B` under a group action has invariant measure at most `K * μ B`
(`CovBySMul.measure_le`); and on a finite measure space with
measurable singletons every atom has a finite orbit (`finite_orbit_of_measure_singleton_ne_zero`).
Continuous scalar maps that preserve the measure also preserve its support
(`Measure.orbit_subset_support`). If a subgroup orbit contains the support, each larger
subgroup of symmetries acts transitively on it (`Measure.orbit_eq_support_of_support_subset_orbit`
and `Measure.ae_orbit_eq_support_of_support_subset_orbit`).
For a minimal action of a group by continuous maps, for instance a transitive one, an invariant
measure is locally finite as soon as some unbounded continuous function is in `Lᵖ` for a `p ≠ 0`
(`MemLp.isLocallyFiniteMeasure_of_smulInvariant`).
For a countable group, pushing forward a measure without atoms to the orbit space gives a measure
without atoms (`nullSingletonClass_map_quotientMk`). The product of two s-finite invariant
measures is invariant under the diagonal action (`Measure.prod.instSMulInvariantMeasure`), the
coordinatewise action of `G × H` on `X × Y` preserves `μ ⊗ ν` when `G` preserves `μ` and `H`
preserves `ν` (`TauCeti.IndependentProd.measurePreserving_smul`), the diagonal action on a
product of jointly measurable actions is jointly measurable (`Prod.instMeasurableSMul₂Diagonal`),
and a scalar action of a countable measurable space with measurable singletons is jointly
measurable whenever each fixed scalar acts measurably (`measurableSMul₂_of_countable`).

For a measure invariant under a generated subgroup, `ae_smul_eq_of_mem_subgroupClosure`
extends almost everywhere invariance of a function from the generators to the subgroup.

For a monoid `G` carrying a right-invariant probability measure `μ`, such as normalized Haar
measure on a compact group, the law `μ.map (· • x)` of the orbit map at `x` is the same for all
points of an orbit (`map_smul_const_smul`), so for a transitive action it does not depend on the
point at all (`map_smul_const_eq_of_isPretransitive`). For a transitive action every
s-finite invariant measure `ν` equals `ν univ • μ.map (· • x)`
(`eq_measure_univ_smul_map_smul_const`), so any invariant probability measure equals this law.
This identifies, for instance, the uniform law on a sphere, which is invariant under rotations,
with the law of a Haar-random rotation of a fixed unit vector.
Without transitivity, the same average gives `ν = ν univ • κ` as soon as `μ`-almost every `g`
preserves `ν` and the orbit maps at `ν`-almost all points have the same law `κ`
(`eq_measure_univ_smul_of_map_smul_eq`). For a measure on `α × X` that is invariant in the second
coordinate it gives a product measure (`eq_fst_prod_of_map_smul_eq`).

A measurable function on `X` invariant under a group `G` factors through the orbit space
`MulAction.orbitRel.Quotient G X`, with its quotient σ-algebra, by a measurable function
(`exists_measurable_quotient_mk_eq`). An action on `X` by measurable maps that commutes with the
action of `G` descends to an action on the orbit space by measurable maps
(`MulAction.orbitRel.Quotient.instMeasurableConstSMul`). In particular the right translations of
`Γ \ G` are measurable (`MulAction.measurableConstSMul_mulOpposite_orbitRel_quotient`).
The permutation of the orbits of a subgroup by an element of its normalizer is measurable as well
(`Subgroup.measurable_normalizerOrbitRelQuotientEquiv`), and it is a measurable equivalence
(`Subgroup.normalizerOrbitRelQuotientMeasurableEquiv`).
-/

public section

open Metric Set

open scoped ENNReal Finset NNReal Pointwise ProbabilityTheory

namespace MeasureTheory

/-- If a measure is invariant under the subgroup generated by `S`, invariance of `D`
almost everywhere under each generator extends to every element of this subgroup.
The exceptional set can depend on the group element. -/
theorem ae_smul_eq_of_mem_subgroupClosure {X G Y : Type*} [MeasurableSpace X]
    {μ : Measure X} [Group G] [MulAction G X]
    {S : Set G} [SMulInvariantMeasure (Subgroup.closure S) X μ] {D : X → Y}
    (h : ∀ g ∈ S, ∀ᵐ x ∂μ, D (g • x) = D x) {g : G} (hg : g ∈ Subgroup.closure S) :
    ∀ᵐ x ∂μ, D (g • x) = D x := by
  have ht (a : G) (ha : a ∈ Subgroup.closure S) : Filter.Tendsto (a • ·) (ae μ) (ae μ) :=
    tendsto_smul_ae μ (⟨a, ha⟩ : Subgroup.closure S)
  induction hg using Subgroup.closure_induction with
  | mem a ha => exact h a ha
  | one => simp
  | mul a b _ hb ha' hb' =>
    filter_upwards [(ht b hb).eventually ha', hb'] with x hx hy
    rw [mul_smul, hx, hy]
  | inv a ha h' =>
    filter_upwards [(ht _ (Subgroup.inv_mem _ ha)).eventually h'] with x hx
    rwa [smul_inv_smul, eq_comm] at hx

section Restrict

variable {G X : Type*} [SMul G X] {m : MeasurableSpace X} {μ : Measure X}

/-- If each scalar acts by a measure-preserving map, the measure is invariant. -/
@[to_additive /-- If each translation preserves the measure, the measure is invariant. -/]
theorem SMulInvariantMeasure.of_measurePreserving
    (hp : ∀ c : G, MeasurePreserving (fun x : X ↦ c • x) μ μ) : SMulInvariantMeasure G X μ :=
  ⟨fun c _ hs ↦ (hp c).measure_preimage hs.nullMeasurableSet⟩

/-- The restriction of an invariant measure to a measurable set that is invariant up to null
sets is invariant. -/
theorem SMulInvariantMeasure.restrict [SMulInvariantMeasure G X μ]
    {u : Set X} (hum : MeasurableSet u) (huinv : ∀ g : G, (g • ·) ⁻¹' u =ᵐ[μ] u) :
    SMulInvariantMeasure G X (μ.restrict u) :=
  ⟨fun g v hv => by
    rw [Measure.restrict_apply' hum, Measure.restrict_apply' hum,
      ← SMulInvariantMeasure.measure_preimage_smul g (hv.inter hum), preimage_inter]
    exact measure_congr (ae_eq_set_inter .rfl (huinv g).symm)⟩

/-- Conditioning an invariant measure on a measurable event that is invariant up to null sets gives
an invariant measure. -/
theorem SMulInvariantMeasure.cond [SMulInvariantMeasure G X μ] {u : Set X} (hum : MeasurableSet u)
    (huinv : ∀ g : G, (g • ·) ⁻¹' u =ᵐ[μ] u) : SMulInvariantMeasure G X μ[|u] := by
  have := SMulInvariantMeasure.restrict hum huinv
  -- `μ[|u]` is `(μ u)⁻¹ • μ.restrict u` by the definition of `ProbabilityTheory.cond`
  rw [ProbabilityTheory.cond]
  infer_instance

/-- For a measure-preserving action, a set almost everywhere equal to a set that is invariant up to
null sets under `g • ·` is also invariant up to null sets under `g • ·`. -/
theorem preimage_smul_ae_eq_self_of_ae_eq [MeasurableConstSMul G X] [SMulInvariantMeasure G X μ]
    {s t : Set X} (hts : t =ᵐ[μ] s) {g : G} (hs : (g • ·) ⁻¹' s =ᵐ[μ] s) :
    (g • ·) ⁻¹' t =ᵐ[μ] t :=
  (((measurePreserving_smul g μ).quasiMeasurePreserving.preimage_ae_eq hts).trans hs).trans
    hts.symm

end Restrict

/-- For a measure invariant under a group action, a set covered by at most `K` translates of `B` has
measure at most `K * μ B`. No measurability is assumed. -/
@[to_additive /-- For a measure invariant under an additive group action, a set covered by at most
`K` translates of `B` has measure at most `K * μ B`. No measurability is assumed. -/]
theorem _root_.CovBySMul.measure_le {G α : Type*} [Group G] [MulAction G α] [MeasurableSpace α]
    {μ : Measure α} [SMulInvariantMeasure G α μ] {K : ℝ} {A B : Set α} (h : CovBySMul G K A B) :
    μ A ≤ ENNReal.ofReal K * μ B := by
  obtain ⟨F, hF, hA⟩ := h
  rw [← iUnion_smul_set] at hA
  calc μ A ≤ ∑ f ∈ F, μ (f • B) := (measure_mono hA).trans (measure_biUnion_finset_le F _)
    _ = #F * μ B := by simp [measure_smul]
    _ ≤ ENNReal.ofReal K * μ B := by
      gcongr
      simpa using ENNReal.ofReal_le_ofReal hF

section Ball

variable {G X : Type*} [Group G] [PseudoMetricSpace X] [MeasurableSpace X] [MulAction G X]
  [IsIsometricSMul G X] [MulAction.IsPretransitive G X]

/-- For a transitive isometric group action, an invariant measure gives all balls of the same
radius the same measure. -/
theorem measure_ball_eq_measure_ball (μ : Measure X) [SMulInvariantMeasure G X μ] (x y : X)
    (r : ℝ) :
    μ (ball x r) = μ (ball y r) := by
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G x y
  rw [← Metric.smul_ball, measure_smul]

end Ball

section Orbit

/-- If every `g • ·` preserves a finite measure on a space with measurable singletons, any point of
nonzero singleton measure has a finite orbit. -/
theorem finite_orbit_of_measure_singleton_ne_zero {G α : Type*} [SMul G α]
    {_ : MeasurableSpace α} [MeasurableSingletonClass α] {μ : Measure α} [IsFiniteMeasure μ]
    [SMulInvariantMeasure G α μ] {x : α} (hx : μ {x} ≠ 0) :
    Finite (MulAction.orbit G x) := by
  rw [Set.finite_coe_iff]
  by_contra hinf
  refine measure_ne_top μ (MulAction.orbit G x)
    ((Set.not_finite.mp hinf).meas_eq_top ⟨μ {x}, hx, ?_⟩)
  rintro _ ⟨g, rfl⟩
  -- `{x}` lies in the preimage of `{g • x}` under `g • ·`, which has the same measure
  rw [← SMulInvariantMeasure.measure_preimage_smul g (measurableSet_singleton (g • x))]
  exact measure_mono (by simp)

/-- **Points of the orbit space of a countable action are null.** If `G` is countable and `μ`
vanishes on points of a space with measurable singletons, then the pushforward of `μ` to the orbit
space of `G` vanishes on every point: the preimage of a point is an orbit, a countable set. This
applies to restrictions `μ.restrict s` to a fundamental domain, so a quotient measure has no atoms,
for instance at the elliptic points of a Fuchsian quotient. -/
instance nullSingletonClass_map_quotientMk {G α : Type*} [Group G] [MulAction G α] [Countable G]
    [MeasurableSpace α] [MeasurableSingletonClass α] {μ : Measure α} [NullSingletonClass μ] :
    NullSingletonClass (μ.map (Quotient.mk (MulAction.orbitRel G α))) where
  measure_singleton q := by
    induction q using Quotient.inductionOn with
    | h x =>
      have hpre : Quotient.mk (MulAction.orbitRel G α) ⁻¹' {Quotient.mk _ x} =
          MulAction.orbit G x := by
        ext y
        simp only [mem_preimage, mem_singleton_iff, Quotient.eq, MulAction.orbitRel_apply]
      have hc : (MulAction.orbit G x).Countable := countable_range _
      rw [Measure.map_apply measurable_quotient_mk''
        (measurableSet_quotient.mpr (hpre ▸ hc.measurableSet)), hpre]
      exact hc.measure_zero μ

/-- A measurable function on `X` invariant under a group `H` is `F' ∘ π` for a measurable `F'` on
the orbit space `π : X → H \ X`, the orbit space carrying the quotient σ-algebra. -/
theorem exists_measurable_quotient_mk_eq {H X Y : Type*} [Group H] [MulAction H X]
    [MeasurableSpace X] [MeasurableSpace Y] {F : X → Y} (hF : Measurable F)
    (hF_inv : ∀ (h : H) (x : X), F (h • x) = F x) :
    ∃ F' : MulAction.orbitRel.Quotient H X → Y,
      Measurable F' ∧ ∀ x, F' (Quotient.mk _ x) = F x := by
  refine ⟨Quotient.lift F fun x y hxy ↦ ?_, measurable_from_quotient.2 hF, fun _ ↦ rfl⟩
  obtain ⟨h, rfl⟩ := MulAction.orbitRel_apply.1 hxy
  exact hF_inv h y

/-- An action on `X` by measurable maps that commutes with the action of `H` descends to an action
on the orbit space by measurable maps. -/
@[to_additive /-- An additive action on `X` by measurable maps that commutes with the additive
action of `H` descends to an additive action on the orbit space by measurable maps. -/]
instance _root_.MulAction.orbitRel.Quotient.instMeasurableConstSMul {H L X : Type*} [Group H]
    [MulAction H X] [MeasurableSpace X] [SMul L X] [SMulCommClass L H X]
    [MeasurableConstSMul L X] : MeasurableConstSMul L (MulAction.orbitRel.Quotient H X) :=
  ⟨fun l ↦ measurable_from_quotient.2 (measurable_quotient_mk''.comp (measurable_const_smul l))⟩

/-- The permutation of the `H`-orbits by an element `t` of the normalizer of `H` is measurable. -/
theorem _root_.Subgroup.measurable_normalizerOrbitRelQuotientEquiv {G X : Type*} [Group G]
    [MulAction G X] [MeasurableSpace X] [MeasurableConstSMul G X] (H : Subgroup G)
    (t : Subgroup.normalizer (H : Set G)) :
    Measurable (TauCeti.MulAction.normalizerOrbitRelQuotientEquiv (X := X) H t) :=
  measurable_from_quotient.2 <| by
    simpa [Function.comp_def] using measurable_quotient_mk''.comp (measurable_const_smul (t : G))

/-- The permutation of the `H`-orbits by an element `t` of the normalizer of `H`, as a measurable
equivalence. -/
def _root_.Subgroup.normalizerOrbitRelQuotientMeasurableEquiv {G X : Type*} [Group G]
    [MulAction G X] [MeasurableSpace X] [MeasurableConstSMul G X] (H : Subgroup G)
    (t : Subgroup.normalizer (H : Set G)) :
    MulAction.orbitRel.Quotient H X ≃ᵐ MulAction.orbitRel.Quotient H X where
  toEquiv := TauCeti.MulAction.normalizerOrbitRelQuotientEquiv H t
  measurable_toFun := H.measurable_normalizerOrbitRelQuotientEquiv t
  measurable_invFun := by
    simpa only [← TauCeti.MulAction.normalizerOrbitRelQuotientEquiv_symm] using
      H.measurable_normalizerOrbitRelQuotientEquiv (X := X) t⁻¹

/-- The measurable equivalence is the permutation of the `H`-orbits by `t`. -/
@[simp]
theorem _root_.Subgroup.coe_normalizerOrbitRelQuotientMeasurableEquiv {G X : Type*} [Group G]
    [MulAction G X] [MeasurableSpace X] [MeasurableConstSMul G X] (H : Subgroup G)
    (t : Subgroup.normalizer (H : Set G)) :
    ⇑(H.normalizerOrbitRelQuotientMeasurableEquiv (X := X) t) =
      TauCeti.MulAction.normalizerOrbitRelQuotientEquiv H t :=
  (rfl)

/-- The inverse of the measurable equivalence by `t` is the one by `t⁻¹`. -/
@[simp]
theorem _root_.Subgroup.normalizerOrbitRelQuotientMeasurableEquiv_symm {G X : Type*} [Group G]
    [MulAction G X] [MeasurableSpace X] [MeasurableConstSMul G X] (H : Subgroup G)
    (t : Subgroup.normalizer (H : Set G)) :
    (H.normalizerOrbitRelQuotientMeasurableEquiv (X := X) t).symm =
      H.normalizerOrbitRelQuotientMeasurableEquiv t⁻¹ :=
  MeasurableEquiv.toEquiv_injective <|
    TauCeti.MulAction.normalizerOrbitRelQuotientEquiv_symm H t

/-- For a subgroup `Γ` of a topological group `G` with its Borel σ-algebra, the right translations
of `Γ \ G` are measurable. The general instances imply this one. Recording it for this shape of
action keeps instance search short when `G` is a concrete group with many structures, such as the
units of a quaternion algebra over the adeles. -/
@[to_additive /-- For an additive subgroup `Γ` of a topological additive group `G` with its Borel
σ-algebra, the right translations of `Γ \ G` are measurable. -/]
instance _root_.MulAction.measurableConstSMul_mulOpposite_orbitRel_quotient {G : Type*} [Group G]
    [TopologicalSpace G] [ContinuousMul G] [MeasurableSpace G] [BorelSpace G] (Γ : Subgroup G) :
    MeasurableConstSMul Gᵐᵒᵖ (MulAction.orbitRel.Quotient Γ G) :=
  inferInstance

open MulAction

variable {G X : Type*} [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X}

/-- Each continuous scalar map that preserves the measure also preserves its support. -/
@[to_additive addOrbit_subset_support
  /-- A continuous translation that preserves the measure also preserves its support. -/]
theorem Measure.orbit_subset_support [SMul G X] [ContinuousConstSMul G X]
    [SMulInvariantMeasure G X μ] {x : X} (hx : x ∈ μ.support) : orbit G x ⊆ μ.support := by
  rintro _ ⟨g, rfl⟩
  refine (Measure.mem_support_iff_forall _).2 fun s hs ↦ ?_
  have h := (Measure.mem_support_iff_forall x).1 hx _ ((continuous_const_smul g).continuousAt hs)
  exact h.trans_le (measure_preimage_smul_le μ g s)

variable [Group G] [MulAction G X] {U L : Subgroup G} [ContinuousConstSMul L X]
  [SMulInvariantMeasure L X μ] {x : X}

/-- If one orbit contains the support, every larger subgroup of symmetries acts
transitively on the support. -/
@[to_additive addOrbit_eq_support_of_support_subset_addOrbit
  /-- If one orbit contains the support, every larger additive subgroup of symmetries acts
transitively on the support. -/]
theorem Measure.orbit_eq_support_of_support_subset_orbit (hUL : U ≤ L)
    (hx : μ.support ⊆ orbit U x) {y : X} (hy : y ∈ μ.support) : orbit L y = μ.support := by
  refine Subset.antisymm (Measure.orbit_subset_support hy) ?_
  rw [← orbit_eq_iff.mpr (hx hy)] at hx
  exact hx.trans (orbit_subgroup_mono hUL y)

/-- On a hereditarily Lindelöf space, if the support lies in a single orbit, almost every
point has the support as its orbit under any larger subgroup of symmetries. -/
@[to_additive ae_addOrbit_eq_support_of_support_subset_addOrbit
  /-- On a hereditarily Lindelöf space, if the support lies in one orbit, almost every point
has the support as its orbit under any larger additive subgroup of symmetries. -/]
theorem Measure.ae_orbit_eq_support_of_support_subset_orbit [HereditarilyLindelofSpace X]
    (hUL : U ≤ L) (hx : μ.support ⊆ orbit U x) : ∀ᵐ y ∂μ, orbit L y = μ.support :=
  Filter.Eventually.mono Measure.support_mem_ae fun _ hy ↦
    Measure.orbit_eq_support_of_support_subset_orbit hUL hx hy

/-- Let `μ` be an invariant measure for a minimal action of a group by continuous maps. If there is
a function `u` in `Lᵖ(μ)` for some `p ≠ 0` whose norm is unbounded and lower semicontinuous, for
instance an unbounded continuous function, then `μ` is locally finite. -/
@[to_additive /-- Let `μ` be an invariant measure for a minimal action of an additive group by
continuous maps. If there is a function `u` in `Lᵖ(μ)` for some `p ≠ 0` whose norm is unbounded and
lower semicontinuous, for instance an unbounded continuous function, then `μ` is locally
finite. -/]
theorem MemLp.isLocallyFiniteMeasure_of_smulInvariant (G : Type*) {X ε : Type*} [Group G]
    [TopologicalSpace X] [MeasurableSpace X] [MulAction G X] [ContinuousConstSMul G X]
    [IsMinimal G X] [TopologicalSpace ε] [ContinuousENorm ε] {μ : Measure X}
    [SMulInvariantMeasure G X μ] {u : X → ε} {p : ℝ≥0∞} (hup : MemLp u p μ) (hp : p ≠ 0)
    (hu : LowerSemicontinuous fun x ↦ ‖u x‖ₑ) (hub : ∀ B : ℝ≥0, ∃ x, B < ‖u x‖ₑ) :
    IsLocallyFiniteMeasure μ := by
  -- Some set `{B < ‖u‖}` has finite measure. It is open and nonempty.
  obtain ⟨B, hB⟩ : ∃ B : ℝ≥0, μ {x | B < ‖u x‖ₑ} ≠ ∞ := by
    rcases eq_or_ne p ∞ with rfl | hp'
    · have hsup : eLpNormEssSup u μ ≠ ∞ := by
        simpa only [eLpNorm_exponent_top hup.aestronglyMeasurable] using hup.eLpNorm_ne_top
      have h0 := ae_iff.1 (ae_le_eLpNormEssSup (f := u) (μ := μ))
      simp only [not_le] at h0
      exact ⟨(eLpNormEssSup u μ).toNNReal, by simp [ENNReal.coe_toNNReal hsup, h0]⟩
    · exact ⟨1, ((measure_mono (ofPred_subset_ofPred.2 fun _ hx ↦ hx.le)).trans_lt
        (hup.meas_ge_lt_top'_eNorm hp hp' (by simp) (by simp))).ne⟩
  exact MeasureTheory.isLocallyFiniteMeasure_of_smulInvariant G (hu.isOpen_preimage B) (hub B) hB

end Orbit

section Average

variable {G X : Type*} [SMul G X] [MeasurableSpace G] [MeasurableSpace X] [MeasurableSMul₂ G X]
  (μ : Measure G) [IsProbabilityMeasure μ] {κ : Measure X}

/-- **Invariant measures on a product with a spectator coordinate.** Let `ν` be an s-finite measure
on `α × X` and `μ` a probability measure on `G`, such that `ν` is invariant under `g • ·` in the
second coordinate for `μ`-almost every `g`. If for `ν`-almost every `(a, x)` the law
`μ.map (· • x)` of the orbit map at `x` is the same measure `κ`, then `ν` is the product of its
first marginal and `κ`. -/
theorem eq_fst_prod_of_map_smul_eq {α : Type*} [MeasurableSpace α] (ν : Measure (α × X))
    [SFinite ν] (hinv : ∀ᵐ g ∂μ, ν.map (Prod.map id (g • ·)) = ν)
    (h : ∀ᵐ p ∂ν, μ.map (· • p.2) = κ) : ν = ν.fst.prod κ := by
  have hsmul : Measurable fun q : G × α × X ↦ (q.2.1, q.1 • q.2.2) := by fun_prop
  -- The map `(g, a, x) ↦ (a, g • x)` sends `μ.prod ν` to `ν`, because almost every `g`
  -- preserves `ν`, and to `ν.fst.prod κ`, because the orbit maps have the law `κ`. Both are skew
  -- products.
  have h₁ : MeasurePreserving (fun q : G × α × X ↦ (q.2.1, q.1 • q.2.2)) (μ.prod ν) ν :=
    measurePreserving_snd.comp ((MeasurePreserving.id μ).skew_product
      (g := fun g ↦ Prod.map id (g • ·)) hsmul hinv)
  have h₂ : MeasurePreserving (fun q : G × α × X ↦ (q.2.1, q.1 • q.2.2)) (μ.prod ν)
      (ν.fst.prod κ) :=
    (MeasurePreserving.skew_product ⟨measurable_fst, rfl⟩ (g := fun p g ↦ g • p.2)
      (by fun_prop) h).comp Measure.measurePreserving_swap
  exact h₁.map_eq.symm.trans h₂.map_eq

/-- Let `ν` be an s-finite measure on `X` and `μ` a probability measure on `G`, such that `ν` is
invariant under `g • ·` for `μ`-almost every `g`. If for `ν`-almost every `x` the law
`μ.map (· • x)` of the orbit map at `x` is the same measure `κ`, then `ν` is its total mass times
`κ`. -/
theorem eq_measure_univ_smul_of_map_smul_eq (ν : Measure X) [SFinite ν]
    (hinv : ∀ᵐ g ∂μ, ν.map (g • ·) = ν) (h : ∀ᵐ x ∂ν, μ.map (· • x) = κ) : ν = ν univ • κ := by
  rcases eq_or_ne ν 0 with rfl | hν
  · simp
  have : NeZero ν := ⟨hν⟩
  obtain ⟨x₀, rfl⟩ := h.exists
  have h' := congrArg Measure.snd <| eq_fst_prod_of_map_smul_eq μ ((Measure.dirac ()).prod ν)
    (hinv.mono fun g hg ↦ by rw [← Measure.map_prod_map _ _ measurable_id (measurable_const_smul g),
      hg, Measure.map_id]) (Measure.quasiMeasurePreserving_snd.ae h)
  rwa [Measure.snd_prod, Measure.snd, Measure.map_snd_prod, Measure.fst_univ, ← Measure.snd_univ,
    Measure.snd_prod] at h'

end Average

section OrbitLaw

variable {G X : Type*} [Monoid G] [MulAction G X] [MeasurableSpace G] [MeasurableSpace X]
  [MeasurableMul G] [MeasurableSMul G X] (μ : Measure G) [μ.IsMulRightInvariant]

/-- Under a right-invariant measure on `G`, the law of the orbit map does not change when the base
point is moved within its orbit. -/
theorem map_smul_const_smul (g : G) (x : X) : μ.map (· • g • x) = μ.map (· • x) := by
  have h : (fun h : G ↦ h • g • x) = (· • x) ∘ (· * g) := funext fun h ↦ (mul_smul h g x).symm
  rw [h, ← Measure.map_map (measurable_smul_const x) (measurable_mul_const g),
    map_mul_right_eq_self]

/-- Under a right-invariant measure on `G` and a transitive action, the law of the orbit map is
independent of the base point. -/
theorem map_smul_const_eq_of_isPretransitive [MulAction.IsPretransitive G X] (x y : X) :
    μ.map (· • x) = μ.map (· • y) := by
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G x y
  exact (map_smul_const_smul μ g x).symm

omit [MeasurableSMul G X] in
/-- **Uniqueness of invariant measures on a homogeneous space.** If `μ` is a right-invariant
probability measure on a monoid acting transitively on `X`, then every s-finite invariant measure on
`X` is its total mass times the law `μ.map (· • x)` of the orbit map at any point `x`. In
particular `X` carries at most one invariant probability measure, and if one exists it equals this
law. -/
theorem eq_measure_univ_smul_map_smul_const [MeasurableSMul₂ G X] [IsProbabilityMeasure μ]
    [MulAction.IsPretransitive G X] (ν : Measure X) [SFinite ν] [SMulInvariantMeasure G X ν]
    (x : X) : ν = ν univ • μ.map (· • x) :=
  eq_measure_univ_smul_of_map_smul_eq μ ν (.of_forall fun g ↦ (measurePreserving_smul g ν).map_eq)
    (.of_forall fun y ↦ map_smul_const_eq_of_isPretransitive μ y x)

end OrbitLaw

section Prod

variable {M X Y : Type*} [SMul M X] [SMul M Y] [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableConstSMul M X] [MeasurableConstSMul M Y] {μ : Measure X} {ν : Measure Y}

/-- The product of two s-finite invariant measures is invariant under the diagonal action. -/
@[to_additive /-- The product of two s-finite invariant measures is invariant under the diagonal
additive action. -/]
instance Measure.prod.instSMulInvariantMeasure [SFinite μ] [SFinite ν]
    [SMulInvariantMeasure M X μ] [SMulInvariantMeasure M Y ν] :
    SMulInvariantMeasure M (X × Y) (μ.prod ν) :=
  ⟨fun c _ hs ↦
    ((measurePreserving_smul c μ).prod (measurePreserving_smul c ν)).measure_preimage
      hs.nullMeasurableSet⟩

/-- The diagonal action on a product of spaces with jointly measurable actions is jointly
measurable. -/
@[to_additive _root_.Prod.instMeasurableVAdd₂Diagonal /-- The diagonal additive action on a
product of spaces with jointly measurable additive actions is jointly measurable. -/]
instance _root_.Prod.instMeasurableSMul₂Diagonal {M X Y : Type*} [MeasurableSpace M]
    [MeasurableSpace X] [MeasurableSpace Y] [SMul M X] [SMul M Y] [MeasurableSMul₂ M X]
    [MeasurableSMul₂ M Y] : MeasurableSMul₂ M (X × Y) where
  measurable_smul :=
    (measurable_fst.smul (measurable_fst.comp measurable_snd)).prodMk
      (measurable_fst.smul (measurable_snd.comp measurable_snd))

end Prod

open scoped TauCeti.IndependentProd in
/-- **The product action preserves the product measure.** If `G` preserves `μ` and `H` preserves
`ν`, the coordinatewise action of `G × H` on `X × Y` preserves `μ ⊗ ν`. -/
theorem _root_.TauCeti.IndependentProd.measurePreserving_smul {G H X Y : Type*} [SMul G X]
    [SMul H Y] [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y} [SFinite μ]
    [SFinite ν] (hμ : ∀ g : G, MeasurePreserving (g • ·) μ μ)
    (hν : ∀ h : H, MeasurePreserving (h • ·) ν ν) (g : G × H) :
    MeasurePreserving (g • ·) (μ.prod ν) (μ.prod ν) :=
  (hμ g.1).prod (hν g.2)

/-- A scalar action of a countable measurable space with measurable singletons is jointly
measurable whenever each fixed scalar acts measurably. -/
@[to_additive measurableVAdd₂_of_countable /-- An additive action of a countable measurable space
with measurable singletons is jointly measurable whenever each fixed element acts measurably. -/]
theorem measurableSMul₂_of_countable {M X : Type*} [MeasurableSpace M] [MeasurableSpace X]
    [Countable M] [MeasurableSingletonClass M] [SMul M X] [MeasurableConstSMul M X] :
    MeasurableSMul₂ M X :=
  ⟨measurable_from_prod_countable_right fun m : M ↦ measurable_const_smul m⟩

end MeasureTheory
