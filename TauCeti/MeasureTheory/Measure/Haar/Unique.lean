/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Consequences of the uniqueness of Haar measure

A continuous group isomorphism into a second-countable locally compact group is nonsingular for
any Haar measures chosen on its source and target. Thus null sets can be transported between the
groups independently of the normalizations of their measures. Both multiplicative and additive
versions are provided.

This uses `MeasureTheory.Measure.absolutelyContinuous_isHaarMeasure` for the pushforward,
which is again a Haar measure.

A finite Haar measure lives on a compact group, where every finite left-invariant measure is a
multiple of it (`MeasureTheory.Measure.isMulInvariant_eq_smul_of_compactSpace`). Hence it is
determined by its total mass among left-invariant measures, and it is also right-invariant and
inversion-invariant. More generally, on any locally compact group, two regular (or inner regular,
with the first finite on compacts) left-invariant measures—the second a Haar measure—that agree on
a single set of positive finite measure are equal.

## Main results

* `ContinuousMulEquiv.quasiMeasurePreserving_haar`: a continuous group isomorphism
  is quasi measure preserving for Haar measures on its source and target.
* `ContinuousAddEquiv.quasiMeasurePreserving_addHaar`: the additive version.
* `MeasureTheory.Measure.haar_apply_le_haar_apply_iff`: two Haar measures on a second-countable
  locally compact group compare sets the same way, since they differ by a positive finite factor.
  The additive version is `MeasureTheory.Measure.addHaar_apply_le_addHaar_apply_iff`.
* `MeasureTheory.Measure.isMulLeftInvariant_eq_of_measure_univ_eq`: a left-invariant measure
  with the same total mass as a finite Haar measure coincides with it.
* `MeasureTheory.Measure.isMulLeftInvariant_eq_of_apply_eq`: a left-invariant measure that is
  finite on compacts and agrees with a Haar measure on a set of positive finite Haar measure
  coincides with it.
* `MeasureTheory.Measure.isMulLeftInvariant_eq_of_measure_eq_of_regular` and
  `MeasureTheory.Measure.isMulLeftInvariant_eq_of_measure_eq_of_innerRegular`: two regular (or
  inner regular) left-invariant measures—the second a Haar measure—that agree on a set of positive
  finite measure coincide.
* `MeasureTheory.Measure.isMulRightInvariant_of_isHaarMeasure_of_isFiniteMeasure` and
  `MeasureTheory.Measure.isInvInvariant_of_isHaarMeasure_of_isFiniteMeasure`: a finite Haar
  measure is right-invariant and inversion-invariant.
* `MeasureTheory.Measure.isHaarMeasure_of_isMulRightInvariant_of_compactSpace`: a nonzero finite
  right-invariant measure on a compact group is a Haar measure.
* `MeasureTheory.Measure.exists_eq_nnreal_smul_of_isMulRightInvariant`: on a second-countable
  locally compact group, a right-invariant measure finite on compact sets is a multiple of any right
  Haar measure. The group need not be unimodular.
* `MeasureTheory.Measure.isMulRightInvariant_of_isHaarMeasure_of_isMulRightInvariant`: on a
  second-countable locally compact group, if one Haar measure is right-invariant, all of them are.
* `MonoidHom.map_haar_eq_self`: a continuous surjective endomorphism of a locally compact group
  preserves every finite Haar measure. The additive version is `AddMonoidHom.map_addHaar_eq_self`.
* `MeasureTheory.Measure.coe_haarScalarFactor_ne_zero`: the scalar factor between two Haar
  measures is nonzero as a real number. The additive version is
  `MeasureTheory.Measure.coe_addHaarScalarFactor_ne_zero`.
* `MeasureTheory.Measure.lintegral_ofReal_eq_haarScalarFactor_mul_of_continuous`: the integrals of
  the positive part of a continuous function for two Haar measures, regular or not, differ by the
  scalar factor. The additive version is
  `MeasureTheory.Measure.lintegral_ofReal_eq_addHaarScalarFactor_mul_of_continuous`.
* `MeasureTheory.measure_mul_lintegral_subgroup_eq`: on a measurable compact subgroup `K` of a
  topological group `G`, a finite left-invariant measure is proportional to the restriction to `K`
  of a left-invariant measure of `G` that is finite on compact sets. The additive version is
  `MeasureTheory.measure_mul_lintegral_addSubgroup_eq`.

All of the `MeasureTheory.Measure` results above have additive versions.
-/

public section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal

/-- A continuous group isomorphism into a second-countable locally compact group is nonsingular
for any Haar measures on its source and target. -/
@[to_additive
/-- A continuous additive equivalence into a second-countable locally compact group is nonsingular
for any additive Haar measures on its source and target. -/]
theorem ContinuousMulEquiv.quasiMeasurePreserving_haar {G H : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [LocallyCompactSpace H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H]
    (e : G ≃ₜ* H) (μ : Measure G) (ν : Measure H)
    [IsHaarMeasure μ] [IsHaarMeasure ν] : QuasiMeasurePreserving e μ ν :=
  ⟨e.continuous.measurable.aemeasurable, absolutelyContinuous_isHaarMeasure (μ.map e) ν⟩

namespace MeasureTheory.Measure

section FiniteHaar

open Set

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- A left-invariant measure with the same total mass as a finite Haar measure on a locally
compact group coincides with it. -/
@[to_additive /-- A left-invariant measure with the same total mass as a finite additive Haar
measure on a locally compact additive group coincides with it. -/]
theorem isMulLeftInvariant_eq_of_measure_univ_eq (μ' μ : Measure G)
    [μ'.IsMulLeftInvariant] [μ.IsHaarMeasure] [IsFiniteMeasure μ] (h : μ' univ = μ univ) :
    μ' = μ := by
  have : CompactSpace G := by
    by_contra H
    rw [not_compactSpace_iff] at H
    exact measure_ne_top μ univ (measure_univ_of_isMulLeftInvariant μ)
  have : IsFiniteMeasure μ' := ⟨h ▸ measure_lt_top μ univ⟩
  obtain ⟨c, rfl⟩ : ∃ c : NNReal, μ' = c • μ :=
    ⟨_, isMulInvariant_eq_smul_of_compactSpace μ' μ⟩
  have hc : (c : ENNReal) * μ univ = 1 * μ univ := by simpa using h
  rw [ENNReal.mul_left_inj (NeZero.ne _) (measure_ne_top _ _), ENNReal.coe_eq_one] at hc
  rw [hc, one_smul]

/-- Every finite Haar measure on a locally compact group is right-invariant. -/
@[to_additive /-- Every finite additive Haar measure on a locally compact additive group is
right-invariant. -/]
theorem isMulRightInvariant_of_isHaarMeasure_of_isFiniteMeasure (μ : Measure G)
    [μ.IsHaarMeasure] [IsFiniteMeasure μ] : μ.IsMulRightInvariant where
  map_mul_right_eq_self g := by
    have : (map (· * g) μ).IsHaarMeasure := isHaarMeasure_map_mul_right μ g
    refine isMulLeftInvariant_eq_of_measure_univ_eq _ _ ?_
    rw [map_apply (measurable_mul_const g) .univ, preimage_univ]

/-- Every finite Haar measure on a locally compact group is invariant under inversion. -/
@[to_additive /-- Every finite additive Haar measure on a locally compact additive group is
invariant under negation. -/]
theorem isInvInvariant_of_isHaarMeasure_of_isFiniteMeasure (μ : Measure G)
    [μ.IsHaarMeasure] [IsFiniteMeasure μ] : μ.IsInvInvariant := by
  have : μ.IsMulRightInvariant := isMulRightInvariant_of_isHaarMeasure_of_isFiniteMeasure μ
  exact ⟨isMulLeftInvariant_eq_of_measure_univ_eq _ _ <| by simp [inv_apply]⟩

omit [LocallyCompactSpace G] in
/-- On a compact group, every nonzero finite right-invariant measure is a Haar measure. -/
@[to_additive /-- On a compact additive group, every nonzero finite right-invariant measure is an
additive Haar measure. -/]
theorem isHaarMeasure_of_isMulRightInvariant_of_compactSpace [CompactSpace G] (μ : Measure G)
    [NeZero μ] [IsFiniteMeasure μ] [μ.IsMulRightInvariant] : μ.IsHaarMeasure := by
  -- The image of `μ` under inversion is left invariant, so it is a finite Haar measure. Such a
  -- measure is invariant under inversion, so it is `μ` itself.
  have : IsFiniteMeasure μ.inv := ⟨by simp⟩
  have h_haar : μ.inv.IsHaarMeasure := isHaarMeasure_of_isCompact_nonempty_interior μ.inv univ
    isCompact_univ (by simp) (by simp [NeZero.ne μ]) (by simp)
  have : μ.inv.IsInvInvariant := isInvInvariant_of_isHaarMeasure_of_isFiniteMeasure μ.inv
  have h_eq : μ = μ.inv := μ.inv_inv.symm.trans (inv_eq_self μ.inv)
  rwa [h_eq]

/-- A continuous surjective endomorphism of a locally compact group preserves every finite Haar
measure. -/
@[to_additive /-- A continuous surjective additive endomorphism of a locally compact additive
group preserves every finite additive Haar measure. -/]
theorem _root_.MonoidHom.map_haar_eq_self {μ : Measure G} [μ.IsHaarMeasure] [IsFiniteMeasure μ]
    (f : G →* G) (hf : Continuous f) (hsurj : Function.Surjective f) : μ.map f = μ := by
  have : (μ.map f).IsHaarMeasure := isHaarMeasure_map_of_isFiniteMeasure μ f hf hsurj
  refine isMulLeftInvariant_eq_of_measure_univ_eq _ _ ?_
  rw [map_apply hf.measurable .univ, preimage_univ]

end FiniteHaar

/-- A left-invariant measure on a second-countable locally compact group that is finite on compact
sets and agrees with a Haar measure on a single set of positive finite Haar measure coincides with
that Haar measure. -/
@[to_additive /-- A left-invariant measure on a second-countable locally compact additive group
that is finite on compact sets and agrees with an additive Haar measure on a single set of positive
finite additive Haar measure coincides with that additive Haar measure. -/]
theorem isMulLeftInvariant_eq_of_apply_eq {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (μ' μ : Measure G)
    [IsHaarMeasure μ] [IsFiniteMeasureOnCompacts μ'] [IsMulLeftInvariant μ']
    {s : Set G} (h₀ : μ s ≠ 0) (htop : μ s ≠ ⊤) (hs : μ' s = μ s) :
    μ' = μ := by
  rw [isMulLeftInvariant_eq_smul μ' μ] at hs ⊢
  have hc : (haarScalarFactor μ' μ : ENNReal) * μ s = 1 * μ s := by simpa using hs
  rw [ENNReal.mul_left_inj h₀ htop, ENNReal.coe_eq_one] at hc
  rw [hc, one_smul]

/-- Two regular left-invariant measures on a locally compact group (the second a Haar measure) that
agree on a set of positive finite measure are equal. -/
@[to_additive /-- Two regular left-invariant measures on a locally compact additive group (the
second an additive Haar measure) that agree on a set of positive finite measure are equal. -/]
theorem isMulLeftInvariant_eq_of_measure_eq_of_regular {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ' μ : Measure G) [μ'.IsMulLeftInvariant] [μ.IsHaarMeasure] [μ'.Regular] [μ.Regular]
    {s : Set G} (hs : μ' s = μ s) (h0 : μ s ≠ 0) (htop : μ s ≠ ∞) : μ' = μ := by
  have hc : μ' = haarScalarFactor μ' μ • μ := isMulLeftInvariant_eq_smul_of_regular μ' μ
  have h1 : (haarScalarFactor μ' μ : ℝ≥0∞) * μ s = 1 * μ s := by
    simpa [smul_apply, nnreal_smul_coe_apply, hs] using congrArg (· s) hc.symm
  rw [ENNReal.mul_left_inj h0 htop, ENNReal.coe_eq_one] at h1
  rw [hc, h1, one_smul]

/-- Two inner regular left-invariant measures on a locally compact group (the first finite on
compacts, the second a Haar measure) that agree on a set of positive finite measure are equal. -/
@[to_additive /-- Two inner regular left-invariant measures on a locally compact additive group
(the first finite on compacts, the second an additive Haar measure) that agree on a set of
positive finite measure are equal. -/]
theorem isMulLeftInvariant_eq_of_measure_eq_of_innerRegular {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G]
    [BorelSpace G] (μ' μ : Measure G) [μ'.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ']
    [μ.IsHaarMeasure] [μ'.InnerRegular] [μ.InnerRegular]
    {s : Set G} (hs : μ' s = μ s) (h0 : μ s ≠ 0) (htop : μ s ≠ ∞) : μ' = μ := by
  have hc : μ' = haarScalarFactor μ' μ • μ := isMulLeftInvariant_eq_smul_of_innerRegular μ' μ
  have h1 : (haarScalarFactor μ' μ : ℝ≥0∞) * μ s = 1 * μ s := by
    simpa [smul_apply, nnreal_smul_coe_apply, hs] using congrArg (· s) hc.symm
  rw [ENNReal.mul_left_inj h0 htop, ENNReal.coe_eq_one] at h1
  rw [hc, h1, one_smul]

/-- Two Haar measures on a second-countable locally compact group are positive finite multiples
of each other, so they compare sets the same way. -/
@[to_additive /-- Two additive Haar measures on a second-countable locally compact group are
positive finite multiples of each other, so they compare sets the same way. -/]
theorem haar_apply_le_haar_apply_iff {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (μ ν : Measure G) [IsHaarMeasure μ] [IsHaarMeasure ν]
    {s t : Set G} : μ s ≤ μ t ↔ ν s ≤ ν t := by
  rw [isMulLeftInvariant_eq_smul μ ν]
  simp [ENNReal.mul_le_mul_iff_right, (haarScalarFactor_pos_of_isHaarMeasure μ ν).ne']

/-- **Uniqueness of right Haar measure**: on a second countable locally compact group, a right
invariant measure `ν` that is finite on compact sets is a multiple of any right Haar measure `μ`,
that is of any right invariant measure finite on compact sets and positive on nonempty open sets. -/
@[to_additive /-- **Uniqueness of right Haar measure**: on a second countable locally compact
additive group, a right invariant measure `ν` that is finite on compact sets is a multiple of any
right Haar measure `μ`, that is of any right invariant measure finite on compact sets and positive
on nonempty open sets. -/]
theorem exists_eq_nnreal_smul_of_isMulRightInvariant {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] (ν μ : Measure G) [ν.IsMulRightInvariant] [IsFiniteMeasureOnCompacts ν]
    [μ.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure] :
    ∃ c : ℝ≥0, ν = c • μ := by
  have : μ.inv.IsHaarMeasure := {}
  -- The images under inversion are left invariant.
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0, ν.inv = c • μ.inv := ⟨_, isMulLeftInvariant_eq_smul ν.inv μ.inv⟩
  exact ⟨c, by rw [← Measure.inv_inv ν, hc, Measure.inv_def,
    Measure.map_smul _ measurable_inv.aemeasurable, ← Measure.inv_def, Measure.inv_inv]⟩

/-- **One right invariant Haar measure makes all of them right invariant**: on a second countable
locally compact group any two left Haar measures are proportional. -/
@[to_additive /-- **One right invariant additive Haar measure makes all of them right invariant**:
on a second countable locally compact additive group any two left Haar measures are
proportional. -/]
theorem isMulRightInvariant_of_isHaarMeasure_of_isMulRightInvariant {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (μ ν : Measure G)
    [μ.IsHaarMeasure] [ν.IsHaarMeasure] [ν.IsMulRightInvariant] : μ.IsMulRightInvariant := by
  rw [isMulLeftInvariant_eq_smul μ ν]
  infer_instance

/-- The scalar factor between two Haar measures is nonzero, as a real number. -/
@[to_additive /-- The scalar factor between two additive Haar measures is nonzero, as a real
number. -/]
theorem coe_haarScalarFactor_ne_zero {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] (μ' μ : Measure G)
    [IsHaarMeasure μ'] [IsHaarMeasure μ] : (haarScalarFactor μ' μ : ℝ) ≠ 0 :=
  NNReal.coe_ne_zero.2 (haarScalarFactor_pos_of_isHaarMeasure μ' μ).ne'

/-- On a locally compact group, the integrals of the positive part of a continuous function for two
Haar measures differ by the scalar factor of the measures. The measures need not be regular, because
the sets `{x | t < f x}` are open. -/
@[to_additive lintegral_ofReal_eq_addHaarScalarFactor_mul_of_continuous /-- On a locally compact
additive group, the integrals of the positive part of a continuous function for two additive Haar
measures differ by the scalar factor of the measures. The measures need not be regular, because the
sets `{x | t < f x}` are open. -/]
theorem lintegral_ofReal_eq_haarScalarFactor_mul_of_continuous {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G]
    [BorelSpace G] (μ ν : Measure G) [μ.IsHaarMeasure] [ν.IsHaarMeasure] {f : G → ℝ}
    (hf : Continuous f) :
    ∫⁻ x, ENNReal.ofReal (f x) ∂μ = μ.haarScalarFactor ν * ∫⁻ x, ENNReal.ofReal (f x) ∂ν := by
  have hf' : Continuous fun x ↦ max (f x) 0 := hf.max continuous_const
  have hf0 (x : G) : 0 ≤ max (f x) 0 := le_max_right _ _
  have hmax (x : G) : ENNReal.ofReal (f x) = ENNReal.ofReal (max (f x) 0) := by simp
  simp_rw [hmax]
  rw [lintegral_eq_lintegral_meas_lt μ (.of_forall hf0) hf'.aemeasurable,
    lintegral_eq_lintegral_meas_lt ν (.of_forall hf0) hf'.aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  exact lintegral_congr fun t ↦
    measure_isHaarMeasure_eq_smul_of_isOpen μ ν (isOpen_lt continuous_const hf')

end MeasureTheory.Measure

/-- **Integrals over a compact subgroup.** Let `K` be a measurable compact subgroup of `G`, let `κ`
be a finite left-invariant measure on `K`, and let `μ` be a left-invariant measure on `G` that is
finite on compact sets. Then `κ` and the restriction of `μ` to `K` are proportional:
`μ(K) ∫_K f dκ = κ(K) ∫_K f dμ`. -/
@[to_additive measure_mul_lintegral_addSubgroup_eq
/-- **Integrals over a compact additive subgroup.** Let `K` be a measurable compact additive
subgroup of `G`, let `κ` be a finite left-invariant measure on `K`, and let `μ` be a left-invariant
measure on `G` that is finite on compact sets. Then `κ` and the restriction of `μ` to `K` are
proportional: `μ(K) ∫_K f dκ = κ(K) ∫_K f dμ`. -/]
theorem MeasureTheory.measure_mul_lintegral_subgroup_eq {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
    [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ] {K : Subgroup G} [CompactSpace K]
    {κ : Measure K} [κ.IsMulLeftInvariant] [IsFiniteMeasure κ] (hK : MeasurableSet (K : Set G))
    (f : G → ℝ≥0∞) : μ K * ∫⁻ k : K, f k ∂κ = κ .univ * ∫⁻ x in K, f x ∂μ := by
  have hμ : ∀ g : G → ℝ≥0∞, ∫⁻ x in K, g x ∂μ = ∫⁻ k : K, g k ∂μ.comap ((↑) : K → G) :=
    fun g ↦ (lintegral_subtype_comap hK g).symm
  have hμK : μ K = μ.comap ((↑) : K → G) .univ := by simpa using hμ 1
  have : IsFiniteMeasure (μ.comap ((↑) : K → G)) :=
    ⟨hμK ▸ (isCompact_iff_compactSpace.2 ‹_›).measure_lt_top⟩
  have : (μ.comap K.subtype).IsMulLeftInvariant := .comap μ (.subtypeVal hK)
  rw [K.coe_subtype] at this
  -- Both measures on `K` are multiples of a Haar measure on `K`.
  rw [hμ, hμK, isMulInvariant_eq_smul_of_compactSpace κ haar,
    isMulInvariant_eq_smul_of_compactSpace (μ.comap ((↑) : K → G)) haar]
  simp only [lintegral_smul_measure, smul_apply, ENNReal.smul_def, smul_eq_mul]
  ring

end
