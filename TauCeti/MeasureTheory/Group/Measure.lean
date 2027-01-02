/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.WithDensity
public import TauCeti.GroupTheory.Index.Ratio
-- Proof-only: right translation of an inner regular Haar measure scales by the modular character.
import Mathlib.MeasureTheory.Group.ModularCharacter
-- Proof-only: change of variables in set integrals along a measurable embedding.
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import TauCeti.MeasureTheory.Group.Arithmetic
-- Proof-only: pushing a measure forward along a measurable embedding.
import TauCeti.MeasureTheory.Measure.AEMeasurable
-- Proof-only: invariance of a pullback, including an undefined one.
import TauCeti.MeasureTheory.Measure.Comap
import TauCeti.MeasureTheory.Measure.Decomposition.Atomic
-- Proof-only: product-measure factor cancellation.
import TauCeti.MeasureTheory.Measure.Prod
-- Proof-only: an open subgroup has finite index in a compact subgroup.
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex

/-!
# Measures and the group operations

This file records measure formulas for finite families of disjoint additive translates.  In
lattice-point counting, the formula turns disjoint translates of a fundamental-domain cell into
measure bounds that can be compared with the number of cells. Dually, a set that each point sees
in only boundedly many of infinitely many translates inside a subgroup of finite measure is null
in that subgroup; over a local field this shows without Fubini's theorem that a set meeting every
line of a fixed direction in boundedly many points is null. It also records that inverting or
negating a probability measure gives a probability measure, so that the law of `X⁻¹` or `-X` can
be used wherever a probability law is expected, that pulling a left- or right-invariant measure
back along a group homomorphism, in particular to a subgroup, keeps it left- or right-invariant
without any measurability hypotheses (for subgroups as typeclass instances), that pushing a
right-invariant measure forward along a surjective measurable homomorphism keeps it
right-invariant, that the product
`volume` of left- or right-invariant measure spaces (such as Lebesgue measure on `ℝ × ℝ`) is
left- or right-invariant, and that restricting
an inversion-invariant measure to a symmetric set, or weighting it by an even density, keeps it
inversion-invariant. Likewise, restricting a left-invariant measure to a set that is invariant
up to null sets under every left translation keeps it left-invariant, and for a measure that is
also inversion-invariant the map `x ↦ g / x` (the point reflection `x ↦ g - x` in additive
notation) preserves its restriction to a set that the map sends onto itself. A left-invariant
probability measure gives mass `n⁻¹` to a measurable subgroup of finite index `n`, since its
`n` cosets have equal mass and partition the group, and a surjective homomorphism onto a finite
group with measurable kernel splits a left-invariant measure evenly among its fibres, the
translates of the kernel. Finally, for an
inner regular measure whose right translations are quasi-measure-preserving—in particular any
inner regular Haar measure on a locally compact group—if an open set `U` lies up to a null set
inside a null-measurable set `V` satisfying `V * s ⊆ V`, then `U * s` (such as the subgroup
saturation `(QuotientGroup.mk : G → G ⧸ N) ⁻¹' (QuotientGroup.mk '' U) = U * N`) also lies in `V`
up to a null set. In a first-countable topological group with measurable open sets and measurable
multiplication, a compact set of positive measure for a left-invariant measure finite on compact
sets forces the group to be locally compact
(`IsCompact.locallyCompactSpace_of_measure_ne_zero_of_group`), and in a weakly locally compact group
a left-invariant measure of finite mass that is positive on open sets forces the group to be
compact.

## Main results

* `Measure.measure_singleton_eq_of_isMulLeftInvariant`,
  `Measure.measure_singleton_eq_of_isAddLeftInvariant`: a left-invariant measure gives the same
  mass to all points; `Measure.measureReal_singleton_eq_of_isMulLeftInvariant` and
  `Measure.measureReal_singleton_eq_of_isAddLeftInvariant` are the real-valued forms.
* `Measure.measure_biUnion_sub_mem`: a finite disjoint union of translates has measure
  equal to the number of translates times the measure of the original set.
* `Measure.measure_inter_addSubgroup_eq_zero_of_encard_le`: if `x + w j ∈ Z` holds for at most
  `D` indices `j`, for every `x`, where the translations `w j` range over infinitely many indices
  in a subgroup `H` of finite measure, then `Z ∩ H` is null.
* `Measure.measure_sub_pair_add_measure_inter_vadd`: for a translation-invariant measure and a
  measurable set `K`, `μ(K − {x, y}) + μ(K ∩ (K + (x − y))) = 2 μ(K)`.
* `Measure.isProbabilityMeasure_inv`, `Measure.isProbabilityMeasure_neg`: the inverse and the
  negation of a probability measure are probability measures.
* `Measure.map_inv_comp`, `Measure.map_neg_comp`: composing a pushforward from the inverted or
  negated measure with inversion or negation recovers the original pushforward.
* `Measure.ae_inv_mem_preimage`, `Measure.ae_neg_mem_preimage`: a full-mass set reflects to a
  full-mass set for the inverted or negated measure.
* `Measure.aemeasurable_inv`, `Measure.aemeasurable_neg`: on a `MeasurableSingletonClass`, an
  inversion- or negation-invariant measure makes inversion or negation almost everywhere measurable
  without requiring `MeasurableInv` or `MeasurableNeg`.
* `Measure.isInvInvariant_restrict`, `Measure.isNegInvariant_restrict`,
  `Measure.isInvInvariant_withDensity`, `Measure.isNegInvariant_withDensity`: restriction to a
  symmetric set and an even density preserve inversion or negation invariance.
* `Measure.isMulLeftInvariant_restrict`, `Measure.isAddLeftInvariant_restrict`: restriction to a
  set invariant up to null sets under left translations preserves left invariance.
* `Measure.measurePreserving_div_left_restrict`, `Measure.measurePreserving_sub_left_restrict`:
  for a left- and inversion-invariant measure, `x ↦ g / x` (or the point reflection `x ↦ g - x`)
  carries the restriction of the measure to a set `t` to its restriction to the image `s` of `t`;
  for `s = t` it preserves the restriction.
* `Measure.isMulLeftInvariant_comap_of_map_mul_left_eq_self`,
  `Measure.isAddLeftInvariant_comap_of_map_add_left_eq_self`,
  `Measure.isMulRightInvariant_comap_of_map_mul_right_eq_self`,
  `Measure.isAddRightInvariant_comap_of_map_add_right_eq_self`: the pullback along a homomorphism
  from a group to a monoid of a measure that is invariant under multiplication from the left or
  right by the elements of the image is left- or right-invariant, without measurability hypotheses
  on the homomorphism.
* `Measure.isMulLeftInvariant_comap`, `Measure.isAddLeftInvariant_comap`,
  `Measure.isMulRightInvariant_comap`, `Measure.isAddRightInvariant_comap`: the pullback of a
  left- or right-invariant measure along a group homomorphism is left- or right-invariant, without
  measurability hypotheses on the homomorphism.
* `Measure.isMulLeftInvariant_comap_subtype`, `Measure.isAddLeftInvariant_comap_subtype`,
  `Measure.isMulRightInvariant_comap_subtype`, `Measure.isAddRightInvariant_comap_subtype`: the
  instances for the pullback of an invariant measure to a subgroup, without measurability
  hypotheses on the subgroup.
* `Measure.isMulRightInvariant_of_isInvInvariant`, `Measure.isAddRightInvariant_of_isNegInvariant`:
  a left- and inversion-invariant measure is right-invariant.
* `Measure.smulInvariantMeasure_of_isScalarTower`, `Measure.vaddInvariantMeasure_of_vaddAssocClass`:
  a left-invariant measure on `G` is invariant under every action on `G` by left translations, that
  is with `[IsScalarTower H G G]`.
* `Measure.isMulRightInvariant_map`, `Measure.isAddRightInvariant_map`,
  `Measure.isMulRightInvariant_map_of_aemeasurable`,
  `Measure.isAddRightInvariant_map_of_aemeasurable`,
  `Measure.isMulRightInvariant_map_of_measurableSingletonClass`,
  `Measure.isAddRightInvariant_map_of_measurableSingletonClass`: the push-forward of a
  right-invariant measure along a surjective measurable homomorphism is right-invariant.
* `Measure.isInvInvariant_map`, `Measure.isNegInvariant_map`: the push-forward of an
  inversion-invariant measure along an almost everywhere measurable homomorphism is
  inversion-invariant (adapted from the inversion-invariance instance for `volume.map embedH` in
  `grh/src/Lib/DiscreteSeries/Bruhat/FloorFibre.lean` of `grh-lean`,
  https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026 Anthropic,
  PBC).
* `Subgroup.measure_eq_inv_index`, `AddSubgroup.measure_eq_inv_index`: a left-invariant
  probability measure gives mass `n⁻¹` to a measurable subgroup of finite index `n`.
* `Subgroup.relIndex_mul_measure_of_le`, `AddSubgroup.relIndex_mul_measure_of_le`:
  `[K : H] · μ(H) = μ(K)` for measurable `H ≤ K` of finite relative index and left-invariant `μ`.
* `Subgroup.relIndex_mul_measure_inf_of_measurableSet`,
  `AddSubgroup.relIndex_mul_measure_inf_of_measurableSet`: `[K : H ∩ K] · μ(H ∩ K) = μ(K)` for
  measurable `H` and `K` with `H ∩ K` of finite index in `K` and left-invariant `μ`.
* `Subgroup.relIndex_mul_measure_eq`, `AddSubgroup.relIndex_mul_measure_eq`:
  `[V : U ∩ V] · μ(U) = [U : U ∩ V] · μ(V)` for measurable commensurable `U` and `V` and
  left-invariant `μ`.
* `Subgroup.eq_indexRatio_of_measure_eq`, `AddSubgroup.eq_indexRatio_of_measure_eq`: if
  `μ(W) = c · μ(U)` for measurable commensurable `U` and `W`, then `c` is the index ratio
  `[W : W ∩ U] / [U : W ∩ U]`.
* `Subgroup.relIndex_mul_measure_inf`, `AddSubgroup.relIndex_mul_measure_inf`,
  `Subgroup.measure_inf_eq_inv_relIndex`, `AddSubgroup.measure_inf_eq_inv_relIndex`: for `K`
  compact and `H` open in a topological group, `[K : H ∩ K] · μ(H ∩ K) = μ(K)` for a left-invariant
  `μ`, so `μ(H ∩ K) = [K : H ∩ K]⁻¹` when `μ(K) = 1`.
* `Subgroup.isOpen_of_haar_pos_ne_top`, `AddSubgroup.isOpen_of_addHaar_pos_ne_top`: a measurable
  subgroup of positive finite Haar measure in a locally compact group is open (Steinhaus).
* `Subgroup.measure_eq_zero_of_ne_top`, `AddSubgroup.measure_eq_zero_of_ne_top`: in a preconnected
  locally compact group, a proper measurable subgroup of finite Haar measure is null.
* `Measure.isMulLeftInvariant_volume_prod`, `Measure.isAddLeftInvariant_volume_prod`,
  `Measure.isMulRightInvariant_volume_prod`, `Measure.isAddRightInvariant_volume_prod`: the
  instances for the `volume` of a product of invariant measure spaces.
* `Measure.isMulRightInvariant_prod_iff`, `Measure.isAddRightInvariant_prod_iff`,
  `Measure.isMulLeftInvariant_prod_iff`, `Measure.isAddLeftInvariant_prod_iff`: a product measure
  `μ.prod η` on `[MulOneClass]` (respectively `[AddZeroClass]`) is left- or right-invariant if and
  only if both factors are, when `η` is `s`-finite, translations are a.e. measurable, and both
  factors admit a set of finite positive measure (adapted from `New.isMulRightInvariant_of_prod` in
  `grh/src/Lib/Weil/Periods/RealAndFinitePoints.lean` of `grh-lean`,
  https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026 Anthropic,
  PBC).
* `IsOpen.measure_mul_sdiff_eq_zero_of_quasiMeasurePreserving`,
  `IsOpen.measure_add_sdiff_eq_zero_of_quasiMeasurePreserving`,
  `IsOpen.measure_mul_sdiff_eq_zero`, `IsOpen.measure_add_sdiff_eq_zero`: if an open set `U` has
  `μ (U \ V) = 0` for a `μ`-null-measurable set `V` invariant under right multiplication (or
  addition) by `s`, then `μ ((U * s) \ V) = 0` (or `μ ((U + s) \ V) = 0`) for any inner regular
  measure with quasi-measure-preserving right translations, and in particular for any inner
  regular Haar measure on a locally compact group.
* `measurable_measure_preimage_mul_right_symmDiff`,
  `measurable_measure_preimage_add_right_symmDiff`: for an s-finite measure, the measure of the
  symmetric difference of a measurable set and its translate depends measurably on the translation.
* `two_mul_measureReal_sdiff_preimage_mul_right`, `two_mul_measureReal_sdiff_preimage_add_right`:
  for a right-invariant measure and a measurable set `s` of finite measure, the measure of the part
  of `s` outside its translate is half the measure of the symmetric difference of the two.
* `measure_preimage_monoidHom`, `measure_preimage_addMonoidHom`: for a surjective homomorphism
  `φ : G → F` onto a finite group with measurable kernel and a left-invariant measure `μ` on `G`,
  the preimage of `T ⊆ F` has measure `#T / #F · μ G`.
* `IsCompact.locallyCompactSpace_of_measure_ne_zero_of_group`,
  `IsCompact.locallyCompactSpace_of_measure_ne_zero_of_addGroup`: in a first-countable
  topological group with measurable open sets and measurable multiplication (or addition), a
  compact set of positive measure for a left-invariant measure finite on compact sets forces the
  group to be locally compact.
* `Measure.compactSpace_of_isMulLeftInvariant_of_isFiniteMeasure`,
  `Measure.compactSpace_of_isAddLeftInvariant_of_isFiniteMeasure`: a weakly locally compact
  group with a left-invariant measure of finite mass, positive on open sets, is compact.
* `Measure.measure_compl_eq_top_of_isCompact_closure_of_isMulLeftInvariant`,
  `Measure.measure_compl_eq_top_of_isCompact_closure_of_isAddLeftInvariant`: in a noncompact
  weakly locally compact group, the complement of a relatively compact set, such as a bounded set
  in a proper metric group, has infinite mass for a left-invariant measure that is positive on
  open sets.
* `Measure.measure_mul_mem_le_preimage_mul_inv` gives a uniform bound for a right invariant
  measure on a subgroup `U`. For every `g`, the set of elements `u` of `U` with `u * g ∈ K`
  has measure at most that of the elements of `U` in `K * K⁻¹`.
* `Measure.measurePreserving_inv_mul_right`, `Measure.measurePreserving_neg_add_right`: for a
  left- and inversion-invariant measure, `a ↦ a⁻¹ * x` (additively `a ↦ -a + x`) preserves `μ`.
* `Measure.measurePreserving_pointReflection`: a left- and negation-invariant measure on an additive
  group, commutative or not, is invariant under every point reflection `x ↦ c - x + c`.
* `Measure.card_mul_measure_le_measure_mul_of_pairwiseDisjoint`,
  `Measure.card_mul_measure_le_measure_add_of_pairwiseDisjoint`: for a left-invariant measure,
  pairwise disjoint translates `f • B` of a null-measurable set `B` by the elements `f` of a finite
  `F ⊆ A` give `#F * μ B ≤ μ (A * B)`.
* `Measure.measure_le_measure_mul_of_nonempty`, `Measure.measure_le_measure_add_of_nonempty`:
  for a left-invariant measure and a nonempty set `S`, `μ A ≤ μ (S * A)` (additively
  `μ A ≤ μ (S + A)`).
* `Measure.one_le_of_measure_mul_le`, `Measure.one_le_of_measure_add_le`: for a left-invariant
  measure, `μ (S * A) ≤ K * μ A` with `0 < μ A < ∞` and `S.Nonempty` forces `1 ≤ K`.
-/

public section

open MeasureTheory Set
open scoped ENNReal Finset NNReal Pointwise symmDiff

namespace TauCeti

variable {E : Type*} [AddGroup E] [MeasurableSpace E] [MeasurableAdd E]

/-- The union of finitely many pairwise disjoint translates of a measurable set has measure equal
to the number of translates times the measure of the set. -/
theorem _root_.MeasureTheory.Measure.measure_biUnion_sub_mem
    (mu : Measure E) [mu.IsAddRightInvariant]
    {G F : Set E} (hFm : MeasurableSet F)
    (hdisj : ∀ w₁ ∈ G, ∀ w₂ ∈ G, w₁ ≠ w₂ →
      Disjoint {y : E | y - w₁ ∈ F} {y : E | y - w₂ ∈ F})
    {T : Finset E} (hT : ↑T ⊆ G) :
    mu (⋃ w ∈ T, {y : E | y - w ∈ F}) = T.card * mu F := by
  rw [measure_biUnion_finset (fun w₁ h₁ w₂ h₂ h ↦ hdisj w₁ (hT h₁) w₂ (hT h₂) h)
    fun w _ ↦ by
      have h : {y : E | y - w ∈ F} = (fun y : E ↦ y + -w) ⁻¹' F := by
        ext y
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, sub_eq_add_neg]
      rw [h]
      exact measurableSet_preimage (measurable_id.add_const (-w)) hFm]
  have htranslate (w : E) : mu {y : E | y - w ∈ F} = mu F := by
    have h : {y : E | y - w ∈ F} = (fun y : E ↦ y + -w) ⁻¹' F := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, sub_eq_add_neg]
    rw [h, measure_preimage_add_right]
  simp_rw [htranslate]
  simp

/-- A set that every point sees in boundedly many translates is null inside a subgroup of finite
measure. Precisely, let `w : ι → E` be a family, indexed by an infinite type, of elements of a
measurable subgroup `H` of finite measure, and suppose that for every `x` at most `D` indices `j`
have `x + w j ∈ Z`. Then `Z ∩ H` is null for every right-invariant measure. -/
theorem _root_.MeasureTheory.Measure.measure_inter_addSubgroup_eq_zero_of_encard_le
    {ι : Type*} [Infinite ι] (μ : Measure E) [μ.IsAddRightInvariant] {Z : Set E}
    (hZ : MeasurableSet Z) {H : AddSubgroup E} (hH : MeasurableSet (H : Set E))
    (hμH : μ H ≠ ∞) {w : ι → E} (hw : ∀ j, w j ∈ H) {D : ℕ}
    (hD : ∀ x, {j | x + w j ∈ Z}.encard ≤ D) :
    μ (Z ∩ H) = 0 := by
  classical
  have hZH : MeasurableSet (Z ∩ H) := hZ.inter hH
  -- The translates `(· + w j) ⁻¹' (Z ∩ H)` all have the measure of `Z ∩ H` and lie in `H`, and no
  -- point lies in more than `D` of them. Integrating the number of them containing `x`, for `j` in
  -- a finite set `s`, bounds `#s` copies of `μ (Z ∩ H)` by `D` copies of `μ H`.
  have key (s : Finset ι) : (s.card : ℝ≥0∞) * μ (Z ∩ H) ≤ D * μ H := by
    calc (s.card : ℝ≥0∞) * μ (Z ∩ H)
        = ∑ j ∈ s, μ ((· + w j) ⁻¹' (Z ∩ H)) := by
          rw [Finset.sum_congr rfl fun j _ ↦ measure_preimage_add_right μ (w j) (Z ∩ H)]
          simp
      _ = ∫⁻ x, ∑ j ∈ s, ((· + w j) ⁻¹' (Z ∩ H)).indicator 1 x ∂μ := by
          rw [lintegral_finsetSum _ fun j _ ↦
            (measurable_one.indicator (measurable_add_const (w j) hZH))]
          simp_rw [lintegral_indicator_one (measurable_add_const _ hZH)]
      _ ≤ ∫⁻ x, (H : Set E).indicator (fun _ ↦ (D : ℝ≥0∞)) x ∂μ := by
          refine lintegral_mono fun x ↦ ?_
          by_cases hx : x ∈ H
          · rw [indicator_of_mem hx]
            calc ∑ j ∈ s, ((· + w j) ⁻¹' (Z ∩ H)).indicator 1 x
                = ((s.filter fun j ↦ x + w j ∈ Z ∩ H).card : ℝ≥0∞) := by
                  simp [indicator_apply, Finset.sum_boole]
              _ ≤ D := by
                  have := (encard_le_encard (s := ↑(s.filter fun j ↦ x + w j ∈ Z ∩ H))
                    (t := {j | x + w j ∈ Z}) fun j hj ↦ by
                      simp only [Finset.coe_filter, mem_ofPred_eq] at hj
                      exact hj.2.1).trans (hD x)
                  rw [encard_coe_eq_coe_finsetCard] at this
                  exact_mod_cast this
          · rw [indicator_of_notMem hx]
            refine (Finset.sum_eq_zero fun j _ ↦ indicator_of_notMem ?_ _).le
            exact fun h ↦ hx ((H.add_mem_cancel_right (hw j)).mp h.2)
      _ = D * μ H := lintegral_indicator_const hH _
  by_contra h0
  have htop : (D : ℝ≥0∞) * μ H / μ (Z ∩ H) ≠ ∞ :=
    ENNReal.div_ne_top (ENNReal.mul_ne_top (by simp) hμH) h0
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt htop
  obtain ⟨s, rfl⟩ := Infinite.exists_subset_card_eq ι N
  exact ((ENNReal.le_div_iff_mul_le (Or.inl h0)
    (Or.inl (ne_top_of_le_ne_top hμH (measure_mono inter_subset_right)))).mpr (key s)).not_gt hN

end TauCeti

namespace MeasureTheory.Measure

/-- Right multiplication by a product pushes a measure forward in two steps. -/
theorem map_mul_right_mul {G : Type*} [Semigroup G] [MeasurableSpace G] [MeasurableMul G]
    (μ : Measure G) (a b : G) : μ.map (· * (a * b)) = (μ.map (· * a)).map (· * b) := by
  rw [Measure.map_map (measurable_mul_const _) (measurable_mul_const _)]
  simp only [Function.comp_def, mul_assoc]

/-- A left-invariant measure gives the same mass to all points. For a Haar measure on a topological
group this is Mathlib's `haar_singleton`. -/
@[to_additive /-- A left-invariant measure gives the same mass to all points. For a Haar measure on
a topological additive group this is Mathlib's `addHaar_singleton`. -/]
theorem measure_singleton_eq_of_isMulLeftInvariant {G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul G] (μ : Measure G) [μ.IsMulLeftInvariant] (x : G) : μ {x} = μ {1} := by
  rw [← measure_preimage_mul μ x {x}, Set.preimage_mul_left_singleton, inv_mul_cancel]

/-- A left-invariant measure gives the same real mass to all points. -/
@[to_additive /-- A left-invariant measure gives the same real mass to all points. -/]
theorem measureReal_singleton_eq_of_isMulLeftInvariant {G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul G] (μ : Measure G) [μ.IsMulLeftInvariant] (x : G) :
    μ.real {x} = μ.real {1} := by
  rw [measureReal_def, measure_singleton_eq_of_isMulLeftInvariant, measureReal_def]

/-- An s-finite left-invariant measure on an uncountable type with right cancellation
and measurable singletons gives every point mass zero. -/
@[to_additive /-- An s-finite left-invariant measure on an uncountable type with right
cancellation for addition and measurable singletons gives every point mass zero. -/]
theorem nullSingletonClass_of_isMulLeftInvariant {G : Type*} [Mul G] [IsRightCancelMul G]
    [Uncountable G] [MeasurableSpace G] [MeasurableSingletonClass G]
    (μ : Measure G) [SFinite μ] [μ.IsMulLeftInvariant] : NullSingletonClass μ :=
  nullSingletonClass_of_injective_eval μ (fun i ↦ (i * ·)) (map_mul_left_eq_self μ)
    fun _ _ _ h ↦ mul_right_cancel h

/-- An s-finite right-invariant measure on an uncountable type with left cancellation
and measurable singletons gives every point mass zero. -/
@[to_additive /-- An s-finite right-invariant measure on an uncountable type with left
cancellation for addition and measurable singletons gives every point mass zero. -/]
theorem nullSingletonClass_of_isMulRightInvariant {G : Type*} [Mul G] [IsLeftCancelMul G]
    [Uncountable G] [MeasurableSpace G] [MeasurableSingletonClass G]
    (μ : Measure G) [SFinite μ] [μ.IsMulRightInvariant] : NullSingletonClass μ :=
  nullSingletonClass_of_injective_eval μ (fun i ↦ (· * i)) (map_mul_right_eq_self μ)
    fun _ _ _ h ↦ mul_left_cancel h

/-- For a measure `μ` invariant under translation and a measurable set `K`, the measure of
`K − {x, y} = (K − x) ∪ (K − y)` and that of the overlap `K ∩ (K + (x − y))` add up to
`2 μ(K)`: inclusion–exclusion for the two translates of `K`. -/
theorem measure_sub_pair_add_measure_inter_vadd {E : Type*}
    [MeasurableSpace E] [AddCommGroup E] [MeasurableAdd E] (μ : Measure E)
    [μ.IsAddLeftInvariant] {K : Set E} (hK : MeasurableSet K) (x y : E) :
    μ (K - {x, y}) + μ (K ∩ ((x - y) +ᵥ K)) = 2 * μ K := by
  have hpair : K - {x, y} = (-x +ᵥ K) ∪ (-y +ᵥ K) := by
    ext z
    simp only [Set.mem_sub, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union,
      Set.mem_vadd_set, vadd_eq_add]
    constructor
    · rintro ⟨k, hk, b, rfl | rfl, rfl⟩
      exacts [Or.inl ⟨k, hk, by abel⟩, Or.inr ⟨k, hk, by abel⟩]
    · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩)
      exacts [⟨k, hk, x, Or.inl rfl, by abel⟩, ⟨k, hk, y, Or.inr rfl, by abel⟩]
  have hinter : (-x +ᵥ K) ∩ (-y +ᵥ K) = -x +ᵥ (K ∩ ((x - y) +ᵥ K)) := by
    rw [Set.vadd_set_inter, vadd_vadd, show -x + (x - y) = -y by abel]
  rw [hpair, ← measure_vadd μ (-x) (K ∩ _), ← hinter,
    measure_union_add_inter _ (hK.const_vadd _), measure_vadd, measure_vadd, two_mul]

/-- Let `f` be a homomorphism from a group `G` to a monoid `M`. If a measure on `M` is invariant
under multiplication from the left by the elements `f g`, which are units of `M`, then its pullback
to `G` is left-invariant. No measurability of `f` is needed: if the pullback is undefined, it is the
zero measure. -/
@[to_additive /-- Let `f` be a homomorphism from an additive group `G` to an additive monoid `M`. If
a measure on `M` is invariant under addition from the left of the elements `f g`, which are additive
units of `M`, then its pullback to `G` is left-invariant. No measurability of `f` is needed: if the
pullback is undefined, it is the zero measure. -/]
theorem isMulLeftInvariant_comap_of_map_mul_left_eq_self {G M F : Type*} [Group G]
    [MeasurableSpace G] [MeasurableMul G] [Monoid M] [MeasurableSpace M] [MeasurableMul M]
    [FunLike F G M] [MonoidHomClass F G M] {μ : Measure M} {f : F}
    (h : ∀ g, μ.map (f g * ·) = μ) : (μ.comap f).IsMulLeftInvariant := by
  refine ⟨fun g ↦ map_comap_eq_comap_of_image_preimage (measurable_const_mul g)
    (measurable_const_mul (f g)).aemeasurable (h g) fun s _ ↦ ?_⟩
  refine Subset.antisymm (image_subset_iff.2 fun y hy ↦ ⟨g * y, hy, map_mul f g y⟩) ?_
  rintro x ⟨y, hy, hyx⟩
  exact ⟨g⁻¹ * y, by simpa using hy, by simp [hyx, ← mul_assoc, ← map_mul f]⟩

/-- **The pullback of a left-invariant measure along a group homomorphism is left-invariant**,
without any measurability assumption on the homomorphism: if the pullback is undefined, it is the
zero measure. -/
@[to_additive /-- **The pullback of a left-invariant measure along an additive group homomorphism
is left-invariant**, without any measurability assumption on the homomorphism: if the pullback is
undefined, it is the zero measure. -/]
theorem isMulLeftInvariant_comap {G H F : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
    [Group H] [MeasurableSpace H] [MeasurableMul H] [FunLike F G H] [MonoidHomClass F G H]
    (μ : Measure H) [μ.IsMulLeftInvariant] (f : F) : (μ.comap f).IsMulLeftInvariant :=
  isMulLeftInvariant_comap_of_map_mul_left_eq_self fun g ↦ map_mul_left_eq_self μ (f g)

/-- Let `f` be a homomorphism from a group `G` to a monoid `M`. If a measure on `M` is invariant
under multiplication from the right by the elements `f g`, which are units of `M`, then its pullback
to `G` is right-invariant. No measurability of `f` is needed: if the pullback is undefined, it is
the zero measure. -/
@[to_additive /-- Let `f` be a homomorphism from an additive group `G` to an additive monoid `M`. If
a measure on `M` is invariant under addition from the right of the elements `f g`, which are
additive units of `M`, then its pullback to `G` is right-invariant. No measurability of `f` is
needed: if the pullback is undefined, it is the zero measure. -/]
theorem isMulRightInvariant_comap_of_map_mul_right_eq_self {G M F : Type*} [Group G]
    [MeasurableSpace G] [MeasurableMul G] [Monoid M] [MeasurableSpace M] [MeasurableMul M]
    [FunLike F G M] [MonoidHomClass F G M] {μ : Measure M} {f : F}
    (h : ∀ g, μ.map (· * f g) = μ) : (μ.comap f).IsMulRightInvariant := by
  refine ⟨fun g ↦ map_comap_eq_comap_of_image_preimage (measurable_mul_const g)
    (measurable_mul_const (f g)).aemeasurable (h g) fun s _ ↦ ?_⟩
  refine Subset.antisymm (image_subset_iff.2 fun y hy ↦ ⟨y * g, hy, map_mul f y g⟩) ?_
  rintro x ⟨y, hy, hyx⟩
  exact ⟨y * g⁻¹, by simpa using hy, by simp [hyx, mul_assoc, ← map_mul f]⟩

/-- **The pullback of a right-invariant measure along a group homomorphism is right-invariant**,
without any measurability assumption on the homomorphism: if the pullback is undefined, it is the
zero measure. -/
@[to_additive /-- **The pullback of a right-invariant measure along an additive group homomorphism
is right-invariant**, without any measurability assumption on the homomorphism: if the pullback is
undefined, it is the zero measure. -/]
theorem isMulRightInvariant_comap {G H F : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
    [Group H] [MeasurableSpace H] [MeasurableMul H] [FunLike F G H] [MonoidHomClass F G H]
    (μ : Measure H) [μ.IsMulRightInvariant] (f : F) : (μ.comap f).IsMulRightInvariant :=
  isMulRightInvariant_comap_of_map_mul_right_eq_self fun g ↦ map_mul_right_eq_self μ (f g)

/-- **The pullback of a left-invariant measure to a subgroup is left-invariant**, without any
measurability assumption on the subgroup. -/
@[to_additive /-- **The pullback of a left-invariant measure to an additive subgroup is
left-invariant**, without any measurability assumption on the subgroup. -/]
instance isMulLeftInvariant_comap_subtype {G S : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul G] [SetLike S G] [SubgroupClass S G] (H : S) (μ : Measure G)
    [μ.IsMulLeftInvariant] : (μ.comap ((↑) : H → G)).IsMulLeftInvariant :=
  isMulLeftInvariant_comap μ (SubgroupClass.subtype H)

/-- **The pullback of a right-invariant measure to a subgroup is right-invariant**, without any
measurability assumption on the subgroup. -/
@[to_additive /-- **The pullback of a right-invariant measure to an additive subgroup is
right-invariant**, without any measurability assumption on the subgroup. -/]
instance isMulRightInvariant_comap_subtype {G S : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul G] [SetLike S G] [SubgroupClass S G] (H : S) (μ : Measure G)
    [μ.IsMulRightInvariant] : (μ.comap ((↑) : H → G)).IsMulRightInvariant :=
  isMulRightInvariant_comap μ (SubgroupClass.subtype H)

/-- **The push-forward of a right-invariant measure along a surjective measurable multiplicative
map is right-invariant**, assuming only that right translations on the source are almost everywhere
measurable. -/
@[to_additive /-- **The push-forward of a right-invariant measure along a surjective measurable
additive map is right-invariant**, assuming only that right translations on the source are almost
everywhere measurable. -/]
theorem isMulRightInvariant_map_of_aemeasurable {G H : Type*} [Mul G] [MeasurableSpace G]
    [Mul H] [MeasurableSpace H] [MeasurableMul H] {μ : Measure G} [μ.IsMulRightInvariant]
    (h_ae : ∀ g : G, AEMeasurable (· * g) μ)
    (f : G →ₙ* H) (hf : Measurable f) (h_surj : Function.Surjective f) :
    (μ.map f).IsMulRightInvariant := by
  refine ⟨fun h ↦ ?_⟩
  obtain ⟨g, rfl⟩ := h_surj h
  have hfg : (· * f g) ∘ f = f ∘ (· * g) := funext fun x ↦ (map_mul f x g).symm
  rw [map_map (measurable_mul_const _) hf, hfg,
    ← AEMeasurable.map_map_of_aemeasurable hf.aemeasurable (h_ae g), map_mul_right_eq_self]

/-- **The push-forward of a right-invariant measure along a surjective measurable multiplicative
map is right-invariant**: the right-handed form of Mathlib's `Measure.isMulLeftInvariant_map`. -/
@[to_additive /-- **The push-forward of a right-invariant measure along a surjective measurable
additive map is right-invariant**: the right-handed form of Mathlib's
`Measure.isAddLeftInvariant_map`. -/]
theorem isMulRightInvariant_map {G H : Type*} [Mul G] [MeasurableSpace G] [MeasurableMul G]
    [Mul H] [MeasurableSpace H] [MeasurableMul H] {μ : Measure G} [μ.IsMulRightInvariant]
    (f : G →ₙ* H) (hf : Measurable f) (h_surj : Function.Surjective f) :
    (μ.map f).IsMulRightInvariant :=
  isMulRightInvariant_map_of_aemeasurable (fun g ↦ (measurable_mul_const g).aemeasurable) f hf
    h_surj

/-- **The push-forward of a right-invariant measure along a surjective measurable multiplicative
map is right-invariant**, replacing `[MeasurableMul G]` by `[MeasurableSingletonClass G]` via
`Measure.aemeasurable_of_map_eq_self`. -/
@[to_additive /-- **The push-forward of a right-invariant measure along a surjective measurable
additive map is right-invariant**, replacing `[MeasurableAdd G]` by `[MeasurableSingletonClass G]`
via `Measure.aemeasurable_of_map_eq_self`. -/]
theorem isMulRightInvariant_map_of_measurableSingletonClass {G H : Type*} [Mul G]
    [MeasurableSpace G] [MeasurableSingletonClass G] [Mul H] [MeasurableSpace H] [MeasurableMul H]
    {μ : Measure G} [μ.IsMulRightInvariant]
    (f : G →ₙ* H) (hf : Measurable f) (h_surj : Function.Surjective f) :
    (μ.map f).IsMulRightInvariant :=
  isMulRightInvariant_map_of_aemeasurable
    (fun g ↦ aemeasurable_of_map_eq_self (map_mul_right_eq_self μ g)) f hf h_surj

/-- **A left- and inversion-invariant measure is right-invariant**, as `μ = μ.inv` and the
inversion of a left-invariant measure is right-invariant. Not an instance: register it locally. -/
@[to_additive /-- **A left- and negation-invariant measure is right-invariant**, as
`μ = μ.neg` and the negation of a left-invariant measure is right-invariant. -/]
theorem isMulRightInvariant_of_isInvInvariant {G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul G] [MeasurableInv G] (μ : Measure G) [μ.IsMulLeftInvariant]
    [μ.IsInvInvariant] : μ.IsMulRightInvariant := by
  rw [← μ.inv_eq_self]
  infer_instance

/-- **A left-invariant measure is invariant under actions by left translations**: if `H` acts on
the group `G` with `[IsScalarTower H G G]`, then `h • y = (h • 1) * y`. Not an instance: register it
locally. -/
@[to_additive /-- **A left-invariant measure is invariant under actions by left translations**: if
`H` acts on the additive group `G` with `[VAddAssocClass H G G]`, then `h +ᵥ y = (h +ᵥ 0) + y`. -/]
theorem smulInvariantMeasure_of_isScalarTower {G H : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul G] [SMul H G] [IsScalarTower H G G] (μ : Measure G) [μ.IsMulLeftInvariant] :
    SMulInvariantMeasure H G μ :=
  ⟨fun h s _ => by simpa only [smul_one_mul] using measure_preimage_mul μ (h • (1 : G)) s⟩

/-- **The product volume of left-invariant measure spaces is left-invariant**: the `volume`
form of Mathlib's `Measure.prod.instIsMulLeftInvariant`, which instance search does not find
through the definition of `volume` on a product. -/
@[to_additive /-- **The product volume of additively left-invariant measure spaces is
left-invariant**, for instance Lebesgue measure on `ℝ × ℝ`: the `volume` form of Mathlib's
`Measure.prod.instIsAddLeftInvariant`. -/]
instance isMulLeftInvariant_volume_prod {G H : Type*} [Mul G] [MeasureSpace G] [MeasurableMul G]
    [(volume : Measure G).IsMulLeftInvariant] [Mul H] [MeasureSpace H] [MeasurableMul H]
    [(volume : Measure H).IsMulLeftInvariant] [SFinite (volume : Measure H)] :
    (volume : Measure (G × H)).IsMulLeftInvariant :=
  prod.instIsMulLeftInvariant

/-- **The product volume of right-invariant measure spaces is right-invariant**: the `volume`
form of Mathlib's `Measure.prod.instIsMulRightInvariant`, which instance search does not find
through the definition of `volume` on a product. -/
@[to_additive /-- **The product volume of additively right-invariant measure spaces is
right-invariant**, for instance Lebesgue measure on `ℝ × ℝ`: the `volume` form of Mathlib's
`Measure.prod.instIsAddRightInvariant`. -/]
instance isMulRightInvariant_volume_prod {G H : Type*} [Mul G] [MeasureSpace G] [MeasurableMul G]
    [(volume : Measure G).IsMulRightInvariant] [Mul H] [MeasureSpace H] [MeasurableMul H]
    [(volume : Measure H).IsMulRightInvariant] [SFinite (volume : Measure H)] :
    (volume : Measure (G × H)).IsMulRightInvariant :=
  prod.instIsMulRightInvariant

section ProdInvariant

variable {A B : Type*} [MulOneClass A] [MeasurableSpace A]
  [MulOneClass B] [MeasurableSpace B] {μ : Measure A} {η : Measure B} [SFinite η]

/-- If `η` is `s`-finite, both `μ` and `η` admit sets of finite positive measure, and right
translations on `A` and `B` are almost-everywhere measurable, then `μ.prod η` is right-invariant
if and only if both factors `μ` and `η` are right-invariant. -/
@[to_additive isAddRightInvariant_prod_iff
  /-- If `η` is `s`-finite, both `μ` and `η` admit sets of finite positive measure, and right
  translations on `A` and `B` are almost-everywhere measurable, then `μ.prod η` is additively
  right-invariant if and only if both factors `μ` and `η` are additively right-invariant. -/]
theorem isMulRightInvariant_prod_iff (hA : ∀ a : A, AEMeasurable (· * a) μ)
    (hB : ∀ b : B, AEMeasurable (· * b) η)
    (hμ : ∃ U, μ U ≠ 0 ∧ μ U ≠ ⊤)
    (hη : ∃ V, η V ≠ 0 ∧ η V ≠ ⊤) :
    (μ.prod η).IsMulRightInvariant ↔ μ.IsMulRightInvariant ∧ η.IsMulRightInvariant :=
  ⟨fun h ↦
    ⟨⟨fun a ↦ map_eq_self_of_prod_map_left (hA a) hη (by
        have h_eq : Prod.map (· * a) (id : B → B) = (· * (a, 1)) :=
          funext fun ⟨_, _⟩ ↦ by simp [Prod.mul_def]
        rw [h_eq]; exact h.map_mul_right_eq_self (a, 1))⟩,
     ⟨fun b ↦ map_eq_self_of_prod_map_right (hB b) hμ (by
        have h_eq : Prod.map (id : A → A) (· * b) = (· * (1, b)) :=
          funext fun ⟨_, _⟩ ↦ by simp [Prod.mul_def]
        rw [h_eq]; exact h.map_mul_right_eq_self (1, b))⟩⟩,
   fun ⟨hμ', hη'⟩ ↦ ⟨fun ⟨a, b⟩ ↦ by
    have h_eq : (fun q : A × B ↦ q * (a, b)) = Prod.map (· * a) (· * b) :=
      funext fun _ ↦ Prod.mul_def ..
    rw [h_eq, ← map_prod_map_of_aemeasurable μ η (hA a) (hB b), hμ'.map_mul_right_eq_self,
      hη'.map_mul_right_eq_self]⟩⟩

/-- If `η` is `s`-finite, both `μ` and `η` admit sets of finite positive measure, and left
translations on `A` and `B` are almost-everywhere measurable, then `μ.prod η` is left-invariant
if and only if both factors `μ` and `η` are left-invariant. -/
@[to_additive isAddLeftInvariant_prod_iff
  /-- If `η` is `s`-finite, both `μ` and `η` admit sets of finite positive measure, and left
  translations on `A` and `B` are almost-everywhere measurable, then `μ.prod η` is additively
  left-invariant if and only if both factors `μ` and `η` are additively left-invariant. -/]
theorem isMulLeftInvariant_prod_iff (hA : ∀ a : A, AEMeasurable (a * ·) μ)
    (hB : ∀ b : B, AEMeasurable (b * ·) η)
    (hμ : ∃ U, μ U ≠ 0 ∧ μ U ≠ ⊤)
    (hη : ∃ V, η V ≠ 0 ∧ η V ≠ ⊤) :
    (μ.prod η).IsMulLeftInvariant ↔ μ.IsMulLeftInvariant ∧ η.IsMulLeftInvariant :=
  ⟨fun h ↦
    ⟨⟨fun a ↦ map_eq_self_of_prod_map_left (hA a) hη (by
        have h_eq : Prod.map (a * ·) (id : B → B) = ((a, 1) * ·) :=
          funext fun ⟨_, _⟩ ↦ by simp [Prod.mul_def]
        rw [h_eq]; exact h.map_mul_left_eq_self (a, 1))⟩,
     ⟨fun b ↦ map_eq_self_of_prod_map_right (hB b) hμ (by
        have h_eq : Prod.map (id : A → A) (b * ·) = ((1, b) * ·) :=
          funext fun ⟨_, _⟩ ↦ by simp [Prod.mul_def]
        rw [h_eq]; exact h.map_mul_left_eq_self (1, b))⟩⟩,
   fun ⟨hμ', hη'⟩ ↦ ⟨fun ⟨a, b⟩ ↦ by
    have h_eq : (fun q : A × B ↦ (a, b) * q) = Prod.map (a * ·) (b * ·) :=
      funext fun _ ↦ Prod.mul_def ..
    rw [h_eq, ← map_prod_map_of_aemeasurable μ η (hA a) (hB b), hμ'.map_mul_left_eq_self,
      hη'.map_mul_left_eq_self]⟩⟩

end ProdInvariant

/-- The inverse of a probability measure is a probability measure. -/
@[to_additive /-- The negation of a probability measure is a probability measure. -/]
instance isProbabilityMeasure_inv {G : Type*} [MeasurableSpace G] [Inv G] (μ : Measure G)
    [IsProbabilityMeasure μ] : IsProbabilityMeasure μ.inv := by
  rw [inv_def]
  infer_instance

/-- Pushing an inverted measure forward along `f` after inversion gives the pushforward of the
original measure along `f`. -/
@[to_additive /-- Pushing a negated measure forward along `f` after negation gives the pushforward
of the original measure along `f`. -/]
theorem map_inv_comp {G H : Type*} [MeasurableSpace G] [MeasurableSpace H] [InvolutiveInv G]
    [MeasurableInv G] (μ : Measure G) {f : G → H} :
    μ.inv.map (f ∘ Inv.inv) = μ.map f := by
  have h : (μ.inv.map Inv.inv).map f = μ.inv.map (f ∘ Inv.inv) :=
    measurableEmbedding_inv.map_map_measure μ.inv f
  rw [← inv_def, Measure.inv_inv] at h
  exact h.symm

/-- A set of full measure reflects to a set of full measure for the inverted measure. -/
@[to_additive /-- A set of full measure reflects to a set of full measure for the negated
measure. -/]
theorem ae_inv_mem_preimage {G : Type*} [MeasurableSpace G] [InvolutiveInv G] [MeasurableInv G]
    (μ : Measure G) {s : Set G} (hμs : ∀ᵐ x ∂μ, x ∈ s) :
    ∀ᵐ x ∂μ.inv, x ∈ Inv.inv ⁻¹' s := by
  have he : MeasurableEmbedding (Inv.inv : G → G) := (MeasurableEquiv.inv G).measurableEmbedding
  rw [inv_def, he.ae_map_iff]
  simpa only [Set.mem_preimage, inv_inv] using hμs

/-- For an inversion-invariant measure `μ` on a `MeasurableSingletonClass`, inversion is
`μ`-almost everywhere measurable, without requiring `MeasurableInv G`. -/
@[to_additive /-- For a negation-invariant measure `μ` on a `MeasurableSingletonClass`, negation is
`μ`-almost everywhere measurable, without requiring `MeasurableNeg G`. -/]
theorem aemeasurable_inv {G : Type*} [Inv G] [MeasurableSpace G]
    [MeasurableSingletonClass G] (μ : Measure G) [μ.IsInvInvariant] :
    AEMeasurable (Inv.inv : G → G) μ :=
  aemeasurable_of_map_eq_self (map_inv_eq_self μ)

section InvolutiveInv

variable {G : Type*} [MeasurableSpace G] [InvolutiveInv G] [MeasurableInv G] {μ : Measure G}

/-- The restriction of an inversion-invariant measure to a set closed under inversion is
inversion-invariant. -/
@[to_additive /-- The restriction of a negation-invariant measure to a set closed under negation
is negation-invariant. -/]
theorem isInvInvariant_restrict [μ.IsInvInvariant] {s : Set G} (hs : s⁻¹ = s) :
    (μ.restrict s).IsInvInvariant := by
  refine ⟨Measure.ext fun t ht ↦ ?_⟩
  rw [inv_apply, restrict_apply ht.inv, restrict_apply ht, ← measure_inv μ, Set.inter_inv,
    inv_inv, hs]

/-- An inversion-invariant measure weighted by a density invariant under inversion is
inversion-invariant. -/
@[to_additive /-- A negation-invariant measure weighted by an even density is
negation-invariant. -/]
theorem isInvInvariant_withDensity [μ.IsInvInvariant] {f : G → ℝ≥0∞} (hf : ∀ x, f x⁻¹ = f x) :
    (μ.withDensity f).IsInvInvariant := by
  refine ⟨Measure.ext fun t ht ↦ ?_⟩
  rw [inv_apply, withDensity_apply _ ht.inv, withDensity_apply _ ht, ← Set.inv_preimage]
  simpa only [hf] using (measurePreserving_inv μ).setLIntegral_comp_preimage_emb
    (MeasurableEquiv.inv G).measurableEmbedding f t

end InvolutiveInv

/-- **Images of inversion-invariant measures.** The image of an inversion-invariant measure under
an almost everywhere measurable group homomorphism is inversion-invariant. The measurability
hypothesis cannot simply be dropped: Mathlib sends the image of a nonzero measure under a map that
is not almost everywhere measurable to a Dirac mass at an arbitrary point
(`Measure.map_of_not_aemeasurable_of_ne_zero`). -/
@[to_additive /-- **Images of negation-invariant measures.** The image of a negation-invariant
measure under an almost everywhere measurable additive group homomorphism is negation-invariant.
-/]
theorem isInvInvariant_map {G H F : Type*} [Group G] [MeasurableSpace G] [DivisionMonoid H]
    [MeasurableSpace H] [MeasurableInv G] [MeasurableInv H] [FunLike F G H] [MonoidHomClass F G H]
    (μ : Measure G) [μ.IsInvInvariant] {f : F} (hf : AEMeasurable f μ) :
    (μ.map f).IsInvInvariant := by
  have hf' : AEMeasurable f (μ.map Inv.inv) := by rwa [map_inv_eq_self]
  have h_comm : Inv.inv ∘ (f : G → H) = f ∘ Inv.inv := funext fun x ↦ (map_inv f x).symm
  refine ⟨?_⟩
  rw [Measure.inv, measurable_inv.aemeasurable.map_map_of_aemeasurable hf, h_comm,
    ← hf'.map_map_of_aemeasurable measurable_inv.aemeasurable, map_inv_eq_self]

section LeftInvariant

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]

/-- Restricting a left-invariant measure to a set that is invariant up to null sets under every
left translation gives a left-invariant measure. -/
@[to_additive /-- Restricting an additive left-invariant measure to a set that is invariant up to
null sets under every left translation gives an additive left-invariant measure. -/]
theorem isMulLeftInvariant_restrict (μ : Measure G) [μ.IsMulLeftInvariant] {s : Set G}
    (h : ∀ g : G, g • s =ᵐ[μ] s) : (μ.restrict s).IsMulLeftInvariant := by
  refine ⟨fun g ↦ ext fun t ht ↦ ?_⟩
  have hpre : (g * ·) ⁻¹' s =ᵐ[μ] s := by
    simpa only [← smul_eq_mul, preimage_smul] using h g⁻¹
  have hinter : (g * ·) ⁻¹' t ∩ s =ᵐ[μ] (g * ·) ⁻¹' t ∩ (g * ·) ⁻¹' s :=
    ae_eq_set_inter (.refl _ _ : (g * ·) ⁻¹' t =ᵐ[μ] (g * ·) ⁻¹' t) hpre.symm
  rw [map_apply (measurable_const_mul g) ht, restrict_apply (measurable_const_mul g ht),
    restrict_apply ht, measure_congr hinter, ← preimage_inter, measure_preimage_mul]

/-- For a left- and inversion-invariant measure, the map `x ↦ g / x` carries the restriction of
the measure to a set `t` to its restriction to the set `s` onto which it maps `t`. -/
@[to_additive /-- For a left- and negation-invariant measure, the point reflection `x ↦ g - x`
carries the restriction of the measure to a set `t` to its restriction to the set `s` onto which it
maps `t`. -/]
theorem measurePreserving_div_left_restrict [MeasurableInv G] (μ : Measure G) [μ.IsInvInvariant]
    [μ.IsMulLeftInvariant] (g : G) {s t : Set G} (hs : ∀ x, g / x ∈ s ↔ x ∈ t) :
    MeasurePreserving (fun x ↦ g / x) (μ.restrict t) (μ.restrict s) := by
  have hpre : (fun x ↦ g / x) ⁻¹' s = t := Set.ext hs
  simpa [hpre] using (μ.measurePreserving_div_left g).restrict_preimage_emb
    (MeasurableEquiv.divLeft g).measurableEmbedding s

/-- For a left- and inversion-invariant measure on a group, the map `a ↦ a⁻¹ * x` preserves `μ`. -/
@[to_additive /-- For a left- and negation-invariant measure on an additive group, the map
`a ↦ -a + x` preserves `μ`. -/]
theorem measurePreserving_inv_mul_right [MeasurableInv G] (μ : Measure G) [μ.IsMulLeftInvariant]
    [μ.IsInvInvariant] (x : G) : MeasurePreserving (fun a : G ↦ a⁻¹ * x) μ μ := by
  simpa only [mul_inv_rev, inv_inv] using μ.measurePreserving_mul_right_inv x⁻¹

/-- A finite family of pairwise disjoint left translates `f • B` of a null-measurable set `B`, by
elements `f ∈ A`, has total measure `#F * μ B` at most `μ (A * B)`. -/
@[to_additive card_mul_measure_le_measure_add_of_pairwiseDisjoint
/-- A finite family of pairwise disjoint translates `f +ᵥ B` of a null-measurable set `B`, by
elements `f ∈ A`, has total measure `#F * μ B` at most `μ (A + B)`. -/]
theorem card_mul_measure_le_measure_mul_of_pairwiseDisjoint {μ : Measure G} [μ.IsMulLeftInvariant]
    {A B : Set G} (hB : NullMeasurableSet B μ) {F : Finset G} (hFA : (F : Set G) ⊆ A)
    (hF : (F : Set G).PairwiseDisjoint (· • B)) :
    #F * μ B ≤ μ (A * B) := by
  calc (#F : ℝ≥0∞) * μ B = ∑ f ∈ F, μ (f • B) := by simp [measure_smul]
    _ = μ (⋃ f ∈ F, f • B) := (measure_biUnion_finset₀ hF.aedisjoint fun f _ ↦ hB.smul f).symm
    _ ≤ μ (A * B) := measure_mono <| iUnion₂_subset fun f hf ↦ smul_set_subset_mul (hFA hf)

end LeftInvariant

/-- A left- and negation-invariant measure on an additive group is invariant under the point
reflection `x ↦ c - x + c` in every point `c`. The group need not be commutative. -/
theorem measurePreserving_pointReflection {G : Type*} [AddGroup G] [MeasurableSpace G]
    [MeasurableAdd G] [MeasurableNeg G] (μ : Measure G) [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
    (c : G) : MeasurePreserving (Equiv.pointReflection c) μ μ := by
  have h : ⇑(Equiv.pointReflection c) = (c - ·) ∘ (-c + ·) := by
    ext x
    simp [Equiv.pointReflection_apply, sub_eq_add_neg, add_assoc]
  rw [h]
  exact (μ.measurePreserving_sub_left c).comp (measurePreserving_add_left μ (-c))

section MulLeftInvariant

variable {G : Type*} [Mul G] [MeasurableSpace G] [MeasurableMul G]

/-- For a left-invariant measure `μ` and a nonempty set `S`, `μ A ≤ μ (S * A)`. -/
@[to_additive /-- For a left-addition-invariant measure `μ` and a nonempty set `S`,
`μ A ≤ μ (S + A)`. -/]
theorem measure_le_measure_mul_of_nonempty {μ : Measure G} [μ.IsMulLeftInvariant] {S A : Set G}
    (hS : S.Nonempty) : μ A ≤ μ (S * A) := by
  obtain ⟨s₀, hs₀⟩ := hS
  exact (measure_mono (show A ⊆ (s₀ * ·) ⁻¹' (S * A) from fun _ ha ↦ Set.mul_mem_mul hs₀ ha)).trans
    ((measurePreserving_mul_left μ s₀).measure_preimage_le _)

/-- If `μ A` is positive and finite, `S` is nonempty, and `μ (S * A) ≤ K * μ A` for a
left-invariant measure `μ`, then `1 ≤ K`. -/
@[to_additive /-- If `μ A` is positive and finite, `S` is nonempty, and `μ (S + A) ≤ K * μ A`
for a left-addition-invariant measure `μ`, then `1 ≤ K`. -/]
theorem one_le_of_measure_mul_le {μ : Measure G} [μ.IsMulLeftInvariant] {A S : Set G}
    (hA₀ : μ A ≠ 0) (hA₁ : μ A ≠ ∞) (hS : S.Nonempty) {K : ℝ}
    (hSA : μ (S * A) ≤ ENNReal.ofReal K * μ A) : 1 ≤ K := by
  have hle : 1 * μ A ≤ ENNReal.ofReal K * μ A := by
    rw [one_mul]
    exact (measure_le_measure_mul_of_nonempty hS).trans hSA
  exact ENNReal.one_le_ofReal.mp ((ENNReal.mul_le_mul_iff_left hA₀ hA₁).1 hle)

end MulLeftInvariant

end MeasureTheory.Measure

/-- A left-invariant probability measure on a group gives mass `n⁻¹` to a measurable subgroup of
finite index `n`: its `n` left cosets have equal mass and partition the group
(`Subgroup.index_mul_measure`). -/
@[to_additive /-- A left-invariant probability measure on an additive group gives mass `n⁻¹` to a
measurable additive subgroup of finite index `n`: its `n` cosets have equal mass and partition the
group (`AddSubgroup.index_mul_measure`). -/]
theorem Subgroup.measure_eq_inv_index {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
    (K : Subgroup G) [K.FiniteIndex] (hK : MeasurableSet (K : Set G)) (μ : Measure G)
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] : μ K = (K.index : ℝ≥0∞)⁻¹ := by
  have h := K.index_mul_measure hK μ
  rw [measure_univ, mul_comm] at h
  exact ENNReal.eq_inv_of_mul_eq_one_left h

/-- For a measurable subgroup `K` and a measurable subgroup `H ≤ K` of finite index in `K`,
`[K : H] · μ(H) = μ(K)` for every left-invariant measure `μ`. -/
@[to_additive AddSubgroup.relIndex_mul_measure_of_le
/-- For a measurable additive subgroup `K` and a measurable additive subgroup `H ≤ K` of finite
index in `K`, `[K : H] · μ(H) = μ(K)` for every additively left-invariant measure `μ`. -/]
theorem Subgroup.relIndex_mul_measure_of_le {G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul G] {H K : Subgroup G} (hHK : H ≤ K) (hK : MeasurableSet (K : Set G))
    (hH : MeasurableSet (H : Set G)) [H.IsFiniteRelIndex K]
    (μ : Measure G) [μ.IsMulLeftInvariant] :
    H.relIndex K * μ H = μ K := by
  have h_emb : MeasurableEmbedding K.subtype := .subtypeVal hK
  have : (μ.comap K.subtype).IsMulLeftInvariant := .comap _ h_emb
  have : (H.subgroupOf K).FiniteIndex := ⟨Subgroup.relIndex_ne_zero⟩
  have h_index := (H.subgroupOf K).index_mul_measure (h_emb.measurable hH) (μ.comap K.subtype)
  have h_image : K.subtype '' (H.subgroupOf K) = (H : Set G) := by
    rw [← Subgroup.coe_map, Subgroup.subgroupOf_map_subtype, inf_eq_left.mpr hHK]
  rwa [h_emb.comap_apply, h_emb.comap_apply, h_image, Set.image_univ, Subgroup.coe_subtype,
    Subtype.range_coe] at h_index

/-- For measurable subgroups `H` and `K` with `H ∩ K` of finite index in `K`,
`[K : H ∩ K] · μ(H ∩ K) = μ(K)` for every left-invariant measure `μ`. -/
@[to_additive AddSubgroup.relIndex_mul_measure_inf_of_measurableSet
/-- For measurable additive subgroups `H` and `K` with `H ∩ K` of finite index in `K`,
`[K : H ∩ K] · μ(H ∩ K) = μ(K)` for every additively left-invariant measure `μ`. -/]
theorem Subgroup.relIndex_mul_measure_inf_of_measurableSet {G : Type*} [Group G]
    [MeasurableSpace G] [MeasurableMul G] {H K : Subgroup G} (hH : MeasurableSet (H : Set G))
    (hK : MeasurableSet (K : Set G)) [H.IsFiniteRelIndex K] (μ : Measure G)
    [μ.IsMulLeftInvariant] : H.relIndex K * μ (H ⊓ K : Subgroup G) = μ K := by
  have : (H ⊓ K).IsFiniteRelIndex K :=
    ⟨(Subgroup.inf_relIndex_right H K).symm ▸ Subgroup.relIndex_ne_zero⟩
  rw [← Subgroup.inf_relIndex_right H K]
  exact Subgroup.relIndex_mul_measure_of_le inf_le_right hK (hH.inter hK) μ

/-- **The measures of two commensurable subgroups are in the ratio of their relative indices**:
`[V : U ∩ V] · μ(U) = [U : U ∩ V] · μ(V)` for measurable commensurable subgroups `U`, `V` and every
left-invariant measure `μ`. Neither subgroup has to contain the other. Compact open subgroups are
commensurable (`Subgroup.Commensurable.of_isCompact_of_isOpen`). -/
@[to_additive AddSubgroup.relIndex_mul_measure_eq
/-- **The measures of two commensurable additive subgroups are in the ratio of their relative
indices**: `[V : U ∩ V] · μ(U) = [U : U ∩ V] · μ(V)` for measurable commensurable additive subgroups
`U`, `V` and every additively left-invariant measure `μ`. Neither subgroup has to contain the other.
Compact open additive subgroups are commensurable
(`AddSubgroup.Commensurable.of_isCompact_of_isOpen`). -/]
theorem Subgroup.relIndex_mul_measure_eq {G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul G] {U V : Subgroup G} (h : U.Commensurable V) (hU : MeasurableSet (U : Set G))
    (hV : MeasurableSet (V : Set G)) (μ : Measure G) [μ.IsMulLeftInvariant] :
    U.relIndex V * μ U = V.relIndex U * μ V := by
  have := h.1
  have := h.2
  rw [← Subgroup.relIndex_mul_measure_inf_of_measurableSet hV hU μ,
    ← Subgroup.relIndex_mul_measure_inf_of_measurableSet hU hV μ, inf_comm V U, mul_left_comm]

/-- **Measure ratios of commensurable subgroups are index ratios**: if `μ(W) = c · μ(U)` for
measurable commensurable subgroups `U` and `W` and a left-invariant measure `μ` with
`0 < μ(U) < ∞`, then `c = [W : W ∩ U] / [U : W ∩ U]`. -/
@[to_additive
/-- **Measure ratios of commensurable additive subgroups are index ratios**: if `μ(W) = c · μ(U)`
for measurable commensurable additive subgroups `U` and `W` and an additively left-invariant measure
`μ` with `0 < μ(U) < ∞`, then `c = [W : W ∩ U] / [U : W ∩ U]`. -/]
theorem Subgroup.eq_indexRatio_of_measure_eq {G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul G] {U W : Subgroup G} (hWU : W.Commensurable U) (hU : MeasurableSet (U : Set G))
    (hW : MeasurableSet (W : Set G)) (μ : Measure G) [μ.IsMulLeftInvariant] (h0 : μ U ≠ 0)
    (htop : μ U ≠ ∞) {c : ℝ≥0} (h : μ W = c * μ U) :
    c = (W.indexRatio U : ℝ≥0) := by
  have key := Subgroup.relIndex_mul_measure_eq hWU.symm hU hW μ
  rw [h, ← mul_assoc, ENNReal.mul_left_inj h0 htop] at key
  have hmul : (U.relIndex W : ℝ≥0) = W.relIndex U * c := by exact_mod_cast key
  have hne : (W.relIndex U : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hWU.1.relIndex_ne_zero
  rw [Subgroup.indexRatio_def, NNRat.cast_div, NNRat.cast_natCast, NNRat.cast_natCast,
    eq_div_iff hne, hmul, mul_comm]

/-! ### Open subgroups of a compact subgroup

The two results of this section are adapted from grh-lean (https://github.com/lsernau/grh-lean,
Apache 2.0, Copyright 2026 Anthropic PBC), `src/Lib/Adelic/Hecke/Basic.lean`
(`New.relIndex_mul_measure_inf`, `New.measure_inter_eq_inv_relIndex`). -/

section RelIndex

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] {H K : Subgroup G}

/-- For `K` compact, `H` open and `μ` left invariant, `[K : H ∩ K] · μ(H ∩ K) = μ(K)`: the cosets of
`H ∩ K` in `K`, all of the same measure, partition `K`. -/
@[to_additive AddSubgroup.relIndex_mul_measure_inf
/-- For additive subgroups `K` compact, `H` open and `μ` additively left invariant,
`[K : H ∩ K] · μ(H ∩ K) = μ(K)`: the cosets of `H ∩ K` in `K`, all of the same measure, partition
`K`. -/]
theorem Subgroup.relIndex_mul_measure_inf (hK : IsCompact (K : Set G)) (hH : IsOpen (H : Set G))
    (μ : Measure G) [μ.IsMulLeftInvariant] :
    H.relIndex K * μ (H ⊓ K : Subgroup G) = μ K :=
  have : H.IsFiniteRelIndex K := ⟨Subgroup.relIndex_ne_zero_of_isOpen_of_isCompact hH hK⟩
  Subgroup.relIndex_mul_measure_inf_of_measurableSet hH.measurableSet hK.isClosed.measurableSet μ

/-- For `K` compact with `μ(K) = 1`, `H` open and `μ` left invariant, `μ(H ∩ K) = [K : H ∩ K]⁻¹`. -/
@[to_additive AddSubgroup.measure_inf_eq_inv_relIndex
/-- For additive subgroups `K` compact with `μ(K) = 1`, `H` open and `μ` additively
left invariant, `μ(H ∩ K) = [K : H ∩ K]⁻¹`. -/]
theorem Subgroup.measure_inf_eq_inv_relIndex (hK : IsCompact (K : Set G))
    (hH : IsOpen (H : Set G)) (μ : Measure G) [μ.IsMulLeftInvariant] (hμ : μ K = 1) :
    μ (H ⊓ K : Subgroup G) = (H.relIndex K : ℝ≥0∞)⁻¹ := by
  have h := (Subgroup.relIndex_mul_measure_inf hK hH μ).trans hμ
  exact ENNReal.eq_inv_of_mul_eq_one_left (by rwa [mul_comm])

end RelIndex

/-- **Steinhaus theorem for subgroups.** In a locally compact group, a measurable subgroup of
positive finite Haar measure is open: it contains `H / H`, a neighbourhood of `1`. -/
@[to_additive /-- **Steinhaus theorem for additive subgroups.** In a locally compact additive
group, a measurable additive subgroup of positive finite Haar measure is open: it contains `H - H`,
a neighbourhood of `0`. -/]
theorem Subgroup.isOpen_of_haar_pos_ne_top {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.InnerRegularCompactLTTop] {H : Subgroup G}
    (hH : MeasurableSet (H : Set G)) (hpos : 0 < μ H) (hfin : μ H ≠ ∞) : IsOpen (H : Set G) := by
  refine H.isOpen_of_mem_nhds (g := 1) (Filter.mem_of_superset
    (Measure.div_mem_nhds_one_of_haar_pos_ne_top μ H hH hpos hfin) ?_)
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact H.div_mem hx hy

/-- **Proper subgroups of a connected group are Haar null.** In a preconnected locally compact
group, a proper measurable subgroup of finite Haar measure is null: otherwise it is open by
Steinhaus' theorem, hence clopen, hence everything. -/
@[to_additive /-- **Proper additive subgroups of a connected group are Haar null.** In a
preconnected locally compact additive group, a proper measurable additive subgroup of finite Haar
measure is null: otherwise it is open by Steinhaus' theorem, hence clopen, hence everything. -/]
theorem Subgroup.measure_eq_zero_of_ne_top {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [PreconnectedSpace G] [MeasurableSpace G]
    [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] [μ.InnerRegularCompactLTTop]
    {H : Subgroup G} (hH : MeasurableSet (H : Set G)) (hfin : μ H ≠ ∞) (hne : H ≠ ⊤) :
    μ H = 0 := by
  by_contra hpos
  have hHo := H.isOpen_of_haar_pos_ne_top μ hH (pos_iff_ne_zero.2 hpos) hfin
  refine hne (H.coe_eq_univ.1 ?_)
  exact IsClopen.eq_univ ⟨H.isClosed_of_isOpen hHo, hHo⟩ ⟨1, H.one_mem⟩

namespace MeasureTheory

/-- Right translation preserves the measure of the part of `t` mapped into `s`. -/
@[to_additive /-- Right translation preserves the measure of the part of `t` mapped into `s`. -/]
theorem measure_preimage_mul_right_inter {G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul G] (μ : Measure G) [μ.IsMulRightInvariant] (g : G) (s t : Set G) :
    μ ((· * g) ⁻¹' s ∩ t) = μ (s ∩ (· * g) '' t) := by
  rw [← measure_preimage_mul_right μ g (s ∩ (· * g) '' t), preimage_inter,
    preimage_image_eq _ (mul_left_injective g)]

/-- The measure of the symmetric difference of a measurable set `s` and its right translate by `g`
depends measurably on `g`. -/
@[to_additive /-- The measure of the symmetric difference of a measurable set `s` and its right
translate by `g` depends measurably on `g`. -/]
theorem measurable_measure_preimage_mul_right_symmDiff {G : Type*} [Mul G] [MeasurableSpace G]
    [MeasurableMul₂ G] {μ : Measure G} [SFinite μ] {s : Set G} (hs : MeasurableSet s) :
    Measurable fun g : G ↦ μ (((fun x ↦ x * g) ⁻¹' s) ∆ s) :=
  measurable_measure_prodMk_left (((measurable_snd.mul measurable_fst) hs).symmDiff
    (measurable_snd hs))

/-- For a right-invariant measure, the measure of the part of a measurable set `s` of finite
measure outside its right translate by `g` is half the measure of the symmetric difference of `s`
and the translate. -/
@[to_additive two_mul_measureReal_sdiff_preimage_add_right /-- For a right-invariant measure, the
measure of the part of a measurable set `s` of finite measure outside its right translate by `g` is
half the measure of the symmetric difference of `s` and the translate. -/]
theorem two_mul_measureReal_sdiff_preimage_mul_right {G : Type*} [Mul G] [MeasurableSpace G]
    [MeasurableMul G] {μ : Measure G} [μ.IsMulRightInvariant] {s : Set G} (hs : MeasurableSet s)
    (hμs : μ s ≠ ∞) (g : G) :
    2 * μ.real (s \ (fun x ↦ x * g) ⁻¹' s) = μ.real (((fun x ↦ x * g) ⁻¹' s) ∆ s) := by
  have hA : MeasurableSet ((fun x ↦ x * g) ⁻¹' s) := measurable_mul_const g hs
  have hvol : μ ((fun x ↦ x * g) ⁻¹' s) = μ s :=
    (measurePreserving_mul_right μ g).measure_preimage hs.nullMeasurableSet
  rw [measureReal_symmDiff_eq hA hs (hvol ▸ hμs) hμs, measureReal_def, measureReal_def,
    measure_sdiff_symm hA.nullMeasurableSet hs.nullMeasurableSet hvol
      (measure_ne_top_of_subset inter_subset_right hμs), two_mul]

/-- **Measure of a preimage under a homomorphism onto a finite group.** If `φ : G →* F` is
surjective onto a finite group and has measurable kernel, then for every left-invariant measure `μ`
on `G` the preimage of `T ⊆ F` has measure `#T / #F · μ univ`: the fibres of `φ` are the
translates of its kernel, which all have the same measure. -/
@[to_additive /-- **Measure of a preimage under an additive homomorphism onto a finite group.** If
`φ : G →+ F` is surjective onto a finite group and has measurable kernel, then for every
left-invariant measure `μ` on `G` the preimage of `T ⊆ F` has measure `#T / #F · μ univ`: the
fibres of `φ` are the translates of its kernel, which all have the same measure. -/]
theorem measure_preimage_monoidHom {G F : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
    [Group F] [Finite F] (μ : Measure G) [μ.IsMulLeftInvariant] (φ : G →* F)
    (hφ : Function.Surjective φ) (hker : MeasurableSet (φ.ker : Set G)) (T : Set F) :
    μ (φ ⁻¹' T) = Nat.card T / Nat.card F * μ univ := by
  classical
  have : Fintype F := Fintype.ofFinite F
  have hfib (t : F) : ∃ a, φ ⁻¹' {t} = (fun h => a⁻¹ * h) ⁻¹' (φ.ker : Set G) := by
    obtain ⟨a, rfl⟩ := hφ t
    exact ⟨a, by ext x; simp only [mem_preimage, mem_singleton_iff, SetLike.mem_coe,
      MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one]; exact eq_comm⟩
  have hfibm (t : F) : MeasurableSet (φ ⁻¹' {t}) := by
    obtain ⟨a, ha⟩ := hfib t
    rw [ha]
    exact hker.preimage (measurable_const_mul _)
  have hfibμ (t : F) : μ (φ ⁻¹' {t}) = μ φ.ker := by
    obtain ⟨a, ha⟩ := hfib t
    rw [ha, measure_preimage_mul]
  have hpre (S : Set F) : μ (φ ⁻¹' S) = Nat.card S * μ φ.ker := by
    have hS : φ ⁻¹' S = ⋃ t ∈ S.toFinset, φ ⁻¹' {t} := by ext; simp
    rw [hS, measure_biUnion_finset (fun s _ t _ hst => (disjoint_singleton.2 hst).preimage φ)
      fun t _ => hfibm t]
    simp [hfibμ]
  have hindex : φ.ker.index = Nat.card F := by
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.2 hφ, Subgroup.card_top]
  have : φ.ker.FiniteIndex := ⟨by rw [hindex]; exact Nat.card_pos.ne'⟩
  have huniv := Subgroup.index_mul_measure φ.ker hker μ
  rw [hindex] at huniv
  have hF0 : (Nat.card F : ℝ≥0∞) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  rw [hpre, ← huniv, ← mul_assoc, ENNReal.div_mul_cancel hF0 (ENNReal.natCast_ne_top _)]

end MeasureTheory

section MulSdiff

/-- On a group with continuous multiplication and measurable open sets, if `U` is open, `V` is
`μ`-null-measurable with `V * s ⊆ V`, right multiplication by `g⁻¹` is quasi-measure-preserving for
an inner regular measure `μ` for every `g ∈ s`, and `μ (U \ V) = 0`, then `μ ((U * s) \ V) = 0`. -/
@[to_additive /-- On an additive group with continuous addition and measurable open sets, if `U` is
open, `V` is `μ`-null-measurable with `V + s ⊆ V`, right addition by `-g` is
quasi-measure-preserving for an inner regular measure `μ` for every `g ∈ s`, and `μ (U \ V) = 0`,
then `μ ((U + s) \ V) = 0`. -/]
theorem IsOpen.measure_mul_sdiff_eq_zero_of_quasiMeasurePreserving
    {G : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G]
    [MeasurableSpace G] [OpensMeasurableSpace G] {μ : Measure G} [μ.InnerRegular]
    {U V s : Set G} (hU : IsOpen U) (hV : NullMeasurableSet V μ) (hVs : V * s ⊆ V)
    (hqmp : ∀ g ∈ s, QuasiMeasurePreserving (· * g⁻¹) μ μ) (hUV : μ (U \ V) = 0) :
    μ ((U * s) \ V) = 0 := by
  by_contra hne
  obtain ⟨E, hEWV, hEm, hEae⟩ :=
    (hU.mul_right.measurableSet.nullMeasurableSet.diff hV).exists_measurable_subset_ae_eq
  obtain ⟨K, hKE, hK, hKpos⟩ :=
    hEm.exists_lt_isCompact (pos_iff_ne_zero.2 ((measure_congr hEae).trans_ne hne))
  have hKWV : K ⊆ (U * s) \ V := hKE.trans hEWV
  have hKcov : K ⊆ ⋃ g : s, (· * (g : G)⁻¹) ⁻¹' U := fun x hx ↦ by
    obtain ⟨u, hu, g, hg, rfl⟩ := mem_mul.1 (hKWV hx).1
    exact mem_iUnion.2 ⟨⟨g, hg⟩, by simpa using hu⟩
  obtain ⟨t, htK⟩ := hK.elim_finite_subcover (fun g : s ↦ (· * (g : G)⁻¹) ⁻¹' U)
    (fun g ↦ hU.preimage (continuous_mul_const _)) hKcov
  have hKsub : K ⊆ ⋃ g : t, (· * ((g : s) : G)⁻¹) ⁻¹' (U \ V) := fun x hx ↦ by
    obtain ⟨g, hgt, hxgU⟩ := mem_iUnion₂.1 (htK hx)
    exact mem_iUnion.2 ⟨⟨g, hgt⟩, hxgU,
      fun hxgV ↦ (hKWV hx).2 (by simpa using hVs (mul_mem_mul hxgV g.property))⟩
  have hKzero : μ K = 0 :=
    measure_mono_null hKsub (measure_iUnion_null fun g : t ↦ (hqmp _ g.val.property).preimage_null
        hUV)
  exact hKpos.ne' hKzero

/-- For an inner regular Haar measure `μ` on a locally compact topological group `G`, if `U` is
open, `V` is `μ`-null-measurable with `V * s ⊆ V`, and `μ (U \ V) = 0`, then
`μ ((U * s) \ V) = 0`. -/
@[to_additive /-- For an inner regular additive Haar measure `μ` on a locally compact additive
topological group `G`, if `U` is open, `V` is `μ`-null-measurable with `V + s ⊆ V`, and
`μ (U \ V) = 0`, then `μ ((U + s) \ V) = 0`. -/]
theorem IsOpen.measure_mul_sdiff_eq_zero
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {μ : Measure G} [μ.IsHaarMeasure] [μ.InnerRegular]
    {U V s : Set G} (hU : IsOpen U) (hV : NullMeasurableSet V μ) (hVs : V * s ⊆ V)
    (hUV : μ (U \ V) = 0) :
    μ ((U * s) \ V) = 0 :=
  hU.measure_mul_sdiff_eq_zero_of_quasiMeasurePreserving hV hVs
    (fun g _ ↦ ⟨(continuous_mul_const g⁻¹).measurable.aemeasurable, by
      rw [Measure.map_right_mul_eq_modularCharacterFun_smul]
      exact Measure.smul_absolutelyContinuous⟩) hUV

end MulSdiff

section LocallyCompact

open Filter Function

open scoped Topology

/-- In a first-countable topological group `G` with measurable open sets and measurable
multiplication, if a left-invariant measure `μ` finite on compact sets assigns positive measure to a
compact set `K`, then `G` is locally compact. -/
@[to_additive /-- In a first-countable additive topological group `G` with measurable open sets
and measurable addition, if a left-invariant measure `μ` finite on compact sets assigns positive
measure to a compact set `K`, then `G` is locally compact. -/]
theorem IsCompact.locallyCompactSpace_of_measure_ne_zero_of_group
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [FirstCountableTopology G] [MeasurableSpace G] [OpensMeasurableSpace G] [MeasurableMul G]
    {μ : Measure G} [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ]
    {K : Set G} (hK : IsCompact K) (hμ : μ K ≠ 0) : LocallyCompactSpace G := by
  classical
  by_contra hlc
  -- Replace `K` by its closure, which is closed, compact (since `G` is regular), and has positive
  -- measure.
  set C : Set G := closure K
  have hC : IsCompact C := hK.closure
  have hC_closed : IsClosed C := isClosed_closure
  have hCμ : μ C ≠ 0 := fun h ↦ hμ (measure_mono_null subset_closure h)
  obtain ⟨U, hU⟩ := (𝓝 (1 : G)).exists_antitone_basis
  -- Outside any finite union of translates of `C * C⁻¹`, every neighbourhood `U n` of `1` has a
  -- point; otherwise that compact union would be a neighbourhood of `1`, making `G` locally
  -- compact.
  have hstep (n : ℕ) (s : Finset G) : ∃ y ∈ U n, ∀ g ∈ s, y ∉ (g * ·) '' (C * C⁻¹) := by
    by_contra! h
    have hcomp : IsCompact (⋃ g ∈ s, (g * ·) '' (C * C⁻¹)) :=
      s.isCompact_biUnion fun g _ ↦ (hC.mul hC.inv).image (continuous_const_mul g)
    have hmem : (⋃ g ∈ s, (g * ·) '' (C * C⁻¹)) ∈ 𝓝 (1 : G) :=
      Filter.mem_of_superset (hU.mem n) fun y hy ↦ by
        obtain ⟨g, hg, hyg⟩ := h y hy
        exact Set.mem_biUnion hg hyg
    exact hlc (hcomp.locallyCompactSpace_of_mem_nhds_of_group hmem)
  choose next hnextU hnextF using hstep
  -- Recursively choose `x n ∈ U n` disjoint from all earlier `x j * (C * C⁻¹)`.
  let S : ℕ → Finset G := Nat.rec ∅ fun n s ↦ insert (next n s) s
  let x : ℕ → G := fun n ↦ next n (S n)
  have hS_mono : Monotone S := monotone_nat_of_le_succ fun n ↦ Finset.subset_insert _ _
  have hxS {j n : ℕ} (hjn : j < n) : x j ∈ S n :=
    hS_mono hjn (Finset.mem_insert_self (x j) (S j))
  -- The sequence `x` converges to `1`, so `insert 1 (range x) * C` is compact.
  have hx_tendsto : Tendsto x atTop (𝓝 (1 : G)) :=
    hU.tendsto_right_iff.2 fun n _ ↦
      eventually_atTop.2 ⟨n, fun m hm ↦ hU.antitone hm (hnextU m (S m))⟩
  have hcompact : IsCompact (insert 1 (Set.range x) * C) :=
    hx_tendsto.isCompact_insert_range.mul hC
  -- The translates `x n * C` are measurable, pairwise disjoint, and lie inside that compact set.
  have hdisj : Pairwise (Disjoint on fun n ↦ (fun y ↦ (x n)⁻¹ * y) ⁻¹' C) := by
    have aux {j k : ℕ} (hjk : j < k) :
        Disjoint ((fun y ↦ (x j)⁻¹ * y) ⁻¹' C) ((fun y ↦ (x k)⁻¹ * y) ⁻¹' C) := by
      refine Set.disjoint_left.2 fun z hzj hzk ↦ hnextF k (S k) (x j) (hxS hjk) ?_
      refine ⟨((x j)⁻¹ * z) * ((x k)⁻¹ * z)⁻¹, Set.mul_mem_mul hzj (Set.inv_mem_inv.2 hzk), ?_⟩
      simp [mul_assoc, x]
    intro j k hjk
    rcases hjk.lt_or_gt with h | h
    · exact aux h
    · exact (aux h).symm
  have hmeas (n : ℕ) : MeasurableSet ((fun y ↦ (x n)⁻¹ * y) ⁻¹' C) :=
    (hC_closed.preimage (continuous_const_mul _)).measurableSet
  have hsub : (⋃ n, (fun y ↦ (x n)⁻¹ * y) ⁻¹' C) ⊆ insert 1 (Set.range x) * C :=
    Set.iUnion_subset fun n z hz ↦
      ⟨x n, Set.mem_insert_of_mem _ ⟨n, rfl⟩, (x n)⁻¹ * z, hz, mul_inv_cancel_left _ _⟩
  have hle : (∑' _ : ℕ, μ C) ≤ μ (insert 1 (Set.range x) * C) := by
    calc (∑' _ : ℕ, μ C) = ∑' n : ℕ, μ ((fun y ↦ (x n)⁻¹ * y) ⁻¹' C) := by
          simp only [measure_preimage_mul]
      _ = μ (⋃ n, (fun y ↦ (x n)⁻¹ * y) ⁻¹' C) := (measure_iUnion hdisj hmeas).symm
      _ ≤ μ (insert 1 (Set.range x) * C) := measure_mono hsub
  rw [ENNReal.tsum_const_eq_top_of_ne_zero hCμ] at hle
  exact hcompact.measure_lt_top.not_ge hle

end LocallyCompact

section CompactSpace

/-- A weakly locally compact group carrying a left-invariant measure of finite total mass that is
positive on open sets, such as a Haar probability measure, is compact. -/
@[to_additive /-- A weakly locally compact additive group carrying a left-invariant measure of
finite total mass that is positive on open sets, such as an additive Haar probability measure, is
compact. -/]
theorem MeasureTheory.Measure.compactSpace_of_isMulLeftInvariant_of_isFiniteMeasure {G : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [WeaklyLocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsOpenPosMeasure] [μ.IsMulLeftInvariant]
    [IsFiniteMeasure μ] : CompactSpace G := by
  by_contra h
  have : NoncompactSpace G := not_compactSpace_iff.mp h
  exact measure_ne_top μ univ (measure_univ_of_isMulLeftInvariant μ)

end CompactSpace

section ComplCompact

/-- In a noncompact weakly locally compact group, the complement of a set with compact closure,
such as a bounded set in a proper metric group, has infinite mass for a left-invariant measure
that is positive on open sets. -/
@[to_additive
/-- In a noncompact weakly locally compact additive group, the complement of a set with compact
closure, such as a bounded set in a proper metric additive group, has infinite mass for an
additively left-invariant measure that is positive on open sets. -/]
theorem MeasureTheory.Measure.measure_compl_eq_top_of_isCompact_closure_of_isMulLeftInvariant
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [WeaklyLocallyCompactSpace G]
    [NoncompactSpace G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsOpenPosMeasure]
    [μ.IsMulLeftInvariant] {s : Set G} (hs : IsCompact (closure s)) : μ sᶜ = ∞ := by
  -- The complements of `closure s` and of a disjoint translate of it cover the group, which has
  -- infinite mass, and the two complements have the same measure.
  obtain ⟨g, hg⟩ := exists_disjoint_smul_of_isCompact hs hs
  have h := measure_union_le (μ := μ) (closure s)ᶜ (g • closure s)ᶜ
  rw [← Set.compl_inter, hg.inter_eq, ← Set.smul_set_compl, measure_smul] at h
  have h' : μ (closure s)ᶜ = ∞ := by simpa [measure_univ_of_isMulLeftInvariant μ] using h
  exact top_unique (h'.ge.trans (measure_mono (Set.compl_subset_compl.2 subset_closure)))

end ComplCompact

namespace MeasureTheory.Measure

variable {G : Type*} [Group G] {U : Subgroup G} [MeasurableSpace U] [MeasurableMul U]
  (m : Measure U) [m.IsMulRightInvariant]

/-- For any ambient element `g`, the mass of the subgroup elements `u` with
`u * g ∈ K` is bounded by the mass of the part of `K * K⁻¹` in the subgroup. -/
theorem measure_mul_mem_le_preimage_mul_inv (K : Set G) (g : G) :
    m {u : U | u.val * g ∈ K} ≤ m ((Subtype.val : U → G) ⁻¹' (K * K⁻¹)) := by
  let A := {u : U | u.val * g ∈ K}
  rcases A.eq_empty_or_nonempty with h | ⟨w, hw⟩
  · unfold A at h
    rw [h, measure_empty]
    exact zero_le
  rw [← measure_preimage_mul_right m w⁻¹ ((Subtype.val : U → G) ⁻¹' (K * K⁻¹))]
  apply measure_mono
  intro u hu
  rw [Set.mem_preimage, Set.mem_preimage, Subgroup.coe_mul, Subgroup.coe_inv]
  have he : u.val * w.val⁻¹ = u.val * g * (w.val * g)⁻¹ := by
    rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel_right]
  rw [he]
  exact mul_mem_mul hu (inv_mem_inv.mpr hw)

end MeasureTheory.Measure
