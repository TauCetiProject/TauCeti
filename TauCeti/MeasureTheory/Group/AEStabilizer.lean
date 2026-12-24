/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.AEStabilizer
public import Mathlib.MeasureTheory.Measure.ContinuousPreimage
public import Mathlib.Topology.Algebra.Group.ClosedSubgroup
public import TauCeti.MeasureTheory.Measure.SeparableMeasure
public import TauCeti.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.Topology.ContinuousMap.Algebra

/-!
# Closure and normal cores of a.e. stabilizers

For a continuous measure-preserving action of a topological group `G` on a space `X` with a
σ-finite locally finite measure `μ` that is inner regular on sets of finite measure, the a.e.
stabilizer `MulAction.aestabilizer G μ s` of a null measurable set `s`, made of the elements `g`
with `g • s =ᵐ[μ] s`, is a closed subgroup of `G`, whatever the measure of `s`.

Mathlib's `isClosed_setOfPred_preimage_ae_eq` (Yury Kudryashov) gives this when `μ s` is finite.
Here `s` is instead tested against sets `E` of finite measure: moving the translation onto `E`
gives `μ (g • s ∩ E) = μ (s ∩ (g • ·) ⁻¹' E)`, and `g ↦ (g • ·) ⁻¹' E` is continuous in measure
(`tendsto_measure_symmDiff_preimage_nhds_zero`). So `g • s` and `s` meet every set of finite
measure in the same measure when `g` lies in the closure of the a.e. stabilizer, and σ-finiteness
then makes them a.e. equal (`TauCeti.ae_eq_of_forall_measure_inter_eq`).

Write `N A` for the normal core of the a.e. stabilizer of `A`. For an invariant measure and
arbitrary sets `A` and `B`, each element of `N A ⊔ N B` moves `A` by at most `2 * μ (A ∆ B)`
in the measure of the symmetric difference. The estimate extends to the closure of the join
for a continuous action of a topological group on an R₁ space with a locally finite Borel
measure that is inner regular on sets of finite measure. Here `A` must be null measurable with
`μ A < ∞`. No measurability assumption on `B` or σ-finiteness of `μ` is needed.

If `μ` is also separable, an uncountable family of null measurable events of finite measure
has a member `A i` that is a limit in measure of events with other indices. The estimate shows
that the intersection of the closed joins of `N (A i)` with all the other cores equals
`N (A i)`. The flow selection argument uses this intersection property on tangent spaces to
choose one direction that tests invariance of events under the group.

## Main results

* `MeasureTheory.NullMeasurableSet.tendsto_measure_symmDiff_preimage_smul` gives
  continuity in measure of preimages under translations.
* `MeasureTheory.Measure.measure_symmDiff_preimage_mul_mul_smul_of_mem_aestabilizer` and
  `MeasureTheory.Measure.measure_symmDiff_preimage_add_add_vadd_of_mem_addAestabilizer`
  show that the measure of the symmetric difference is constant on double cosets.
* `MeasureTheory.NullMeasurableSet.mem_aestabilizer_of_tendsto_mul_mul` and
  `MeasureTheory.NullMeasurableSet.mem_addAestabilizer_of_tendsto_add_add` put a limit
  of such double cosets in the a.e. stabilizer when the middle factors tend to the identity.
* `TauCeti.measure_smul_inter_eq_of_mem_closure_aestabilizer` and
  `TauCeti.measure_vadd_inter_eq_of_mem_closure_aestabilizer` preserve measures of intersections
  with sets of finite measure for elements of the closure of the a.e. stabilizer.
* `TauCeti.isClosed_aestabilizer` and `TauCeti.isClosed_addAestabilizer` give closedness of
  the a.e. stabilizer of a null measurable set.
* `TauCeti.inv_mem_aestabilizer_iff` and `TauCeti.neg_mem_addAestabilizer_iff` characterize
  membership of an inverse or a negative by almost everywhere equality of preimages.
* `TauCeti.measure_symmDiff_preimage_smul_le_of_mem_sup_normalCore` and
  `TauCeti.measure_symmDiff_preimage_vadd_le_of_mem_sup_normalCore` bound the change in `A`
  for elements of the join of two normal cores.
* `TauCeti.measure_symmDiff_preimage_smul_le_of_mem_topologicalClosure_sup_normalCore` and
  `TauCeti.measure_symmDiff_preimage_vadd_le_of_mem_topologicalClosure_sup_normalCore` extend
  the bound to the closure of the join.
* `TauCeti.exists_forall_mem_normalCore_aestabilizer_of_mem_topologicalClosure_sup` and
  `TauCeti.exists_forall_mem_normalCore_addAestabilizer_of_mem_topologicalClosure_sup` detect
  membership in one normal core from membership in its closed joins with the other cores.
-/

public section

open Filter Set MeasureTheory Measure Topology
open scoped Pointwise ENNReal symmDiff

namespace TauCeti

section Closed

variable {G X : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace X] [R1Space X] [MeasurableSpace X] [BorelSpace X]
  [MulAction G X] [ContinuousSMul G X]
  {μ : Measure X} [SMulInvariantMeasure G X μ] [μ.InnerRegularCompactLTTop]
  [IsLocallyFiniteMeasure μ]

/-- For a null measurable set of finite measure, the preimages under convergent
translations converge in measure to the preimage under the limit translation. -/
@[to_additive
  /-- For a null measurable set of finite measure, the preimages under convergent
  additive translations converge in measure to the preimage under the limit translation. -/]
theorem _root_.MeasureTheory.NullMeasurableSet.tendsto_measure_symmDiff_preimage_smul
    {A : Set X} (hA : NullMeasurableSet A μ) (hf : μ A ≠ ∞) {ι : Type*} {l : Filter ι}
    {g : ι → G} {b : G} (hg : Tendsto g l (𝓝 b)) :
    Tendsto (fun i ↦ μ (((g i • ·) ⁻¹' A) ∆ ((b • ·) ⁻¹' A))) l (𝓝 0) := by
  exact tendsto_measure_symmDiff_preimage_nhds_zero (hg.smul_const (ContinuousMap.id X))
    (.of_forall fun i ↦ measurePreserving_smul (g i) μ) (measurePreserving_smul b μ) hA hf

/-- If `g` lies in the closure of the a.e. stabilizer of `s`, then `g • s` and `s` meet every
set of finite measure in the same measure. This holds even when `s` has infinite measure. -/
@[to_additive /-- If `g` lies in the closure of the additive a.e. stabilizer of `s`, then
`g +ᵥ s` and `s` meet every set of finite measure in the same measure. This holds even when `s`
has infinite measure. -/]
theorem measure_smul_inter_eq_of_mem_closure_aestabilizer {s E : Set X} {g : G}
    (hg : g ∈ closure (MulAction.aestabilizer G μ s : Set G)) (hE : NullMeasurableSet E μ)
    (hμE : μ E ≠ ∞) : μ (g • s ∩ E) = μ (s ∩ E) := by
  -- Move the translation from `s` onto the finite-measure set `E`.
  have key (h : G) : μ (h • s ∩ E) = μ (s ∩ (h • ·) ⁻¹' E) := by
    rw [preimage_smul]
    exact (measure_inter_inv_smul μ h s E).symm
  -- Moving `E` changes the measure of `s ∩ E` by at most that of the symmetric difference.
  have le_add (A B : Set X) : μ (s ∩ A) ≤ μ (s ∩ B) + μ (A ∆ B) := by
    refine (measure_mono ?_).trans (measure_union_le _ _)
    rintro x ⟨hxs, hxA⟩
    by_cases hxB : x ∈ B
    · exact Or.inl ⟨hxs, hxB⟩
    · exact Or.inr (mem_symmDiff.2 (Or.inl ⟨hxA, hxB⟩))
  -- The preimages of `E` under the translations depend continuously on the translation.
  have hF := hE.tendsto_measure_symmDiff_preimage_smul hμE (tendsto_id (x := 𝓝 g))
  -- For every `ε > 0` there is an element of the a.e. stabilizer moving `E` by less than `ε`.
  have approx (ε : ℝ≥0∞) (hε : 0 < ε) : ∃ h ∈ MulAction.aestabilizer G μ s,
      μ (((h • ·) ⁻¹' E) ∆ ((g • ·) ⁻¹' E)) < ε :=
    ((mem_closure_iff_frequently.1 hg).and_eventually (hF.eventually (gt_mem_nhds hε))).exists
  -- On the a.e. stabilizer the translated measure is `μ (s ∩ E)`.
  have hstab {h : G} (hh : h ∈ MulAction.aestabilizer G μ s) :
      μ (s ∩ (h • ·) ⁻¹' E) = μ (s ∩ E) := by
    rw [← key]
    exact measure_congr ((MulAction.mem_aestabilizer.1 hh).inter (.refl _ _ : E =ᵐ[μ] E))
  rw [key]
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_)
    (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_)
  · obtain ⟨h, hh, hlt⟩ := approx ε (by exact_mod_cast hε)
    calc μ (s ∩ (g • ·) ⁻¹' E)
        ≤ μ (s ∩ (h • ·) ⁻¹' E) + μ (((g • ·) ⁻¹' E) ∆ ((h • ·) ⁻¹' E)) := le_add _ _
      _ ≤ μ (s ∩ E) + ε := by
        rw [hstab hh, symmDiff_comm]
        gcongr
  · obtain ⟨h, hh, hlt⟩ := approx ε (by exact_mod_cast hε)
    calc μ (s ∩ E) = μ (s ∩ (h • ·) ⁻¹' E) := (hstab hh).symm
      _ ≤ μ (s ∩ (g • ·) ⁻¹' E) + μ (((h • ·) ⁻¹' E) ∆ ((g • ·) ⁻¹' E)) := le_add _ _
      _ ≤ μ (s ∩ (g • ·) ⁻¹' E) + ε := by gcongr

/-- **The a.e. stabilizer of a set is closed.** For a continuous measure-preserving action of a
topological group on an R₁ space with a σ-finite locally finite measure that is inner regular on
sets of finite measure, the elements `g` with `g • s =ᵐ[μ] s` form a closed subgroup. The set `s`
may have infinite measure; compare `isClosed_setOfPred_preimage_ae_eq`, which needs `μ s ≠ ∞`. -/
@[to_additive isClosed_addAestabilizer /-- **The additive a.e. stabilizer of a set is closed.**
For a continuous measure-preserving additive action of a topological additive group on an R₁ space
with a σ-finite locally finite measure that is inner regular on sets of finite measure, the
elements `g` with `g +ᵥ s =ᵐ[μ] s` form a closed subgroup, whatever the measure of `s`. -/]
theorem isClosed_aestabilizer [SigmaFinite μ] {s : Set X} (hs : NullMeasurableSet s μ) :
    IsClosed (MulAction.aestabilizer G μ s : Set G) := by
  refine closure_subset_iff_isClosed.1 fun g hg ↦ ?_
  exact ae_eq_of_forall_measure_inter_eq (hs.smul g) hs fun E hE hμE ↦
    measure_smul_inter_eq_of_mem_closure_aestabilizer hg hE hμE

end Closed

open MulAction

variable {G X : Type*} [Group G] [MeasurableSpace X] [MulAction G X]
  {μ : Measure X} [SMulInvariantMeasure G X μ]

/-- The inverse belongs to the a.e. stabilizer exactly when the preimage agrees with the
original set almost everywhere. -/
@[to_additive neg_mem_addAestabilizer_iff
  /-- The negative belongs to the additive a.e. stabilizer if and only if the preimage
  agrees with the set almost everywhere. -/]
theorem inv_mem_aestabilizer_iff {g : G} {A : Set X} :
    g⁻¹ ∈ aestabilizer G μ A ↔ (g • ·) ⁻¹' A =ᵐ[μ] A := by
  rw [mem_aestabilizer, preimage_smul]

/-- Multiplication on either side by an element of the a.e. stabilizer of `A`
preserves the measure of the symmetric difference of `A` and its preimage. -/
@[to_additive measure_symmDiff_preimage_add_add_vadd_of_mem_addAestabilizer
  /-- Addition on either side by an element of the additive a.e. stabilizer of `A`
  preserves the measure of the symmetric difference of `A` and its preimage. -/]
theorem _root_.MeasureTheory.Measure.measure_symmDiff_preimage_mul_mul_smul_of_mem_aestabilizer
    (μ : Measure X) [SMulInvariantMeasure G X μ] {A : Set X} {u v : G}
    (hu : u ∈ aestabilizer G μ A) (hv : v ∈ aestabilizer G μ A) (g : G) :
    μ ((((u * g * v) • ·) ⁻¹' A) ∆ A) = μ (((g • ·) ⁻¹' A) ∆ A) := by
  rw [preimage_smul, preimage_smul, mul_inv_rev, mul_inv_rev, mul_smul, mul_smul,
    measure_inv_smul_symmDiff μ v]
  have hu' : u⁻¹ • A =ᵐ[μ] A := mem_aestabilizer.mp (Subgroup.inv_mem _ hu)
  exact measure_congr (ae_eq_set_symmDiff ((smul_set_ae_eq g⁻¹).mpr hu')
    (mem_aestabilizer.mp hv))

/-- For arbitrary sets `A` and `B`, each element of the join of the normal cores of their
a.e. stabilizers moves `A` by at most `2 * μ (A ∆ B)` in symmetric difference. -/
@[to_additive
  /-- For arbitrary sets `A` and `B`, each element of the join of the normal cores of their
  additive a.e. stabilizers moves `A` by at most `2 * μ (A ∆ B)` in symmetric difference. -/]
theorem measure_symmDiff_preimage_smul_le_of_mem_sup_normalCore {A B : Set X} {g : G}
    (hg : g ∈ (aestabilizer G μ A).normalCore ⊔ (aestabilizer G μ B).normalCore) :
    μ (((g • ·) ⁻¹' A) ∆ A) ≤ μ (A ∆ B) + μ (A ∆ B) := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Subgroup.mem_sup_of_normal_left.mp hg
  have hpre {x : G} {S : Set X} (hx : x ∈ (aestabilizer G μ S).normalCore) :
      (x • ·) ⁻¹' S =ᵐ[μ] S :=
    inv_mem_aestabilizer_iff.mp (Subgroup.inv_mem _ (Subgroup.normalCore_le _ hx))
  have h : (b • ·) ⁻¹' ((a • ·) ⁻¹' A) =ᵐ[μ] (b • ·) ⁻¹' A :=
    tendsto_smul_ae μ b (hpre ha)
  have he : ((a * b) • ·) ⁻¹' A = (b • ·) ⁻¹' ((a • ·) ⁻¹' A) := by
    ext x
    simp only [mem_preimage, mul_smul]
  rw [he, measure_congr (ae_eq_set_symmDiff h (s' := A) .rfl)]
  refine (measure_symmDiff_le _ B _).trans (add_le_add ?_ ?_)
  · rw [measure_congr (ae_eq_set_symmDiff (s := (b • ·) ⁻¹' A) .rfl (hpre hb).symm),
      ← preimage_symmDiff]
    exact (measure_preimage_smul μ b _).le
  · rw [symmDiff_comm]

variable [TopologicalSpace G] [TopologicalSpace X] [R1Space X]
  [BorelSpace X] [ContinuousSMul G X] [μ.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure μ]

/-- Let `A` be a null measurable event of finite measure. Suppose `g i` tends to the
identity and both outer factors eventually preserve `A` almost everywhere.
If `u i * g i * v i` tends to `b`, then `b` preserves `A` almost everywhere. -/
@[to_additive mem_addAestabilizer_of_tendsto_add_add
  /-- Suppose `g i` tends to zero and the outer terms eventually preserve the null
  measurable set `A` of finite measure almost everywhere. If `u i + g i + v i` tends
  to `b`, then `b` preserves `A` almost everywhere. -/]
theorem _root_.MeasureTheory.NullMeasurableSet.mem_aestabilizer_of_tendsto_mul_mul
    {ι : Type*} {l : Filter ι} [l.NeBot] {g u v : ι → G} {b : G} {A : Set X}
    (hA : NullMeasurableSet A μ) (hf : μ A ≠ ∞) (hg : Tendsto g l (𝓝 1))
    (hu : ∀ᶠ i in l, u i ∈ aestabilizer G μ A) (hv : ∀ᶠ i in l, v i ∈ aestabilizer G μ A)
    (ht : Tendsto (fun i ↦ u i * g i * v i) l (𝓝 b)) : b ∈ aestabilizer G μ A := by
  have h₁ := hA.tendsto_measure_symmDiff_preimage_smul hf ht
  have h₂ := hA.tendsto_measure_symmDiff_preimage_smul hf hg
  simp only [one_smul, Set.preimage_id'] at h₂
  have hsum := h₁.add h₂
  rw [add_zero] at hsum
  apply (Subgroup.inv_mem_iff _).mp
  rw [inv_mem_aestabilizer_iff, ← measure_symmDiff_eq_zero_iff]
  apply nonpos_iff_eq_zero.mp
  apply ge_of_tendsto hsum
  filter_upwards [hu, hv] with i hi hj
  rw [← μ.measure_symmDiff_preimage_mul_mul_smul_of_mem_aestabilizer hi hj (g i),
    symmDiff_comm _ ((b • ·) ⁻¹' A)]
  exact measure_symmDiff_le _ _ _

variable [IsTopologicalGroup G]

/-- Let `A` be null measurable with `μ A < ∞` and let `B` be any set. Each element of the
closure of the join of the normal cores of their a.e. stabilizers moves `A` by at most
`2 * μ (A ∆ B)` in symmetric difference. -/
@[to_additive
  /-- Let `A` be null measurable with `μ A < ∞` and let `B` be any set. Each element of the
  closure of the join of the normal cores of their additive a.e. stabilizers moves `A`
  by at most `2 * μ (A ∆ B)` in symmetric difference. -/]
theorem measure_symmDiff_preimage_smul_le_of_mem_topologicalClosure_sup_normalCore
    {A B : Set X} (hfin : μ A ≠ ∞) (hA : NullMeasurableSet A μ) {g : G}
    (hg : g ∈ ((aestabilizer G μ A).normalCore ⊔
      (aestabilizer G μ B).normalCore).topologicalClosure) :
    μ (((g • ·) ⁻¹' A) ∆ A) ≤ μ (A ∆ B) + μ (A ∆ B) := by
  let S : Set G := ↑((aestabilizer G μ A).normalCore ⊔ (aestabilizer G μ B).normalCore)
  have : (𝓝[S] g).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hg
  have hlim := hA.tendsto_measure_symmDiff_preimage_smul hfin
    (tendsto_id'.mpr (nhdsWithin_le_nhds : 𝓝[S] g ≤ 𝓝 g))
  have hs := hlim.add (tendsto_const_nhds (x := μ (A ∆ B) + μ (A ∆ B)))
  rw [zero_add] at hs
  apply ge_of_tendsto hs
  filter_upwards [self_mem_nhdsWithin] with b hb
  refine (measure_symmDiff_le _ ((b • ·) ⁻¹' A) _).trans ?_
  rw [symmDiff_comm _ ((b • ·) ⁻¹' A)]
  exact add_le_add le_rfl (measure_symmDiff_preimage_smul_le_of_mem_sup_normalCore hb)

attribute [local instance] Subgroup.is_normal_topologicalClosure

/-- One event in an uncountable family detects membership in its own normal core
from membership in all pairwise closed joins with that core. -/
@[to_additive exists_forall_mem_normalCore_addAestabilizer_of_mem_topologicalClosure_sup
  /-- One event in an uncountable family detects membership in its additive normal core
  from membership in closed joins. -/]
theorem exists_forall_mem_normalCore_aestabilizer_of_mem_topologicalClosure_sup
    [MeasureTheory.IsSeparable μ] {ι : Type*} [Uncountable ι] {A : ι → Set X}
    (hA : ∀ t, NullMeasurableSet (A t) μ) (hfin : ∀ t, μ (A t) ≠ ∞) :
    ∃ i : ι, ∀ g : G, (∀ j : ι, j ≠ i →
      g ∈ ((aestabilizer G μ (A i)).normalCore ⊔
        (aestabilizer G μ (A j)).normalCore).topologicalClosure) →
      g ∈ (aestabilizer G μ (A i)).normalCore := by
  obtain ⟨i, j, hj, ht⟩ := exists_tendsto_measure_symmDiff_of_isSeparable hA hfin
  refine ⟨i, ?_⟩
  intro g hg a
  apply (Subgroup.inv_mem_iff _).mp
  rw [inv_mem_aestabilizer_iff, ← measure_symmDiff_eq_zero_iff]
  have hs := ht.add ht
  rw [add_zero] at hs
  apply nonpos_iff_eq_zero.mp
  apply ge_of_tendsto hs
  filter_upwards with n
  exact measure_symmDiff_preimage_smul_le_of_mem_topologicalClosure_sup_normalCore
    (hfin i) (hA i) (Subgroup.Normal.conj_mem _ (hg _ (hj n)) a)

end TauCeti
