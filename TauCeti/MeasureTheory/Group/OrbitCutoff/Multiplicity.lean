/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupAction.Orbit.Weight
public import TauCeti.MeasureTheory.Group.OrbitCutoff.Basic
import Mathlib.MeasureTheory.Group.Measure

/-!
# Orbit cutoffs from coset multiplicities

For a set stable under a subgroup `K`, the elements sending a point into the set form a
union of right `K`-cosets. For a right invariant measure these cosets have equal measure.
Dividing the indicator of the set by the measure of `K` and the orbit multiplicity therefore
normalizes the orbit integral to one wherever the cover has finite nonzero multiplicity.
The weight is zero for infinite multiplicity, and the quotient integral formula allows such
orbits provided the integrand vanishes on them.

This is the cutoff used in `New.Grading.exists_integral_eq_sum_over_cut` in
[lsernau/grh-lean, `New/UpperBound/Seesaw/IntegralAsCosetSum.lean`][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Seesaw/IntegralAsCosetSum.lean
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace Subgroup

variable {H X : Type*} [Group H] [MulAction H X] [MeasurableSpace H]

/-- The inverse-volume weight on a cut. At a point of `T` with nonzero orbit multiplicity
this is the reciprocal of the volume of `K` times the multiplicity, and it is zero elsewhere. -/
noncomputable def orbitWeightCutoff (K : Subgroup H) (ν : Measure H) (T : Set X) : X → ℝ≥0∞ :=
  T.indicator fun y ↦ if K.orbitWeight T y = 0 then 0 else (ν K * ↑(K.orbitWeight T y))⁻¹

open Classical in
/-- The cutoff is supported on the cut and vanishes when the multiplicity is zero. -/
theorem orbitWeightCutoff_apply (K : Subgroup H) (ν : Measure H) (T : Set X) (x : X) :
    K.orbitWeightCutoff ν T x =
      if x ∈ T ∧ K.orbitWeight T x ≠ 0 then (ν K * ↑(K.orbitWeight T x))⁻¹ else 0 := by
  by_cases hx : x ∈ T <;> by_cases hw : K.orbitWeight T x = 0 <;>
    simp [orbitWeightCutoff, hx, hw]

/-- The weight vanishes off the cut. -/
@[simp] theorem orbitWeightCutoff_of_notMem (K : Subgroup H) (ν : Measure H) {T : Set X} {x : X}
    (hx : x ∉ T) : K.orbitWeightCutoff ν T x = 0 := by
  simp [orbitWeightCutoff_apply, hx]

omit [MeasurableSpace H] in
/-- The fibre of the right-coset projection is a right translate of the subgroup. -/
private theorem preimage_mk_rightRel_singleton (K : Subgroup H)
    (c : Quotient (QuotientGroup.rightRel K)) :
    Quotient.mk (QuotientGroup.rightRel K) ⁻¹' {c} = (· * c.out⁻¹) ⁻¹' (K : Set H) := by
  ext g
  simp only [mem_preimage, mem_singleton_iff]
  let q := Quotient.mk (QuotientGroup.rightRel K)
  change q g = c ↔ g * c.out⁻¹ ∈ K
  calc
    q g = c ↔ q c.out = q g := by simp only [q, Quotient.out_eq, eq_comm]
    _ ↔ g * c.out⁻¹ ∈ K := Quotient.eq'.trans QuotientGroup.rightRel_apply

variable [MeasurableMul H]

/-- The measure of the elements sending `x` into a `K`-stable set is the measure of `K`
times the number of right cosets doing so, when that number is finite. -/
theorem measure_smul_mem_eq_mul_orbitWeight (K : Subgroup H) (ν : Measure H)
    [ν.IsMulRightInvariant] (hK : MeasurableSet (K : Set H)) {T : Set X}
    (hT : ∀ k ∈ K, ∀ y ∈ T, k • y ∈ T) (x : X) (hfin : (K.orbitWeightCosets T x).Finite) :
    ν {g | g • x ∈ T} = ν K * K.orbitWeight T x := by
  classical
  let q : H → Quotient (QuotientGroup.rightRel K) := Quotient.mk _
  have hpre : q ⁻¹' K.orbitWeightCosets T x = {g | g • x ∈ T} :=
    Set.ext fun _ ↦ K.mk_mem_orbitWeightCosets_iff hT
  rw [← hpre, ← tsum_measure_preimage_singleton hfin.countable
    (fun c _ ↦ preimage_mk_rightRel_singleton K c ▸ hK.preimage (measurable_mul_const _))]
  let := hfin.fintype
  simp only [q, preimage_mk_rightRel_singleton, measure_preimage_mul_right, tsum_fintype,
    Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
    ← orbitWeight_def, nsmul_eq_mul, mul_comm]

/-- Infinitely many contributing cosets of positive volume give infinite orbit-preimage measure. -/
private theorem measure_smul_mem_eq_top_of_infinite_orbitWeightCosets
    (K : Subgroup H) (ν : Measure H) [ν.IsMulRightInvariant] (hK : MeasurableSet (K : Set H))
    (hν₀ : ν K ≠ 0) {T : Set X} (hT : ∀ k ∈ K, ∀ y ∈ T, k • y ∈ T) (x : X)
    (hinf : (K.orbitWeightCosets T x).Infinite) : ν {g | g • x ∈ T} = ∞ := by
  let q := Quotient.mk (QuotientGroup.rightRel K)
  let A (c : K.orbitWeightCosets T x) := q ⁻¹' {c.val}
  have hA (c : K.orbitWeightCosets T x) : MeasurableSet (A c) := by
    simpa only [A, q, preimage_mk_rightRel_singleton] using
      hK.preimage (measurable_mul_const c.val.out⁻¹)
  have := hinf.to_subtype
  refine top_le_iff.mp ?_
  calc
    ∞ = ∑' c : K.orbitWeightCosets T x, ν (A c) := by
      simpa only [A, q, preimage_mk_rightRel_singleton, measure_preimage_mul_right] using
        (ENNReal.tsum_const_eq_top_of_ne_zero (α := K.orbitWeightCosets T x) hν₀).symm
    _ ≤ ν (⋃ c, A c) := tsum_meas_le_meas_iUnion_of_disjoint ν hA fun c d hcd ↦
      Set.pairwiseDisjoint_fiber q _ c.property d.property (Subtype.val_injective.ne hcd)
    _ ≤ ν {g | g • x ∈ T} := measure_mono (iUnion_subset fun c g hg ↦ by
      have hc : q g ∈ K.orbitWeightCosets T x := (mem_singleton_iff.mp hg).symm ▸ c.property
      exact (K.mk_mem_orbitWeightCosets_iff hT).mp hc)

/-- The normalized weight has orbit integral one wherever the multiplicity is nonzero. At zero
multiplicity (including an infinite coset count), the orbit integral is zero. -/
theorem lintegral_orbitWeight_cutoff (K : Subgroup H) (ν : Measure H)
    [ν.IsMulRightInvariant] (hK : MeasurableSet (K : Set H)) (hν₀ : ν K ≠ 0)
    (hνtop : ν K ≠ ∞) [MeasurableSpace X] [MeasurableSMul₂ H X] {T : Set X}
    (hTm : MeasurableSet T) (hT : ∀ k ∈ K, ∀ y ∈ T, k • y ∈ T) (x : X) :
    (∫⁻ g, K.orbitWeightCutoff ν T (g • x) ∂ν) =
      if K.orbitWeight T x = 0 then 0 else 1 := by
  classical
  have heq : (fun g : H ↦ K.orbitWeightCutoff ν T (g • x)) =
      {g : H | g • x ∈ T}.indicator (fun _ ↦ if K.orbitWeight T x = 0 then 0
        else (ν K * (K.orbitWeight T x : ℝ≥0∞))⁻¹) := by
    funext g
    by_cases hg : g • x ∈ T <;> simp [orbitWeightCutoff_apply, hg, K.orbitWeight_smul]
  have hm : MeasurableSet {g : H | g • x ∈ T} :=
    hTm.preimage (measurable_id.smul_const x)
  rw [heq, lintegral_indicator_const hm]
  split_ifs with h
  · exact zero_mul _
  · have hfin : (K.orbitWeightCosets T x).Finite :=
      Set.finite_of_ncard_ne_zero (by simpa only [← orbitWeight_def] using h)
    rw [K.measure_smul_mem_eq_mul_orbitWeight ν hK hT x hfin, ENNReal.inv_mul_cancel]
    · exact mul_ne_zero hν₀ (by exact_mod_cast h)
    · exact ENNReal.mul_ne_top hνtop (ENNReal.natCast_ne_top _)

/-- When the subgroup has positive measure, the weight of a measurable stable cut is
measurable: on the cut it is the reciprocal of the orbit-preimage measure. -/
theorem measurable_orbitWeightCutoff (K : Subgroup H) (ν : Measure H) [SFinite ν]
    [ν.IsMulRightInvariant] (hK : MeasurableSet (K : Set H)) (hν₀ : ν K ≠ 0)
    [MeasurableSpace X] [MeasurableSMul₂ H X] {T : Set X} (hTm : MeasurableSet T)
    (hT : ∀ k ∈ K, ∀ y ∈ T, k • y ∈ T) :
    Measurable (K.orbitWeightCutoff ν T) := by
  classical
  let m : X → ℝ≥0∞ := fun x ↦ ν {g | g • x ∈ T}
  have hm : Measurable m := by
    have h : Measurable fun p : X × H ↦ T.indicator (fun _ ↦ (1 : ℝ≥0∞)) (p.2 • p.1) :=
      (measurable_const.indicator hTm).comp (measurable_snd.smul measurable_fst)
    convert h.lintegral_prod_right' (ν := ν) using 1
    ext x
    have hx : MeasurableSet {g : H | g • x ∈ T} := hTm.preimage (measurable_id.smul_const x)
    exact (lintegral_indicator_one hx).symm
  convert hm.inv.indicator hTm using 1
  ext x
  by_cases hx : x ∈ T
  · by_cases hfin : (K.orbitWeightCosets T x).Finite
    · have hmass : m x = ν K * K.orbitWeight T x :=
        K.measure_smul_mem_eq_mul_orbitWeight ν hK hT x hfin
      simp [orbitWeightCutoff_apply, hx, hmass, (K.orbitWeight_pos hx hfin).ne']
    · have hmass : m x = ∞ := measure_smul_mem_eq_top_of_infinite_orbitWeightCosets K ν hK hν₀
        hT x hfin
      have hw : K.orbitWeight T x = 0 := K.orbitWeight_def.trans (Set.Infinite.ncard hfin)
      simp [orbitWeightCutoff_apply, hx, hw, hmass]
  · simp [hx]

/-- Integrate an invariant function by weighting its restriction to a measurable stable cut by
inverse coset multiplicities. The function must vanish on orbits with zero or infinitely many
contributing cosets. A pre-existing orbit cutoff is used only on those orbits. -/
theorem integral_cutoffMeasure_eq_integral_orbitWeightCutoff
    (K : Subgroup H) (ν : Measure H) [SFinite ν] [MeasurableInv H] [ν.IsInvInvariant]
    [ν.IsMulRightInvariant] (hK : MeasurableSet (K : Set H)) (hν₀ : ν K ≠ 0) (hνtop : ν K ≠ ∞)
    [MeasurableSpace X] [MeasurableSMul₂ H X] [HasOrbitCutoff ν X] (μ : Measure X) [SFinite μ]
    [SMulInvariantMeasure H X μ] {T : Set X} (hTm : MeasurableSet T)
    (hT : ∀ k ∈ K, ∀ y ∈ T, k • y ∈ T)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {F : X → E} (hF : Measurable F) (hFinv : ∀ (g : H) (x : X), F (g • x) = F x)
    (hFzero : ∀ x, K.orbitWeight T x = 0 → F x = 0) :
    ∫ x, F x ∂ν.cutoffMeasure μ = ∫ x in T, (K.orbitWeightCutoff ν T x).toReal • F x ∂μ := by
  classical
  let w := K.orbitWeightCutoff ν T
  have hw : Measurable w := K.measurable_orbitWeightCutoff ν hK hν₀ hTm hT
  have hm : Measurable fun x ↦ ∫⁻ g, w (g • x) ∂ν :=
    (hw.comp (measurable_snd.smul measurable_fst)).lintegral_prod_right'
  let U := {x | K.orbitWeight T x = 0}
  have hU : MeasurableSet U := by
    have heq : U = {x | (∫⁻ g, w (g • x) ∂ν) = 0} := by
      ext x
      simp [U, w, K.lintegral_orbitWeight_cutoff ν hK hν₀ hνtop hTm hT x]
    rw [heq]
    exact measurableSet_eq_fun hm measurable_const
  let β := U.piecewise ν.orbitCutoff w
  have hβ : IsOrbitCutoff ν β := by
    refine ⟨(ν.isOrbitCutoff_orbitCutoff.measurable).piecewise hU hw, fun x ↦ ?_⟩
    by_cases hx : K.orbitWeight T x = 0
    · simpa [β, U, hx, K.orbitWeight_smul] using ν.isOrbitCutoff_orbitCutoff.lintegral_smul x
    · simpa [β, U, hx, K.orbitWeight_smul, w] using
        K.lintegral_orbitWeight_cutoff ν hK hν₀ hνtop hTm hT x
  rw [hβ.integral_cutoffMeasure hF hFinv, ← integral_indicator hTm]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  by_cases hx : K.orbitWeight T x = 0
  · by_cases ht : x ∈ T <;> simp [ht, hFzero x hx]
  · by_cases ht : x ∈ T <;> simp [β, U, hx, w, orbitWeightCutoff_apply, ht]

end Subgroup
