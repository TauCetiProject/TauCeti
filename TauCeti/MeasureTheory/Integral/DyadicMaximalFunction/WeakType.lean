/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.DyadicMaximalFunction.DyadicSystem
import TauCeti.MeasureTheory.Covering.DyadicCubes.Average
import Mathlib.Order.Int.LeastGreatest

/-!
# Maximal cubes and the weak type inequality for a dyadic system

The dyadic maximal operator of any dyadic system satisfies the sharp weak type estimate
`t ν {M_𝒟 f > t} ≤ ∫_{M_𝒟 f > t} ‖f‖ₑ dν` for **every** measure `ν`.
This localized form is useful when integrating in the height to get strong type estimates.

The stopping cubes are indexed by level and centre, as in the Euclidean
`TauCeti.calderonZygmundCubes` of `TauCeti.MeasureTheory.Integral.CalderonZygmund.Decomposition`.
Here the scale decreases as the level increases. We allow a set of admissible levels so that
we can start at a fixed coarse level and then exhaust all levels. This avoids assuming that
averages decay along ancestors. Even a constant function on a bounded space may exceed the
threshold at every level, leaving no maximal cube.
For a doubling measure and a function of finite integral, the global stopping cubes do cover
the superlevel set whenever the height exceeds the global average.
The almost everywhere lower bound follows the truncation argument of
`TauCeti.ae_enorm_le_dyadicMaximalFunction` for Euclidean cubes.

## References

* E. Stein, *Harmonic Analysis*, Chapter I.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace TauCeti.DyadicSystem

variable {X F : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ ν : Measure X}
  (𝒟 : DyadicSystem X μ) [ENorm F] {g : X → ℝ≥0∞} {t : ℝ≥0∞} {s : Set ℤ}

/-- The **Calderón–Zygmund cubes** at height `t` among levels in `s`. Their averages exceed
`t`, and no ancestor at a strictly coarser admissible level has this property. This selects
the coarsest occurrence even if a cube repeats at several levels. -/
def calderonZygmundCubes (ν : Measure X) (g : X → ℝ≥0∞) (t : ℝ≥0∞) (s : Set ℤ) :
    Set (Σ k, 𝒟.centers k) :=
  {q | q.1 ∈ s ∧ t < ⨍⁻ y in 𝒟.cube q.1 q.2, g y ∂ν ∧
    ∀ k ∈ s, k < q.1 → ∀ z, 𝒟.cube q.1 q.2 ⊆ 𝒟.cube k z → ⨍⁻ y in 𝒟.cube k z, g y ∂ν ≤ t}

variable {𝒟} {q : Σ k, 𝒟.centers k}

/-- Characterization by the average and all coarser admissible ancestors. -/
theorem mem_calderonZygmundCubes :
    q ∈ 𝒟.calderonZygmundCubes ν g t s ↔
      q.1 ∈ s ∧ t < ⨍⁻ y in 𝒟.cube q.1 q.2, g y ∂ν ∧
        ∀ k ∈ s, k < q.1 → ∀ z, 𝒟.cube q.1 q.2 ⊆ 𝒟.cube k z →
          ⨍⁻ y in 𝒟.cube k z, g y ∂ν ≤ t :=
  Iff.rfl

/-- The index type for summation over the stopping cubes is countable. -/
instance (𝒟 : DyadicSystem X μ) (ν : Measure X) (g : X → ℝ≥0∞) (t : ℝ≥0∞) (s : Set ℤ) :
    Countable (𝒟.calderonZygmundCubes ν g t s) := by
  have (k : ℤ) : Countable (𝒟.centers k) := (𝒟.countable_centers k).to_subtype
  infer_instance

/-- A stopping cube has finite measure, since its lower average is positive. -/
theorem measure_cube_ne_top_of_mem_calderonZygmundCubes
    (hq : q ∈ 𝒟.calderonZygmundCubes ν g t s) : ν (𝒟.cube q.1 q.2) ≠ ∞ := by
  intro h
  have ht := (mem_calderonZygmundCubes.1 hq).2.1
  rw [setLAverage_eq, h, ENNReal.div_top] at ht
  exact ENNReal.not_lt_zero ht

/-- The exceptional set covered by the stopping cubes is measurable. -/
theorem measurableSet_biUnion_calderonZygmundCubes :
    MeasurableSet (⋃ q ∈ 𝒟.calderonZygmundCubes ν g t s, 𝒟.cube q.1 q.2) :=
  .biUnion (to_countable (𝒟.calderonZygmundCubes ν g t s))
    fun q _ ↦ 𝒟.measurableSet_cube q.1 q.2

/-- At a given point, a stopping cube is characterized by the first admissible level where
the average exceeds the threshold. -/
theorem mem_calderonZygmundCubes_iff_isLeast {x : X} (hx : x ∈ 𝒟.cube q.1 q.2) :
    q ∈ 𝒟.calderonZygmundCubes ν g t s ↔
      IsLeast {k | k ∈ s ∧ t < ⨍⁻ y in 𝒟.cube k (𝒟.centerOf k x), g y ∂ν} q.1 := by
  rw [mem_calderonZygmundCubes]
  have hz := 𝒟.mem_cube_iff_eq_centerOf.1 hx
  constructor
  · rintro ⟨hs, ht, h⟩
    refine ⟨⟨hs, by rwa [← hz]⟩, fun k hk ↦ le_of_not_gt fun hlt ↦ ?_⟩
    exact hk.2.not_ge (h k hk.1 hlt _ (hz.symm ▸ 𝒟.cube_centerOf_subset_cube_centerOf hlt.le x))
  · rintro ⟨⟨hs, ht⟩, h⟩
    refine ⟨hs, by rwa [hz], fun k hk hlt z hsub ↦ ?_⟩
    rw [𝒟.mem_cube_iff_eq_centerOf.1 (hsub hx)]
    exact le_of_not_gt fun hgt ↦ hlt.not_ge (h ⟨hk, hgt⟩)

/-- The stopping cubes are pairwise disjoint, even as indexed sets. -/
theorem pairwiseDisjoint_calderonZygmundCubes :
    (𝒟.calderonZygmundCubes ν g t s).PairwiseDisjoint fun q ↦ 𝒟.cube q.1 q.2 := by
  rintro ⟨k, z⟩ h ⟨l, w⟩ h' hne
  refine Set.disjoint_left.2 fun x hx hx' ↦ hne ?_
  have he : k = l := ((mem_calderonZygmundCubes_iff_isLeast hx).1 h).unique
    ((mem_calderonZygmundCubes_iff_isLeast hx').1 h')
  subst l
  exact congrArg (Sigma.mk k) ((𝒟.mem_cube_iff_eq_centerOf.1 hx).trans
    (𝒟.mem_cube_iff_eq_centerOf.1 hx').symm)

/-- For a higher threshold, a stopping cube meeting one at the lower threshold lies inside it. -/
theorem cube_subset_of_mem_calderonZygmundCubes_of_le {t' : ℝ≥0∞} (htt' : t ≤ t')
    {p : Σ k, 𝒟.centers k} (hp : p ∈ 𝒟.calderonZygmundCubes ν g t' s)
    (hq : q ∈ 𝒟.calderonZygmundCubes ν g t s)
    (h : (𝒟.cube p.1 p.2 ∩ 𝒟.cube q.1 q.2).Nonempty) :
    𝒟.cube p.1 p.2 ⊆ 𝒟.cube q.1 q.2 := by
  obtain ⟨x, hx, hx'⟩ := h
  have hl := (mem_calderonZygmundCubes_iff_isLeast hx).1 hp
  have hk := (mem_calderonZygmundCubes_iff_isLeast hx').1 hq
  rw [𝒟.mem_cube_iff_eq_centerOf.1 hx, 𝒟.mem_cube_iff_eq_centerOf.1 hx']
  exact 𝒟.cube_centerOf_subset_cube_centerOf (hk.2 ⟨hl.1.1, htt'.trans_lt hl.1.2⟩) x

variable (𝒟)

/-- If the levels with average above `t` are bounded below at each point, the stopping cubes
cover exactly the points with such an average. -/
theorem biUnion_calderonZygmundCubes_eq
    (hb : ∀ x, BddBelow {k | k ∈ s ∧ t < ⨍⁻ y in 𝒟.cube k (𝒟.centerOf k x), g y ∂ν}) :
    (⋃ q ∈ 𝒟.calderonZygmundCubes ν g t s, 𝒟.cube q.1 q.2) =
      {x | ∃ k ∈ s, t < ⨍⁻ y in 𝒟.cube k (𝒟.centerOf k x), g y ∂ν} := by
  ext x
  rw [mem_iUnion₂, mem_ofPred]
  constructor
  · rintro ⟨q, hq, hx⟩
    exact ⟨q.1, ((mem_calderonZygmundCubes_iff_isLeast hx).1 hq).1⟩
  · intro hx
    obtain ⟨k, hk, hmin⟩ := Int.exists_least_of_bdd (P := fun k ↦
      k ∈ s ∧ t < ⨍⁻ y in 𝒟.cube k (𝒟.centerOf k x), g y ∂ν) (hb x) hx
    refine ⟨⟨k, 𝒟.centerOf k x⟩, ?_, 𝒟.mem_cube_centerOf k x⟩
    exact (mem_calderonZygmundCubes_iff_isLeast (𝒟.mem_cube_centerOf k x)).2
      ⟨hk, fun j hj ↦ hmin j hj⟩

/-- The stopping cubes satisfy the localized weak type estimate. -/
theorem mul_measure_biUnion_calderonZygmundCubes_le :
    t * ν (⋃ q ∈ 𝒟.calderonZygmundCubes ν g t s, 𝒟.cube q.1 q.2) ≤
      ∫⁻ x in ⋃ q ∈ 𝒟.calderonZygmundCubes ν g t s, 𝒟.cube q.1 q.2, g x ∂ν := by
  rw [measure_biUnion (to_countable _) pairwiseDisjoint_calderonZygmundCubes
      fun q _ ↦ 𝒟.measurableSet_cube q.1 q.2,
    lintegral_biUnion (to_countable _) (fun q _ ↦ 𝒟.measurableSet_cube q.1 q.2)
      pairwiseDisjoint_calderonZygmundCubes, ← ENNReal.tsum_mul_left]
  exact tsum_le_tsum fun q ↦ mul_measure_le_setLIntegral_of_le_setLAverage
    (mem_calderonZygmundCubes.1 q.property).2.1.le

/-- The height times the sum of the measures of the bad cubes is bounded by the integral. -/
theorem mul_tsum_measure_calderonZygmundCubes_le (ν : Measure X) (g : X → ℝ≥0∞) (t : ℝ≥0∞)
    (s : Set ℤ) :
    t * ∑' q : 𝒟.calderonZygmundCubes ν g t s, ν (𝒟.cube q.val.1 q.val.2) ≤ ∫⁻ x, g x ∂ν := by
  have h := 𝒟.mul_measure_biUnion_calderonZygmundCubes_le (ν := ν) (g := g) (t := t) (s := s)
  rw [measure_biUnion (to_countable _) pairwiseDisjoint_calderonZygmundCubes
    fun q _ ↦ 𝒟.measurableSet_cube q.1 q.2] at h
  exact h.trans (setLIntegral_le_lintegral _ _)

/-- **Localized weak type (1, 1)** with constant one. No doubling, integrability or
measurability assumption is needed. -/
theorem mul_measure_lt_dyadicMaximalFunction_le_setLIntegral (ν : Measure X) (f : X → F)
    (t : ℝ≥0∞) :
    t * ν {x | t < 𝒟.dyadicMaximalFunction ν f x} ≤
      ∫⁻ x in {x | t < 𝒟.dyadicMaximalFunction ν f x}, ‖f x‖ₑ ∂ν := by
  let S := fun n : ℤ ↦ {x | ∃ k ≥ n, t < ⨍⁻ y in 𝒟.cube k (𝒟.centerOf k x), ‖f y‖ₑ ∂ν}
  have hS : Antitone S := by
    rintro n m h x ⟨k, hk, ht⟩
    exact ⟨k, h.trans hk, ht⟩
  have he : {x | t < 𝒟.dyadicMaximalFunction ν f x} = ⋃ n, S n := by
    ext x
    simp only [mem_ofPred, dyadicMaximalFunction_eq_iSup_centerOf, lt_iSup_iff, mem_iUnion, S]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, k, le_rfl, hk⟩, fun ⟨_, k, _, hk⟩ ↦ ⟨k, hk⟩⟩
  rw [he, hS.measure_iUnion, ENNReal.mul_iSup]
  refine iSup_le fun n ↦ le_trans ?_ (lintegral_mono_set (subset_iUnion S n))
  have h := 𝒟.biUnion_calderonZygmundCubes_eq (s := Ici n) (ν := ν) (g := fun y ↦ ‖f y‖ₑ)
    (t := t) (fun _ ↦ ⟨n, fun _ hk ↦ hk.1⟩)
  simp only [mem_Ici] at h
  unfold S
  rw [← h]
  exact 𝒟.mul_measure_biUnion_calderonZygmundCubes_le

/-- **Weak type (1, 1)** of the dyadic maximal function, with constant one. -/
theorem mul_measure_lt_dyadicMaximalFunction_le (ν : Measure X) (f : X → F) (t : ℝ≥0∞) :
    t * ν {x | t < 𝒟.dyadicMaximalFunction ν f x} ≤ ∫⁻ x, ‖f x‖ₑ ∂ν :=
  (𝒟.mul_measure_lt_dyadicMaximalFunction_le_setLIntegral ν f t).trans
    (setLIntegral_le_lintegral _ _)

variable {D : ℝ≥0}

/-- Above the global average, the superlevel set is exactly the disjoint union of the
Calderón–Zygmund cubes. The global lower average is zero when the space has infinite measure. -/
theorem setOf_lt_dyadicMaximalFunction_eq [OpensMeasurableSpace X] (hD : IsDoubling ν D)
    {f : X → F} (hf : ∫⁻ y, ‖f y‖ₑ ∂ν ≠ ∞) (ht : (⨍⁻ y, ‖f y‖ₑ ∂ν) < t) :
    {x | t < 𝒟.dyadicMaximalFunction ν f x} =
      ⋃ q ∈ 𝒟.calderonZygmundCubes ν (‖f ·‖ₑ) t univ, 𝒟.cube q.1 q.2 := by
  rw [𝒟.biUnion_calderonZygmundCubes_eq]
  · simp only [dyadicMaximalFunction_eq_iSup_centerOf, lt_iSup_iff, mem_univ, true_and]
  intro x
  obtain ⟨n, hn⟩ := eventually_atBot.1
    ((𝒟.tendsto_setLAverage_cube_atBot hD hf x).eventually (gt_mem_nhds ht))
  exact ⟨n, fun k hk ↦ le_of_not_gt fun h ↦ hk.2.not_ge (hn k h.le).le⟩

/-- On a stopping cube the average exceeds the threshold by at most the parent-to-child
measure ratio bound. -/
theorem setLAverage_le_of_mem_calderonZygmundCubes
    (hD : IsDoubling μ D) {q : Σ k, 𝒟.centers k}
    (hq : q ∈ 𝒟.calderonZygmundCubes μ g t univ) :
    ⨍⁻ y in 𝒟.cube q.1 q.2, g y ∂μ ≤
      ENNReal.ofReal (D * (2 * 𝒟.C₀ / (𝒟.c₀ * 𝒟.δ)) ^ Real.logb 2 D) * t := by
  obtain ⟨k, z⟩ := q
  obtain ⟨l, rfl⟩ : ∃ l : ℤ, k = l + 1 := ⟨k - 1, by omega⟩
  have hs := 𝒟.cube_subset_parent l z
  have hfin := ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_cube_ne_top_of_mem_calderonZygmundCubes hq))
    (𝒟.measure_cube_parent_le hD l z)
  exact (setLAverage_le_div_mul_setLAverage_of_subset hs hfin).trans
    (mul_le_mul' (ENNReal.div_le_of_le_mul (𝒟.measure_cube_parent_le hD l z))
      ((mem_calderonZygmundCubes.1 hq).2.2 l trivial (lt_add_one l) _ hs))

/-- Almost everywhere a function is dominated in extended norm by its dyadic maximal
function. Only the extended norm needs to be measurable. -/
theorem ae_enorm_le_dyadicMaximalFunction [BorelSpace X] [IsLocallyFiniteMeasure ν]
    (hD : IsDoubling ν D) {f : X → F} (hf : AEMeasurable (fun x ↦ ‖f x‖ₑ) ν) :
    ∀ᵐ x ∂ν, ‖f x‖ₑ ≤ 𝒟.dyadicMaximalFunction ν f x := by
  have hk (k : ℕ) : ∀ᵐ x ∂ν, min ‖f x‖ₑ k ≤ 𝒟.dyadicMaximalFunction ν f x := by
    let u := fun y ↦ (min ‖f y‖ₑ (k : ℝ≥0∞)).toReal
    have hu (y : X) : ‖u y‖ₑ = min ‖f y‖ₑ k :=
      (Real.eNorm_of_nonneg ENNReal.toReal_nonneg).trans
        (ENNReal.ofReal_toReal (ne_top_of_le_ne_top (ENNReal.natCast_ne_top k) (min_le_right _ _)))
    have hi : LocallyIntegrable u ν := by
      refine (locallyIntegrable_const (k : ℝ)).mono_eNorm
        (hf.min aemeasurable_const).ennreal_toReal.aestronglyMeasurable ?_
      exact .of_forall fun y ↦ by simp [hu]
    filter_upwards [𝒟.ae_tendsto_setAverage_cube hD hi] with x hx
    rw [← hu]
    refine le_of_tendsto' hx.eNorm fun j ↦ (enorm_setAverage_le_setLAverage _ _ _).trans ?_
    exact (setLAverage_mono_ae _ (.of_forall fun y ↦ (hu y).trans_le (min_le_left _ _))).trans
      (𝒟.setLAverage_le_dyadicMaximalFunction ν f (𝒟.mem_cube_centerOf j x))
  filter_upwards [ae_all_iff.2 hk] with x hx
  by_contra! hlt
  obtain ⟨k, hk⟩ := ENNReal.exists_nat_gt hlt.ne_top
  exact (lt_min hlt hk).not_ge (hx k)

end TauCeti.DyadicSystem
