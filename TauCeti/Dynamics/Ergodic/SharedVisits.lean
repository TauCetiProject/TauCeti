/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.BirkhoffSum.Maximal
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Continuity

/-!
# Simultaneous visits to sets of large measure

The maximal ergodic inequality bounds the set of points whose orbits
spend more than a quarter of some initial interval outside a test set.
Any two other points visit the test set together at arbitrarily late
times. No ergodicity or finite total mass is required.

For measures of infinite mass, subtract one quarter only on a set of
finite measure before applying the maximal ergodic inequality. The finite
unions of preimages of the missing set cover all exceptional points.
-/

public section

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace MeasureTheory

variable {X : Type*} {T : X → X} {A : Set X}

/-- The points that spend too much time outside `A` in some initial interval. -/
def infrequentVisits (T : X → X) (A : Set X) : Set X :=
  {x | ((1 / 4 : ℝ) : EReal) < birkhoffAverageSup T (Aᶜ.indicator (fun _ ↦ (1 : ℝ))) x}

/-- The exceptional set is a strict superlevel set of the maximal average. -/
theorem infrequentVisits_def (T : X → X) (A : Set X) :
    infrequentVisits T A =
      {x | ((1 / 4 : ℝ) : EReal) < birkhoffAverageSup T (Aᶜ.indicator (fun _ ↦ (1 : ℝ))) x} :=
  (rfl)

/-- An exceptional point has an initial interval with more than a quarter of
its visits outside the test set. -/
theorem mem_infrequentVisits_iff {x : X} :
    x ∈ infrequentVisits T A ↔
      ∃ n, 1 / 4 < birkhoffAverage ℝ T (Aᶜ.indicator (fun _ ↦ (1 : ℝ))) n x := by
  simp only [infrequentVisits_def, mem_ofPred_eq, birkhoffAverageSup, lt_iSup_iff,
    EReal.coe_lt_coe_iff]

/-- Every initial interval satisfies the bound outside the exceptional set. -/
theorem birkhoffAverage_compl_le_of_notMem_infrequentVisits
    {x : X} (hx : x ∉ infrequentVisits T A) (n : ℕ) :
    birkhoffAverage ℝ T (Aᶜ.indicator (fun _ ↦ (1 : ℝ))) n x ≤ 1 / 4 :=
  le_of_not_gt fun h ↦ hx (mem_infrequentVisits_iff.mpr ⟨n, h⟩)

/-- Enlarging the test set shrinks the exceptional set. -/
theorem infrequentVisits_antitone (T : X → X) : Antitone (infrequentVisits T) := by
  intro B C h x hx
  obtain ⟨n, hn⟩ := mem_infrequentVisits_iff.mp hx
  refine mem_infrequentVisits_iff.mpr ⟨n, hn.trans_le ?_⟩
  simp only [birkhoffAverage, birkhoffSum, smul_eq_mul]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
  exact indicator_le_indicator_apply_of_subset (compl_subset_compl.mpr h) zero_le_one

/-- Two points with small maximal averages of the complement return together. -/
theorem frequently_pair_mem {x y : X}
    (hx : x ∉ infrequentVisits T A) (hy : y ∉ infrequentVisits T A) :
    ∃ᶠ n in atTop, T^[n] x ∈ A ∧ T^[n] y ∈ A := by
  classical
  let f := Aᶜ.indicator (fun _ ↦ (1 : ℝ))
  let u (n : ℕ) := if T^[n] x ∈ A ∧ T^[n] y ∈ A then (1 : ℝ) else 0
  by_contra hn
  have hu : Tendsto u atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [not_frequently.mp hn] with n h
    exact (ite_eq_right h).symm
  have hl (i : ℕ) : 1 ≤ f (T^[i] x) + f (T^[i] y) + u i := by
    by_cases h : T^[i] x ∈ A <;> by_cases k : T^[i] y ∈ A <;> simp [f, u, h, k]
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  obtain ⟨n, hn', hn''⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (hu.cesaro.eventually (gt_mem_nhds hhalf))).exists
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn'
  have hs := mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (s := Finset.range n) fun i _ ↦ hl i) (inv_nonneg.mpr (Nat.cast_nonneg n))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_range, Finset.sum_add_distrib,
    mul_add, inv_mul_cancel₀ hnR.ne'] at hs
  have hm (z : X) (hz : z ∉ infrequentVisits T A) :
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f (T^[i] z) ≤ 1 / 4 := by
    simpa only [f, birkhoffAverage, birkhoffSum, smul_eq_mul] using
      birkhoffAverage_compl_le_of_notMem_infrequentVisits hz n
  linarith [hm x hx, hm y hy]

variable [MeasurableSpace X] {μ : Measure X}

namespace MeasurePreserving

-- Localize the constant threshold to keep both observables integrable.
private theorem measure_infrequentVisits_inter_le (ht : MeasurePreserving T μ μ)
    (ha : MeasurableSet Aᶜ) (ha' : μ Aᶜ ≠ ∞) {B : Set X} (hb : MeasurableSet B)
    (hb' : μ B ≠ ∞) : μ (infrequentVisits T A ∩ B) ≤ 4 * μ Aᶜ := by
  let f := Aᶜ.indicator (fun _ ↦ (1 : ℝ))
  let b := B.indicator (fun _ ↦ (1 / 4 : ℝ))
  let E := {x | 0 < birkhoffSumSup T (f - b) x}
  have hi : Integrable f μ := (integrable_indicator_iff ha).mpr (integrableOn_const ha')
  have hj : Integrable b μ := (integrable_indicator_iff hb).mpr (integrableOn_const hb')
  have hsub : infrequentVisits T A ⊆ E := by
    intro x hx
    rw [infrequentVisits_def, mem_ofPred_eq,
      lt_birkhoffAverageSup_iff_lt_birkhoffSumSup (by norm_num)] at hx
    refine hx.trans_le (iSup_mono fun n ↦ EReal.coe_le_coe_iff.mpr ?_)
    refine Finset.sum_le_sum fun i _ ↦ sub_le_sub_left ?_ _
    exact indicator_le_self' (fun _ _ ↦ by norm_num) _
  have h := setIntegral_birkhoffSumSup_nonneg μ ht (hi.sub hj)
  rw [integral_sub' hi.integrableOn hj.integrableOn, sub_nonneg] at h
  have hle : ∫ x in E, b x ∂μ ≤ ∫ x, f x ∂μ :=
    h.trans (setIntegral_le_integral hi (ae_of_all _ (indicator_nonneg fun _ _ ↦ zero_le_one)))
  unfold b f at hle
  rw [setIntegral_indicator hb, setIntegral_const, integral_indicator ha, setIntegral_const,
    smul_eq_mul, smul_eq_mul, mul_one] at hle
  simp only [measureReal_def] at hle
  refine (measure_mono (inter_subset_inter_left B hsub)).trans ?_
  rw [← ENNReal.toReal_le_toReal (ne_top_of_le_ne_top hb' (measure_mono inter_subset_right))
    (by finiteness), ENNReal.toReal_mul]
  norm_num
  linarith

-- Every exceptional orbit meets the complement. Finite unions of its preimages
-- give a countable cover by sets of finite measure.
private theorem measure_infrequentVisits_le_of_measurable (ht : MeasurePreserving T μ μ)
    (ha : MeasurableSet Aᶜ) (ha' : μ Aᶜ ≠ ∞) :
    μ (infrequentVisits T A) ≤ 4 * μ Aᶜ := by
  let S (i : ℕ) := T^[i] ⁻¹' Aᶜ
  have hsub : infrequentVisits T A ⊆ ⋃ n, infrequentVisits T A ∩ accumulate S n := by
    intro x hx
    by_contra h
    have hzero (i : ℕ) : Aᶜ.indicator (fun _ ↦ (1 : ℝ)) (T^[i] x) = 0 := by
      have hn : T^[i] x ∉ Aᶜ := fun hi ↦ h (mem_iUnion.mpr ⟨i, hx, subset_accumulate hi⟩)
      exact indicator_of_notMem hn _
    obtain ⟨n, hn⟩ := mem_infrequentVisits_iff.mp hx
    norm_num [birkhoffAverage, birkhoffSum, hzero] at hn
  have hm : Monotone (fun n ↦ infrequentVisits T A ∩ accumulate S n) :=
    fun _ _ h ↦ inter_subset_inter_right _ (monotone_accumulate h)
  refine (measure_mono hsub).trans ?_
  rw [hm.measure_iUnion]
  refine iSup_le fun n ↦ ht.measure_infrequentVisits_inter_le ha ha' ?_ ?_
  · exact MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun _ ↦ (ht.iterate i).measurable ha
  · refine (measure_biUnion_lt_top (finite_Iic n) (f := S) fun i _ ↦ ?_).ne
    exact ((ht.iterate i).measure_preimage_le _).trans_lt ha'.lt_top

/-- For any test set the exceptional mass is at most four times the missing mass. -/
theorem measure_infrequentVisits_le (ht : MeasurePreserving T μ μ) :
    μ (infrequentVisits T A) ≤ 4 * μ Aᶜ := by
  by_cases ha : μ Aᶜ = ∞
  · simp [ha]
  let B := (toMeasurable μ Aᶜ)ᶜ
  have hB : B ⊆ A := compl_subset_comm.mpr (subset_toMeasurable μ _)
  refine (measure_mono (infrequentVisits_antitone T hB)).trans ?_
  have hm : MeasurableSet Bᶜ := by simp [B, measurableSet_toMeasurable]
  have he : μ Bᶜ = μ Aᶜ := by simp [B]
  exact (ht.measure_infrequentVisits_le_of_measurable hm (he.trans_ne ha)).trans_eq
    (congrArg (4 * ·) he)

/-- A summable sequence of missing masses gives simultaneous visits on a conull set. -/
theorem exists_conull_shared_visits (ht : MeasurePreserving T μ μ)
    {M : ℕ → Set X} (hs : (∑' k, μ (M k)ᶜ) ≠ ∞) :
    ∃ Z : Set X, (∀ᵐ x ∂μ, x ∈ Z) ∧ ∀ x ∈ Z, ∀ y ∈ Z, ∀ᶠ k in atTop,
      ∃ᶠ n in atTop, T^[n] x ∈ M k ∧ T^[n] y ∈ M k := by
  have hsum : (∑' k, μ (infrequentVisits T (M k))) ≠ ∞ := by
    refine ne_of_lt ((tsum_le_tsum (g := fun k ↦ 4 * μ (M k)ᶜ)
      fun _ ↦ ht.measure_infrequentVisits_le).trans_lt ?_)
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_lt_top (by norm_num) hs.lt_top
  refine ⟨{x | ∀ᶠ k in atTop, x ∉ infrequentVisits T (M k)}, ae_eventually_notMem hsum, ?_⟩
  intro x hx y hy
  exact (Filter.Eventually.and hx hy).mono fun _ h ↦ frequently_pair_mem h.1 h.2

end MeasurePreserving

end MeasureTheory
