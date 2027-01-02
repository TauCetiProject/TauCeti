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
import TauCeti.Dynamics.BirkhoffSum.Basic
import TauCeti.Dynamics.BirkhoffSum.Maximal

/-!
# Simultaneous visits to sets of large measure

For a positive threshold `a`, the exceptional set consists of the points whose orbits
spend more than a proportion `a` of some initial interval outside a test set `A`.

* If `a < 1 / 2`, any two points outside the exceptional set visit `A` together at
  arbitrarily late times.
* The maximal ergodic inequality gives `μ (maximalMissSet T a A) ≤ μ Aᶜ / a`.
* If the missing masses of a sequence of test sets are summable, a single conull set
  works for all pairs. Each pair visits every sufficiently late test set together
  at arbitrarily late times. The threshold index can depend on the pair.

## References

The simultaneous return argument is the measure-theoretic step in the proof of Basic Lemma 7.5
in G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups over
local fields on homogeneous spaces*, Inventiones Mathematicae 116 (1994), pp. 372–376.
-/

public section

open Set Filter
open scoped ENNReal Topology

variable {X : Type*} {T : X → X} {A : Set X}

namespace TauCeti

/-- The points that spend too much time outside `A` in some initial interval. -/
def maximalMissSet (T : X → X) (a : ℝ) (A : Set X) : Set X :=
  {x | (a : EReal) < birkhoffAverageSup T (Aᶜ.indicator (fun _ ↦ (1 : ℝ))) x}

/-- The exceptional set is a strict superlevel set of the maximal average. -/
theorem maximalMissSet_def (T : X → X) (a : ℝ) (A : Set X) :
    maximalMissSet T a A =
      {x | (a : EReal) < birkhoffAverageSup T (Aᶜ.indicator (fun _ ↦ (1 : ℝ))) x} :=
  (rfl)

variable {a : ℝ}

/-- Membership means that some initial interval exceeds the threshold for visits outside `A`. -/
@[simp]
theorem mem_maximalMissSet_iff {x : X} :
    x ∈ maximalMissSet T a A ↔
      ∃ n, a < birkhoffAverage ℝ T (Aᶜ.indicator (fun _ ↦ (1 : ℝ))) n x := by
  simp only [maximalMissSet_def, mem_ofPred_eq, birkhoffAverageSup, lt_iSup_iff,
    EReal.coe_lt_coe_iff]

/-- Every initial interval satisfies the bound outside the exceptional set. -/
theorem birkhoffAverage_compl_le_of_notMem_maximalMissSet
    {x : X} (hx : x ∉ maximalMissSet T a A) (n : ℕ) :
    birkhoffAverage ℝ T (Aᶜ.indicator (fun _ ↦ (1 : ℝ))) n x ≤ a :=
  le_of_not_gt fun h ↦ hx (mem_maximalMissSet_iff.mpr ⟨n, h⟩)

/-- Enlarging the test set shrinks the exceptional set. -/
theorem maximalMissSet_antitone (T : X → X) (a : ℝ) : Antitone (maximalMissSet T a) := by
  intro B C h x hx
  obtain ⟨n, hn⟩ := mem_maximalMissSet_iff.mp hx
  refine mem_maximalMissSet_iff.mpr ⟨n, hn.trans_le ?_⟩
  simp only [birkhoffAverage, smul_eq_mul]
  refine mul_le_mul_of_nonneg_left (birkhoffSum_mono ?_ n x) (by positivity)
  exact fun _ ↦ indicator_le_indicator_apply_of_subset (compl_subset_compl.mpr h) zero_le_one

/-- Two points with small maximal averages of the complement return together. -/
theorem frequently_iterate_mem_and_mem_of_notMem_maximalMissSet
    (ha : a < 1 / 2) {x y : X}
    (hx : x ∉ maximalMissSet T a A) (hy : y ∉ maximalMissSet T a A) :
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
  have hhalf : (0 : ℝ) < 1 - 2 * a := by linarith
  obtain ⟨n, hn', hn''⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (hu.cesaro.eventually (gt_mem_nhds hhalf))).exists
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn'
  have hs := mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (s := Finset.range n) fun i _ ↦ hl i) (inv_nonneg.mpr (Nat.cast_nonneg n))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_range, Finset.sum_add_distrib,
    mul_add, inv_mul_cancel₀ hnR.ne'] at hs
  have hm (z : X) (hz : z ∉ maximalMissSet T a A) :
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f (T^[i] z) ≤ a := by
    simpa only [f, birkhoffAverage, birkhoffSum, smul_eq_mul] using
      birkhoffAverage_compl_le_of_notMem_maximalMissSet hz n
  linarith [hm x hx, hm y hy]

/-- Every exceptional orbit leaves the test set when the threshold is nonnegative. -/
theorem exists_iterate_notMem_of_mem_maximalMissSet (ha : 0 ≤ a) {x : X}
    (hx : x ∈ maximalMissSet T a A) : ∃ i : ℕ, T^[i] x ∉ A := by
  by_contra! h
  obtain ⟨n, hn⟩ := mem_maximalMissSet_iff.mp hx
  exact ha.not_gt (by simpa [birkhoffAverage, birkhoffSum, h] using hn)

end TauCeti

open MeasureTheory TauCeti

variable {a : ℝ} [MeasurableSpace X] {μ : Measure X}

namespace MeasureTheory.MeasurePreserving

private theorem measure_maximalMissSet_le_of_measurable (ht : MeasurePreserving T μ μ)
    (ha₀ : 0 < a) (ha : MeasurableSet Aᶜ) (ha' : μ Aᶜ ≠ ∞) :
    μ (maximalMissSet T a A) ≤ μ Aᶜ / ENNReal.ofReal a := by
  have hi : Integrable (Aᶜ.indicator fun _ ↦ (1 : ℝ)) μ :=
    (integrable_indicator_iff ha).mpr (integrableOn_const ha')
  rw [maximalMissSet_def, ENNReal.le_div_iff_mul_le (.inl (ENNReal.ofReal_pos.mpr ha₀).ne')
    (.inl ENNReal.ofReal_ne_top), mul_comm]
  simpa only [norm_indicator_eq_indicator_norm, norm_one, integral_indicator_const _ ha,
    smul_eq_mul, mul_one, ofReal_measureReal ha'] using
    ht.ofReal_mul_measure_lt_birkhoffAverageSup_norm_le hi.norm a

/-- The exceptional mass is at most the missing mass divided by the nonnegative threshold. -/
theorem measure_maximalMissSet_le (ht : MeasurePreserving T μ μ) (ha₀ : 0 ≤ a) :
    μ (maximalMissSet T a A) ≤ μ Aᶜ / ENNReal.ofReal a := by
  rcases ha₀.eq_or_lt with he | ha₀
  · subst a
    by_cases hz : μ Aᶜ = 0
    · have hsub : maximalMissSet T 0 A ⊆ ⋃ i : ℕ, T^[i] ⁻¹' Aᶜ := by
        intro x hx
        exact mem_iUnion.mpr (exists_iterate_notMem_of_mem_maximalMissSet le_rfl hx)
      have hnull : μ (⋃ i : ℕ, T^[i] ⁻¹' Aᶜ) = 0 :=
        measure_iUnion_null fun i ↦
          le_bot_iff.mp (((ht.iterate i).measure_preimage_le _).trans_eq hz)
      exact (measure_mono hsub).trans (hnull.trans_le bot_le)
    · simp [ENNReal.div_zero hz]
  by_cases ha : μ Aᶜ = ∞
  · rw [ha, div_eq_mul_inv, ENNReal.top_mul (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)]
    exact le_top
  let B := (toMeasurable μ Aᶜ)ᶜ
  have hB : B ⊆ A := compl_subset_comm.mpr (subset_toMeasurable μ _)
  refine (measure_mono (maximalMissSet_antitone T a hB)).trans ?_
  have hm : MeasurableSet Bᶜ := by simp [B, measurableSet_toMeasurable]
  have he : μ Bᶜ = μ Aᶜ := by simp [B]
  exact (ht.measure_maximalMissSet_le_of_measurable ha₀ hm (he.trans_ne ha)).trans_eq
    (congrArg (· / ENNReal.ofReal a) he)

/-- If the masses of `(M k)ᶜ` are summable, there is a conull set `Z` such that for
each pair `x, y ∈ Z` and all sufficiently large `k` (depending on the pair), the two
points visit `M k` together at arbitrarily late times. -/
theorem exists_conull_eventually_frequently_iterate_mem_and_mem (ht : MeasurePreserving T μ μ)
    {M : ℕ → Set X} (hs : (∑' k, μ (M k)ᶜ) ≠ ∞) :
    ∃ Z : Set X, (∀ᵐ x ∂μ, x ∈ Z) ∧ ∀ x ∈ Z, ∀ y ∈ Z, ∀ᶠ k in atTop,
      ∃ᶠ n in atTop, T^[n] x ∈ M k ∧ T^[n] y ∈ M k := by
  have hsum : (∑' k, μ (maximalMissSet T (1 / 4) (M k))) ≠ ∞ := by
    have ha : (0 : ℝ) < 1 / 4 := by norm_num
    refine ne_of_lt ((tsum_le_tsum (g := fun k ↦ μ (M k)ᶜ / ENNReal.ofReal (1 / 4))
      fun _ ↦ ht.measure_maximalMissSet_le ha.le).trans_lt ?_)
    simp_rw [div_eq_mul_inv]
    rw [ENNReal.tsum_mul_right]
    exact ENNReal.mul_lt_top hs.lt_top
      (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr ha).ne').lt_top
  refine ⟨{x | ∀ᶠ k in atTop, x ∉ maximalMissSet T (1 / 4) (M k)}, ae_eventually_notMem hsum, ?_⟩
  intro x hx y hy
  exact (Filter.Eventually.and hx hy).mono fun _ h ↦
    frequently_iterate_mem_and_mem_of_notMem_maximalMissSet (by norm_num) h.1 h.2

end MeasureTheory.MeasurePreserving
