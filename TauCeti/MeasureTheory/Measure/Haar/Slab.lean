/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.InnerProductSpace.HalfSpace
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# The measure of a slab inside a ball

Let `μ` be an additive Haar measure on a finite-dimensional real inner product space of dimension
`d`, and let `ν` be a unit vector. The part of a ball `B(x, ρ)` lying in the slab
`{z | a < ⟪z - x, ν⟫ < b}` of width `b - a` has measure at most `2^{d+1} (b - a) / ρ` times that of
the ball (`MeasureTheory.Measure.addHaar_ball_inter_setOf_inner_sub_mem_Ioo_le`).

The half-spaces `{z | ⟪z - x, ν⟫ < b}` and the slabs `{z | a < ⟪z - x, ν⟫ < b}` are measurable
(`TauCeti.measurableSet_setOf_inner_sub_lt`, `TauCeti.measurableSet_setOf_inner_sub_mem_Ioo`).

The proof uses only the translation invariance of `μ` and the doubling of balls: for
`N = ⌊ρ / (b - a)⌋` the translates of the set by `k (b - a) ν`, `0 ≤ k < N`, are pairwise
disjoint, since they lie in the disjoint slabs `{a + k (b - a) < ⟪z - x, ν⟫ < b + k (b - a)}`, and
they all lie in `B(x, 2ρ)`, so `N μ(B(x, ρ) ∩ slab) ≤ μ(B(x, 2ρ)) = 2^d μ(B(x, ρ))`.

In a finite-dimensional real normed space, the slabs `{y ∈ closedBall 0 R | |L y| ≤ δ}` around the
kernel of a nonzero linear form `L` have measure tending to zero as `δ → 0⁺`
(`TauCeti.tendsto_addHaar_closedBall_inter_abs_le`), since they decrease to the part of the
kernel in the ball, a null set.

A thin slab is the region between two parallel hyperplanes. Bounds of this kind measure how much
of a ball a flat boundary layer occupies, for instance near the boundary of a Reifenberg-flat
domain, which at each scale lies in such a slab.
-/

public section

open Metric Module Set
open scoped InnerProductSpace ENNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E]

/-- The half-space `{z | ⟪z - x, ν⟫ < b}` below a level of `z ↦ ⟪z - x, ν⟫` is measurable. -/
theorem measurableSet_setOf_inner_sub_lt (x ν : E) (b : ℝ) :
    MeasurableSet {z : E | ⟪z - x, ν⟫_ℝ < b} :=
  (isOpen_setOf_inner_sub_lt x ν b).measurableSet

/-- The slab `{z | a < ⟪z - x, ν⟫ < b}` between two levels of `z ↦ ⟪z - x, ν⟫` is measurable. -/
theorem measurableSet_setOf_inner_sub_mem_Ioo (x ν : E) (a b : ℝ) :
    MeasurableSet {z : E | ⟪z - x, ν⟫_ℝ ∈ Ioo a b} :=
  measurableSet_Ioo.preimage (by fun_prop : Continuous fun z : E => ⟪z - x, ν⟫_ℝ).measurable

end TauCeti

namespace MeasureTheory.Measure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- `N` translates of the part of `B(x, ρ)` in the slab `{a < ⟪z - x, ν⟫ < b}` by multiples of
`(b - a) ν` are pairwise disjoint and, when `N (b - a) ≤ ρ`, lie in `B(x, 2ρ)`. Hence `N` times
its measure is at most `μ(B(x, 2ρ)) = 2^d μ(B(x, ρ))`. -/
private theorem natCast_mul_addHaar_ball_inter_setOf_inner_sub_mem_Ioo_le {ν : E} (hν : ‖ν‖ = 1)
    (x : E) {ρ a b : ℝ} (hab : a < b) {N : ℕ} (hN : N * (b - a) ≤ ρ) :
    (N : ℝ≥0∞) * μ (ball x ρ ∩ {z | ⟪z - x, ν⟫_ℝ ∈ Ioo a b}) ≤
      2 ^ finrank ℝ E * μ (ball x ρ) := by
  set S := ball x ρ ∩ {z | ⟪z - x, ν⟫_ℝ ∈ Ioo a b}
  set w := b - a
  have hw : 0 < w := sub_pos.2 hab
  set T : ℕ → Set E := fun k => (fun z => z + -((k * w : ℝ) • ν)) ⁻¹' S
  have hSm : MeasurableSet S :=
    measurableSet_ball.inter (TauCeti.measurableSet_setOf_inner_sub_mem_Ioo x ν a b)
  have hinner : ∀ (k : ℕ) (z : E),
      ⟪z + -((k * w : ℝ) • ν) - x, ν⟫_ℝ = ⟪z - x, ν⟫_ℝ - k * w := fun k z => by
    rw [show z + -((k * w : ℝ) • ν) - x = (z - x) + (-(k * w)) • ν by module,
      TauCeti.real_inner_add_smul_self_of_norm_eq_one hν]
    ring
  -- The translates lie in disjoint slabs.
  have hdisj : (Finset.range N : Set ℕ).PairwiseDisjoint T := by
    intro j _ k _ hjk
    refine Set.disjoint_left.2 fun z hzj hzk => ?_
    have hj := hzj.2
    have hk := hzk.2
    simp only [mem_ofPred_eq, mem_Ioo, hinner] at hj hk
    rcases Nat.lt_or_gt_of_ne hjk with h | h
    · have : (j : ℝ) + 1 ≤ k := by exact_mod_cast h
      nlinarith
    · have : (k : ℝ) + 1 ≤ j := by exact_mod_cast h
      nlinarith
  -- Each is shifted by less than `ρ`.
  have hsub : ∀ k ∈ Finset.range N, T k ⊆ ball x (2 * ρ) := by
    intro k hk z hz
    have hkw : (k : ℝ) * w < ρ := (mul_lt_mul_of_pos_right
      (by exact_mod_cast Finset.mem_range.1 hk) hw).trans_le hN
    have hz1 := mem_ball.1 hz.1
    simp only [mem_ball, dist_eq_norm] at hz1 ⊢
    calc ‖z - x‖ = ‖(z + -((k * w : ℝ) • ν) - x) + (k * w : ℝ) • ν‖ := by
          congr 1
          abel
      _ ≤ ‖z + -((k * w : ℝ) • ν) - x‖ + ‖(k * w : ℝ) • ν‖ := norm_add_le _ _
      _ < ρ + ρ := by
          rw [norm_smul, hν, mul_one, Real.norm_of_nonneg (by positivity)]
          linarith
      _ = 2 * ρ := by ring
  rw [← μ.addHaar_ball_two_mul x ρ]
  calc (N : ℝ≥0∞) * μ S = ∑ k ∈ Finset.range N, μ (T k) := by
        simp [T, measure_preimage_add_right, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = μ (⋃ k ∈ Finset.range N, T k) :=
        (measure_biUnion_finset hdisj fun k _ => hSm.preimage (measurable_id.add_const _)).symm
    _ ≤ μ (ball x (2 * ρ)) := measure_mono (iUnion₂_subset hsub)

/-- **The measure of a slab inside a ball.** For an additive Haar measure `μ` on a
finite-dimensional real inner product space of dimension `d` and a unit vector `ν`, the part of
the ball `B(x, ρ)` in the slab `{z | a < ⟪z - x, ν⟫ < b}` has measure at most
`2^{d+1} (b - a) / ρ` times the measure of the ball. -/
theorem addHaar_ball_inter_setOf_inner_sub_mem_Ioo_le {ν : E} (hν : ‖ν‖ = 1) (x : E)
    (ρ a b : ℝ) :
    μ (ball x ρ ∩ {z | ⟪z - x, ν⟫_ℝ ∈ Ioo a b}) ≤
      ENNReal.ofReal (2 ^ (finrank ℝ E + 1) * ((b - a) / ρ)) * μ (ball x ρ) := by
  set S := ball x ρ ∩ {z | ⟪z - x, ν⟫_ℝ ∈ Ioo a b}
  -- An empty slab or an empty ball carries no measure.
  rcases le_or_gt b a with hw | hw
  · have hS : S = ∅ := eq_empty_iff_forall_notMem.2 fun z hz => by
      have := hz.2.1.trans hz.2.2
      linarith
    simp [hS]
  rcases le_or_gt ρ 0 with hρ | hρ
  · simp [S, ball_eq_empty.2 hρ]
  -- A wide slab: the bound exceeds the measure of the whole ball.
  rcases le_or_gt ρ (2 * (b - a)) with hwide | hthin
  · have hd : (1 : ℝ) ≤ 2 ^ finrank ℝ E := one_le_pow₀ one_le_two
    have hwr : 1 / 2 ≤ (b - a) / ρ := by rw [le_div_iff₀ hρ]; linarith
    have hc : (1 : ℝ) ≤ 2 ^ (finrank ℝ E + 1) * ((b - a) / ρ) := by rw [pow_succ]; nlinarith
    exact (measure_mono inter_subset_left).trans
      (le_mul_of_one_le_left bot_le (ENNReal.one_le_ofReal.2 hc))
  -- A thin slab: `N = ⌊ρ / (b - a)⌋ ≥ 2` disjoint translates fit in `B(x, 2ρ)`, and
  -- `2^d / N ≤ 2^{d+1} (b - a) / ρ` since `N > ρ / (2 (b - a))`.
  have hw' : 0 < b - a := sub_pos.2 hw
  set N := ⌊ρ / (b - a)⌋₊
  have hNw : (N : ℝ) * (b - a) ≤ ρ :=
    (le_div_iff₀ hw').1 (Nat.floor_le (div_nonneg hρ.le hw'.le))
  have hN1 : (1 : ℝ) ≤ N := by
    have : (1 : ℕ) ≤ N := Nat.le_floor (by rw [Nat.cast_one, le_div_iff₀ hw']; linarith)
    exact_mod_cast this
  have hNlt : ρ < 2 * N * (b - a) := by
    have := (div_lt_iff₀ hw').1 (Nat.lt_floor_add_one (ρ / (b - a)))
    nlinarith
  have hNpos : (0 : ℝ) < N := by linarith
  have hS : μ S ≤ (N : ℝ≥0∞)⁻¹ * (2 ^ finrank ℝ E * μ (ball x ρ)) := by
    rw [← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast hNpos.ne'))
      (Or.inl (ENNReal.natCast_ne_top N)), mul_comm]
    exact natCast_mul_addHaar_ball_inter_setOf_inner_sub_mem_Ioo_le μ hν x hw hNw
  refine hS.trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ bot_le
  have hcoef : (2 : ℝ) ^ finrank ℝ E / N ≤ 2 ^ (finrank ℝ E + 1) * ((b - a) / ρ) := by
    rw [div_le_iff₀ hNpos, show (2 : ℝ) ^ (finrank ℝ E + 1) * ((b - a) / ρ) * N =
      2 ^ finrank ℝ E * (2 * N * (b - a) / ρ) by field_simp; ring]
    exact le_mul_of_one_le_right (by positivity) ((one_le_div hρ).2 hNlt.le)
  calc (N : ℝ≥0∞)⁻¹ * 2 ^ finrank ℝ E = ENNReal.ofReal ((2 : ℝ) ^ finrank ℝ E / N) := by
        rw [ENNReal.ofReal_div_of_pos hNpos, ENNReal.ofReal_pow zero_le_two,
          ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast, ENNReal.div_eq_inv_mul]
    _ ≤ _ := ENNReal.ofReal_le_ofReal hcoef

end MeasureTheory.Measure

namespace TauCeti

open MeasureTheory Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {L : E →L[ℝ] ℝ}

/-- **Thin slabs around a hyperplane are small.** Against an additive Haar measure, the slabs
`{y ∈ closedBall 0 R | |L y| ≤ δ}` around the kernel of a nonzero linear form `L` have measure
tending to zero as `δ → 0⁺`. -/
theorem tendsto_addHaar_closedBall_inter_abs_le (hL : L ≠ 0) (R : ℝ) :
    Tendsto (fun δ : ℝ => μ (closedBall (0 : E) R ∩ {y | |L y| ≤ δ})) (𝓝[>] 0) (𝓝 0) := by
  have hker : LinearMap.ker (L : E →ₗ[ℝ] ℝ) ≠ ⊤ := fun h =>
    hL (ContinuousLinearMap.coe_injective (LinearMap.ker_eq_top.1 h))
  have hlim := tendsto_measure_biInter_gt (μ := μ) (a := (0 : ℝ))
    (s := fun δ => closedBall (0 : E) R ∩ {y | |L y| ≤ δ})
    (fun δ _ => (isClosed_closedBall.inter
      (isClosed_le (continuous_abs.comp L.continuous) continuous_const)).nullMeasurableSet)
    (fun i j _ hij => inter_subset_inter_right _ fun y hy => le_trans hy hij)
    ⟨1, one_pos, ((measure_mono inter_subset_left).trans_lt measure_closedBall_lt_top).ne⟩
  -- The intersection of the slabs lies in the kernel, which is null.
  have hnull : μ (⋂ δ > (0 : ℝ), closedBall (0 : E) R ∩ {y | |L y| ≤ δ}) = 0 := by
    refine measure_mono_null (fun y hy => ?_) (Measure.addHaar_submodule μ _ hker)
    simp only [mem_iInter, mem_inter_iff, mem_ofPred_eq] at hy
    simp only [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    exact abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => by simpa using (hy ε hε).2)
  rw [hnull] at hlim
  exact hlim

end TauCeti
