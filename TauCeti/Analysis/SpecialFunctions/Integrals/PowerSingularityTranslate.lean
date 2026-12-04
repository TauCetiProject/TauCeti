/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Analysis.Normed.Group.Bounded
import TauCeti.Analysis.SpecialFunctions.Integrability.Rpow
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The `L¹` modulus of continuity of a cut-off power singularity on the line

For `0 ≤ a < 1` and a Lipschitz, compactly supported cutoff `χ : ℝ → F`, translating
`|x| ^ (-a) χ(x)` by `h` with `|h| ≤ 1` changes it by `O(|h| ^ (1 - a))` in `L¹(ℝ)`. The proof
splits the difference into the change of `|x| ^ (-a)`, controlled on an interval by
`TauCeti.integral_abs_abs_add_rpow_neg_sub_le`, and the change of `χ`, controlled by its
Lipschitz constant.

## Main declarations

* `TauCeti.exists_integral_norm_rpow_neg_smul_add_sub_le`: the bound
  `∫ ‖|x + h| ^ (-a) χ(x + h) - |x| ^ (-a) χ(x)‖ ≤ C |h| ^ (1 - a)` for `|h| ≤ 1`.
-/

public section

noncomputable section

open MeasureTheory Set Metric
open scoped NNReal

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- For a cutoff `χ` bounded by `M`, `K`-Lipschitz and vanishing outside `[-R, R]`, a nonnegative
`g` and a shift `|h| ≤ 1`, `‖g (x + h) χ (x + h) - g x χ x‖` is at most
`M |g (x + h) - g x| + K |h| g x` on `(-L, L]` for `L = |R| + 2`, and vanishes outside it. -/
private theorem norm_smul_comp_add_sub_le_indicator {g : ℝ → ℝ} (hg : ∀ x, 0 ≤ g x)
    {χ : ℝ → F} {K : ℝ≥0} (hχ : LipschitzWith K χ) {M R : ℝ} (hM : ∀ x, ‖χ x‖ ≤ M)
    (hzero : ∀ y, R < |y| → χ y = 0) {h : ℝ} (hh : |h| ≤ 1) (x : ℝ) :
    ‖g (x + h) • χ (x + h) - g x • χ x‖ ≤ (Ioc (-(|R| + 2)) (|R| + 2)).indicator
      (fun x ↦ M * |g (x + h) - g x| + K * |h| * g x) x := by
  by_cases hx : x ∈ Ioc (-(|R| + 2)) (|R| + 2)
  · -- Split the difference into the change of `g` and the change of `χ`.
    have hsplit : g (x + h) • χ (x + h) - g x • χ x =
        (g (x + h) - g x) • χ (x + h) + g x • (χ (x + h) - χ x) := by
      rw [sub_smul, smul_sub]
      abel
    rw [indicator_of_mem hx, hsplit]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg (hg x), mul_comm M,
      mul_comm (K * |h| : ℝ)]
    gcongr
    · exact hM _
    · exact hg x
    · simpa [dist_eq_norm, Real.norm_eq_abs] using hχ.dist_le_mul (x + h) x
  · -- Outside `(-L, L]`, `|x| ≥ L` and `|x + h| ≥ L - 1`, both beyond `R`.
    have hxL : |R| + 2 ≤ |x| := by
      rw [mem_Ioc, not_and_or, not_lt, not_le] at hx
      rcases hx with hx | hx
      · rw [abs_of_neg (a := x) (by linarith [abs_nonneg R])]; linarith
      · rw [abs_of_pos (a := x) (by linarith [abs_nonneg R])]; linarith
    have hxh : |x| - |h| ≤ |x + h| := by
      have := abs_sub_abs_le_abs_sub x (-h)
      rwa [abs_neg, sub_neg_eq_add] at this
    rw [indicator_of_notMem hx, hzero x (by linarith [le_abs_self R]),
      hzero (x + h) (by linarith [le_abs_self R]), smul_zero, smul_zero, sub_zero, norm_zero]

/-- **The `L¹` modulus of continuity of a cut-off power singularity on the line.** For `0 ≤ a < 1`
and a Lipschitz compactly supported `χ`, translating `|x| ^ (-a) χ(x)` by `h`, `|h| ≤ 1`, changes
it by at most `C |h| ^ (1 - a)` in `L¹`. -/
theorem exists_integral_norm_rpow_neg_smul_add_sub_le {a : ℝ} (ha0 : 0 ≤ a) (ha : a < 1)
    {χ : ℝ → F} {K : ℝ≥0} (hχ : LipschitzWith K χ) (hχc : HasCompactSupport χ) :
    ∃ C, ∀ h : ℝ, ‖h‖ ≤ 1 →
      ∫ x, ‖‖x + h‖ ^ (-a) • χ (x + h) - ‖x‖ ^ (-a) • χ x‖ ≤ C * ‖h‖ ^ (1 - a) := by
  obtain ⟨M, hM⟩ := hχ.continuous.bounded_above_of_compact_support hχc
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  obtain ⟨R, hR⟩ := hχc.isCompact.isBounded.subset_closedBall (0 : ℝ)
  have hzero (y : ℝ) (hy : R < |y|) : χ y = 0 :=
    image_eq_zero_of_notMem_tsupport fun hmem ↦ by
      have := hR hmem
      rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs] at this
      linarith
  -- Both `χ (x + h)` and `χ x` vanish outside `(-L, L]`.
  set L := |R| + 2
  have hL : 0 < L := by positivity
  have hp : -1 < -a := by linarith
  have hg := intervalIntegrable_abs_rpow hp
  have hint : ∫ x in -L..L, |x| ^ (-a) = 2 * L ^ (1 - a) / (1 - a) := by
    have := integral_abs_sub_rpow_of_le (r := -a) (c := 0) (a := -L) (b := L) (by linarith)
      (by linarith) hL.le
    simp only [sub_zero] at this
    rw [this]
    simp only [zero_sub, neg_neg, neg_add_eq_sub]
    ring
  refine ⟨M * 4 / (1 - a) + K * (2 * L ^ (1 - a) / (1 - a)), fun h hh ↦ ?_⟩
  simp only [Real.norm_eq_abs] at hh ⊢
  have hA := intervalIntegrable_abs_abs_add_rpow_sub hp h (-L) L
  have hB : IntervalIntegrable (fun x ↦ M * |(|x + h| ^ (-a) - |x| ^ (-a))| + K * |h| * |x| ^ (-a))
      volume (-L) L :=
    (hA.const_mul M).add ((hg _ _).const_mul _)
  have hpt := norm_smul_comp_add_sub_le_indicator (g := fun x ↦ |x| ^ (-a))
    (fun x ↦ Real.rpow_nonneg (abs_nonneg x) _) hχ hM hzero hh
  have hh1 : |h| ≤ |h| ^ (1 - a) := Real.self_le_rpow_of_le_one (abs_nonneg h) hh (by linarith)
  calc ∫ x, ‖|x + h| ^ (-a) • χ (x + h) - |x| ^ (-a) • χ x‖
      ≤ ∫ x, (Ioc (-L) L).indicator
          (fun x ↦ M * |(|x + h| ^ (-a) - |x| ^ (-a))| + K * |h| * |x| ^ (-a)) x :=
        integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
          ((integrable_indicator_iff measurableSet_Ioc).2 hB.1) (.of_forall fun x ↦ hpt x)
    _ = M * (∫ x in -L..L, |(|x + h| ^ (-a) - |x| ^ (-a))|) +
          K * |h| * ∫ x in -L..L, |x| ^ (-a) := by
        rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le (by linarith),
          intervalIntegral.integral_add (hA.const_mul M) ((hg _ _).const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    _ ≤ M * (4 * |h| ^ (1 - a) / (1 - a)) + K * |h| ^ (1 - a) * (2 * L ^ (1 - a) / (1 - a)) := by
        rw [hint]
        have : 0 ≤ 2 * L ^ (1 - a) / (1 - a) := div_nonneg (by positivity) (by linarith)
        gcongr
        exact integral_abs_abs_add_rpow_neg_sub_le ha0 ha h
    _ = (M * 4 / (1 - a) + K * (2 * L ^ (1 - a) / (1 - a))) * |h| ^ (1 - a) := by ring

end TauCeti
