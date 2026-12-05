/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Smooth plateaus on intervals

Two translated smooth transitions produce a cutoff with controlled derivative on the
endpoint intervals and value one on the intervening interval.
-/

public noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace Real.smoothTransition

/-- The smooth plateau on `[a, b]` with transition width `δ`. -/
def plateau (a b δ t : ℝ) : ℝ :=
  smoothTransition ((t - a) / δ) * smoothTransition ((b - t) / δ)

/-- The plateau is smooth at every order. -/
theorem contDiff_plateau {a b δ : ℝ} : ContDiff ℝ ∞ (plateau a b δ) := by
  have hleft : ContDiff ℝ ∞ (fun t : ℝ ↦ (t - a) / δ) := by fun_prop
  have hright : ContDiff ℝ ∞ (fun t : ℝ ↦ (b - t) / δ) := by fun_prop
  exact (smoothTransition.contDiff.comp hleft).mul (smoothTransition.contDiff.comp hright)

/-- The plateau takes values in the closed unit interval. -/
theorem plateau_mem_Icc (a b δ t : ℝ) : plateau a b δ t ∈ Icc 0 1 :=
  ⟨mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _),
    (mul_le_of_le_one_right (smoothTransition.nonneg _)
      (smoothTransition.le_one _)).trans (smoothTransition.le_one _)⟩

/-- The plateau vanishes outside the open interval between the endpoints. -/
theorem plateau_eq_zero {a b δ t : ℝ} (hδ : 0 < δ) (ht : t ∉ Ioo a b) :
    plateau a b δ t = 0 := by
  rw [mem_Ioo, not_and_or, not_lt, not_lt] at ht
  rcases ht with ht | ht
  · rw [plateau, smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr ht) hδ.le), zero_mul]
  · rw [plateau, smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr ht) hδ.le), mul_zero]

/-- The plateau is one at points at least one transition width from both endpoints. -/
theorem plateau_eqOn_one {a b δ : ℝ} (hδ : 0 < δ) :
    EqOn (plateau a b δ) (fun _ ↦ 1) (Icc (a + δ) (b - δ)) := by
  intro t ht
  have hleft : 1 ≤ (t - a) / δ := (one_le_div hδ).2 (by linarith [ht.1])
  have hright : 1 ≤ (b - t) / δ := (one_le_div hδ).2 (by linarith [ht.2])
  simp only [plateau, smoothTransition.one_of_one_le hleft,
    smoothTransition.one_of_one_le hright, mul_one]

/-- On the open middle interval the plateau is locally constant. -/
theorem plateau_eventuallyEq_one {a b δ t : ℝ} (hδ : 0 < δ)
    (ht : t ∈ Ioo (a + δ) (b - δ)) :
    plateau a b δ =ᶠ[𝓝 t] fun _ ↦ 1 := by
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
  exact plateau_eqOn_one hδ (Ioo_subset_Icc_self hs)

/-- At either unit-width endpoint transition the derivative has the bound of the original
smooth transition, provided the endpoint intervals are disjoint. -/
theorem abs_deriv_plateau_le {a b D t : ℝ} (hab : a + 2 ≤ b)
    (hD : ∀ x, ‖deriv smoothTransition x‖ ≤ D)
    (ht : t ∈ Ioo a (a + 1) ∨ t ∈ Ioo (b - 1) b) :
    |deriv (plateau a b 1) t| ≤ D := by
  rcases ht with ht | ht
  · have heq : plateau a b 1 =ᶠ[𝓝 t] fun s ↦ smoothTransition (s - a) := by
      filter_upwards [gt_mem_nhds (show t < b - 1 by linarith [ht.2])] with s hs
      rw [plateau, div_one, div_one,
        smoothTransition.one_of_one_le (x := b - s) (by linarith), mul_one]
    have hd : HasDerivAt (fun s ↦ smoothTransition (s - a))
        (deriv smoothTransition (t - a)) t := by
      simpa only [smul_eq_mul, one_mul, Function.comp_def] using
        ((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero (t - a)).hasDerivAt.scomp
          t ((hasDerivAt_id' t).sub_const a)
    rw [heq.deriv_eq, hd.deriv]
    simpa only [Real.norm_eq_abs] using hD (t - a)
  · have heq : plateau a b 1 =ᶠ[𝓝 t] fun s ↦ smoothTransition (b - s) := by
      filter_upwards [lt_mem_nhds (show a + 1 < t by linarith [ht.1])] with s hs
      rw [plateau, div_one, div_one,
        smoothTransition.one_of_one_le (x := s - a) (by linarith), one_mul]
    have hd : HasDerivAt (fun s ↦ smoothTransition (b - s))
        (-deriv smoothTransition (b - t)) t := by
      simpa only [neg_smul, one_smul, Function.comp_def] using
        ((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero (b - t)).hasDerivAt.scomp
          t ((hasDerivAt_id' t).const_sub b)
    rw [heq.deriv_eq, hd.deriv, abs_neg]
    simpa only [Real.norm_eq_abs] using hD (b - t)

end Real.smoothTransition
