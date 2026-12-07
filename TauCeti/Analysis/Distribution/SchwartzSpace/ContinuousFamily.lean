/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

/-!
# Continuous families of Schwartz functions

A family `G : X → 𝓢(E, F)` that is continuous into the Schwartz space is jointly continuous as a
function of the parameter and the point, and is uniformly rapidly decreasing over a compact set of
parameters: every Schwartz seminorm is continuous on the Schwartz space, so the weighted bounds
`(1 + ‖y‖) ^ k ‖D^n f y‖ ≤ C` hold uniformly over the family. This is the domination that
integrals of time-dependent Schwartz data need, for instance Duhamel integrals with a forcing term
continuous into the Schwartz space.

## Main statements

* `SchwartzMap.instContinuousEval`: evaluation `𝓢(E, F) × E → F` is jointly continuous, so
  `(x, y) ↦ G x y` is continuous for a continuous family `G`.
* `IsCompact.exists_one_add_norm_pow_mul_norm_iteratedFDeriv_le_of_continuousOn`: for a family
  `G` of Schwartz functions continuous on a compact set `K`, there is `C` with
  `(1 + ‖y‖) ^ k ‖D^n (G x) y‖ ≤ C` for all `x ∈ K` and all `y`.
* `IsCompact.exists_pow_mul_norm_le_of_continuousOn`: the same decay in the weighted form
  `‖y‖ ^ n ‖G x y‖ ≤ C (1 + ‖y‖) ^ (-k)`, which turns into domination by an integrable function.
-/

public section

open scoped SchwartzMap

variable {E F X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [TopologicalSpace X]

/-- Evaluation of Schwartz functions is jointly continuous, since it factors through the
continuous inclusion into bounded continuous functions. -/
instance SchwartzMap.instContinuousEval : ContinuousEval 𝓢(E, F) E F :=
  ContinuousEval.of_continuous_forget (SchwartzMap.toBoundedContinuousFunctionCLM ℝ E F).continuous

/-- **Uniform decay of a continuous family of Schwartz functions.** If `G` is continuous on a
compact set `K`, then for all `k` and `n` there is `C` with `(1 + ‖y‖) ^ k ‖D^n (G x) y‖ ≤ C` for
every `x ∈ K` and every `y`. -/
theorem IsCompact.exists_one_add_norm_pow_mul_norm_iteratedFDeriv_le_of_continuousOn
    {K : Set X} (hK : IsCompact K) {G : X → 𝓢(E, F)} (hG : ContinuousOn G K) (k n : ℕ) :
    ∃ C, ∀ x ∈ K, ∀ y, (1 + ‖y‖) ^ k * ‖iteratedFDeriv ℝ n (G x) y‖ ≤ C := by
  -- The finite supremum of seminorms in Mathlib's bound is at most their sum `q`, which is
  -- continuous along `G`, hence bounded on `K`.
  set q : 𝓢(E, F) → ℝ := fun f ↦
    ∑ m ∈ Finset.Iic (k, n), SchwartzMap.seminorm ℝ m.1 m.2 f
  have hqc : ContinuousOn (fun x ↦ q (G x)) K :=
    continuousOn_finsetSum _ fun m _ ↦
      (SchwartzMap.continuous_seminorm m.1 m.2).comp_continuousOn hG
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hqc
  refine ⟨2 ^ k * C, fun x hx y ↦ ?_⟩
  calc (1 + ‖y‖) ^ k * ‖iteratedFDeriv ℝ n (G x) y‖
      ≤ 2 ^ k * (Finset.Iic (k, n)).sup (fun m ↦ SchwartzMap.seminorm ℝ m.1 m.2) (G x) :=
        (G x).one_add_le_sup_seminorm_apply (m := (k, n)) le_rfl le_rfl y
    _ ≤ 2 ^ k * q (G x) := by
        gcongr
        exact Seminorm.finset_sup_apply_le (Finset.sum_nonneg fun m _ ↦ apply_nonneg _ _)
          fun m hm ↦ Finset.single_le_sum
            (f := fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℝ m.1 m.2 (G x))
            (fun m _ ↦ apply_nonneg _ _) hm
    _ ≤ 2 ^ k * C := by
        gcongr
        exact (Real.le_norm_self _).trans (hC x hx)

/-- **Uniform decay of a continuous family of Schwartz functions, weighted form.** If `G` is
continuous on a compact set `K`, then for all `n` and `k` there is `C ≥ 0` with
`‖y‖ ^ n ‖G x y‖ ≤ C (1 + ‖y‖) ^ (-k)` for every `x ∈ K` and every `y`. -/
theorem IsCompact.exists_pow_mul_norm_le_of_continuousOn {K : Set X} (hK : IsCompact K)
    {G : X → 𝓢(E, F)} (hG : ContinuousOn G K) (n k : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ x ∈ K, ∀ y, ‖y‖ ^ n * ‖G x y‖ ≤ C * (1 + ‖y‖) ^ (-(k : ℝ)) := by
  obtain ⟨C, hC⟩ := hK.exists_one_add_norm_pow_mul_norm_iteratedFDeriv_le_of_continuousOn hG
    (n + k) 0
  simp only [norm_iteratedFDeriv_zero] at hC
  refine ⟨max C 0, le_max_right _ _, fun x hx y ↦ ?_⟩
  have hpos : 0 < (1 + ‖y‖) ^ k := by positivity
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ hpos]
  calc ‖y‖ ^ n * ‖G x y‖ * (1 + ‖y‖) ^ k ≤ (1 + ‖y‖) ^ n * ‖G x y‖ * (1 + ‖y‖) ^ k := by
        gcongr
        linarith [norm_nonneg y]
    _ = (1 + ‖y‖) ^ (n + k) * ‖G x y‖ := by ring
    _ ≤ max C 0 := (hC x hx y).trans (le_max_left _ _)
