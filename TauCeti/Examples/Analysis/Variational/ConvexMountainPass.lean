/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Variational.ConvexMountainPass
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# A minimax principle on convex sets: a check

Checks for `TauCeti.exists_lt_forall_le_zero_of_isLocalMaxOn`. The function `cos` on `K = ℝ` has the
isolated maximisers `0` and `2π`, and `ℝ` is compact modulo the translations by multiples of `2π`.
So the minimax principle gives a zero of `sin` at which `cos` is less than `1`.
-/

public section

open Set

namespace TauCeti.Examples.ConvexMountainPass

/-- The minimax principle for `cos` on `ℝ`, which finds a minimum between two maxima. -/
example : ∃ x : ℝ, Real.cos x < 1 ∧ Real.sin x = 0 := by
  have hπ := Real.pi_pos
  obtain ⟨x, -, hx, hx'⟩ := exists_lt_forall_le_zero_of_isLocalMaxOn (K := univ) (W := Real.cos)
    (W' := fun x ↦ ContinuousLinearMap.toSpanSingleton ℝ (-Real.sin x))
    (Λ := AddSubgroup.zmultiples (2 * Real.pi)) (C := Icc 0 (2 * Real.pi)) (a := 0)
    (b := 2 * Real.pi) isClosed_univ convex_univ
    (fun x _ ↦ (Real.hasDerivAt_cos x).hasFDerivAt.hasFDerivWithinAt)
    (((ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).continuous.comp
      Real.continuous_sin.neg).continuousOn)
    (fun _ _ _ _ ↦ mem_univ _)
    (by rintro _ ⟨n, rfl⟩ x -; simp)
    (by rintro _ ⟨n, rfl⟩ x -; simp)
    isCompact_Icc
    (fun x _ ↦ by
      obtain ⟨n, hn, -⟩ := existsUnique_add_zsmul_mem_Ico (by positivity : 0 < 2 * Real.pi) x 0
      exact ⟨n • (2 * Real.pi), ⟨n, rfl⟩, by simpa using Ico_subset_Icc_self hn⟩)
    (mem_univ _) (IsMaxOn.isLocalMaxOn fun x _ ↦ by simpa using Real.cos_le_one x)
    (by
      rw [nhdsWithin_univ]
      filter_upwards [Ioo_mem_nhds (by linarith : -(2 * Real.pi) < 0)
        (by linarith : 0 < 2 * Real.pi)] with x hx h
      exact (Real.cos_eq_one_iff_of_lt_of_lt hx.1 hx.2).1 (h.trans Real.cos_zero))
    (mem_univ _) (by simp) (by positivity)
  refine ⟨x, by simpa using hx, ?_⟩
  have h₁ := hx' (x + 1) (mem_univ _)
  have h₂ := hx' (x - 1) (mem_univ _)
  simp at h₁ h₂
  linarith

end TauCeti.Examples.ConvexMountainPass
