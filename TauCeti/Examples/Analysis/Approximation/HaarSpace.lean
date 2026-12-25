/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.ContinuousMap.Lattice
import TauCeti.Analysis.Approximation.HaarSpace.Uniqueness
import TauCeti.Topology.ContinuousMap.Compact

/-!
# A line of functions without unique best approximation

The multiples of `x` on `[-1, 1]` form a one-dimensional subspace of `C([-1, 1], ℝ)` which is not a
Haar space of dimension `1`, since `x` vanishes at `0`. By Haar's theorem some continuous function
has several best uniform approximations from it. An explicit one is `1 - |x|`: each `c x` with
`|c| ≤ 1` is at the least possible distance `1` from it.
-/

open Metric Set TauCeti

variable {p : C(Icc (-1 : ℝ) 1, ℝ)}

-- `p x = x` vanishes at a point, so its multiples are not a Haar space of dimension `1`. By Haar's
-- theorem some continuous function has no unique best approximation `c x`.
example (hp : ∀ x, p x = x) :
    ¬∀ f : C(Icc (-1 : ℝ) 1, ℝ), ∃! v : Submodule.span ℝ {p},
      ‖f - (v : C(Icc (-1 : ℝ) 1, ℝ))‖ =
        infDist f (Submodule.span ℝ {p} : Set C(Icc (-1 : ℝ) 1, ℝ)) := by
  have hne : p ≠ 0 := fun h ↦ by simpa [hp] using DFunLike.congr_fun h ⟨1, by simp⟩
  rw [forall_existsUnique_norm_sub_eq_infDist_iff_isHaarSpace (finrank_span_singleton hne)]
  exact fun h ↦ hne (h.eq_zero_of_card_le (s := {⟨0, by simp⟩}) (by simp)
    (Submodule.mem_span_singleton_self _) (by simp [hp]))

-- For `1 - |x|`, each `c x` with `|c| ≤ 1` is a best approximation.
example (hp : ∀ x, p x = x) (c : ℝ) (hc : |c| ≤ 1) :
    ‖(1 - |p|) - c • p‖ =
      infDist (1 - |p|) (Submodule.span ℝ {p} : Set C(Icc (-1 : ℝ) 1, ℝ)) := by
  refine le_antisymm (le_trans (b := 1) ?_ ((le_infDist ⟨0, zero_mem _⟩).2 fun w hw ↦ ?_))
    ((infDist_le_dist_of_mem (Submodule.smul_mem _ c
      (Submodule.mem_span_singleton_self _))).trans_eq (dist_eq_norm _ _))
  · refine (ContinuousMap.norm_le _ zero_le_one).2 fun x ↦ ?_
    have hx : |(x : ℝ)| ≤ 1 := abs_le.2 x.property
    have h : |c * x| ≤ |(x : ℝ)| := by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) hc
    simp only [sub_apply, smul_apply, one_apply, ContinuousMap.abs_apply, hp, smul_eq_mul,
      Real.norm_eq_abs]
    grind
  · -- At `0` every `c x` vanishes, and `1 - |x|` is `1`.
    obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.1 hw
    rw [dist_eq_norm]
    simpa [ContinuousMap.abs_apply, hp] using
      ((1 - |p|) - d • p).abs_apply_le_norm ⟨0, by simp⟩
