/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Percolation.LastPassage.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Switching between two lines in last passage percolation

The path visits line 0 first and line 1 second. Its weight differs from the gap between
the lines at the switching time by a constant. Thus the best switch is at a maximum of
the gap. The two endpoint switches give the individual line increments, so a strict gain
over both requires an interior gap larger than both endpoint gaps.

For lines starting at zero this gives the pathwise two-line formula in the Brownian
last passage example. Neither continuity nor attainment is required for the strict gain
criterion.

## References

* D. Dauvergne, J. Ortmann and B. Virág, *The directed landscape*, Acta Math. 229
  (2022), equation (1).
-/

public section

open Set

namespace TauCeti.LastPassage

variable {x y : ℝ} {τ : Fin 3 → ℝ}

/-- A two-line path collects the gap at its switch plus the final ordinate minus the
initial ordinate. -/
theorem pathWeight_two (f : Fin 2 → ℝ → ℝ)
    (hx : τ 0 = x) (hy : τ 2 = y) :
    pathWeight f τ = f 0 (τ 1) - f 1 (τ 1) + (f 1 y - f 0 x) := by
  subst x y
  rw [pathWeight_def, Fin.sum_univ_two]
  change f 0 (τ 1) - f 0 (τ 0) + (f 1 (τ 2) - f 1 (τ 1)) = _
  ring

/-- Every switch in the closed interval is allowed, including either endpoint. -/
theorem image_pathWeight_two (f : Fin 2 → ℝ → ℝ) (x y : ℝ) :
    pathWeight f '' jumpTimes 1 x y =
      (fun r ↦ f 0 r - f 1 r + (f 1 y - f 0 x)) '' Icc x y := by
  ext w
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    obtain ⟨hx, hy, -⟩ := mem_jumpTimes.mp hσ
    exact ⟨σ 1, mem_Icc_of_mem_jumpTimes hσ 1, (pathWeight_two f hx hy).symm⟩
  · rintro ⟨r, ⟨hx, hy⟩, rfl⟩
    let σ : Fin 3 → ℝ := ![x, r, y]
    have hσ : σ ∈ jumpTimes 1 x y := by
      refine mem_jumpTimes.mpr ⟨rfl, rfl, Fin.monotone_iff_le_succ.mpr ?_⟩
      intro i
      fin_cases i
      · exact hx
      · exact hy
    exact ⟨σ, hσ, pathWeight_two f (τ := σ) rfl rfl⟩

/-- A two-line schedule dominates every admissible schedule exactly when its switch gap
dominates every gap in the interval. For an admissible schedule this characterizes optimality. -/
theorem isMaxOn_pathWeight_two_iff (f : Fin 2 → ℝ → ℝ)
    (hx : τ 0 = x) (hy : τ 2 = y) :
    IsMaxOn (pathWeight f) (jumpTimes 1 x y) τ ↔
      IsMaxOn (fun r ↦ f 0 r - f 1 r) (Icc x y) (τ 1) := by
  have h : (∀ w ∈ pathWeight f '' jumpTimes 1 x y, w ≤ pathWeight f τ) ↔
      IsMaxOn (pathWeight f) (jumpTimes 1 x y) τ := forall_mem_image
  rw [← h, image_pathWeight_two, forall_mem_image, pathWeight_two f hx hy]
  simp only [add_le_add_iff_right]
  rfl

/-- Switching strictly improves on both individual increments exactly when some interior
gap exceeds both endpoint gaps. Boundedness ensures the real supremum is meaningful. -/
theorem max_sub_lt_value_two_iff {f : Fin 2 → ℝ → ℝ} (hxy : x ≤ y)
    (hb : BddAbove (pathWeight f '' jumpTimes 1 x y)) :
    max (f 0 y - f 0 x) (f 1 y - f 1 x) < value f x y ↔
      ∃ r ∈ Ioo x y, max (f 0 x - f 1 x) (f 0 y - f 1 y) < f 0 r - f 1 r := by
  rw [value_def, lt_csSup_iff hb ((jumpTimes_nonempty_iff.mpr hxy).image _),
    image_pathWeight_two, exists_mem_image]
  simp only [max_lt_iff, mem_Icc, mem_Ioo]
  constructor
  · rintro ⟨r, ⟨hx, hy⟩, h₀, h₁⟩
    have hxr : x ≠ r := by rintro rfl; linarith
    have hry : r ≠ y := by rintro rfl; linarith
    exact ⟨r, ⟨hx.lt_of_ne hxr, hy.lt_of_ne hry⟩, by linarith, by linarith⟩
  · rintro ⟨r, ⟨hx, hy⟩, h₀, h₁⟩
    exact ⟨r, ⟨hx.le, hy.le⟩, by linarith, by linarith⟩

end TauCeti.LastPassage
