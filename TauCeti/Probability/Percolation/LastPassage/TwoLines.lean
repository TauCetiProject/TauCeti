/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Percolation.LastPassage.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# Two-line last passage

A path switches once, so the only part of its weight that depends on the switch time
is the difference of the two lines there. For Brownian paths starting at zero this gives
the second line at the terminal time plus the running maximum of the difference.
-/

public section

open Set

namespace TauCeti.LastPassage

/-- The attainable weights on two lines are the differences at all possible switch times,
translated by the endpoint contribution. Both endpoints are allowed as switches. -/
theorem image_pathWeight_two (f : Fin 2 → ℝ → ℝ) (x y : ℝ) :
    pathWeight f '' jumpTimes 1 x y =
      (fun d ↦ d + (f 1 y - f 0 x)) '' ((fun t ↦ f 0 t - f 1 t) '' Icc x y) := by
  have weight (τ : Fin 3 → ℝ) (hτ : τ ∈ jumpTimes 1 x y) :
      pathWeight f τ = f 0 (τ 1) - f 1 (τ 1) + (f 1 y - f 0 x) := by
    rw [pathWeight_def, Fin.sum_univ_two]
    change f 0 (τ 1) - f 0 (τ 0) + (f 1 (τ (Fin.last 2)) - f 1 (τ 1)) = _
    obtain ⟨hx, hy, -⟩ := mem_jumpTimes.mp hτ
    rw [hx, hy]
    abel
  rw [image_image]
  ext w
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    exact ⟨τ 1, mem_Icc_of_mem_jumpTimes hτ 1, (weight τ hτ).symm⟩
  · rintro ⟨t, ht, rfl⟩
    let τ : Fin 3 → ℝ := fun i ↦ if i = 0 then x else if i = 1 then t else y
    have hτ : τ ∈ jumpTimes 1 x y :=
      mem_jumpTimes.mpr ⟨rfl, rfl,
        Fin.monotone_iff_le_succ.mpr (Fin.forall_fin_two.mpr ⟨ht.1, ht.2⟩)⟩
    exact ⟨τ, hτ, weight τ hτ⟩

/-- Two-line last passage via the running supremum of the difference. Only the difference
needs an upper bound, and the supremum need not be attained. -/
theorem value_two {f : Fin 2 → ℝ → ℝ} {x y : ℝ} (hxy : x ≤ y)
    (hb : BddAbove ((fun t ↦ f 0 t - f 1 t) '' Icc x y)) :
    value f x y = sSup ((fun t ↦ f 0 t - f 1 t) '' Icc x y) + (f 1 y - f 0 x) := by
  rw [value_def, image_pathWeight_two]
  exact ((OrderIso.addRight (f 1 y - f 0 x)).map_csSup' ((nonempty_Icc.mpr hxy).image _) hb).symm

end TauCeti.LastPassage
