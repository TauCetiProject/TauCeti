/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Uniform
public import TauCeti.Geometry.Euclidean.Voronoi.Tessellation
import TauCeti.Analysis.Convex.Hull

/-!
# The Voronoi cells of the integers

The integers form a closed discrete subset of `ℝ`, and the Voronoi cell of `n` is the interval
`[n - 1/2, n + 1/2]`. These cells form a locally finite family, and the cells of `n` and `n + 1`
meet in the midpoint `n + 1/2`, an exposed face of the cell of `n`. Since the convex hull of the
integers is `ℝ` (`TauCeti.convexHull_range_intCast`), the cells form a tessellation of `ℝ`, an
instance of `TauCeti.isTessellation_voronoiTess`.

## References

* R. Schneider, W. Weil, *Stochastic and Integral Geometry*, Springer, 2008, §10.2, p. 471.
-/

public section

open Set

namespace TauCeti.Examples.VoronoiIntegers

/-- The Voronoi cell of the integer `n` with respect to the integers is `[n - 1/2, n + 1/2]`. -/
theorem voronoiCellSet_range_intCast (n : ℤ) :
    voronoiCellSet (range ((↑) : ℤ → ℝ)) n = Icc ((n : ℝ) - 1 / 2) (n + 1 / 2) := by
  ext y
  simp only [mem_voronoiCellSet, forall_mem_range, Real.dist_eq, mem_Icc]
  constructor
  · -- compare with the neighbours `n - 1` and `n + 1`
    intro h
    have h₁ := h (n - 1)
    have h₂ := h (n + 1)
    push_cast at h₁ h₂
    rw [← sq_le_sq₀ (abs_nonneg _) (abs_nonneg _), sq_abs, sq_abs] at h₁ h₂
    constructor <;> nlinarith
  · -- every other integer is at distance at least `1` from `n`
    rintro ⟨h₁, h₂⟩ m
    have hyn : |y - n| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
    rcases eq_or_ne m n with rfl | hmn
    · exact le_rfl
    have hk : (1 : ℝ) ≤ |(m : ℝ) - n| := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hmn)
    have := abs_sub_abs_le_abs_sub ((m : ℝ) - n) (y - n)
    rw [show (m : ℝ) - n - (y - n) = -(y - m) by ring, abs_neg] at this
    linarith

/-- The Voronoi cells of the integers form a locally finite family. -/
theorem locallyFinite_voronoiCellSet_range_intCast :
    LocallyFinite fun x : range ((↑) : ℤ → ℝ) ↦ voronoiCellSet (range ((↑) : ℤ → ℝ)) x :=
  locallyFinite_voronoiCellSet Real.isClosedEmbedding_intCast.isInducing.isDiscrete_range
    Real.isClosed_range_intCast

/-- The Voronoi cells of the integers `n` and `n + 1` meet in the midpoint `n + 1/2`, which is an
exposed face of the cell of `n`. -/
theorem voronoiCellSet_inter_range_intCast (n : ℤ) :
    voronoiCellSet (range ((↑) : ℤ → ℝ)) n ∩ voronoiCellSet (range ((↑) : ℤ → ℝ)) (n + 1 : ℤ) =
      {(n : ℝ) + 1 / 2} ∧
    IsExposed ℝ (voronoiCellSet (range ((↑) : ℤ → ℝ)) n) {(n : ℝ) + 1 / 2} := by
  have he : voronoiCellSet (range ((↑) : ℤ → ℝ)) n ∩
      voronoiCellSet (range ((↑) : ℤ → ℝ)) (n + 1 : ℤ) = {(n : ℝ) + 1 / 2} := by
    rw [voronoiCellSet_range_intCast, voronoiCellSet_range_intCast, Int.cast_add, Int.cast_one,
      show (n : ℝ) + 1 - 1 / 2 = n + 1 / 2 by ring]
    exact Icc_inter_Icc_eq_singleton (by linarith) (by linarith)
  refine ⟨he, he ▸ isExposed_voronoiCellSet_inter (mem_range_self n) (mem_range_self (n + 1))⟩

/-- The Voronoi cells `[n - 1/2, n + 1/2]` of the integers form a tessellation of `ℝ`. -/
theorem isTessellation_voronoiTess_range_intCast :
    IsTessellation (voronoiTess (range ((↑) : ℤ → ℝ))) :=
  isTessellation_voronoiTess Real.isClosedEmbedding_intCast.isInducing.isDiscrete_range
    Real.isClosed_range_intCast convexHull_range_intCast

end TauCeti.Examples.VoronoiIntegers
