/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import TauCeti.Combinatorics.SimpleGraph.BoxPower

/-!
# Graph distance in uniform grids of the unit cube

The triadic formula is from X. Zhou, *On the multiplicity one conjecture in min-max
theory* (2020), Appendix A, p. 37.
-/

public section

namespace SimpleGraph

/-- On a grid of mesh `1 / n`, graph distance is `n` times the physical ℓ¹ distance.
At `n = 0` the grid has only one vertex. -/
theorem dist_uniformGrid {m n : ℕ} (x y : Fin m → Fin (n + 1)) :
    (((pathGraph (n + 1)).boxPower m).dist x y : ℝ) =
      n * ∑ i, |((x i).val : ℝ) / n - ((y i).val : ℝ) / n| := by
  obtain rfl | hn := Nat.eq_zero_or_pos n
  · have he : x = y := funext fun i ↦ Fin.ext (by omega)
    rw [he, dist_self]
    simp
  rw [dist_boxPower_pathGraph, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← sub_div, abs_div, abs_of_pos h, mul_div_cancel₀ _ h.ne',
    Nat.dist_eq_max_sub_min, Nat.cast_sub min_le_max, Nat.cast_max, Nat.cast_min,
    max_sub_min_eq_abs']

/-- In the triadic grid of the unit cube, combinatorial distance is the sum of the
absolute differences of the physical coordinates multiplied by the subdivision factor. -/
theorem dist_triadicGrid {m k : ℕ} (x y : Fin m → Fin (3 ^ k + 1)) :
    (((pathGraph (3 ^ k + 1)).boxPower m).dist x y : ℝ) =
      3 ^ k * ∑ i, |((x i).val : ℝ) / 3 ^ k - ((y i).val : ℝ) / 3 ^ k| := by
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using dist_uniformGrid x y

end SimpleGraph
