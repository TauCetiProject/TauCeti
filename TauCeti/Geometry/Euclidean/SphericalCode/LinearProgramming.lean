/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Zonal.Fischer
public import TauCeti.Geometry.Euclidean.SphericalCode.Basic

/-!
# The linear programming bound for spherical codes

A polynomial with nonnegative zonal coefficients, a strictly positive degree-zero
coefficient, and nonpositive values on the allowed inner products of distinct points bounds
the size of every spherical code. This is the linear programming bound of Delsarte, Goethals
and Seidel, *Spherical codes and designs* (1977).
See also Henry Cohn, *Packing, coding, and ground states*, Lecture 4, Theorem 4.1.
-/

public section

open Finset Polynomial
open scoped InnerProductSpace

namespace TauCeti

variable {n d : ℕ} {s : ℝ} {c : ℕ → ℝ} {h : ℝ[X]}
  {S : Finset (EuclideanSpace ℝ (Fin n))}

/-- **Delsarte–Goethals–Seidel linear programming bound.** If `h` has nonnegative
zonal coefficients with positive degree-zero coefficient and is nonpositive on `[-1, s]`,
a spherical code with bound `s` has at most `h(1) / c 0` points. -/
theorem IsSphericalCode.card_le_eval_one_div (hS : IsSphericalCode S s)
    (hh : h = ∑ k ∈ range (d + 1), C (c k) * zonalPolynomial n k)
    (hc : ∀ k, 0 < k → k ≤ d → 0 ≤ c k) (hc0 : 0 < c 0)
    (hneg : ∀ t ∈ Set.Icc (-1 : ℝ) s, h.eval t ≤ 0) :
    (S.card : ℝ) ≤ h.eval 1 / c 0 := by
  rw [le_div_iff₀ hc0]
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp only [card_empty, Nat.cast_zero, zero_mul, hh, eval_finsetSum, eval_mul, eval_C,
      zonalPolynomial_eval_one, mul_one]
    refine sum_nonneg fun k hk ↦ ?_
    rcases k.eq_zero_or_pos with rfl | hk0
    · exact hc0.le
    · exact hc k hk0 (Nat.le_of_lt_succ (mem_range.mp hk))
  have hle := (le_sum_sum_eval_of_zonalPolynomial (fun _ ↦ hS.norm_eq_one) hh
    hc).trans (hS.sum_sum_inner_le (f := fun t ↦ h.eval t) hneg)
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hne.card_pos : (0 : ℝ) < S.card)
  linear_combination hle

end TauCeti
