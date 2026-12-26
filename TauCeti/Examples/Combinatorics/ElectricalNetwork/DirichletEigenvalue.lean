/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.DirichletEigenvalue
public import TauCeti.Examples.Combinatorics.ElectricalNetwork.Capacity
import Mathlib.Tactic.FinCases

/-!
# The principal Dirichlet eigenvalue of a weighted triangle

On the triangle with conductances `c(0, 1) = 1`, `c(0, 2) = 2`, `c(1, 2) = 3`, whose weights at `0`
and `1` are `3` and `4`, the eigenvalue equations outside `B = {2}` are `3 a - b = 3 λ a` and
`4 b - a = 4 λ b`. So `12 (1 - λ)² = 1`, and the least solution is `λ_B = 1 - 1 / (2 √3)`, with
eigenfunction `(2, √3, 0)`.
-/

public section

namespace TauCeti.Examples.ElectricalNetworkCapacity

open TauCeti ElectricalNetwork

/-- The principal Dirichlet eigenvalue of the triangle outside `{2}` is `1 - 1 / (2 √3)`. -/
theorem dirichletEigenvalue_triangle : triangle.dirichletEigenvalue {2} = 1 - 1 / (2 * √3) := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hw0 : triangle.weight 0 = 3 := by
    norm_num [weight_eq_sum, triangle_cond, Fin.sum_univ_three]
  have hw1 : triangle.weight 1 = 4 := by
    norm_num [weight_eq_sum, triangle_cond, Fin.sum_univ_three]
  refine (isLeast_dirichletEigenvalue ⟨0, by decide⟩
    fun x _ => triangle.weight_pos_of_preconnected preconnected_triangle x).unique
      ⟨⟨![2, √3, 0], ?_, ?_, ?_⟩, ?_⟩
  · exact fun h => two_ne_zero (congrFun h 0)
  · simp
  · intro x hx
    fin_cases x
    · simp [triangle_cond, Fin.sum_univ_three, hw0]
      field_simp
      linarith
    · simp [triangle_cond, Fin.sum_univ_three, hw1]
      field_simp
      linarith
    · simp at hx
  · rintro l ⟨f, h0, hf, h⟩
    have hf2 := hf 2 (by simp)
    have e0 : 3 * f 0 - f 1 = 3 * l * f 0 := by
      have := h 0 (by decide)
      simp [triangle_cond, Fin.sum_univ_three, hw0, hf2] at this
      linarith
    have e1 : 4 * f 1 - f 0 = 4 * l * f 1 := by
      have := h 1 (by decide)
      simp [triangle_cond, Fin.sum_univ_three, hw1, hf2] at this
      linarith
    -- Eliminating `f 1` from the two equations gives `12 (1 - l)² = 1`.
    have hb : f 1 = 3 * (1 - l) * f 0 := by linarith
    have ha : f 0 ≠ 0 := fun ha => h0 <| by
      ext x
      fin_cases x
      exacts [ha, by simpa [ha] using hb, hf2]
    have hl : 12 * (1 - l) ^ 2 = 1 := by
      rw [hb] at e1
      refine mul_right_cancel₀ ha ?_
      linarith
    rw [sub_le_comm, le_div_iff₀ (by positivity)]
    exact abs_le_of_sq_le_sq' (by nlinarith) zero_le_one |>.2

end TauCeti.Examples.ElectricalNetworkCapacity
