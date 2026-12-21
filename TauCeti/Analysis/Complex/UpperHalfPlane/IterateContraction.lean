/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Iterating a map that contracts `|a - b|² / (Im a Im b)`

For points `a`, `b` of the upper half-plane, the quantity `|a - b|² / (Im a Im b)` is
`4 sinh² (d(a, b) / 2)`, where `d` is the hyperbolic distance. A self-map `f` of a set `S` of the
upper half-plane that multiplies this quantity by at most `c²`, for a constant `|c| < 1`, need
not be a contraction for `d`, but on a set where the imaginary parts are bounded its iterates
still converge: the consecutive steps decay geometrically, `|fⁿ(w) - fⁿ⁺¹(w)| ≤ K |c|ⁿ`.

This is the mechanism behind the convergence of the fixed-point iterations that solve the
self-consistent equations for resolvent transforms, such as the Pastur equation
`m = ∫ (x - z - t m)⁻¹ dν(x)`: the Cauchy–Schwarz inequality gives the contraction of the
quantity above, and the solutions are bounded by `(Im z)⁻¹` times the mass.

## Main results

* `Complex.dist_iterate_le_of_sq_norm_sub_mul_im_le`: the steps of the iteration decay
  geometrically.
* `Complex.exists_tendsto_iterate_of_sq_norm_sub_mul_im_le`: the iterates converge.
-/

public section

open Filter Topology

namespace Complex

variable {f : ℂ → ℂ} {S : Set ℂ} {B c : ℝ} {w : ℂ}

/-- Let `f` map a set `S` of the upper half-plane with imaginary parts at most `B` into itself,
and satisfy `|f a - f b|² Im a Im b ≤ c² |a - b|² Im (f a) Im (f b)` on `S`. Then from `w ∈ S`
the steps of the iteration decay geometrically:
`|fⁿ(w) - fⁿ⁺¹(w)| ≤ B √(|w - f w|² / (Im w Im (f w))) |c|ⁿ`. -/
theorem dist_iterate_le_of_sq_norm_sub_mul_im_le (hS : Set.MapsTo f S S)
    (him : ∀ a ∈ S, 0 < a.im ∧ a.im ≤ B)
    (hf : ∀ a ∈ S, ∀ b ∈ S,
      ‖f a - f b‖ ^ 2 * (a.im * b.im) ≤ c ^ 2 * ‖a - b‖ ^ 2 * ((f a).im * (f b).im))
    (hw : w ∈ S) (n : ℕ) :
    dist (f^[n] w) (f^[n + 1] w) ≤
      B * √(‖w - f w‖ ^ 2 / (w.im * (f w).im)) * |c| ^ n := by
  simp_rw [← sq_abs c] at hf
  have hc : 0 ≤ |c| := abs_nonneg c
  generalize |c| = c at hf hc ⊢
  set u : ℕ → ℂ := fun n ↦ f^[n] w
  have hu (n : ℕ) : u (n + 1) = f (u n) := Function.iterate_succ_apply' _ _ _
  have hmem (n : ℕ) : u n ∈ S := hS.iterate n hw
  have hpos (n : ℕ) : 0 < (u n).im * (u (n + 1)).im :=
    mul_pos (him _ (hmem n)).1 (him _ (hmem (n + 1))).1
  set δ := ‖u 0 - u 1‖ ^ 2 / ((u 0).im * (u 1).im)
  -- The quantity `|uₙ - uₙ₊₁|² / (Im uₙ Im uₙ₊₁)` decreases by the factor `c²` at each step.
  have hdec (n : ℕ) : ‖u n - u (n + 1)‖ ^ 2 ≤ c ^ (2 * n) * δ * ((u n).im * (u (n + 1)).im) := by
    induction n with
    | zero => rw [mul_zero, pow_zero, one_mul, div_mul_cancel₀ _ (hpos 0).ne']
    | succ n ih =>
      have hkey := hf _ (hmem n) _ (hmem (n + 1))
      rw [← hu, ← hu] at hkey
      have hk : ‖u (n + 1) - u (n + 1 + 1)‖ ^ 2 * ((u n).im * (u (n + 1)).im) ≤
          c ^ (2 * (n + 1)) * δ * ((u (n + 1)).im * (u (n + 1 + 1)).im) *
            ((u n).im * (u (n + 1)).im) := by
        calc _ ≤ c ^ 2 * ‖u n - u (n + 1)‖ ^ 2 * ((u (n + 1)).im * (u (n + 1 + 1)).im) := hkey
          _ ≤ c ^ 2 * (c ^ (2 * n) * δ * ((u n).im * (u (n + 1)).im)) *
                ((u (n + 1)).im * (u (n + 1 + 1)).im) := by
              gcongr
              exact (hpos (n + 1)).le
          _ = _ := by ring
      exact le_of_mul_le_mul_right hk (hpos n)
  have hδ : 0 ≤ δ := div_nonneg (sq_nonneg _) (hpos 0).le
  have hB : 0 ≤ B := (him _ hw).1.le.trans (him _ hw).2
  rw [dist_eq_norm]
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  calc ‖u n - u (n + 1)‖ ^ 2 ≤ c ^ (2 * n) * δ * ((u n).im * (u (n + 1)).im) := hdec n
    _ ≤ c ^ (2 * n) * δ * (B * B) := by
        have h₀ := him _ (hmem n)
        have h₁ := him _ (hmem (n + 1))
        gcongr
        · exact h₁.1.le
        · exact h₀.2
        · exact h₁.2
    _ = (B * √δ * c ^ n) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hδ, ← pow_mul]
        ring

/-- Under the hypotheses of `Complex.dist_iterate_le_of_sq_norm_sub_mul_im_le` with `|c| < 1`,
the iterates of `f` from a point of `S` converge. -/
theorem exists_tendsto_iterate_of_sq_norm_sub_mul_im_le (hS : Set.MapsTo f S S)
    (him : ∀ a ∈ S, 0 < a.im ∧ a.im ≤ B) (hc : |c| < 1)
    (hf : ∀ a ∈ S, ∀ b ∈ S,
      ‖f a - f b‖ ^ 2 * (a.im * b.im) ≤ c ^ 2 * ‖a - b‖ ^ 2 * ((f a).im * (f b).im))
    (hw : w ∈ S) : ∃ m, Tendsto (fun n ↦ f^[n] w) atTop (𝓝 m) :=
  cauchySeq_tendsto_of_complete <|
    cauchySeq_of_le_geometric |c| _ hc (dist_iterate_le_of_sq_norm_sub_mul_im_le hS him hf hw)

end Complex
