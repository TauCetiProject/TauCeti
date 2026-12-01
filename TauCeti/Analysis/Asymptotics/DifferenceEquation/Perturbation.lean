/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Analysis.SpecificLimits.ForcedIncrements

/-!
# Exact solutions near approximate solutions of second-order difference equations

Consider the difference equation

  `w (n + 2) + f n * w (n + 1) + g n * w n = 0`

over a complete normed field, and an approximate solution `u` that vanishes nowhere, with
residual `r k = u (k + 2) + f k * u (k + 1) + g k * u k`. Writing a solution as `v = x * u`, the
increments of `x` satisfy

  `(x (k + 2) - x (k + 1)) * u (k + 2) = g k * u k * (x (k + 1) - x k) - r k * x (k + 1)`.

If `‖g k‖ ‖u k‖ ≤ q ‖u (k + 2)‖` and `‖r k‖ ≤ B φ k ‖u (k + 2)‖` with a summable weight `φ ≥ 0`,
the increments are damped by `q` and forced by `B φ k ‖x (k + 1)‖`, so
`TauCeti.norm_sub_le_mul_of_norm_sub_add_two_le` bounds them by `D φ k`. Then `x` converges, and
dividing `v` by the limit gives an exact solution within `O(‖u k‖ ∑_{j ≥ k} φ j)` of `u`.

## Main results

* `TauCeti.norm_div_sub_div_le_of_difference_eq_zero`: for a solution `v`, the increments of
  `x = v / u` satisfy `‖x (k + 2) - x (k + 1)‖ ≤ q ‖x (k + 1) - x k‖ + B φ k ‖x (k + 1)‖`.
* `TauCeti.exists_difference_solution_near_of_norm_residual_le`: given bounds `D` on the
  increments and `M` on the quotient with `D ∑ φ < 1`, a solution `w` with
  `‖w k - u k‖ ≤ D / (1 - D ∑ φ) ‖u k‖ ∑_{j ≥ k} φ j`.
-/

public section

namespace TauCeti

variable {𝕜 : Type*} [NormedField 𝕜]

/-- **Increments of the quotient by an approximate solution.** For a solution `v` of the
difference equation, the increments of `x = v / u` satisfy
`‖x (k + 2) - x (k + 1)‖ ≤ q ‖x (k + 1) - x k‖ + B φ k ‖x (k + 1)‖` when
`‖g k‖ ‖u k‖ ≤ q ‖u (k + 2)‖` and the residual `r k` of `u` is at most `B φ k ‖u (k + 2)‖`: the
increments satisfy
`(x (k + 2) - x (k + 1)) u (k + 2) = g k u k (x (k + 1) - x k) - r k x (k + 1)`. -/
theorem norm_div_sub_div_le_of_difference_eq_zero {f g u v : ℕ → 𝕜} {φ : ℕ → ℝ} {q B : ℝ}
    (hu : ∀ k, u k ≠ 0) (hv : ∀ k, v (k + 2) + f k * v (k + 1) + g k * v k = 0)
    (hgu : ∀ k, ‖g k‖ * ‖u k‖ ≤ q * ‖u (k + 2)‖)
    (hr : ∀ k, ‖u (k + 2) + f k * u (k + 1) + g k * u k‖ ≤ B * φ k * ‖u (k + 2)‖) (k : ℕ) :
    ‖v (k + 2) / u (k + 2) - v (k + 1) / u (k + 1)‖ ≤
      q * ‖v (k + 1) / u (k + 1) - v k / u k‖ + B * φ k * ‖v (k + 1) / u (k + 1)‖ := by
  set x : ℕ → 𝕜 := fun j ↦ v j / u j
  set r := u (k + 2) + f k * u (k + 1) + g k * u k
  have hrec : (x (k + 2) - x (k + 1)) * u (k + 2) =
      g k * u k * (x (k + 1) - x k) - r * x (k + 1) := by
    have hxu (j : ℕ) : v j = x j * u j := (div_mul_cancel₀ _ (hu j)).symm
    have h := hv k
    rw [hxu (k + 2), hxu (k + 1), hxu k] at h
    linear_combination h
  refine le_of_mul_le_mul_right ?_ (norm_pos_iff.2 (hu (k + 2)))
  calc ‖x (k + 2) - x (k + 1)‖ * ‖u (k + 2)‖
      = ‖g k * u k * (x (k + 1) - x k) - r * x (k + 1)‖ := by rw [← hrec, norm_mul]
    _ ≤ ‖g k‖ * ‖u k‖ * ‖x (k + 1) - x k‖ + ‖r‖ * ‖x (k + 1)‖ := by
        refine (norm_sub_le _ _).trans_eq ?_
        rw [norm_mul, norm_mul, norm_mul]
    _ ≤ q * ‖u (k + 2)‖ * ‖x (k + 1) - x k‖ + B * φ k * ‖u (k + 2)‖ * ‖x (k + 1)‖ :=
        add_le_add (mul_le_mul_of_nonneg_right (hgu k) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (hr k) (norm_nonneg _))
    _ = (q * ‖x (k + 1) - x k‖ + B * φ k * ‖x (k + 1)‖) * ‖u (k + 2)‖ := by ring

/-- **An exact solution near an approximate solution.** Let `u` vanish nowhere, with
`‖g k‖ ‖u k‖ ≤ q ‖u (k + 2)‖`, and let the residual of `u` be at most `B φ k ‖u (k + 2)‖`, where
`φ ≥ 0` is summable. Let `D ≥ 0` and `M` satisfy `D ∑ φ < 1`, `1 + D ∑ φ ≤ M` and
`(q D + B M) φ k ≤ D φ (k + 1)` for every `k`. Then the difference equation has a solution `w`
with `‖w k - u k‖ ≤ D / (1 - D ∑ φ) ‖u k‖ ∑_{j ≥ k} φ j`.

The solution is a multiple of the one that agrees with `u` at `0` and `1`: the increments of its
quotient by `u` are at most `D φ k`, and the quotient tends to a limit of norm at least
`1 - D ∑ φ`. -/
theorem exists_difference_solution_near_of_norm_residual_le [CompleteSpace 𝕜] {f g u : ℕ → 𝕜}
    {φ : ℕ → ℝ} {q B D M : ℝ} (hu : ∀ k, u k ≠ 0) (hgu : ∀ k, ‖g k‖ * ‖u k‖ ≤ q * ‖u (k + 2)‖)
    (hr : ∀ k, ‖u (k + 2) + f k * u (k + 1) + g k * u k‖ ≤ B * φ k * ‖u (k + 2)‖)
    (hφ0 : ∀ k, 0 ≤ φ k) (hφ : Summable φ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hsmall : D * ∑' k, φ k < 1) (hM : 1 + D * ∑' k, φ k ≤ M)
    (hstep : ∀ k, (q * D + B * M) * φ k ≤ D * φ (k + 1)) :
    ∃ w : ℕ → 𝕜, (∀ k, w (k + 2) + f k * w (k + 1) + g k * w k = 0) ∧
      ∀ k, ‖w k - u k‖ ≤ D / (1 - D * ∑' j, φ j) * ‖u k‖ * ∑' j, φ (j + k) := by
  -- `v` is the solution with `v 0 = u 0` and `v 1 = u 1`
  set v : ℕ → 𝕜 := Nat.twoStepInduction (motive := fun _ ↦ 𝕜) (u 0) (u 1)
    fun k a b ↦ -(f k * b + g k * a) with hv_def
  have hv (k : ℕ) : v (k + 2) + f k * v (k + 1) + g k * v k = 0 := by
    simp only [hv_def, Nat.twoStepInduction]
    ring
  set x : ℕ → 𝕜 := fun k ↦ v k / u k with hx_def
  have hq : 0 ≤ q := le_of_mul_le_mul_right (by simpa using
    (mul_nonneg (norm_nonneg (g 0)) (norm_nonneg (u 0))).trans (hgu 0)) (norm_pos_iff.2 (hu 2))
  have hx0 : x 0 = 1 := by simp [hx_def, hv_def, Nat.twoStepInduction, div_self (hu 0)]
  have hx1 : x 1 = 1 := by simp [hx_def, hv_def, Nat.twoStepInduction, div_self (hu 1)]
  -- the increments `x (k + 1) - x k` are at most `D φ k`
  have hdist (k : ℕ) : dist (x k) (x k.succ) ≤ D * φ k :=
    ((dist_comm _ _).trans (dist_eq_norm _ _)).trans_le <|
      norm_sub_le_mul_of_norm_sub_add_two_le
        (norm_div_sub_div_le_of_difference_eq_zero hu hv hgu hr) hφ0 hφ hq hB hD
        (by rw [hx1, hx0, sub_self, norm_zero]; exact mul_nonneg hD (hφ0 0))
        (by rwa [hx0, norm_one]) hstep k
  -- so `x` tends to some `L`, with `‖x k - L‖ ≤ D ∑_{j ≥ k} φ j`, and `‖L‖ ≥ 1 - D ∑ φ`
  have hDφ : Summable fun k ↦ D * φ k := hφ.mul_left D
  obtain ⟨L, hxL⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_dist_le_of_summable _ hdist hDφ)
  have htail (k : ℕ) : ‖x k - L‖ ≤ D * ∑' j, φ (j + k) := by
    rw [← dist_eq_norm, ← tsum_mul_left]
    simpa only [add_comm k] using dist_le_tsum_of_dist_le_of_tendsto _ hdist hDφ hxL k
  have hS : 0 < 1 - D * ∑' j, φ j := sub_pos.2 hsmall
  have hL : 1 - D * ∑' j, φ j ≤ ‖L‖ := by
    have h := htail 0
    simp only [add_zero, hx0] at h
    linarith [norm_le_norm_add_norm_sub' (1 : 𝕜) L, norm_one (α := 𝕜)]
  have hL0 : 0 < ‖L‖ := hS.trans_le hL
  -- the solution is `v / L`
  refine ⟨fun k ↦ v k / L, fun k ↦ ?_, fun k ↦ ?_⟩
  · linear_combination hv k / L
  · have heq : v k / L - u k = u k * (x k - L) / L := by
      simp only [hx_def]
      field_simp [hu k, norm_pos_iff.1 hL0]
    rw [heq, norm_div, norm_mul, div_le_iff₀ hL0]
    have hT : 0 ≤ ∑' j, φ (j + k) := tsum_nonneg fun j ↦ hφ0 _
    calc ‖u k‖ * ‖x k - L‖ ≤ ‖u k‖ * (D * ∑' j, φ (j + k)) :=
          mul_le_mul_of_nonneg_left (htail k) (norm_nonneg _)
      _ = D / (1 - D * ∑' j, φ j) * ‖u k‖ * (∑' j, φ (j + k)) * (1 - D * ∑' j, φ j) := by
          field_simp [hS.ne']
      _ ≤ D / (1 - D * ∑' j, φ j) * ‖u k‖ * (∑' j, φ (j + k)) * ‖L‖ :=
          mul_le_mul_of_nonneg_left hL
            (mul_nonneg (mul_nonneg (div_nonneg hD hS.le) (norm_nonneg _)) hT)

end TauCeti
