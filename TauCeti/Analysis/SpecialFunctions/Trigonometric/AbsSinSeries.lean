/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.SpecialFunctions.Complex.Log.UnitCircle

/-!
# The Fourier series of `|sin|`

The function `|sin θ|` is even, `π`-periodic and continuous, and its Fourier series converges
absolutely:

`|sin θ| = 2 / π - (4 / π) ∑_{m ≥ 1} cos (2 m θ) / (4 m² - 1)`.

This file proves it in the form `Real.hasSum_cos_two_mul_div_four_mul_sq_sub_one`:
`∑_{m ≥ 1} cos (2 m θ) / (4 m² - 1) = 1 / 2 - (π / 4) |sin θ|` for every real `θ`. At `θ = 0` it
is the telescoping sum `∑_{m ≥ 1} 1 / (4 m² - 1) = 1 / 2`. The expansion turns sums of
`|sin (j x)| / j` into averages of the cosine sums `∑ cos (j y) / j`, which is how Pomerance bounds
the former in his explicit Pólya–Vinogradov inequalities.

## Implementation notes

Rather than computing Fourier coefficients, the partial sums are evaluated in closed form. Since
`1 / (4 m² - 1) = (1 / (2m - 1) - 1 / (2m + 1)) / 2` and
`2 sin θ sin ((2m + 1) θ) = cos (2m θ) - cos ((2m + 2) θ)`, induction on `M` gives

`∑_{m=1}^M cos (2 m θ) / (4 m² - 1) = (1 - cos (2 M θ) / (2 M + 1)) / 2 - sin θ · O_M(θ)`,

where `O_M(θ) = ∑_{n ≤ 2M} sin (n θ) / n - (1 / 2) ∑_{n ≤ M} sin (2 n θ) / n` is the partial sum
of the sine series over the odd `n < 2M`. For `0 < θ < π` the sawtooth series
`Real.tendsto_sum_Icc_sin_mul_div` at `θ` and at `2θ` gives `O_M(θ) → (π - θ) / 2 - (π - 2θ) / 4
= π / 4`, and both sides of the expansion are `π`-periodic.

## References

* C. Pomerance, *Remarks on the Pólya–Vinogradov inequality*, Integers 11 (2011), 531–542,
  proof of Lemma 3.
-/

public section

open Finset Filter Topology
open scoped Real

namespace Real

/-- The partial sums of the Fourier series of `|sin|` in closed form, in terms of partial sums of
the sawtooth series at `θ` and `2θ`. -/
private theorem sum_range_cos_two_mul_div_four_mul_sq_sub_one (θ : ℝ) (M : ℕ) :
    ∑ m ∈ range M, cos (2 * (m + 1) * θ) / (4 * (m + 1) ^ 2 - 1) =
      (1 - cos (2 * M * θ) / (2 * M + 1)) / 2 - sin θ *
        (∑ n ∈ Icc 1 (2 * M), sin (n * θ) / n - (∑ n ∈ Icc 1 M, sin (n * (2 * θ)) / n) / 2) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_range_succ, ih, show 2 * (M + 1) = 2 * M + 1 + 1 by ring,
      sum_Icc_succ_top (by omega), sum_Icc_succ_top (by omega), sum_Icc_succ_top (by omega)]
    push_cast
    have h₁ : cos (2 * M * θ) = cos ((2 * M + 1) * θ) * cos θ + sin ((2 * M + 1) * θ) * sin θ := by
      rw [← cos_sub]; ring_nf
    have h₂ : cos (2 * (M + 1) * θ) =
        cos ((2 * M + 1) * θ) * cos θ - sin ((2 * M + 1) * θ) * sin θ := by
      rw [← cos_add]; ring_nf
    have h₃ : sin ((M + 1) * (2 * θ)) = sin ((2 * M + 1 + 1) * θ) := by ring_nf
    rw [h₁, h₂, h₃, show 4 * ((M : ℝ) + 1) ^ 2 - 1 = (2 * M + 1) * (2 * M + 3) by ring]
    field_simp
    ring

/-- For `0 ≤ θ < π`, the partial sums of the Fourier series of `|sin|` tend to
`1 / 2 - (π / 4) sin θ`. -/
private theorem tendsto_sum_range_cos_two_mul_div_four_mul_sq_sub_one {θ : ℝ}
    (hθ : θ ∈ Set.Ico 0 π) :
    Tendsto (fun M : ℕ ↦ ∑ m ∈ range M, cos (2 * (m + 1) * θ) / (4 * (m + 1) ^ 2 - 1)) atTop
      (𝓝 (1 / 2 - π / 4 * sin θ)) := by
  simp_rw [sum_range_cos_two_mul_div_four_mul_sq_sub_one]
  -- The boundary term `cos (2 M θ) / (2 M + 1)` tends to `0`.
  have hcos : Tendsto (fun M : ℕ ↦ cos (2 * M * θ) / (2 * M + 1)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun M ↦ ?_) (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [norm_div, norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * M + 1)]
    exact div_le_div₀ zero_le_one (abs_cos_le_one _) (by positivity)
      (by linarith [M.cast_nonneg (α := ℝ)])
  -- The odd part of the sawtooth series tends to `π / 4`; at `θ = 0` its factor `sin θ` vanishes.
  have hodd : Tendsto (fun M : ℕ ↦ sin θ * (∑ n ∈ Icc 1 (2 * M), sin (n * θ) / n -
      (∑ n ∈ Icc 1 M, sin (n * (2 * θ)) / n) / 2)) atTop (𝓝 (sin θ * (π / 4))) := by
    rcases hθ.1.eq_or_lt with rfl | hθ₀
    · simp
    have h₁ : Tendsto (fun M : ℕ ↦ ∑ n ∈ Icc 1 (2 * M), sin (n * θ) / n) atTop
        (𝓝 ((π - θ) / 2)) := (tendsto_sum_Icc_sin_mul_div ⟨hθ₀, by linarith [hθ.2, pi_pos]⟩).comp
      (tendsto_atTop_mono (fun M ↦ by omega : ∀ M : ℕ, M ≤ 2 * M) tendsto_id)
    have h₂ := tendsto_sum_Icc_sin_mul_div (θ := 2 * θ) ⟨by positivity, by linarith [hθ.2]⟩
    convert (h₁.sub (h₂.div_const 2)).const_mul (sin θ) using 2
    ring
  convert ((hcos.const_sub 1).div_const 2).sub hodd using 2
  ring

/-- **The Fourier series of `|sin|`.** For every real `θ`,
`∑_{m ≥ 1} cos (2 m θ) / (4 m² - 1) = 1 / 2 - (π / 4) |sin θ|`; equivalently
`|sin θ| = 2 / π - (4 / π) ∑_{m ≥ 1} cos (2 m θ) / (4 m² - 1)`. -/
theorem hasSum_cos_two_mul_div_four_mul_sq_sub_one (θ : ℝ) :
    HasSum (fun m : ℕ ↦ cos (2 * (m + 1) * θ) / (4 * (m + 1) ^ 2 - 1))
      (1 / 2 - π / 4 * |sin θ|) := by
  -- Both sides are `π`-periodic in `θ`, so it suffices to take `0 ≤ θ < π`.
  have hper : Function.Periodic
      (fun θ : ℝ ↦ ((fun m : ℕ ↦ cos (2 * (m + 1) * θ) / (4 * (m + 1) ^ 2 - 1)), |sin θ|)) π := by
    intro θ
    ext m
    · simp only
      rw [show 2 * ((m : ℝ) + 1) * (θ + π) = 2 * (m + 1) * θ + (m + 1 : ℕ) * (2 * π) by
        push_cast; ring, (cos_periodic.nat_mul (m + 1)) _]
    · simp [sin_add_pi]
  obtain ⟨y, hy, hθy⟩ := hper.exists_mem_Ico₀ pi_pos θ
  simp only [Prod.ext_iff] at hθy
  rw [hθy.1, hθy.2, abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi hy.1 hy.2.le)]
  have hsum : Summable fun m : ℕ ↦ cos (2 * (m + 1) * y) / (4 * (m + 1) ^ 2 - 1) := by
    refine Summable.of_norm_bounded ((summable_nat_add_iff 1).mpr
      (summable_one_div_nat_pow.mpr one_lt_two)) fun m ↦ ?_
    have hm : (1 : ℝ) ≤ m + 1 := by linarith [m.cast_nonneg (α := ℝ)]
    push_cast
    rw [norm_div, norm_of_nonneg (by nlinarith [hm] : (0 : ℝ) ≤ 4 * (m + 1) ^ 2 - 1)]
    exact div_le_div₀ zero_le_one (abs_cos_le_one _) (by positivity) (by nlinarith [hm])
  exact (hsum.hasSum_iff_tendsto_nat).mpr (tendsto_sum_range_cos_two_mul_div_four_mul_sq_sub_one hy)

end Real
