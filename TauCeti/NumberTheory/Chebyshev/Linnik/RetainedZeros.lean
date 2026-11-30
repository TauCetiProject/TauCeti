/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.NumberTheory.LFunctions.Zeros.Counting.Linnik

/-!
# The retained Perron zero contribution in Linnik's range

At height `q² exp (√(log x))`, this file bounds the retained zeros' two-endpoint Perron
contribution relative to the exceptional-zero-corrected Chebyshev main term. The bound uses
cumulative density and gap estimates at the conductor logarithm for the retained zeros with
real part at least `1/2`. The exponential factor gives a saving when `c > 0` and both
`log x / log q` and `√(log x)` are large.

See Iwaniec–Kowalski, *Analytic Number Theory*, Chapter 18, for the Linnik argument, and
P. X. Gallagher, *A large sieve density estimate near σ = 1*, Invent. Math. 11 (1970),
329–339, after (29), for the relative-error context.
-/

public section

namespace TauCeti

open Finset Real

/-- Given cumulative density and gap bounds for the retained zeros with real part at least
`1/2`, the norm of their weighted Perron sum is at most an explicit factor times the corrected
Chebyshev main term. For `c > 0`, the two exponentials decay as `log x / log q` and `√(log x)`
grow. The cutoff depends only on `A` and `κ`, not on the modulus or the finite zero family.
The lower endpoint `y i` can vary across terms; `0` gives the unsubtracted kernel.

Use `β = none` when there is no exceptional zero; then the coefficient `a` is immaterial.
If `β = some b`, omit that exceptional zero from the retained family and use the gap
`D = (1 - b) ℒ / κ`. The common factor `1 / φ(q)` is omitted on both sides. -/
theorem norm_retained_perron_zero_sum_le_in_linnik_range {A κ : ℝ} (hκ : 0 < κ) :
    ∃ L > (0 : ℝ), ∀ {C c q x : ℝ}, 0 ≤ c → 2 ≤ q → q ^ L ≤ x →
      ∀ {ι : Type*} {s : Finset ι} (ρ : ι → ℂ) (m : ι → ℕ) (w : ι → ℂ) (y : ι → ℝ)
        (β : Option ℝ) {a : ℝ}, (β.isSome → a ≤ 1) →
        (∀ b ∈ β, b ∈ Set.Ico (1 / 2 : ℝ) 1) →
      let ℒ := log (q * (q ^ 2 * exp (√(log x)) + 2))
      let D := β.elim 1 (fun b ↦ (1 - b) * ℒ / κ)
      (∀ i ∈ s, 1 / 2 ≤ (ρ i).re) →
      (∀ i ∈ s, max (c / ℒ) (κ / ℒ * log D⁻¹) ≤ 1 - (ρ i).re) →
      (∀ σ ∈ Set.Icc (1 / 2 : ℝ) 1,
        (∑ i ∈ s.filter (fun i ↦ σ ≤ (ρ i).re), (m i : ℝ)) ≤ C * exp (A * ℒ * (1 - σ))) →
      (∀ i ∈ s, ‖w i‖ ≤ 1) → (∀ i ∈ s, y i ∈ Set.Icc 0 x) →
      ‖∑ i ∈ s, (m i : ℂ) * (w i * (((x : ℂ) ^ ρ i - (y i : ℂ) ^ ρ i) / ρ i))‖ ≤
        32 * C * max 1 κ⁻¹ *
          (exp (-(c / 20) * log x / log q) + exp (-(c / 20) * √(log x))) *
          (x - β.elim 0 (fun b ↦ a * (x ^ b / b))) := by
  obtain ⟨L, hL, hrelative⟩ := exists_pos_sum_mul_le_linnik_relative_of_cumulative_le (A := A) hκ
  refine ⟨L, hL, ?_⟩
  intro C c q x hc hq hx ι s ρ m w y β a ha hβ ℒ D hstrip hgap hcount hw hy
  let K (i : ι) := ((x : ℂ) ^ ρ i - (y i : ℂ) ^ ρ i) / ρ i
  have hweight (i : ι) (hi : i ∈ s) : ‖w i * K i‖ ≤ 4 * x ^ (ρ i).re := by
    obtain ⟨hy₀, hyx⟩ := hy i hi
    have hx₀ := hy₀.trans hyx
    have hre : 0 < (ρ i).re := (by norm_num : (0 : ℝ) < 1 / 2).trans_le (hstrip i hi)
    have hnorm := (hstrip i hi).trans (Complex.re_le_norm (ρ i))
    have hpow : ‖(y i : ℂ) ^ ρ i‖ ≤ x ^ (ρ i).re := by
      rw [Complex.norm_cpow_eq_rpow_re_of_nonneg hy₀ hre.ne']
      exact rpow_le_rpow hy₀ hyx hre.le
    have hK : ‖K i‖ ≤ 4 * x ^ (ρ i).re := by
      dsimp only [K]
      rw [norm_div, div_le_iff₀ (hre.trans_le (Complex.re_le_norm _))]
      calc
        _ ≤ ‖(x : ℂ) ^ ρ i‖ + ‖(y i : ℂ) ^ ρ i‖ := norm_sub_le ..
        _ ≤ x ^ (ρ i).re + x ^ (ρ i).re := by
          rw [Complex.norm_cpow_eq_rpow_re_of_nonneg hx₀ hre.ne']
          exact add_le_add_right hpow _
        _ ≤ _ := by
          nlinarith [mul_nonneg (rpow_nonneg hx₀ (ρ i).re) (sub_nonneg.mpr hnorm)]
    exact (norm_mul_le _ _).trans (by
      simpa using mul_le_mul (hw i hi) hK (norm_nonneg _) zero_le_one)
  refine (norm_sum_le s (fun i ↦ (m i : ℂ) * (w i * K i))).trans ?_
  simpa only [norm_mul (m _ : ℂ), Complex.norm_natCast] using
    (hrelative hc hq hx ρ m (fun i ↦ ‖w i * K i‖) β ha hβ
      (fun i hi ↦ ⟨hstrip i hi, hweight i hi⟩) hgap hcount)

end TauCeti
