/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Struve.Basic
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.MellinBarnes

/-!
# Barnes contour integrals for the Struve functions

Let `-1 < c < 0`, so that the line `Re s = c` separates the poles `0, 1, 2, …` of `π / sin (π s)`
from `-1, -2, …`. The integrals of `π / sin (π s) * (Γ(3/2 + s) Γ(3/2 + ν + s))⁻¹ * w ^ s` along
this line with `w = x² / 4`, and along a loop around the poles `0, 1, 2, …` with `w = -z² / 4`,
are the Struve functions `𝐇_ν(x)` and `𝐋_ν(z)` up to elementary factors.

## Main results

* `Complex.integrable_struveH_mellinBarnes`, `Complex.struveH_mellinBarnes`: absolute convergence
  and value `-2πi (x/2)^{-ν-1} 𝐇_ν(x)` of the integral along the line, for real `x`
  and `-1 < Re ν + 2 c` (DLMF 11.5.8).
* `Complex.tendsto_struveL_mellinBarnes_loop`: the loop integral tends to
  `2πi (z/2)^{-ν-1} 𝐋_ν(z)`, for every `z ≠ 0` and every order `ν` (DLMF 11.5.9).

Both are the case `a = 3/2`, `b = ν + 3/2` of the integrals for the regularized `₁F₂(1; a, b; ·)`.

## References

* R. B. Dingle, *Asymptotic Expansions: Their Derivation and Interpretation*, Academic Press
  (1973), Chapter XVIII, §2, (8), p. 372.
* NIST *Digital Library of Mathematical Functions*, §11.5(ii), <https://dlmf.nist.gov/11.5.ii>.

The statements are adapted from B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>), `struveH_barnes` and `struveL_barnes_loop`.
-/

public section

open Complex Filter MeasureTheory
open scoped Real Topology

namespace Complex

variable {ν : ℂ}

/-- The Barnes integral for `𝐇_ν(x)` converges absolutely: for real `x`, for `c` not an integer and
`-1 < Re ν + 2 c`, the integrand is integrable along the line `Re s = c`. -/
theorem integrable_struveH_mellinBarnes (x : ℝ) {c : ℝ} (hc : ∀ k : ℤ, c ≠ k)
    (hνc : -1 < ν.re + 2 * c) :
    Integrable fun y : ℝ ↦ (π / sin (π * (c + y * I))) *
      (Gamma (3 / 2 + (c + y * I)) * Gamma (3 / 2 + ν + (c + y * I)))⁻¹ *
        ((x : ℂ) ^ 2 / 4) ^ (c + y * I) := by
  have h := integrable_mellinBarnes_one_pair (a := 3 / 2) (b := 3 / 2 + ν) (x := x ^ 2 / 4)
    (by positivity) hc (by norm_num; linarith)
  push_cast at h
  exact h

/-- **Barnes integral for the Struve function `𝐇_ν`** (DLMF 11.5.8). For real `x`,
`-1 < c < 0` and `-1 < Re ν + 2 c`,
`∫_{c-i∞}^{c+i∞} π / sin (π s) * (Γ(3/2 + s) Γ(3/2 + ν + s))⁻¹ * (x²/4)^s ds`
`= -2πi (x/2)^{-ν-1} 𝐇_ν(x)`. At `x = 0` both sides are `0`. -/
theorem struveH_mellinBarnes (x : ℝ) {c : ℝ} (hc : -1 < c) (hc0 : c < 0)
    (hνc : -1 < ν.re + 2 * c) :
    I * ∫ y : ℝ, (π / sin (π * (c + y * I))) *
      (Gamma (3 / 2 + (c + y * I)) * Gamma (3 / 2 + ν + (c + y * I)))⁻¹ *
        ((x : ℂ) ^ 2 / 4) ^ (c + y * I) =
      -2 * π * I * ((x : ℂ) / 2) ^ (-ν - 1) * struveH ν x := by
  rcases eq_or_ne x 0 with rfl | hx
  · have hν : ν + 1 ≠ 0 := fun h ↦ by
      have := congrArg re h
      simp only [add_re, one_re, zero_re] at this
      linarith
    have hs (y : ℝ) : (c : ℂ) + y * I ≠ 0 := fun h ↦ hc0.ne (by simpa using congrArg re h)
    simp [struveH_zero_right hν, zero_cpow (hs _)]
  have h := integral_mellinBarnes_one_pair (a := 3 / 2) (b := 3 / 2 + ν) (x := x ^ 2 / 4)
    (by positivity) hc hc0 (by norm_num; linarith)
  push_cast at h
  have hw : -((x : ℂ) ^ 2 / 4) = -(x / 2) ^ 2 := by ring
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx
  rw [h, hw, add_comm (3 / 2) ν, ← struveH_div_cpow ν hx0, ← neg_add', cpow_neg]
  ring

/-- **Loop integral for the modified Struve function `𝐋_ν`** (DLMF 11.5.9). For `z ≠ 0`,
`-1 < c < 0` and `h > 0`, the integral of
`π / sin (π s) * (Γ(3/2 + s) Γ(3/2 + ν + s))⁻¹ * (-z²/4)^s`, with the principal power, along the
path from `R + ih` to `c + ih` to `c - ih` to `R - ih` tends to `2πi (z/2)^{-ν-1} 𝐋_ν(z)` as
`R → ∞`. -/
theorem tendsto_struveL_mellinBarnes_loop (ν : ℂ) {z : ℂ} (hz : z ≠ 0) {c h : ℝ} (hc : -1 < c)
    (hc0 : c < 0) (hh : 0 < h) :
    Tendsto (fun R : ℝ ↦
      (∫ x in c..R, π / sin (π * (x - h * I)) *
        (Gamma (3 / 2 + (x - h * I)) * Gamma (3 / 2 + ν + (x - h * I)))⁻¹ *
          (-z ^ 2 / 4) ^ (x - h * I)) -
      (∫ x in c..R, π / sin (π * (x + h * I)) *
        (Gamma (3 / 2 + (x + h * I)) * Gamma (3 / 2 + ν + (x + h * I)))⁻¹ *
          (-z ^ 2 / 4) ^ (x + h * I)) -
      I * ∫ y in -h..h, π / sin (π * (c + y * I)) *
        (Gamma (3 / 2 + (c + y * I)) * Gamma (3 / 2 + ν + (c + y * I)))⁻¹ *
          (-z ^ 2 / 4) ^ (c + y * I))
      atTop (𝓝 (2 * π * I * (z / 2) ^ (-ν - 1) * struveL ν z)) := by
  have hw : -(-z ^ 2 / 4) = (z / 2) ^ 2 := by ring
  have hlim := tendsto_mellinBarnes_loop_one_pair (3 / 2) (3 / 2 + ν) (w := -z ^ 2 / 4)
    (by simpa using hz) hc hc0 hh
  have hval : 2 * π * I * (z / 2) ^ (-ν - 1) * struveL ν z =
      2 * π * I * regularizedHGFun {1} {3 / 2, 3 / 2 + ν} (-(-z ^ 2 / 4)) := by
    rw [hw, add_comm (3 / 2) ν, ← struveL_div_cpow ν hz, ← neg_add', cpow_neg]
    ring
  rw [hval]
  exact hlim

end Complex
