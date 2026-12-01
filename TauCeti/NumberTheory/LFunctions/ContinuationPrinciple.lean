/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude Code
-/
module

public import Mathlib.Analysis.MellinTransform
public import TauCeti.Analysis.Meromorphic.ZeroFree
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import TauCeti.Analysis.MellinInversion
import TauCeti.Analysis.MellinTransform.ZeroFree
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The continuation principle for zero-free half-planes of families

For a family of `L`-functions this is the *continuation principle*: suppose an average `J η`
attached to each member has a direct bound `O(Z^{θ + c})`, and is close, up to
`O(Z^{β* + c - σ})` with `σ > 0`, to a Mellin integral whose integrand carries
`exp ((s - 5/6)²) H η / (L η D η)`. Here `β*` is the zero abscissa of the family
(`TauCeti.zeroAbscissa`). Then `β* ≤ θ`: otherwise a zero of some member just left of `β*` would
lie in a half-plane where the two estimates continue `1 / (L η D η)`. The exponents `θ`, `c`, `σ`
are fixed before the member, while the implied constants and the auxiliary factors may depend on
it. This is how a direct estimate for an average over a family of `L`-functions yields a
zero-free half-plane for the whole family.

The continuation itself is `TauCeti.zeroFreeRightOf_of_mellinInv_isBigO`, applied to the Gaussian
integrand on the lines `re s = 2` and `re s = 3`.

## Main results

* `TauCeti.zeroAbscissa_le_of_isBigO`: the continuation principle for a family.

## References

* OpenAI, *The Quasi-Riemann Hypothesis: A Zero-Free Half-Plane `Re(s) > 7/8`*, preprint of
  30 September 2026, Proposition 2.1, whose proof this file follows.
* B. Liu, *Improved zero-free half-planes for the quasi-Riemann hypothesis*, arXiv:2610.12234,
  Proposition 3.1.
-/

public section

open Complex Set Filter MeasureTheory Asymptotics
open scoped Topology Real

namespace TauCeti

/-- On the strip `2 ≤ re s ≤ 3`, the Gaussian factor `exp ((s - 5/6)²)` is bounded by
`exp ((13/6)² - (im s)²)`. -/
private theorem norm_cexp_sq_le {s : ℂ} (hs : s.re ∈ Icc (2 : ℝ) 3) :
    ‖cexp ((s - 5 / 6) ^ 2)‖ ≤ Real.exp ((13 / 6) ^ 2 - s.im ^ 2) := by
  rw [norm_exp]
  refine Real.exp_le_exp.2 ?_
  have : ((s - 5 / 6) ^ 2).re = (s.re - 5 / 6) ^ 2 - s.im ^ 2 := by
    simp [sq]
  rw [this]
  nlinarith [hs.1, hs.2]

/-- The Gaussian profile `t ↦ exp (a - t²) K` is integrable and tends to `0` at infinity. -/
private theorem integrable_and_tendsto_exp_sub_sq_mul (a K : ℝ) :
    Integrable (fun t : ℝ ↦ Real.exp (a - t ^ 2) * K) ∧
      Tendsto (fun t : ℝ ↦ Real.exp (a - t ^ 2) * K) (cocompact ℝ) (𝓝 0) := by
  have he (t : ℝ) : Real.exp (a - t ^ 2) * K = Real.exp a * K * Real.exp (-1 * t ^ 2) := by
    rw [neg_one_mul, Real.exp_sub, Real.exp_neg]
    ring
  simp_rw [he]
  refine ⟨(integrable_exp_neg_mul_sq one_pos).const_mul _, ?_⟩
  simpa using (tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact one_pos 0).const_mul
    (Real.exp a * K)

/-- **The continuation principle.** Let `L : ι → ℂ → ℂ` be a family each of whose members is
meromorphic on `θ < re s` and analytic and nonzero on `1 < re s`, where `1/2 ≤ θ`. For each `η`
let `D η` and `H η` be analytic and nonzero on `θ < re s`, with `H η / (L η * D η)` bounded on
`2 ≤ re s`, and put

`f η Z = (2πi)⁻¹ ∫_{re s = 2} Z^{s + c} exp ((s - 5/6)²) H η s / (L η s * D η s) ds`.

If, for each `η`, some function `J η` satisfies `J η Z = O(Z^{θ + c})` and
`J η Z - f η Z = O(Z^{β* + c - σ})` as `Z → ∞`, where `β*` is the zero abscissa of the family and
`σ > 0`, then `β* ≤ θ`, so every member is zero-free right of `θ`.

Only `c`, `θ` and `σ` are fixed in advance; the implied constants, `D`, `H` and `J` may depend on
`η`. With `θ = σ₀ + ω`, this says that when `σ₀ < β*` no such data exist with
`0 < ω < β* - σ₀` and `1/2 ≤ σ₀ + ω`. The hypotheses on `H` and `D` hold when `D η` is analytic
and nonzero on `0 < re s`, `1 / (L η * D η)` is bounded on `2 ≤ re s`, and `H η` is analytic with
`‖H η s - 1‖ ≤ 1/2` on `σ₀ < re s`. -/
theorem zeroAbscissa_le_of_isBigO {ι : Type*} {L D H : ι → ℂ → ℂ} {J : ι → ℝ → ℂ}
    {θ c σ : ℝ} (hθ : 1 / 2 ≤ θ) (hσ : 0 < σ)
    (hLm : ∀ η s, θ < s.re → MeromorphicAt (L η) s)
    (hL : ∀ η s, 1 < s.re → AnalyticAt ℂ (L η) s) (hL0 : ∀ η s, 1 < s.re → L η s ≠ 0)
    (hD : ∀ η s, θ < s.re → AnalyticAt ℂ (D η) s) (hD0 : ∀ η s, θ < s.re → D η s ≠ 0)
    (hH : ∀ η s, θ < s.re → AnalyticAt ℂ (H η) s) (hH0 : ∀ η s, θ < s.re → H η s ≠ 0)
    (hbdd : ∀ η, ∃ K, ∀ s : ℂ, 2 ≤ s.re → ‖H η s / (L η s * D η s)‖ ≤ K)
    (hJ : ∀ η, J η =O[atTop] fun Z ↦ Z ^ (θ + c))
    (hJf : ∀ η, (fun Z : ℝ ↦ J η Z - (2 * π)⁻¹ * ∫ t : ℝ, (Z : ℂ) ^ ((2 : ℂ) + t * I + c) *
        (cexp ((2 + t * I - 5 / 6) ^ 2) * H η (2 + t * I) / (L η (2 + t * I) * D η (2 + t * I))))
      =O[atTop] fun Z ↦ Z ^ (zeroAbscissa L + c - σ)) :
    zeroAbscissa L ≤ θ := by
  rcases le_or_gt 1 θ with h1 | h1
  · exact (zeroAbscissa_le (by norm_num) fun η ↦
      (zeroFreeRightOf_iff_of_analyticAt (hL η)).2 (hL0 η)).trans h1
  set θ' := max θ (zeroAbscissa L - σ)
  suffices h : ∀ η, ZeroFreeRightOf θ' (L η) by
    rcases le_max_iff.1 (zeroAbscissa_le (hθ.trans (le_max_left _ _)) h) with h' | h'
    · exact h'
    · linarith
  intro η
  obtain ⟨K, hK⟩ := hbdd η
  have hθ1 (s : ℂ) (hs : 1 < s.re) : θ < s.re := h1.trans hs
  have hθ'θ (s : ℂ) (hs : θ' < s.re) : θ < s.re := (le_max_left _ _).trans_lt hs
  refine zeroFreeRightOf_of_mellinInv_isBigO (α := 1) (σ₁ := 2) (σ₂ := 3)
    (G := fun s ↦ cexp ((s - 5 / 6) ^ 2) * H η s / (L η s * D η s))
    (W := fun s ↦ cexp ((s - 5 / 6) ^ 2) * H η s / D η s)
    (φ := fun t ↦ Real.exp ((13 / 6) ^ 2 - t ^ 2) * K) (by norm_num) (by norm_num)
    (fun s hs ↦ hLm η s (hθ'θ s hs))
    (fun s hs ↦ ((by fun_prop : AnalyticAt ℂ (fun s ↦ cexp ((s - 5 / 6) ^ 2)) s).mul
      (hH η s (hθ1 s hs))).div ((hL η s hs).mul (hD η s (hθ1 s hs)))
      (mul_ne_zero (hL0 η s hs) (hD0 η s (hθ1 s hs))))
    (fun s hs ↦ ((by fun_prop : AnalyticAt ℂ (fun s ↦ cexp ((s - 5 / 6) ^ 2)) s).mul
      (hH η s (hθ'θ s hs))).div (hD η s (hθ'θ s hs)) (hD0 η s (hθ'θ s hs)))
    (fun s hs ↦ div_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (hH0 η s (hθ'θ s hs)))
      (hD0 η s (hθ'θ s hs)))
    (fun s hs ↦ by field_simp [hL0 η s hs]) ?_ ?_ ?_ ?_
  · exact (integrable_and_tendsto_exp_sub_sq_mul _ K).1
  · exact (integrable_and_tendsto_exp_sub_sq_mul _ K).2
  · intro s hs
    rw [mul_div_assoc, norm_mul]
    exact mul_le_mul (norm_cexp_sq_le hs) (hK s hs.1) (norm_nonneg _) (Real.exp_pos _).le
  · refine mellinInv_isBigO_of_integral_cpow_add_mul_isBigO (c := c) ?_
    refine ((hJ η).trans (isBigO_rpow_rpow_atTop_of_le
      (by linarith [le_max_left θ (zeroAbscissa L - σ)]))).sub
      ((hJf η).trans (isBigO_rpow_rpow_atTop_of_le
        (by linarith [le_max_right θ (zeroAbscissa L - σ)])))
      |>.congr_left fun Z ↦ ?_
    simp only [smul_eq_mul, real_smul, ofReal_ofNat]
    ring

end TauCeti
