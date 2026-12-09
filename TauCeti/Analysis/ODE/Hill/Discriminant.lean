/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.Hill.Floquet

/-!
# Growth of the discriminant of Hill's equation

Let `Q : ℝ → ℝ` be continuous, and let `w_I(·, λ)`, `w_II(·, λ)` be the basic solutions of Hill's
equation `w′′ + (λ + Q(x)) w = 0` with Cauchy data `(1, 0)` and `(0, 1)` at `0`. For large `λ`
they are close to the solutions `cos(√λ x)` and `sin(√λ x)/√λ` of the equation with `Q = 0`. This
file uses the solution comparisons in `TauCeti.Analysis.ODE.Hill` for the discriminant
`Δ(λ) = w_I(π, λ) + w_II′(π, λ)` and deduces that `Δ(λ) - 2 cos(π√λ)` is
`O(e^{π|Im √λ|}/|√λ|)`. Periodicity of `Q` is not used.

## Main results

* `TauCeti.norm_hillDiscriminant_sub_two_mul_cos_le`: there is `C ≥ 0` with
  `‖Δ(λ) - 2 cos(π√λ)‖ ≤ C e^{π|Im √λ|}/|√λ|` for `|λ| ≥ 1`.
* `TauCeti.hillDiscriminant_growth`: `Δ` is entire and satisfies this bound, with the square
  root written as the principal power `λ ^ (1 / 2)`.

The square root is the principal one, `Complex.sqrt`. The proofs use the solution comparisons
`TauCeti.norm_hillWI_sub_cos_le` and `TauCeti.norm_deriv_hillWII_sub_cos_le`.

## References

* B. M. Levitan, I. S. Sargsjan, *Sturm–Liouville and Dirac Operators*, Mathematics and its
  Applications (Soviet Series) 59, Kluwer, 1991, Lemma 1.2.2, p. 6, and §1.4, pp. 18–21.
* NIST Digital Library of Mathematical Functions, 28.29.15, <https://dlmf.nist.gov/28.29>.
-/

public section

open Set MeasureTheory
open scoped Real

namespace TauCeti

variable {Q : ℝ → ℝ}

/-- **Growth of the discriminant.** For continuous `Q` there is `C ≥ 0` such that
`‖Δ(λ) - 2 cos(π√λ)‖ ≤ C e^{π|Im √λ|}/|√λ|` for all `λ` with `|λ| ≥ 1`, with the principal
square root. Here `2 cos(π√λ)` is the discriminant for `Q = 0`. -/
theorem norm_hillDiscriminant_sub_two_mul_cos_le (hQ : Continuous Q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ lam : ℂ, 1 ≤ ‖lam‖ →
      ‖hillDiscriminant Q lam - 2 * Complex.cos (π * Complex.sqrt lam)‖ ≤
        C * Real.exp (π * |(Complex.sqrt lam).im|) / ‖Complex.sqrt lam‖ := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := norm_hillWI_sub_cos_le hQ π
  obtain ⟨C₂, hC₂0, hC₂⟩ := norm_deriv_hillWII_sub_cos_le hQ π
  refine ⟨C₁ + C₂, add_nonneg hC₁0 hC₂0, fun lam hlam ↦ ?_⟩
  have h₁ := hC₁ lam hlam π Real.pi_pos.le le_rfl
  have h₂ := hC₂ lam hlam π Real.pi_pos.le le_rfl
  have hsplit : hillDiscriminant Q lam - 2 * Complex.cos (π * Complex.sqrt lam) =
      (hillWI Q lam π - Complex.cos (Complex.sqrt lam * π)) +
        (deriv (hillWII Q lam) π - Complex.cos (Complex.sqrt lam * π)) := by
    rw [hillDiscriminant_def, mul_comm (π : ℂ)]
    ring
  rw [hsplit, add_mul, add_div]
  exact (norm_add_le _ _).trans (add_le_add h₁ h₂)

/-- **Growth of the discriminant.** For continuous `Q` the discriminant `Δ` of Hill's equation is
entire, and there is `C` such that `‖Δ(λ) - 2 cos(π λ^{1/2})‖ ≤ C e^{π|Im λ^{1/2}|}/|λ^{1/2}|`
for all `λ` with `|λ| ≥ 1`, with the principal power `λ^{1/2}`. -/
theorem hillDiscriminant_growth (hQ : Continuous Q) :
    Differentiable ℂ (hillDiscriminant Q) ∧
      ∃ C : ℝ, ∀ lam : ℂ, 1 ≤ ‖lam‖ →
        ‖hillDiscriminant Q lam - 2 * Complex.cos (π * lam ^ (1 / 2 : ℂ))‖ ≤
          C * Real.exp (π * |(lam ^ (1 / 2 : ℂ)).im|) / ‖lam ^ (1 / 2 : ℂ)‖ := by
  obtain ⟨C, -, hC⟩ := norm_hillDiscriminant_sub_two_mul_cos_le hQ
  refine ⟨differentiable_hillDiscriminant hQ, C, fun lam hlam ↦ ?_⟩
  -- `Complex.sqrt lam` is by definition the principal power `lam ^ 2⁻¹`.
  simpa only [Complex.sqrt, one_div] using hC lam hlam

end TauCeti
