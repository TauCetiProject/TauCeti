/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Perron.ZeroSum

/-!
# Error from the retained zeros in a Dirichlet explicit formula

Extract the upper endpoint of the exceptional term and charge its lower endpoint to the
error. Retained zeros with real part at least `1/2` are estimated by the power sum
`∑ x ^ re ρ` without logarithmic loss, the form to which a log-free zero density estimate
applies. Bounding that sum relative to the depleted main term `x - x ^ β / β` also uses
Deuring–Heilbronn repulsion from the exceptional zero `β`. The split and the exceptional
normalization are those used in the proof of Linnik's theorem; see Iwaniec–Kowalski,
*Analytic Number Theory*, Chapter 18.
-/

public section

open Finset Real

namespace TauCeti

/-- Given a whole-range explicit formula with residual `A`, bound `A` plus the upper endpoint term
of a distinguished real zero `β`. For a character `χ` mod `q`, take `A` to be the twisted
Chebyshev sum `∑ n ≤ x, χ n Λ n` minus its pole term; for the zeta function, take
`A = ψ x - x`. Take `e = 1` for the exceptional character and `e = 0` when there is no
exceptional term; the range condition on `β` is only needed when `e ≠ 0`. The multiset specified
by `S` and `m` contains the retained zeros, with just the distinguished copy removed if one was
extracted. The remainder separates the low zeros, the high zeros and the lower endpoint at `a`. -/
theorem norm_add_exceptional_le_of_explicit_formula (A : ℂ) (S : Finset ℂ) (m : ℂ → ℕ)
    {a x β E : ℝ} (ha : 1 ≤ a) (hax : a ≤ x) (e : ℂ) (hβ : e ≠ 0 → 1 / 2 ≤ β ∧ β ≤ 1)
    (hformula : ‖A + e * (((x ^ β - a ^ β) / β : ℝ) : ℂ) +
      ∑ ρ ∈ S, (m ρ : ℂ) * (((x : ℂ) ^ ρ - (a : ℂ) ^ ρ) / ρ)‖ ≤ E) :
    ‖A + e * ((x ^ β / β : ℝ) : ℂ)‖ ≤
      E + 2 * ‖e‖ * a +
        (2 * √x *
          (∑ ρ ∈ S.filter (fun ρ ↦ ρ.re < 1 / 2), (m ρ : ℝ) * min 1 ‖ρ‖⁻¹) +
        4 * ∑ ρ ∈ S.filter (fun ρ ↦ 1 / 2 ≤ ρ.re), (m ρ : ℝ) * x ^ ρ.re) := by
  let Z : ℂ := ∑ ρ ∈ S, (m ρ : ℂ) * (((x : ℂ) ^ ρ - (a : ℂ) ^ ρ) / ρ)
  have hZ : ‖Z‖ ≤ _ := (norm_sum_le_of_le _ fun _ _ ↦ by
    rw [norm_mul, Complex.norm_natCast]).trans (S.sum_norm_perron_zero_terms_le_split m ha hax)
  exact (norm_add_exceptional_le_of_perron_residual ha hβ hformula).trans (add_le_add_right hZ _)

end TauCeti
