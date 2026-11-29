/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.NumberTheory.DirichletCharacter.Basic
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Perron.ZeroKernel

/-!
# Error from the retained zeros in a Dirichlet explicit formula

Extract the upper endpoint of the exceptional term and charge its lower endpoint to the
error. Retained zeros with real part at least `1/2` are estimated without logarithmic loss, so a
log-free density estimate can bound their contribution relative to the depleted main term.
The split and the exceptional normalization are those used in the proof of Linnik's theorem;
see Iwaniec–Kowalski, *Analytic Number Theory*, Chapter 18.
-/

public section

open Finset Real ArithmeticFunction

namespace DirichletCharacter

/-- Given a whole-range explicit formula, bound the twisted Chebyshev sum after removing
its pole term `P` and the upper endpoint term of the distinguished real zero `β`.
In the Dirichlet application, take `e = 1` for the exceptional character and `e = 0`
when there is no exceptional term. The multiset specified by `S` and `m` contains the
retained zeros, with just the distinguished copy removed if one was extracted.
The remainder separates the low zeros, the high zeros and the lower endpoint at `a`. -/
theorem norm_sum_vonMangoldt_add_exceptional_le_of_explicit_formula {q : ℕ}
    (χ : DirichletCharacter ℂ q) (S : Finset ℂ) (m : ℂ → ℕ) {a x β E : ℝ}
    (ha : 1 ≤ a) (hax : a ≤ x)
    (hβ : 1 / 2 ≤ β) (hβ₁ : β ≤ 1) (P e : ℂ)
    (hformula : ‖(∑ n ∈ Ioc 0 ⌊x⌋₊, χ n * vonMangoldt n) - P +
      e * (((x ^ β - a ^ β) / β : ℝ) : ℂ) +
      ∑ ρ ∈ S, (m ρ : ℂ) * (((x : ℂ) ^ ρ - (a : ℂ) ^ ρ) / ρ)‖ ≤ E) :
    ‖(∑ n ∈ Ioc 0 ⌊x⌋₊, χ n * vonMangoldt n) - P + e * ((x ^ β / β : ℝ) : ℂ)‖ ≤
      E + 2 * ‖e‖ * a +
        (2 * √x * max 1 (log x) *
          (∑ ρ ∈ S.filter (fun ρ ↦ ρ.re < 1 / 2), (m ρ : ℝ) * min 1 ‖ρ‖⁻¹) +
        4 * ∑ ρ ∈ S.filter (fun ρ ↦ 1 / 2 ≤ ρ.re), (m ρ : ℝ) * x ^ ρ.re) := by
  let Z : ℂ := ∑ ρ ∈ S, (m ρ : ℂ) * (((x : ℂ) ^ ρ - (a : ℂ) ^ ρ) / ρ)
  have hZ : ‖Z‖ ≤ _ := (norm_sum_le_of_le _ fun _ _ ↦ by
    rw [norm_mul, Complex.norm_natCast]).trans
    (TauCeti.sum_norm_perron_zero_terms_le_of_split S m ha hax)
  have hL : ‖e * ((a ^ β / β : ℝ) : ℂ)‖ ≤ 2 * ‖e‖ * a := by
    have hpow : a ^ β ≤ a := by simpa using rpow_le_rpow_of_exponent_le ha hβ₁
    have haβ : 0 ≤ a ^ β / β := by positivity
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg haβ]
    calc
      _ ≤ ‖e‖ * (2 * a) := by
        gcongr
        rw [div_le_iff₀ (by linarith : 0 < β)]
        nlinarith [mul_nonneg (sub_nonneg.mpr hβ) (show 0 ≤ a by linarith)]
      _ = _ := by ring
  let ψ : ℂ := ∑ n ∈ Ioc 0 ⌊x⌋₊, χ n * vonMangoldt n
  have hsplit : ψ - P + e * ((x ^ β / β : ℝ) : ℂ) =
      (ψ - P + e * (((x ^ β - a ^ β) / β : ℝ) : ℂ) + Z) +
        e * ((a ^ β / β : ℝ) : ℂ) - Z := by
    push_cast
    ring
  calc
    ‖ψ - P + e * ((x ^ β / β : ℝ) : ℂ)‖ ≤ _ := by rw [hsplit]; exact norm_sub_le _ _
    _ ≤ _ := add_le_add ((norm_add_le _ _).trans (add_le_add hformula hL)) hZ

end DirichletCharacter
