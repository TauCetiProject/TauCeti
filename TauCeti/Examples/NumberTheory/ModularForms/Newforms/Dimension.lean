/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Newforms.Dimension

/-!
# Checks of the newspace dimension formula at levels `11` and `22`

In weight two and trivial nebentypus, the newspace dimension formula
`dim S₂(N, 1)ⁿᵉʷ = ∑_{M ∣ N} β(N / M) dim S₂(Γ₀(M))` with `β = μ * μ`
(`TauCeti.natCast_finrank_cuspFormsNew_inf_cuspFormCharSpace_one_eq_sum_divisors`) has the
coefficients `β(1) = 1`, `β(p) = -2` for a prime `p` and `β(pq) = 4` for distinct primes `p`, `q`
(`ArithmeticFunction.moebius_mul_moebius_apply_prime`,
`ArithmeticFunction.moebius_mul_moebius_apply_mul_of_prime`).
This file evaluates the coefficients at levels `11` and `22`:

* `natCast_newDimension_eleven_eq_finrank_sub`:
  `dim S₂(11, 1)ⁿᵉʷ = dim S₂(Γ₀(11)) - 2 dim S₂(Γ₀(1))`.
* `natCast_newDimension_twentyTwo_eq_finrank_sub_sub_add`:
  `dim S₂(22, 1)ⁿᵉʷ = dim S₂(Γ₀(22)) - 2 dim S₂(Γ₀(11)) - 2 dim S₂(Γ₀(2)) + 4 dim S₂(Γ₀(1))`.

With `dim S₂(Γ₀(M)) = 1, 2, 0` for `M = 11, 22, 2`
(`TauCeti.Examples.Analysis.Complex.ModularForms.CongruenceSubgroups.Dimension`) and
`S₂(Γ₀(1)) = 0`, the right-hand sides are `1 - 2 · 0 = 1` and `2 - 2 · 1 - 2 · 0 + 4 · 0 = 0`.
These are the new dimensions `TauCeti.Examples.Nebentypus.newDimension_eleven` and
`TauCeti.Examples.Nebentypus.newDimension_twentyTwo`, which are found there from the old parts:
at level `22` the old part is spanned by `f(z)` and `f(2z)` for the newform `f` of level `11`.

## References

* Fred Diamond and Jerry Shurman, *A First Course in Modular Forms*, Graduate Texts in
  Mathematics 228, Springer, 2005, Theorem 5.8.3.
-/

public section

open Module CongruenceSubgroup Matrix.SpecialLinearGroup ArithmeticFunction
open scoped MatrixGroups Moebius

namespace TauCeti.Examples.NewspaceDimension

/-- **The newspace formula at level `11`**: `β(1) = 1` and `β(11) = -2` give
`dim S₂(11, 1)ⁿᵉʷ = dim S₂(Γ₀(11)) - 2 dim S₂(Γ₀(1))`. -/
theorem natCast_newDimension_eleven_eq_finrank_sub :
    (newDimension 11 : ℤ) =
      finrank ℂ (CuspForm (Gamma0 11) 2) - 2 * finrank ℂ (CuspForm (Gamma0 1) 2) := by
  have h11 : Nat.Prime 11 := by decide
  have hβ := isMultiplicative_moebius.mul isMultiplicative_moebius
  have hβ₁₁ : (μ * μ) 11 = -2 := moebius_mul_moebius_apply_prime h11
  rw [newDimension_def, natCast_finrank_cuspFormsNew_inf_cuspFormCharSpace_one_eq_sum_divisors,
    h11.divisors, Finset.sum_pair (by norm_num)]
  norm_num [hβ₁₁, hβ.map_one]
  ring

/-- **The newspace formula at level `22`**: `β(1) = 1`, `β(2) = β(11) = -2` and `β(22) = 4` give
`dim S₂(22, 1)ⁿᵉʷ = dim S₂(Γ₀(22)) - 2 dim S₂(Γ₀(11)) - 2 dim S₂(Γ₀(2)) + 4 dim S₂(Γ₀(1))`. -/
theorem natCast_newDimension_twentyTwo_eq_finrank_sub_sub_add :
    (newDimension 22 : ℤ) = finrank ℂ (CuspForm (Gamma0 22) 2) -
      2 * finrank ℂ (CuspForm (Gamma0 11) 2) - 2 * finrank ℂ (CuspForm (Gamma0 2) 2) +
        4 * finrank ℂ (CuspForm (Gamma0 1) 2) := by
  have h11 : Nat.Prime 11 := by decide
  have hdiv : Nat.divisors 22 = {1, 2, 11, 22} := by decide
  have hβ := isMultiplicative_moebius.mul isMultiplicative_moebius
  have hβ₂ : (μ * μ) 2 = -2 := moebius_mul_moebius_apply_prime Nat.prime_two
  have hβ₁₁ : (μ * μ) 11 = -2 := moebius_mul_moebius_apply_prime h11
  have hβ₂₂ : (μ * μ) 22 = 4 :=
    moebius_mul_moebius_apply_mul_of_prime Nat.prime_two h11 (by decide)
  rw [newDimension_def, natCast_finrank_cuspFormsNew_inf_cuspFormCharSpace_one_eq_sum_divisors,
    hdiv, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_pair (by simp)]
  norm_num [hβ₂₂, hβ₁₁, hβ₂, hβ.map_one]
  ring

end TauCeti.Examples.NewspaceDimension
