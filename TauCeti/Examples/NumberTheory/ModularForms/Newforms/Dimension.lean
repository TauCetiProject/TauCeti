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
coefficients `β(1) = 1`, `β(p) = -2` for a prime `p` and `β(pq) = 4` for distinct primes `p`, `q`:

* At level `11` it reads `dim S₂(Γ₀(11)) - 2 dim S₂(Γ₀(1))`, that is `1 - 2 · 0 = 1`
  (`natCast_newDimension_eleven`).
* At level `22` it reads `dim S₂(Γ₀(22)) - 2 dim S₂(Γ₀(11)) - 2 dim S₂(Γ₀(2)) + 4 dim S₂(Γ₀(1))`,
  that is `2 - 2 · 1 - 2 · 0 + 4 · 0 = 0` (`natCast_newDimension_twentyTwo`).

The dimensions `dim S₂(Γ₀(M))` are those of
`TauCeti.Examples.Analysis.Complex.ModularForms.CongruenceSubgroups.Dimension`, and `S₂(Γ₀(1)) = 0`.
The values `1` and `0` agree with the new dimensions found from the old parts in
`TauCeti.Examples.NumberTheory.ModularForms.Newforms.Nebentypus`, where the old part at level `22`
is spanned by `f(z)` and `f(2z)` for the newform `f` of level `11`.

## References

* Fred Diamond and Jerry Shurman, *A First Course in Modular Forms*, Graduate Texts in
  Mathematics 228, Springer, 2005, Theorem 5.8.3.
-/

public section

open Module CongruenceSubgroup Matrix.SpecialLinearGroup ArithmeticFunction
open scoped MatrixGroups Moebius

namespace TauCeti.Examples.NewspaceDimension

/-- **The newspace formula at level `11`**: `β(1) = 1` and `β(11) = -2` give
`dim S₂(11, 1)ⁿᵉʷ = dim S₂(Γ₀(11)) - 2 dim S₂(Γ₀(1))`, that is `1 - 2 · 0 = 1`. -/
theorem natCast_newDimension_eleven :
    (newDimension 11 : ℤ) =
      finrank ℂ (CuspForm (Gamma0 11) 2) - 2 * finrank ℂ (CuspForm (Gamma0 1) 2) := by
  rw [newDimension_def, natCast_finrank_cuspFormsNew_inf_cuspFormCharSpace_one_eq_sum_divisors,
    (show Nat.Prime 11 by decide).divisors, Finset.sum_pair (show (1 : ℕ) ≠ 11 by decide),
    show (11 : ℕ) / 1 = 11 from rfl, show (11 : ℕ) / 11 = 1 from rfl,
    moebius_mul_moebius_apply_prime (show Nat.Prime 11 by decide),
    (isMultiplicative_moebius.mul isMultiplicative_moebius).map_one]
  ring

/-- **The newspace formula at level `22`**: `β(1) = 1`, `β(2) = β(11) = -2` and `β(22) = 4` give
`dim S₂(22, 1)ⁿᵉʷ = dim S₂(Γ₀(22)) - 2 dim S₂(Γ₀(11)) - 2 dim S₂(Γ₀(2)) + 4 dim S₂(Γ₀(1))`,
that is `2 - 2 · 1 - 2 · 0 + 4 · 0 = 0`. -/
theorem natCast_newDimension_twentyTwo :
    (newDimension 22 : ℤ) = finrank ℂ (CuspForm (Gamma0 22) 2) -
      2 * finrank ℂ (CuspForm (Gamma0 11) 2) - 2 * finrank ℂ (CuspForm (Gamma0 2) 2) +
        4 * finrank ℂ (CuspForm (Gamma0 1) 2) := by
  have hβ := isMultiplicative_moebius.mul isMultiplicative_moebius
  have h2 : (μ * μ) 2 = -2 := moebius_mul_moebius_apply_prime Nat.prime_two
  have h11 : (μ * μ) 11 = -2 := moebius_mul_moebius_apply_prime (by decide)
  have h22 : (μ * μ) 22 = 4 :=
    (hβ.map_mul_of_coprime (show Nat.Coprime 2 11 by decide)).trans (by rw [h2, h11]; norm_num)
  rw [newDimension_def, natCast_finrank_cuspFormsNew_inf_cuspFormCharSpace_one_eq_sum_divisors,
    show (22 : ℕ).divisors = {1, 2, 11, 22} by decide,
    Finset.sum_insert (show (1 : ℕ) ∉ ({2, 11, 22} : Finset ℕ) by decide),
    Finset.sum_insert (show (2 : ℕ) ∉ ({11, 22} : Finset ℕ) by decide),
    Finset.sum_pair (show (11 : ℕ) ≠ 22 by decide), show (22 : ℕ) / 1 = 22 from rfl,
    show (22 : ℕ) / 2 = 11 from rfl, show (22 : ℕ) / 11 = 2 from rfl,
    show (22 : ℕ) / 22 = 1 from rfl, h22, h11, h2, hβ.map_one]
  ring

end TauCeti.Examples.NewspaceDimension
