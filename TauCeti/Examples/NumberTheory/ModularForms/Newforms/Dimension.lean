/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Newforms.Dimension
import TauCeti.Examples.Analysis.Complex.ModularForms.CongruenceSubgroups.Dimension
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Index
import TauCeti.NumberTheory.ModularForms.SturmBound

/-!
# Checks of the newspace dimension formula at levels `11`, `13` and `22`

In weight two, the newspace dimension formula
`dim S₂(Γ₁(N))ⁿᵉʷ = ∑_{M ∣ N} β(N / M) dim S₂(Γ₁(M))` with `β = μ * μ`
(`TauCeti.natCast_finrank_cuspFormsNew_eq_sum_divisors`) and its trivial-nebentypus form
`dim S₂(N, 1)ⁿᵉʷ = ∑_{M ∣ N} β(N / M) dim S₂(Γ₀(M))`
(`TauCeti.natCast_finrank_cuspFormsNew_inf_cuspFormCharSpace_one_eq_sum_divisors`) have the
coefficients `β(1) = 1`, `β(p) = -2` for a prime `p` and `β(pq) = 4` for distinct primes `p`, `q`
(`ArithmeticFunction.moebius_mul_moebius_apply_prime`,
`ArithmeticFunction.moebius_mul_moebius_apply_mul_of_prime`).
This file evaluates the coefficients at levels `11`, `13` and `22`:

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

The formula for `Γ₁` needs the dimensions for `Γ₁`, which can be larger:

* `finrank_cuspFormsNew_thirteen_two`, `newDimension_thirteen`: at `Γ₁(13)` the new dimension is
  `2 - 2 · 0 = 2`, as `X₁(13)` has genus `2`, but with trivial nebentypus it is `0 - 2 · 0 = 0`,
  as `X₀(13)` has genus `0`.
* `finrank_cuspFormsNew_twentyTwo_two`: at `Γ₁(22)` the new dimension is
  `6 - 2 · 1 - 2 · 0 + 4 · 0 = 4`, as `X₁(22)` and `X₁(11)` have genera `6` and `1`. The
  dimensions for `Γ₀` would give the new dimension `0` of trivial nebentypus instead.

Here `S₂(Γ₁(1)) = S₂(Γ₁(2)) = S₂(Γ₀(1)) = 0` by the Sturm bound
(`CuspForm.eq_zero_of_mul_index_lt_twelve`), since these groups have index `1`, `3` and `1`.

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

/-- Weight-two cusp forms for a subgroup of `SL(2, ℤ)` of index below `6` vanish, by the Sturm
bound. -/
private theorem finrank_cuspForm_two_eq_zero {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
    (h : Γ.index < 6) : finrank ℂ (CuspForm (Γ.map (mapGL ℝ)) 2) = 0 :=
  have : Subsingleton (CuspForm (Γ.map (mapGL ℝ)) 2) := ⟨fun f g ↦
    (CuspForm.eq_zero_of_mul_index_lt_twelve (by omega) f).trans
      (CuspForm.eq_zero_of_mul_index_lt_twelve (by omega) g).symm⟩
  finrank_zero_of_subsingleton

/-- **At `Γ₁(13)` the new dimension is `2`**: `β(1) = 1` and `β(13) = -2` give
`dim S₂(Γ₁(13))ⁿᵉʷ = dim S₂(Γ₁(13)) - 2 dim S₂(Γ₁(1)) = 2 - 2 · 0`. -/
theorem finrank_cuspFormsNew_thirteen_two : finrank ℂ (cuspFormsNew 13 2) = 2 := by
  have h13 : Nat.Prime 13 := by decide
  have hβ := isMultiplicative_moebius.mul isMultiplicative_moebius
  have h := natCast_finrank_cuspFormsNew_eq_sum_divisors (N := 13) 2
  rw [h13.divisors, Finset.sum_pair (by norm_num), Dimension.finrank_cuspForm_Gamma1_thirteen_two,
    finrank_cuspForm_two_eq_zero (Γ := Gamma1 1) (by simp [Gamma1_index])] at h
  norm_num [moebius_mul_moebius_apply_prime h13, hβ.map_one] at h
  exact_mod_cast h

/-- **At `Γ₀(13)` the new dimension is `0`**: the same coefficients give
`dim S₂(13, 1)ⁿᵉʷ = dim S₂(Γ₀(13)) - 2 dim S₂(Γ₀(1)) = 0 - 2 · 0`. -/
theorem newDimension_thirteen : newDimension 13 = 0 := by
  have h13 : Nat.Prime 13 := by decide
  have hβ := isMultiplicative_moebius.mul isMultiplicative_moebius
  have h := natCast_finrank_cuspFormsNew_inf_cuspFormCharSpace_one_eq_sum_divisors (N := 13) 2
  rw [← newDimension_def, h13.divisors, Finset.sum_pair (by norm_num),
    Dimension.finrank_cuspForm_Gamma0_thirteen_two,
    finrank_cuspForm_two_eq_zero (Γ := Gamma0 1) (by simp [Gamma0_one_top])] at h
  norm_num [moebius_mul_moebius_apply_prime h13, hβ.map_one] at h
  exact_mod_cast h

/-- **At `Γ₁(22)` the new dimension is `4`**: `β(1) = 1`, `β(2) = β(11) = -2` and `β(22) = 4` give
`dim S₂(Γ₁(22))ⁿᵉʷ = 6 - 2 · 1 - 2 · 0 + 4 · 0`, with the dimensions of `S₂(Γ₁(M))` for
`M = 22, 11, 2, 1`. Those of `S₂(Γ₀(M))`, namely `2, 1, 0, 0`, would give `0`. -/
theorem finrank_cuspFormsNew_twentyTwo_two : finrank ℂ (cuspFormsNew 22 2) = 4 := by
  have h11 : Nat.Prime 11 := by decide
  have hdiv : Nat.divisors 22 = {1, 2, 11, 22} := by decide
  have hβ := isMultiplicative_moebius.mul isMultiplicative_moebius
  have h := natCast_finrank_cuspFormsNew_eq_sum_divisors (N := 22) 2
  rw [hdiv, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_pair (by simp),
    Dimension.finrank_cuspForm_Gamma1_twentyTwo_two, Dimension.finrank_cuspForm_Gamma1_eleven_two,
    finrank_cuspForm_two_eq_zero (Γ := Gamma1 1) (by simp [Gamma1_index]),
    finrank_cuspForm_two_eq_zero (Γ := Gamma1 2)
      (by simp [Gamma1_index, Gamma0_prime_index 2 Nat.prime_two])] at h
  norm_num [moebius_mul_moebius_apply_mul_of_prime Nat.prime_two h11 (by decide),
    moebius_mul_moebius_apply_prime h11, moebius_mul_moebius_apply_prime Nat.prime_two,
    hβ.map_one] at h
  exact_mod_cast h

end TauCeti.Examples.NewspaceDimension
