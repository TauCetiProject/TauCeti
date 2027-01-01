/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.ModularSymbols.Hom.Period.Basic
public import TauCeti.NumberTheory.ModularForms.Twist.Period

import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.Algebra.Module.LinearMap.Iterate
import TauCeti.Data.Nat.Choose.Basic

/-!
# The twisted Mellin formula for period symbols

Let `f` be a cusp form of weight `w + 2` on a finite-index subgroup `Γ` of `SL(2, ℤ)`. For
`j ≤ w`, the differential functional `λ_{j,x}(P) = (j!/w!) (∂_Y^{w-j} P)(1, -x)`, where
`Y = X 1`, applied to `ψ_f({b} - {a})\) gives `2πi ∫_a^b f(z) (z - x)^j dz`.
Summing these values against a primitive Dirichlet character, and using the integral twisted
Mellin formula of `TauCeti.NumberTheory.ModularForms.Twist.Period`, expresses twisted values of
`L`-functions through the period symbol.

## Main results

* `TauCeti.ModularSymbol.eval_iterate_pderiv_periodSymbol`: the differential functional extracts
  `2πi` times a shifted period from the period symbol.
* `TauCeti.ModularSymbol.sum_dirichletCharacter_mul_eval_iterate_pderiv_periodSymbol`: the twisted
  Mellin formula written with the period symbol.

## References

* R. Pollack, *Overconvergent modular symbols*, Arizona Winter School 2011 lecture notes, §2.1,
  §2.8.
* Y. I. Manin, *Periods of parabolic forms and p-adic Hecke series*, Mat. Sb. **92** (1973),
  378–401, §1.
-/

public section

open UpperHalfPlane hiding I
open Complex OnePoint CongruenceSubgroup Matrix.SpecialLinearGroup MvPolynomial
open scoped Nat Real MatrixGroups

namespace TauCeti

variable {m : ℕ} [NeZero m] {k : ℤ}

section Symbol

/-- For `j ≤ w`, the differential functional `λ_{j,x}(P) = (j!/w!) (∂_Y^{w-j} P)(1, -x)`,
with `Y = X 1`, applied to the period symbol `ψ_f({b} - {a})` of a cusp form `f` of weight
`w + 2` on a finite-index subgroup of `SL(2, ℤ)`, gives `2πi ∫_a^b f(z) (z - x)ʲ dz`. -/
theorem ModularSymbol.eval_iterate_pderiv_periodSymbol {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
    {w j : ℕ} (hk : k = w + 2)
    (f : CuspForm (Γ.map (mapGL ℝ)) k) (hj : j ≤ w) (x : ℂ) (a b : OnePoint ℚ) :
    (j ! / w ! : ℂ) *
        eval ![1, -x] ((MvPolynomial.pderiv (1 : Fin 2))^[w - j]
          ((ModularSymbol.periodSymbol Γ hk f).val (ModularSymbols.divisor ℤ a b) :
            MvPolynomial (Fin 2) ℂ)) =
      2 * π * I * cuspIntegral (fun z : ℍ ↦ f z * ((z : ℂ) - x) ^ j) a b := by
  have hexp := ModularSymbols.cuspIntegral_mul_sub_pow_of_le f hk hj x a b
  have hcoe : ((ModularSymbol.periodSymbol Γ hk f).val (ModularSymbols.divisor ℤ a b) :
      MvPolynomial (Fin 2) ℂ) = ModularSymbol.periodValue w f a b := by
    rw [ModularSymbol.coe_periodSymbol_apply]
    exact ModularSymbol.coe_rawPeriodSymbol_divisor (f := f) (hk := hk) a b
  rw [hcoe, ModularSymbol.periodValue_def,
    TauCeti.iterate_map_sum (MvPolynomial.pderiv (1 : Fin 2)) _ _ _]
  simp_rw [MvPolynomial.iterate_pderiv_C_mul_X_pow_mul_X_pow
    (show (0 : Fin 2) ≠ 1 by decide)]
  simp only [map_sum, map_mul, map_pow, eval_C, eval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, one_pow, mul_one]
  rw [hexp, Finset.mul_sum, Finset.mul_sum]
  rw [← Finset.sum_subset (s₁ := Finset.range (j + 1)) (s₂ := Finset.range (w + 1))
    (Finset.range_subset_range.mpr (by omega))]
  · refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hlj : l ≤ j := Finset.mem_range_succ_iff.mp hl
    rw [show w - l - (w - j) = j - l by omega]
    have hcoef : (j ! / w ! : ℂ) * ((w.choose l : ℂ) * ((w - l).descFactorial (w - j) : ℂ)) =
        (j.choose l : ℂ) := by
      have h := Nat.factorial_mul_choose_mul_descFactorial (l := l) hj
      have hw : (w ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero w
      field_simp
      exact_mod_cast h
    rw [← hcoef]
    ring
  · intro l hl hnot
    have hlw : l ≤ w := Finset.mem_range_succ_iff.mp hl
    have hjl : j < l := by simp only [Finset.mem_range] at hnot; omega
    simp [Nat.descFactorial_eq_zero_iff_lt.mpr (show w - l < w - j by omega)]

/-- **The twisted Mellin formula for the period symbol.** For a primitive Dirichlet character `χ`
modulo `m` and `j ≤ w`, applying `λ_{j,a/m}(P) = (j!/w!) (∂_Y^{w-j} P)(1, -a/m)` to
`ψ_f({a/m} - {∞})` and summing against `χ` gives
`τ(χ) · j! / (-2πi)ʲ · L(f ⊗ χ⁻¹, j + 1)`. -/
theorem ModularSymbol.sum_dirichletCharacter_mul_eval_iterate_pderiv_periodSymbol
    {N L : ℕ} [NeZero N] [NeZero L] {w j : ℕ} (hk : k = w + 2)
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k)
    {χ : DirichletCharacter ℂ m} (hχ : χ.IsPrimitive) (hNL : N * m ∣ L) (hML : m * m ∣ L)
    (hj : j ≤ w) :
    ∑ a : ZMod m, χ a * ((j ! / w ! : ℂ) *
        eval ![1, -((a.val : ℂ) / m)] ((MvPolynomial.pderiv (1 : Fin 2))^[w - j]
          ((ModularSymbol.periodSymbol (Gamma1 N) hk f).val
            (ModularSymbols.divisor ℤ ∞ (((a.val : ℚ) / m : ℚ) : OnePoint ℚ)) :
              MvPolynomial (Fin 2) ℂ))) =
      gaussSum χ ZMod.stdAddChar * (j ! / (-2 * π * I) ^ j) *
        ModularForm.L (show 0 < k by omega) (CuspForm.twist (⇑χ⁻¹) hNL hML f) (j + 1) := by
  rw [← sum_dirichletCharacter_mul_cuspIntegral_eq_L (show 0 < k by omega) f hχ hNL hML j]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [ModularSymbol.eval_iterate_pderiv_periodSymbol hk f hj]
  ring

end Symbol

end TauCeti
