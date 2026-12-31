/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Derivative
import TauCeti.Analysis.Complex.Taylor.EulerTower
import TauCeti.Analysis.SpecialFunctions.GeneralizedHypergeometric.Derivative

/-!
# Addition by shifting one hypergeometric parameter

The Euler recurrences give expansions of an entire regularized hypergeometric function
at `x + y` in terms of values at `x` with one lower parameter decreased or one upper parameter
increased. These generalize DLMF 13.13.2 and 13.13.3 for the regularized Kummer function.
-/

public section

open scoped Nat
open Polynomial

namespace Complex

/-- If there are at most as many upper as lower parameters and `‖y‖ < ‖x‖`, then
`𝐅(A; b, B; x + y) = (1 + y/x)^{1−b} ∑ₙ (y/x)ⁿ / n! 𝐅(A; b − n, B; x)`,
where `𝐅` is the regularized hypergeometric function and the prefactor uses the principal power. -/
theorem hasSum_regularizedHGFun_add_lower_sub {A B : Multiset ℂ} {b x y : ℂ}
    (hc : A.card ≤ (b ::ₘ B).card) (hy : ‖y‖ < ‖x‖) :
    HasSum (fun n : ℕ => (1 + y / x) ^ (1 - b) * ((y / x) ^ n / n ! *
        regularizedHGFun A ((b - n) ::ₘ B) x))
      (regularizedHGFun A (b ::ₘ B) (x + y)) := by
  have hc' (u : ℂ) : A.card ≤ (u ::ₘ B).card := by simpa using hc
  have h := hasSum_one_add_div_cpow_smul_of_euler_tower (σ := b - 1) (U := Set.univ)
    (H := fun n => regularizedHGFun A ((b - n) ::ₘ B)) (Set.subset_univ _)
    (fun n z _ => differentiable_regularizedHGFun_of_card_le (hc' _) z)
    (fun n z _ => by
      have h := sub_one_mul_regularizedHGFun_add_mul_deriv_of_mem_right (hc' (b - n))
        (Multiset.mem_cons_self _ _) z
      rw [Multiset.erase_cons_head] at h
      rw [smul_eq_mul, smul_eq_mul, Nat.cast_succ, ← sub_sub, ← h]
      ring) hy
  simp only [neg_sub, CharP.cast_eq_zero, sub_zero, smul_eq_mul] at h
  convert h using 2 with n
  ring

/-- If there are at most as many upper as lower parameters and `‖y‖ < ‖x + y‖`, then
`𝐅(a, A; B; x + y) = (x/(x + y))^a ∑ₙ (a)ₙ / n! (y/(x + y))ⁿ 𝐅(a + n, A; B; x)`,
where `𝐅` is the regularized hypergeometric function, `(a)ₙ` is the rising factorial,
and the prefactor uses the principal power. -/
theorem hasSum_regularizedHGFun_add_upper_add {A B : Multiset ℂ} {a x y : ℂ}
    (hc : (a ::ₘ A).card ≤ B.card) (hy : ‖y‖ < ‖x + y‖) :
    HasSum (fun n : ℕ => (x / (x + y)) ^ a * ((ascPochhammer ℂ n).eval a / n ! *
        (y / (x + y)) ^ n * regularizedHGFun ((a + n) ::ₘ A) B x))
      (regularizedHGFun (a ::ₘ A) B (x + y)) := by
  have hc' (u : ℂ) : (u ::ₘ A).card ≤ B.card := by simpa using hc
  have hd (u z : ℂ) := differentiable_regularizedHGFun_of_card_le (hc' u) z
  have he (u : ℂ) : regularizedGeneralizedHypergeometric (u ::ₘ A) B =
      regularizedHGFun (u ::ₘ A) B :=
    funext (regularizedGeneralizedHypergeometric_of_card_ne
      (Nat.ne_of_lt (Nat.lt_succ_of_le (hc' u))))
  have h := hasSum_div_add_cpow_smul_of_euler_tower (s := a) (U := Set.univ)
    (H := fun n z => (ascPochhammer ℂ n).eval a * regularizedHGFun ((a + n) ::ₘ A) B z)
    (Set.subset_univ _) (fun n z _ => (hd _ z).const_mul _)
    (fun n z _ => by
      have h := thetaShift_regularizedGeneralizedHypergeometric_top (a₀ := a + n)
        (a := A) (b := B) (z := z) (by simp at hc; omega)
        (by rw [hgDomain_of_card_ne (Nat.ne_of_lt (Nat.lt_succ_of_le (hc' _)))]; trivial)
      rw [he, he, thetaShift_apply] at h
      rw [smul_eq_mul, smul_eq_mul, ((hd _ z).hasDerivAt.const_mul _).deriv,
        ascPochhammer_succ_eval, Nat.cast_succ, ← add_assoc]
      linear_combination (ascPochhammer ℂ n).eval a * h) hy
  simp only [CharP.cast_eq_zero, add_zero, ascPochhammer_zero, eval_one, one_mul,
    smul_eq_mul] at h
  convert h using 2 with n
  ring

end Complex
