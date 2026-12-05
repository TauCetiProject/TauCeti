/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.PartialFractions
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Polynomial.RingDivision

/-!
# Partial fractions with two denominators in the polynomial ring

Mathlib states the two-denominator partial fraction decomposition
(`Polynomial.div_eq_quo_add_rem_div_add_rem_div`) in a field containing `R[X]`, which needs `R`
to be a domain. Over an arbitrary commutative ring, the polynomial-level form
`f = q g₁ g₂ + r₁ g₂ + r₂ g₁` with `deg rᵢ < deg gᵢ`, for monic coprime `g₁` and `g₂`, is the
two-denominator case of `Polynomial.eq_quo_mul_prod_add_sum_rem_mul_prod`
(`Polynomial.eq_quo_mul_mul_add_rem_mul_add_rem_mul`).

When `g` is monic and `g(a)` is a unit, `(X - a) ^ n` and `g` are coprime, so every `f` is
`K (X - a) ^ n + ρ g` with `deg ρ < n` (`Polynomial.exists_eq_mul_X_sub_C_pow_add_mul`).
-/

public section

namespace Polynomial

variable {R : Type*} [CommRing R]

/-- Let `g₁` and `g₂` be monic and coprime. Then every `f` can be written as
`q g₁ g₂ + r₁ g₂ + r₂ g₁` with `deg rᵢ < deg gᵢ`: the partial fraction decomposition of
`f / (g₁ g₂)` with the denominator cleared. -/
theorem eq_quo_mul_mul_add_rem_mul_add_rem_mul [Nontrivial R] (f : R[X]) {g₁ g₂ : R[X]}
    (hg₁ : g₁.Monic) (hg₂ : g₂.Monic) (hcoprime : IsCoprime g₁ g₂) :
    ∃ q r₁ r₂ : R[X], r₁.degree < g₁.degree ∧ r₂.degree < g₂.degree ∧
      f = q * (g₁ * g₂) + r₁ * g₂ + r₂ * g₁ := by
  obtain ⟨q, r, hr, hf⟩ := eq_quo_mul_prod_add_sum_rem_mul_prod (s := Finset.univ) f
    (g := ![g₁, g₂]) (by simp [Fin.forall_fin_two, hg₁, hg₂])
    (by intro i _ j _ hij; fin_cases i <;> fin_cases j <;> simp_all [hcoprime.symm])
  have e₀ : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have e₁ : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  refine ⟨q, r 0, r 1, by simpa using hr 0 (Finset.mem_univ 0),
    by simpa using hr 1 (Finset.mem_univ 1), ?_⟩
  simpa [Fin.prod_univ_two, Fin.sum_univ_two, e₀, e₁, add_assoc] using hf

/-- If `g` is monic and `g(a)` is a unit, every `f` is `K (X - a) ^ n + ρ g` with `deg ρ < n`: the
partial fraction decomposition of `f / ((X - a) ^ n g)` with the denominator cleared. -/
theorem exists_eq_mul_X_sub_C_pow_add_mul (f : R[X]) {g : R[X]} (hg : g.Monic) {a : R}
    (hga : IsUnit (g.eval a)) (n : ℕ) :
    ∃ K ρ : R[X], f = K * (X - C a) ^ n + ρ * g ∧ ρ.degree < n := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact ⟨0, 0, Subsingleton.elim _ _, by rw [degree_zero]; exact WithBot.bot_lt_coe n⟩
  obtain ⟨q, ρ, ρ₂, hρ, -, hf⟩ := eq_quo_mul_mul_add_rem_mul_add_rem_mul f
    ((monic_X_sub_C a).pow n) hg (((isCoprime_X_sub_C_iff_isUnit_eval g).mpr hga).pow_left)
  have hdeg : ((X - C a) ^ n).degree = (n : WithBot ℕ) := by compute_degree!
  exact ⟨q * g + ρ₂, ρ, by linear_combination hf, hdeg ▸ hρ⟩

end Polynomial
