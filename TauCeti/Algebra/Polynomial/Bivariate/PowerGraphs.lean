/-
Copyright (c) 2026 The Tau Ceti contributors, Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Bivariate.Basic

/-!
# The equations of two transposed power graphs

Vanishing under the substitutions `(X, X ^ p)` and `(X ^ p, X)` determines a monic polynomial
of degree at most `p + 1` when `p ≠ 1`. At exponent zero the second substitution alone
cannot annihilate a monic polynomial over a nontrivial ring.

## Provenance

This lemma was developed for the two-graph proof of Kronecker's congruence in Tau Ceti.
Xiangmiao Yin's cyclotomic proof computes the prime-level product explicitly in
[formalCoxPolynomial_prime_one_factorization](https://github.com/SmwYin/XYin/blob/4a4dad60387ca9cda6ce6cf258a42a3438fc7d6e/XYin/PhD/Cox/KroneckerFrobenius.lean#L36-L60).
-/

public section

open scoped Polynomial.Bivariate

namespace Polynomial

/-- A monic polynomial of degree at most `n + 1` vanishing on the graph of the `n`th
power map and its transpose is the product of their equations for `n ≠ 1`, including `n = 0`. -/
theorem eq_mul_of_aevalAeval_X_pow_eq_zero {R : Type*} [CommRing R] {P : R[X][Y]} {p : ℕ}
    (hp₁ : p ≠ 1) (hP : P.Monic) (hd : P.natDegree ≤ p + 1)
    (h₁ : aevalAeval (X : R[X]) (X ^ p) P = 0)
    (h₂ : aevalAeval (X ^ p : R[X]) X P = 0) :
    P = (Y ^ p - C X) * (Y - C X ^ p) := by
  nontriviality R
  have hp : 1 < p := by
    by_contra! le
    obtain rfl : p = 0 := by omega
    simp only [pow_zero] at h₂
    -- At exponent zero the second substitution evaluates coefficients at one, preserving monicity.
    have he : (aevalAeval (1 : R[X]) X).toRingHom = mapRingHom (evalRingHom (1 : R)) := by
      ext <;> simp
    exact (hP.map (evalRingHom 1)).ne_zero ((DFunLike.congr_fun he P).symm.trans h₂)
  rw [aevalAeval_eq_eval₂, aeval_X_left] at h₁
  obtain ⟨Q, hQ⟩ := (dvd_iff_isRoot.mpr h₁ :
    (Y - C (X ^ p)) ∣ P)
  have hm : ((X : R[X]) ^ (p * p) - X).Monic := monic_X_pow_sub (by
    simp only [degree_X]
    exact_mod_cast (show 1 < p * p by nlinarith))
  rw [hQ, map_mul, map_sub, aevalAeval_Y, aevalAeval_C, map_pow, aeval_X,
    ← pow_mul, ← neg_sub (X ^ (p * p)) X, neg_mul, neg_eq_zero, hm.mul_right_eq_zero_iff] at h₂
  have hs : (Y - C (X ^ p)) ∣ Bivariate.swap Q := dvd_iff_isRoot.mpr (by
    rw [← Bivariate.aevalAeval_swap X (X ^ p) Q, aevalAeval_eq_eval₂, aeval_X_left] at h₂
    exact h₂)
  have hdvd := _root_.map_dvd (Bivariate.swap (R := R)).toRingHom hs
  -- Expose the algebra equivalence underlying the ring homomorphism used by `map_dvd`.
  change Bivariate.swap (Y - C (X ^ p)) ∣ Bivariate.swap (Bivariate.swap Q) at hdvd
  simp only [map_sub, Bivariate.swap_Y,
    map_pow, Bivariate.swap_X, Bivariate.swap_swap_apply] at hdvd
  have hdvd' : (Y ^ p - C X) ∣ Q := by
    simpa only [neg_sub, neg_dvd] using (neg_dvd.mpr hdvd)
  have hprod : ((Y ^ p - C X) * (Y - C X ^ p)) ∣ P := by
    rw [hQ, mul_comm (Y ^ p - C X), C_pow]
    exact mul_dvd_mul_left _ hdvd'
  have hmon := (monic_X_pow_sub_C (X : R[X]) (by omega : p ≠ 0)).mul
    (monic_X_sub_C (X ^ p))
  refine eq_of_monic_of_dvd_of_natDegree_le (by simpa [C_pow] using hmon) hP hprod ?_
  rw [← C_pow, (monic_X_pow_sub_C _ (by omega : p ≠ 0)).natDegree_mul (monic_X_sub_C _),
    natDegree_X_pow_sub_C, natDegree_X_sub_C]
  exact hd

end Polynomial
