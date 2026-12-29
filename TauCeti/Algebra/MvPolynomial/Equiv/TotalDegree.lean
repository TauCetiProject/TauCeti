/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.MvPolynomial.CommRing
import TauCeti.Algebra.MvPolynomial.Degrees
import TauCeti.Algebra.MvPolynomial.Equiv

/-!
# Total degree and division in one variable

Mathlib's `MvPolynomial.finSuccEquiv` reads a polynomial in `n + 1` variables as a polynomial in
`X₀` whose coefficients are polynomials in the other `n` variables. This file bounds total degrees
along this equivalence and its inverse.

The main result concerns division with remainder in `X₀` by a polynomial `g` that is monic in `X₀`.
If no monomial of `g` has larger total degree than its leading power of `X₀`, each step of the
division replaces a monomial by monomials of at most the same total degree. So the remainder of `p`
has total degree at most the total degree of `p`.

## Main results

* `MvPolynomial.totalDegree_coeff_finSuccEquiv_le`: the coefficients of `p` as a polynomial in `X₀`
  have total degree at most that of `p`.
* `MvPolynomial.totalDegree_finSuccEquiv_symm_monomial_le`: `c X₀ᵏ` has total degree at most the
  total degree of `c` plus `k`.
* `MvPolynomial.totalDegree_finSuccEquiv_symm_modByMonic_le`: division with remainder in `X₀` does
  not increase the total degree.
-/

public section

namespace MvPolynomial

variable {n : ℕ}

/-- The coefficients of a polynomial `p`, read as a polynomial in the first variable, have total
degree at most the total degree of `p`. -/
theorem totalDegree_coeff_finSuccEquiv_le {R : Type*} [CommSemiring R]
    (p : MvPolynomial (Fin (n + 1)) R) (i : ℕ) :
    ((finSuccEquiv R n p).coeff i).totalDegree ≤ p.totalDegree := by
  by_cases h : (finSuccEquiv R n p).coeff i = 0
  · simp [h]
  · exact (Nat.le_add_right _ i).trans (totalDegree_coeff_finSuccEquiv_add_le p i h)

/-- The product of a polynomial `c` in the last `n` variables and the `k`-th power of the first
variable has total degree at most `c.totalDegree + k`. -/
theorem totalDegree_finSuccEquiv_symm_monomial_le {R : Type*} [CommSemiring R]
    (k : ℕ) (c : MvPolynomial (Fin n) R) :
    ((finSuccEquiv R n).symm (Polynomial.monomial k c)).totalDegree ≤ c.totalDegree + k := by
  have h : (finSuccEquiv R n).symm (Polynomial.monomial k c) = rename Fin.succ c * X 0 ^ k := by
    rw [AlgEquiv.symm_apply_eq, map_mul, map_pow, finSuccEquiv_X_zero, ← Fin.succAbove_zero,
      ← finSuccEquiv'_zero, finSuccEquiv'_rename_succAbove, Polynomial.C_mul_X_pow_eq_monomial]
  rw [h]
  refine (totalDegree_mul _ _).trans (add_le_add (totalDegree_rename_le _ _) ?_)
  exact (totalDegree_pow _ _).trans
    ((Nat.mul_le_mul_left k (TauCeti.totalDegree_X_le _)).trans_eq (mul_one k))

variable {R : Type*} [CommRing R] {g : MvPolynomial (Fin (n + 1)) R}

/-- Let `g` be monic in the first variable, of total degree at most its degree in that variable.
Then the remainder of `p` on division by `g` in the first variable has total degree at most the
total degree of `p`. -/
theorem totalDegree_finSuccEquiv_symm_modByMonic_le (hg : (finSuccEquiv R n g).Monic)
    (hdeg : g.totalDegree ≤ (finSuccEquiv R n g).natDegree) (p : MvPolynomial (Fin (n + 1)) R) :
    ((finSuccEquiv R n).symm (finSuccEquiv R n p %ₘ finSuccEquiv R n g)).totalDegree ≤
      p.totalDegree := by
  cases subsingleton_or_nontrivial R
  · exact (congrArg totalDegree (Subsingleton.elim _ p)).le
  induction hk : (finSuccEquiv R n p).natDegree using Nat.strong_induction_on generalizing p with
  | _ k ih =>
  subst hk
  set G := finSuccEquiv R n g with hG
  set P := finSuccEquiv R n p with hP
  by_cases hlt : P.degree < G.degree
  · rw [(Polynomial.modByMonic_eq_self_iff hg).mpr hlt, hP, AlgEquiv.symm_apply_apply]
  have hle : G.natDegree ≤ P.natDegree := Polynomial.natDegree_le_natDegree (not_lt.mp hlt)
  have hP0 : P ≠ 0 := fun h ↦ hlt <| by
    simpa [h, bot_lt_iff_ne_bot] using hg.ne_zero
  -- One division step cancels the leading term of `P` and does not raise the total degree.
  let c := Polynomial.monomial (P.natDegree - G.natDegree) P.leadingCoeff
  let q := p - (finSuccEquiv R n).symm c * g
  have hq : finSuccEquiv R n q = P - G * c := by simp [q, mul_comm, hP, hG]
  have hmod : P %ₘ G = finSuccEquiv R n q %ₘ G := by
    rw [hq, Polynomial.sub_modByMonic,
      (Polynomial.modByMonic_eq_zero_iff_dvd hg).mpr (dvd_mul_right _ _), sub_zero]
  have hqdeg : q.totalDegree ≤ p.totalDegree := by
    refine (totalDegree_sub _ _).trans (max_le le_rfl ((totalDegree_mul _ _).trans ?_))
    have h1 : ((finSuccEquiv R n).symm c).totalDegree ≤ _ :=
      totalDegree_finSuccEquiv_symm_monomial_le _ _
    have h2 : P.leadingCoeff.totalDegree + _ ≤ _ :=
      totalDegree_coeff_finSuccEquiv_add_le p P.natDegree (Polynomial.leadingCoeff_ne_zero.mpr hP0)
    omega
  rw [hmod]
  by_cases hq0 : finSuccEquiv R n q = 0
  · simp [hq0]
  refine (ih _ (Polynomial.natDegree_lt_natDegree hq0 ?_) q rfl).trans hqdeg
  rw [hq]
  simpa only [c, ← Polynomial.C_mul_X_pow_eq_monomial] using
    Polynomial.div_wf_lemma ⟨not_lt.mp hlt, hP0⟩ hg

/-- Let `g` be monic in the first variable, of total degree at most its degree in that variable.
Then the coefficients of the remainder of `p` on division by `g` in the first variable have total
degree at most the total degree of `p`. -/
theorem totalDegree_coeff_finSuccEquiv_modByMonic_le (hg : (finSuccEquiv R n g).Monic)
    (hdeg : g.totalDegree ≤ (finSuccEquiv R n g).natDegree) (p : MvPolynomial (Fin (n + 1)) R)
    (i : ℕ) :
    ((finSuccEquiv R n p %ₘ finSuccEquiv R n g).coeff i).totalDegree ≤ p.totalDegree := by
  refine le_trans ?_ (totalDegree_finSuccEquiv_symm_modByMonic_le hg hdeg p)
  simpa using totalDegree_coeff_finSuccEquiv_le
    ((finSuccEquiv R n).symm (finSuccEquiv R n p %ₘ finSuccEquiv R n g)) i

end MvPolynomial
