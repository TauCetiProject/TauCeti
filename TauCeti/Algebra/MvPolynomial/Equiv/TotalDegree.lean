/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Polynomial.Div
public import TauCeti.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.CommRing
import TauCeti.Algebra.MvPolynomial.Degrees

/-!
# Total degree and division in one variable

Mathlib's `MvPolynomial.optionEquivLeft` reads a polynomial in the variables `Option σ` as a
polynomial in the variable `X none` whose coefficients are polynomials in the variables `σ`, and
`MvPolynomial.finSuccEquiv'` is the case of `n + 1` variables with one of them singled out. This
file bounds total degrees along these equivalences and their inverses.

The main result concerns division with remainder in the singled-out variable by a polynomial `g`
that is monic in it. If no monomial of `g` has larger total degree than its leading power of that
variable, each step of the division replaces a monomial by monomials of at most the same total
degree. So the remainder of `p` has total degree at most the total degree of `p`.

## Main results

* `MvPolynomial.totalDegree_optionEquivLeft_symm_monomial_le`: `c X^k`, for `X` the singled-out
  variable, has total degree at most the total degree of `c` plus `k`.
* `MvPolynomial.totalDegree_optionEquivLeft_symm_modByMonic_le`: division with remainder in the
  singled-out variable does not increase the total degree.
* `MvPolynomial.totalDegree_coeff_optionEquivLeft_modByMonic_le`: the same bound for the
  coefficients of the remainder.
* `MvPolynomial.totalDegree_finSuccEquiv'_symm_monomial_le`,
  `MvPolynomial.totalDegree_finSuccEquiv'_symm_modByMonic_le`,
  `MvPolynomial.totalDegree_coeff_finSuccEquiv'_modByMonic_le`: these bounds for `n + 1` variables,
  with any one of them singled out.
-/

public section

namespace MvPolynomial

section Option

variable {σ : Type*}

/-- The product of a polynomial `c` in the variables `some j` and the `k`-th power of `X none` has
total degree at most `c.totalDegree + k`. -/
theorem totalDegree_optionEquivLeft_symm_monomial_le {R : Type*} [CommSemiring R]
    (k : ℕ) (c : MvPolynomial σ R) :
    ((optionEquivLeft R σ).symm (Polynomial.monomial k c)).totalDegree ≤ c.totalDegree + k := by
  rw [optionEquivLeft_symm_monomial]
  refine (totalDegree_mul _ _).trans (add_le_add (totalDegree_rename_le _ _) ?_)
  exact (totalDegree_pow _ _).trans
    ((Nat.mul_le_mul_left k (TauCeti.totalDegree_X_le _)).trans_eq (mul_one k))

variable {R : Type*} [CommRing R] {g : MvPolynomial (Option σ) R}

/-- Let `g` be monic in the variable `X none`, of total degree at most its degree in that variable.
Then the remainder of `p` on division by `g` in the variable `X none` has total degree at most the
total degree of `p`. -/
theorem totalDegree_optionEquivLeft_symm_modByMonic_le (hg : (optionEquivLeft R σ g).Monic)
    (hdeg : g.totalDegree ≤ (optionEquivLeft R σ g).natDegree) (p : MvPolynomial (Option σ) R) :
    ((optionEquivLeft R σ).symm (optionEquivLeft R σ p %ₘ optionEquivLeft R σ g)).totalDegree ≤
      p.totalDegree := by
  cases subsingleton_or_nontrivial R
  · exact (congrArg totalDegree (Subsingleton.elim _ p)).le
  induction hk : (optionEquivLeft R σ p).natDegree using Nat.strong_induction_on generalizing p with
  | _ k ih =>
  subst hk
  set G := optionEquivLeft R σ g with hG
  set P := optionEquivLeft R σ p with hP
  by_cases hlt : P.degree < G.degree
  · rw [(Polynomial.modByMonic_eq_self_iff hg).mpr hlt, hP, AlgEquiv.symm_apply_apply]
  have hle : G.natDegree ≤ P.natDegree := Polynomial.natDegree_le_natDegree (not_lt.mp hlt)
  have hP0 : P ≠ 0 := fun h ↦ hlt <| by
    simpa [h, bot_lt_iff_ne_bot] using hg.ne_zero
  have hPp : P.natDegree ≤ p.totalDegree := by
    rw [hP, natDegree_optionEquivLeft]
    exact degreeOf_le_totalDegree p none
  -- One division step cancels the leading term of `P` and does not raise the total degree.
  let c := Polynomial.monomial (P.natDegree - G.natDegree) P.leadingCoeff
  let q := p - (optionEquivLeft R σ).symm c * g
  have hq : optionEquivLeft R σ q = P - G * c := by simp [q, mul_comm, hP, hG]
  have hmod : P %ₘ G = optionEquivLeft R σ q %ₘ G := by
    rw [hq, Polynomial.sub_modByMonic,
      (Polynomial.modByMonic_eq_zero_iff_dvd hg).mpr (dvd_mul_right _ _), sub_zero]
  have hqdeg : q.totalDegree ≤ p.totalDegree := by
    refine (totalDegree_sub _ _).trans (max_le le_rfl ((totalDegree_mul _ _).trans ?_))
    have h1 : ((optionEquivLeft R σ).symm c).totalDegree ≤ _ :=
      totalDegree_optionEquivLeft_symm_monomial_le _ _
    have h2 : P.leadingCoeff.totalDegree + _ ≤ _ :=
      totalDegree_coeff_optionEquivLeft_add_le R σ p P.natDegree hPp
    omega
  rw [hmod]
  by_cases hq0 : optionEquivLeft R σ q = 0
  · simp [hq0]
  refine (ih _ (Polynomial.natDegree_lt_natDegree hq0 ?_) q rfl).trans hqdeg
  rw [hq]
  simpa only [c, ← Polynomial.C_mul_X_pow_eq_monomial] using
    Polynomial.div_wf_lemma ⟨not_lt.mp hlt, hP0⟩ hg

/-- Let `g` be monic in the variable `X none`, of total degree at most its degree in that variable.
Then the coefficients of the remainder of `p` on division by `g` in the variable `X none` have total
degree at most the total degree of `p`. -/
theorem totalDegree_coeff_optionEquivLeft_modByMonic_le (hg : (optionEquivLeft R σ g).Monic)
    (hdeg : g.totalDegree ≤ (optionEquivLeft R σ g).natDegree) (p : MvPolynomial (Option σ) R)
    (i : ℕ) :
    ((optionEquivLeft R σ p %ₘ optionEquivLeft R σ g).coeff i).totalDegree ≤ p.totalDegree := by
  refine le_trans ?_ (totalDegree_optionEquivLeft_symm_modByMonic_le hg hdeg p)
  simpa using totalDegree_coeff_optionEquivLeft_le R σ
    ((optionEquivLeft R σ).symm (optionEquivLeft R σ p %ₘ optionEquivLeft R σ g)) i

end Option

section Fin

variable {n : ℕ}

/-- The product of a polynomial `c` in the variables other than `X i` and the `k`-th power of `X i`
has total degree at most `c.totalDegree + k`. -/
theorem totalDegree_finSuccEquiv'_symm_monomial_le {R : Type*} [CommSemiring R] (i : Fin (n + 1))
    (k : ℕ) (c : MvPolynomial (Fin n) R) :
    ((finSuccEquiv' R i).symm (Polynomial.monomial k c)).totalDegree ≤ c.totalDegree + k := by
  rw [finSuccEquiv'_def, AlgEquiv.symm_trans_apply, renameEquiv_symm, totalDegree_renameEquiv]
  exact totalDegree_optionEquivLeft_symm_monomial_le k c

variable {R : Type*} [CommRing R] {i : Fin (n + 1)} {g : MvPolynomial (Fin (n + 1)) R}

/-- Let `g` be monic in the variable `X i`, of total degree at most its degree in that variable.
Then the remainder of `p` on division by `g` in the variable `X i` has total degree at most the
total degree of `p`. -/
theorem totalDegree_finSuccEquiv'_symm_modByMonic_le (hg : (finSuccEquiv' R i g).Monic)
    (hdeg : g.totalDegree ≤ (finSuccEquiv' R i g).natDegree) (p : MvPolynomial (Fin (n + 1)) R) :
    ((finSuccEquiv' R i).symm (finSuccEquiv' R i p %ₘ finSuccEquiv' R i g)).totalDegree ≤
      p.totalDegree := by
  rw [finSuccEquiv'_def, AlgEquiv.trans_apply] at hg hdeg
  rw [finSuccEquiv'_def, AlgEquiv.symm_trans_apply, renameEquiv_symm, totalDegree_renameEquiv,
    AlgEquiv.trans_apply, AlgEquiv.trans_apply,
    ← totalDegree_renameEquiv (_root_.finSuccEquiv' i) p]
  rw [← totalDegree_renameEquiv (_root_.finSuccEquiv' i) g] at hdeg
  exact totalDegree_optionEquivLeft_symm_modByMonic_le hg hdeg _

/-- Let `g` be monic in the variable `X i`, of total degree at most its degree in that variable.
Then the coefficients of the remainder of `p` on division by `g` in the variable `X i` have total
degree at most the total degree of `p`. -/
theorem totalDegree_coeff_finSuccEquiv'_modByMonic_le (hg : (finSuccEquiv' R i g).Monic)
    (hdeg : g.totalDegree ≤ (finSuccEquiv' R i g).natDegree) (p : MvPolynomial (Fin (n + 1)) R)
    (k : ℕ) :
    ((finSuccEquiv' R i p %ₘ finSuccEquiv' R i g).coeff k).totalDegree ≤ p.totalDegree := by
  rw [finSuccEquiv'_def, AlgEquiv.trans_apply] at hg hdeg
  rw [finSuccEquiv'_def, AlgEquiv.trans_apply, AlgEquiv.trans_apply,
    ← totalDegree_renameEquiv (_root_.finSuccEquiv' i) p]
  rw [← totalDegree_renameEquiv (_root_.finSuccEquiv' i) g] at hdeg
  exact totalDegree_coeff_optionEquivLeft_modByMonic_le hg hdeg _ k

end Fin

end MvPolynomial
