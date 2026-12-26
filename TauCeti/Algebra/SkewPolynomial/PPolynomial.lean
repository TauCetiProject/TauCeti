/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MvPolynomial.Additive
import TauCeti.Algebra.Polynomial.Coeff.ToMvPolynomial
public import TauCeti.Algebra.SkewPolynomial.TwistedEval

/-!
# Row vectors of twisted polynomials are p-polynomials

A row vector `v = (v_j)_(j ∈ κ)` of twisted polynomials `v_j = ∑ₙ a_{j,n} Fⁿ` over `R` has a value
`∑ⱼ v_j(x_j) = ∑ⱼ ∑ₙ a_{j,n} x_j ^ p ^ n` in the polynomial ring `R[x_j : j ∈ κ]`. This is a
p-polynomial in the sense of `MvPolynomial.IsPPolynomial`, and since the monomials `x_j ^ p ^ n`
are distinct for `p > 1`, every p-polynomial in finitely many variables is the value of exactly
one row vector (`SkewPolynomial.piEquivPPolynomial`).

When `p` is a prime that vanishes in `R`, the p-polynomials are the additive polynomials
(`MvPolynomial.isAdditive_iff_isPPolynomial`), so this describes the homomorphisms `𝔾ₐⁿ → 𝔾ₐ` by
row vectors of twisted polynomials.

## Main statements

* `SkewPolynomial.coeff_sum_twistedEval_mvPolynomialX_right_single_pow`: the coefficient
  of `x_i ^ p ^ n` in `∑ⱼ v_j(x_j)` is the `n`-th coefficient of `v_i`.
* `SkewPolynomial.piEquivPPolynomial`: `v ↦ ∑ⱼ v_j(x_j)` is a bijection from the row vectors of
  twisted polynomials onto the p-polynomials.

## References

* B. Conrad, *The structure of solvable groups over general fields*, Autour des schémas en
  groupes II, Panoramas et Synthèses 46, Soc. Math. France (2015), 159–192, Definition 1.5 and
  Proposition 1.6.
-/

public section

noncomputable section

open MvPolynomial

namespace SkewPolynomial

variable {κ R : Type*} [CommSemiring R] {p : ℕ}

/-- The value `∑ aₙ x_i ^ p ^ n` of a twisted polynomial at a variable is a p-polynomial. -/
@[simp]
theorem isPPolynomial_twistedEval_mvPolynomialX_right (f : SkewPolynomial R) (i : κ) :
    (twistedEval p f (MvPolynomial.X i : MvPolynomial κ R)).IsPPolynomial p := by
  refine isPPolynomial_iff_mem_span.2 (Submodule.span_mono ?_
    ((range_twistedEval p (MvPolynomial.X i)).subset ⟨f, rfl⟩))
  rintro _ ⟨n, rfl⟩
  exact ⟨(i, n), rfl⟩

/-- For `p > 1`, the coefficient of `x_i ^ p ^ n` in the value `∑ aₘ x_j ^ p ^ m` of a twisted
polynomial at the variable `x_j` is `aₙ` if `j = i`, and `0` otherwise. -/
theorem coeff_twistedEval_mvPolynomialX_right_single_pow [DecidableEq κ] (hp : 1 < p)
    (f : SkewPolynomial R) (i j : κ) (n : ℕ) :
    (twistedEval p f (MvPolynomial.X j : MvPolynomial κ R)).coeff (Finsupp.single i (p ^ n)) =
      if j = i then f.coeff n else 0 := by
  -- The value at `x_j` is the one-variable polynomial `∑ aₘ X ^ p ^ m`, renamed to `x_j`.
  rw [← aeval_twistedEval_X_right p (MvPolynomial.X j : MvPolynomial κ R),
    Polynomial.aeval_X_eq_toMvPolynomial]
  split_ifs with hji
  · rw [hji, Polynomial.coeff_toMvPolynomial_single, coeff_twistedEval_X_right_pow p hp]
  · refine MvPolynomial.notMem_support_iff.1 fun h ↦ ?_
    obtain ⟨m, -, hm⟩ := Polynomial.mem_support_toMvPolynomial.1 h
    have hpn : p ^ n ≠ 0 := pow_ne_zero n (by omega)
    simp_all [Finsupp.single_eq_single_iff]

variable [Fintype κ]

/-- For `p > 1`, the coefficient of `x_i ^ p ^ n` in `∑ⱼ v_j(x_j)` is the `n`-th coefficient of
the twisted polynomial `v_i`. -/
theorem coeff_sum_twistedEval_mvPolynomialX_right_single_pow (hp : 1 < p)
    (v : κ → SkewPolynomial R) (i : κ) (n : ℕ) :
    (∑ j, twistedEval p (v j) (MvPolynomial.X j : MvPolynomial κ R)).coeff
      (Finsupp.single i (p ^ n)) = (v i).coeff n := by
  classical
  simp [coeff_twistedEval_mvPolynomialX_right_single_pow hp]

/-- The value `∑ⱼ v_j(x_j)` of a row vector of twisted polynomials is a p-polynomial. -/
theorem isPPolynomial_sum_twistedEval_mvPolynomialX_right (v : κ → SkewPolynomial R) :
    (∑ j, twistedEval p (v j) (MvPolynomial.X j : MvPolynomial κ R)).IsPPolynomial p :=
  isPPolynomial_iff_mem_span.2 <| Submodule.sum_mem _ fun j _ ↦
    isPPolynomial_iff_mem_span.1 (isPPolynomial_twistedEval_mvPolynomialX_right (v j) j)

/-- For `p > 1`, a row vector `v` of twisted polynomials is determined by the polynomial
`∑ⱼ v_j(x_j)`. -/
theorem sum_twistedEval_mvPolynomialX_right_injective (hp : 1 < p) :
    Function.Injective fun v : κ → SkewPolynomial R ↦
      ∑ j, twistedEval p (v j) (MvPolynomial.X j : MvPolynomial κ R) := by
  refine fun v w h ↦ funext fun i ↦ SkewPolynomial.ext_iff.2 fun n ↦ ?_
  rw [← coeff_sum_twistedEval_mvPolynomialX_right_single_pow hp v,
    ← coeff_sum_twistedEval_mvPolynomialX_right_single_pow hp w]
  exact congrArg (fun q : MvPolynomial κ R ↦ q.coeff (Finsupp.single i (p ^ n))) h

/-- Every p-polynomial in finitely many variables is the value `∑ⱼ v_j(x_j)` of a row vector of
twisted polynomials. -/
theorem exists_sum_twistedEval_mvPolynomialX_right_eq {f : MvPolynomial κ R}
    (hf : f.IsPPolynomial p) :
    ∃ v : κ → SkewPolynomial R,
      ∑ j, twistedEval p (v j) (MvPolynomial.X j : MvPolynomial κ R) = f := by
  classical
  rw [isPPolynomial_iff_mem_span] at hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨⟨i, n⟩, rfl⟩ := hf
    refine ⟨Pi.single i (monomial n 1), ?_⟩
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun j _ hj ↦ by simp [hj]]
    simp
  | zero => exact ⟨0, by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨v, rfl⟩ := hf
    obtain ⟨w, rfl⟩ := hg
    exact ⟨v + w, by simp [Finset.sum_add_distrib]⟩
  | smul c f _ hf =>
    obtain ⟨v, rfl⟩ := hf
    exact ⟨c • v, by simp [Finset.smul_sum]⟩

/-- **Row vectors of twisted polynomials are p-polynomials.** For `p > 1` and finitely many
variables `x_j`, sending `v = (v_j)` to `∑ⱼ v_j(x_j)` is a bijection from the row vectors of
twisted polynomials onto the p-polynomials. -/
def piEquivPPolynomial (hp : 1 < p) :
    (κ → SkewPolynomial R) ≃ {f : MvPolynomial κ R // f.IsPPolynomial p} :=
  .ofBijective (fun v ↦ ⟨_, isPPolynomial_sum_twistedEval_mvPolynomialX_right v⟩)
    ⟨fun _ _ h ↦ sum_twistedEval_mvPolynomialX_right_injective hp (congrArg Subtype.val h),
      fun f ↦ (exists_sum_twistedEval_mvPolynomialX_right_eq f.property).imp
        fun _ h ↦ Subtype.ext h⟩

@[simp]
theorem coe_piEquivPPolynomial_apply (hp : 1 < p) (v : κ → SkewPolynomial R) :
    (piEquivPPolynomial hp v : MvPolynomial κ R) = ∑ j, twistedEval p (v j) (MvPolynomial.X j) :=
  (rfl)

/-- The row vector of a p-polynomial `f` is read off from its coefficients: the `n`-th coefficient
of the `i`-th entry is the coefficient of `x_i ^ p ^ n` in `f`. -/
@[simp]
theorem coeff_piEquivPPolynomial_symm_apply (hp : 1 < p)
    (f : {f : MvPolynomial κ R // f.IsPPolynomial p}) (i : κ) (n : ℕ) :
    ((piEquivPPolynomial hp).symm f i).coeff n =
      (f : MvPolynomial κ R).coeff (Finsupp.single i (p ^ n)) := by
  rw [← coeff_sum_twistedEval_mvPolynomialX_right_single_pow hp, ← coe_piEquivPPolynomial_apply hp,
    Equiv.apply_symm_apply]

end SkewPolynomial
