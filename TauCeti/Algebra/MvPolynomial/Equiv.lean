/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.RingTheory.AdjoinRoot
public import TauCeti.Data.Finsupp.Fin
public import TauCeti.Logic.Equiv.Sigma
import TauCeti.Algebra.MonoidAlgebra.Basic

/-!
# Singling out an arbitrary variable of a polynomial ring in `n + 1` variables

Mathlib's `MvPolynomial.finSuccEquiv` identifies `R[X₀, …, Xₙ]` with the polynomial ring in the
variable `X₀` over `R[X₁, …, Xₙ]`. This file does the same with an arbitrary variable `Xₚ`
singled out: the remaining variables are indexed by `Fin n` through `p.succAbove`, as in the
equivalence `finSuccEquiv' p : Fin (n + 1) ≃ Option (Fin n)`.

This is the form in which a polynomial ring acquires one new variable in the middle of its
list, as happens to the coefficient ring of a grid complex when a grid diagram is stabilized.

## Main definitions

* `MvPolynomial.finSuccEquiv'`: the `R`-algebra isomorphism
  `R[X₀, …, Xₙ] ≃ R[X_{p.succAbove 0}, …, X_{p.succAbove (n-1)}][Xₚ]`.
* `MvPolynomial.sigmaFinSuccAlgEquiv`: for a family `β : Fin (k + 1) → Type*`, the `R`-algebra
  isomorphism splitting `MvPolynomial (Σ i : Fin (k + 1), β i) R` into polynomials in `β 0` over
  `MvPolynomial (Σ i : Fin k, β i.succ) R`.

## Main results

* `MvPolynomial.finSuccEquiv'_X_self`, `MvPolynomial.finSuccEquiv'_rename_succAbove`: the
  singled-out variable goes to the polynomial variable, and the others are constants.
* `MvPolynomial.finSuccEquiv'_symm_apply`: the inverse renames the coefficients along
  `p.succAbove` and evaluates the polynomial variable at `X p`.
* `MvPolynomial.finSuccEquiv'_symm_monomial`, `MvPolynomial.optionEquivLeft_symm_monomial`: the
  inverses take the monomial `c Xᵏ` to the renaming of `c` times the `k`-th power of the singled-out
  variable.
* `MvPolynomial.polynomial_eval_finSuccEquiv'`: evaluating the polynomial variable at `a`
  substitutes `a` for `X p`.
* `MvPolynomial.finSuccEquiv'_zero`: for `p = 0` this is Mathlib's `MvPolynomial.finSuccEquiv`.
* `MvPolynomial.eq_sum_rename_succ_mul_X_zero_pow`: a polynomial of degree at most `N` in `X₀`
  is `∑_{i ≤ N} (rename Fin.succ qᵢ) X₀ⁱ` for its coefficients `qᵢ` along `finSuccEquiv`.
* `MvPolynomial.degreeOf_eval_C_finSuccEquiv_le`: specializing `X₀ = a` via `finSuccEquiv` bounds
  the degree in `Xⱼ` by `P.degreeOf j.succ`.
* `MvPolynomial.uniqueAlgEquiv_X`, `MvPolynomial.uniqueAlgEquiv_pderiv`,
  `MvPolynomial.eval_uniqueAlgEquiv`: in one variable, `uniqueAlgEquiv` takes the variable to the
  univariate variable, the partial derivative to the univariate polynomial derivative and
  evaluation at `x default` to `eval x`.
* `MvPolynomial.quotientSpanAlgEquivAdjoinRoot`: in one variable, the quotient of
  `MvPolynomial σ R` by `(f)` is `AdjoinRoot (uniqueAlgEquiv R σ f)`.
* `MvPolynomial.optionEquivLeft_rename_some`: singling out the variable `none`, a polynomial in
  the remaining variables becomes a constant polynomial.
* `MvPolynomial.optionEquivLeft_X_none_pow_sub_C`: singling out the variable `none`, the
  polynomial `X none ^ N - c` becomes `X ^ N - c`.
* `MvPolynomial.degreeOf_coeff_optionEquivLeft_le`: singling out the variable `none` does not raise
  the degrees in the other variables.
* `MvPolynomial.monomial_optionElim`: the monomial with exponent `Finsupp.optionElim y f` is the
  monomial with exponent `Finsupp.optionElim 0 f` times `X none ^ y`.
* `MvPolynomial.monomial_eq_rename_some_mul_X_none_pow`: a monomial in the variables `Option σ` is
  the renaming of the monomial of its `some` part times a power of `X none`.
* `MvPolynomial.optionEquivLeft_aeval_elim`, `MvPolynomial.coeff_optionEquivLeft_aeval_elim`:
  the substitution `X none ↦ e * X none`, `X (some j) ↦ φ (X j)` applies `φ` to the coefficients
  in `X none` and multiplies the coefficient of `X none ^ q` by `e ^ q`.
* `MvPolynomial.pow_sub_mul_coeff_optionEquivLeft_of_aeval_elim_eq`: if this substitution carries
  `f` to `e ^ d * f'` with `e` left regular, then the coefficient of `X none ^ q` in `f'` is
  `e ^ (-(d - q))` times the image of that of `f`, for `q ≤ d`.
* `MvPolynomial.map_eval_optionEquivLeft`: specializing the coefficients of `optionEquivLeft R σ f`
  at `z` agrees with evaluating `f` into `R[X]` via `none ↦ X`, `some t ↦ C (z t)`.
* `MvPolynomial.coeff_optionEquivLeft_pderiv_some`,
  `MvPolynomial.coeff_optionEquivLeft_pderiv_some_eq_zero_of_monic`,
  `MvPolynomial.monic_optionEquivLeft_add_sum_pderiv`: `optionEquivLeft` commutes coefficientwise
  with `pderiv (some t)`, and adding any linear combination of `some`-variable partial derivatives
  preserves monicity in `X none`.
* `MvPolynomial.optionEquivLeft_map`, `MvPolynomial.finSuccEquiv'_map`,
  `MvPolynomial.finSuccEquiv_map`: singling out a variable commutes with mapping the coefficients
  along a ring homomorphism.
* `MvPolynomial.polynomial_eval_map_finSuccEquiv'`, `MvPolynomial.polynomial_eval_map_finSuccEquiv`:
  specializing the other variables to a point `s` and then evaluating the polynomial variable at
  `y` is evaluating at the point obtained by inserting `y` into `s` at position `p`.

The last two results are the compatibility of this equivalence with coefficient maps and with
evaluation. They let a polynomial in `n + 1` variables be treated as a family of univariate
polynomials in `X p` parametrized by the other coordinates, with integer input mapped to the
reals either before or after the variable is singled out.

Dually, the last variable `Xₙ` can be moved into the coefficients instead, through Mathlib's
`MvPolynomial.optionEquivRight` after renaming along `finSuccEquivLast`. This identifies
`R[X₀, …, Xₙ]` with the polynomials in `X₀, …, Xₙ₋₁` whose coefficients are polynomials in `Xₙ`.
The coefficient of `Xᵘ` then has as its coefficient of `Xₙ ^ k` the coefficient of `f` at the
exponent `Finsupp.snoc u k` (`MvPolynomial.optionEquivRight_rename_finSuccEquivLast_coeff_coeff`).
This is the form used for Lazard evaluation, where the base variables are eliminated first and
the last variable is kept. Specializing the base variables in this form gives the ordinary fibre
`(optionEquivLeft R (Fin n) (rename finSuccEquivLast f)).map (eval α)`
(`MvPolynomial.eval_optionEquivRight`), whose value at `β` is the value of `f` at `Fin.snoc α β`
(`MvPolynomial.polynomial_eval_map_optionEquivLeft_rename_finSuccEquivLast`).
More generally, specializing the coefficients of `optionEquivLeft R σ f` at a point `s` with
values in an `R`-algebra `A` and the polynomial variable at `y` evaluates `f` at the point
`Option.elim · y s` (`MvPolynomial.optionEquivLeft_elim_aeval`); for real polynomials and complex
points, this is how a real polynomial singled out in one variable is evaluated off the real line.

-/

public section

namespace MvPolynomial

variable (R : Type*) [CommSemiring R] {n : ℕ}

/-- The `R`-algebra isomorphism between polynomials in the variables `Fin (n + 1)` and
polynomials in the variable `X p` over the polynomials in the other variables, which are indexed
by `Fin n` through `p.succAbove`. -/
noncomputable def finSuccEquiv' (p : Fin (n + 1)) :
    MvPolynomial (Fin (n + 1)) R ≃ₐ[R] Polynomial (MvPolynomial (Fin n) R) :=
  (renameEquiv R (_root_.finSuccEquiv' p)).trans (optionEquivLeft R (Fin n))

variable {R}

/-- `finSuccEquiv' R p` moves the variable `X p` to `X none` and then singles out `X none`. -/
theorem finSuccEquiv'_def (p : Fin (n + 1)) :
    finSuccEquiv' R p =
      (renameEquiv R (_root_.finSuccEquiv' p)).trans (optionEquivLeft R (Fin n)) :=
  (rfl)

/-- The singled-out variable becomes the polynomial variable. -/
@[simp]
theorem finSuccEquiv'_X_self (p : Fin (n + 1)) : finSuccEquiv' R p (X p) = Polynomial.X := by
  simp [finSuccEquiv', optionEquivLeft_X_none]

/-- A variable other than the singled-out one becomes a constant. -/
@[simp]
theorem finSuccEquiv'_X_succAbove (p : Fin (n + 1)) (i : Fin n) :
    finSuccEquiv' R p (X (p.succAbove i)) = Polynomial.C (X i) := by
  simp [finSuccEquiv', optionEquivLeft_X_some]

/-- Polynomials not involving the singled-out variable become constants. -/
@[simp]
theorem finSuccEquiv'_rename_succAbove (p : Fin (n + 1)) (f : MvPolynomial (Fin n) R) :
    finSuccEquiv' R p (rename p.succAbove f) = Polynomial.C f := by
  have : ((finSuccEquiv' R p).toAlgHom.comp (rename p.succAbove) :
      MvPolynomial (Fin n) R →ₐ[R] Polynomial (MvPolynomial (Fin n) R)) = Polynomial.CAlgHom :=
    algHom_ext fun i => by simp
  exact DFunLike.congr_fun this f

/-- Constants stay constant. -/
@[simp]
theorem finSuccEquiv'_C (p : Fin (n + 1)) (r : R) :
    finSuccEquiv' R p (C r) = Polynomial.C (C r) :=
  (finSuccEquiv' R p).commutes r

/-- The polynomial variable comes from the singled-out variable. -/
@[simp]
theorem finSuccEquiv'_symm_X (p : Fin (n + 1)) :
    (finSuccEquiv' R p).symm Polynomial.X = X p :=
  (finSuccEquiv' R p).symm_apply_eq.mpr (finSuccEquiv'_X_self p).symm

/-- The constants come from the polynomials in the other variables. -/
@[simp]
theorem finSuccEquiv'_symm_C (p : Fin (n + 1)) (f : MvPolynomial (Fin n) R) :
    (finSuccEquiv' R p).symm (Polynomial.C f) = rename p.succAbove f :=
  (finSuccEquiv' R p).symm_apply_eq.mpr (finSuccEquiv'_rename_succAbove p f).symm

/-- The monomial `c Xᵏ` comes from the product of `c`, a polynomial in the other variables, and the
`k`-th power of the singled-out variable. -/
@[simp]
theorem finSuccEquiv'_symm_monomial (p : Fin (n + 1)) (k : ℕ) (c : MvPolynomial (Fin n) R) :
    (finSuccEquiv' R p).symm (Polynomial.monomial k c) = rename p.succAbove c * X p ^ k := by
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, finSuccEquiv'_symm_C,
    finSuccEquiv'_symm_X]

/-- The inverse of `finSuccEquiv' R p` renames the coefficients along `p.succAbove` and then
evaluates the polynomial variable at `X p`. -/
theorem finSuccEquiv'_symm_apply (p : Fin (n + 1)) (f : Polynomial (MvPolynomial (Fin n) R)) :
    (finSuccEquiv' R p).symm f = (f.map (rename p.succAbove).toRingHom).eval (X p) := by
  rw [Polynomial.eval_map]
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simp only [map_add, Polynomial.eval₂_add, hf, hg]
  | monomial k a => simp [← Polynomial.C_mul_X_pow_eq_monomial]

/-- Evaluating the singled-out variable at `a` is substituting `a` for `X p` and keeping the
other variables. -/
theorem polynomial_eval_finSuccEquiv' (p : Fin (n + 1)) (a : MvPolynomial (Fin n) R)
    (f : MvPolynomial (Fin (n + 1)) R) :
    Polynomial.eval a (finSuccEquiv' R p f) = aeval (Fin.insertNth p a X) f := by
  induction f using MvPolynomial.induction_on with
  | C r =>
    rw [← algebraMap_eq, AlgEquiv.commutes, AlgHom.commutes, Polynomial.algebraMap_apply,
      Polynomial.eval_C]
  | add f g hf hg => rw [map_add, Polynomial.eval_add, hf, hg, map_add]
  | mul_X f i hf =>
    rw [map_mul, Polynomial.eval_mul, hf, map_mul, aeval_X]
    congr 1
    obtain rfl | ⟨i, rfl⟩ := Fin.eq_self_or_eq_succAbove p i <;> simp

/-- Singling out the variable `X 0` is `MvPolynomial.finSuccEquiv`. -/
theorem finSuccEquiv'_zero : finSuccEquiv' R (0 : Fin (n + 1)) = finSuccEquiv R n := by
  rw [finSuccEquiv', finSuccEquiv, _root_.finSuccEquiv'_zero]

/-- **Expanding a polynomial in the variable `X₀`**: a polynomial in `m + 1` variables of degree at
most `N` in `X₀` is `∑_{i ≤ N} (rename Fin.succ qᵢ) X₀ⁱ`, for the coefficients `qᵢ` of its
expansion in `X₀` (`MvPolynomial.finSuccEquiv`). -/
theorem eq_sum_rename_succ_mul_X_zero_pow {m N : ℕ} (p : MvPolynomial (Fin (m + 1)) R)
    (hp : degreeOf 0 p ≤ N) :
    p = ∑ i : Fin (N + 1),
      rename Fin.succ ((finSuccEquiv R m p).coeff i) * X 0 ^ (i : ℕ) := by
  apply (finSuccEquiv R m).injective
  rw [map_sum, Fin.sum_univ_eq_sum_range (fun i ↦ finSuccEquiv R m
      (rename Fin.succ ((finSuccEquiv R m p).coeff i) * X 0 ^ i))]
  conv_lhs => rw [(finSuccEquiv R m p).as_sum_range' (N + 1)
    (by rw [natDegree_finSuccEquiv]; omega)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← finSuccEquiv'_zero, ← Fin.succAbove_zero, ← finSuccEquiv'_symm_monomial,
    AlgEquiv.apply_symm_apply]

/-- Singling out a variable takes its partial derivative to the univariate derivative. -/
@[simp]
theorem finSuccEquiv'_pderiv (f : MvPolynomial (Fin (n + 1)) R) (p : Fin (n + 1)) :
    finSuccEquiv' R p (pderiv p f) = (finSuccEquiv' R p f).derivative := by
  induction f using MvPolynomial.induction_on with
  | C r => simp [finSuccEquiv'_C]
  | add f g hf hg => simp [hf, hg]
  | mul_X f i hf =>
    obtain rfl | ⟨i, rfl⟩ := Fin.eq_self_or_eq_succAbove p i <;>
      simp [Derivation.leibniz, smul_eq_mul, pderiv_X, hf, Polynomial.derivative_mul,
        mul_comm]

/-- Renaming singleton variables before passing to univariate polynomials gives the same
algebra equivalence as passing to univariate polynomials directly. -/
@[simp]
theorem renameEquiv_trans_uniqueAlgEquiv {σ τ : Type*} [Unique σ] [Unique τ] (e : σ ≃ τ) :
    (renameEquiv R e).trans (uniqueAlgEquiv R τ) = uniqueAlgEquiv R σ := by
  apply AlgEquiv.ext
  have h : ((renameEquiv R e).trans (uniqueAlgEquiv R τ)).toAlgHom =
      (uniqueAlgEquiv R σ).toAlgHom := by
    apply algHom_ext
    intro i
    simp [renameEquiv_apply, uniqueAlgEquiv_apply]
  exact AlgHom.congr_fun h

/-- In one variable, `uniqueAlgEquiv` takes the partial derivative to the univariate polynomial
derivative. -/
theorem uniqueAlgEquiv_pderiv {σ : Type*} [Unique σ] (i : σ) (f : MvPolynomial σ R) :
    uniqueAlgEquiv R σ (pderiv i f) = (uniqueAlgEquiv R σ f).derivative := by
  ext n
  simp only [Polynomial.coeff_derivative, coeff_uniqueAlgEquiv, Unique.eq_default i, coeff_pderiv,
    Finsupp.single_eq_same, ← Finsupp.single_add]

/-- In one variable, evaluating `uniqueAlgEquiv R σ g` at `x default` equals evaluating `g` at
`x`. -/
theorem eval_uniqueAlgEquiv {σ : Type*} [Unique σ] (x : σ → R) (g : MvPolynomial σ R) :
    Polynomial.eval (x default) (uniqueAlgEquiv R σ g) = eval x g := by
  rw [← MvPolynomial.eval₂_id, ← Polynomial.eval₂_id, eval₂_uniqueAlgEquiv]

/-- In one variable, the quotient of `MvPolynomial σ R` by the ideal `(f)` is
`AdjoinRoot (uniqueAlgEquiv R σ f)`, transported along `uniqueAlgEquiv`. -/
noncomputable def quotientSpanAlgEquivAdjoinRoot {R σ : Type*} [CommRing R] [Unique σ]
    (f : MvPolynomial σ R) :
    (MvPolynomial σ R ⧸ Ideal.span {f}) ≃ₐ[R] AdjoinRoot (uniqueAlgEquiv R σ f) :=
  Ideal.quotientEquivAlg _ _ (uniqueAlgEquiv R σ) <| by
    rw [Ideal.map_span, Set.image_singleton, RingHom.coe_coe]

/-- `quotientSpanAlgEquivAdjoinRoot` sends the class of `g` to the class of
`uniqueAlgEquiv R σ g`. -/
@[simp]
theorem quotientSpanAlgEquivAdjoinRoot_mk {R σ : Type*} [CommRing R] [Unique σ]
    (f g : MvPolynomial σ R) :
    quotientSpanAlgEquivAdjoinRoot f (Ideal.Quotient.mk _ g) =
      AdjoinRoot.mk _ (uniqueAlgEquiv R σ g) := by
  rw [quotientSpanAlgEquivAdjoinRoot]
  -- `AdjoinRoot.mk` is by definition `Ideal.Quotient.mk`; Mathlib has no lemma stating this.
  change _ = Ideal.Quotient.mk _ (uniqueAlgEquiv R σ g)
  exact Ideal.quotientEquivAlg_mk ..

/-- In one variable, the class of the variable maps to the adjoined root. -/
theorem quotientSpanAlgEquivAdjoinRoot_mk_X {R σ : Type*} [CommRing R] [Unique σ]
    (f : MvPolynomial σ R) :
    quotientSpanAlgEquivAdjoinRoot f (Ideal.Quotient.mk _ (X default)) = AdjoinRoot.root _ := by
  simp [AdjoinRoot.mk_X]

/-- In one variable, `uniqueAlgEquiv` sends the variable to the univariate variable. -/
theorem uniqueAlgEquiv_X {R σ : Type*} [CommSemiring R] [Unique σ] (i : σ) :
    uniqueAlgEquiv R σ (X i) = Polynomial.X := by
  rw [uniqueAlgEquiv_apply, eval₂_X]

/-- In one variable, the linear factor `X i - C b` maps to the univariate `X - C b`. -/
theorem uniqueAlgEquiv_X_sub_C {R σ : Type*} [CommRing R] [Unique σ] (i : σ) (b : R) :
    uniqueAlgEquiv R σ (X i - C b) = Polynomial.X - Polynomial.C b := by
  rw [map_sub]
  simp

section Map

variable {S : Type*} [CommSemiring S]

/-- Singling out the variable `X none` commutes with mapping the coefficients along `φ`. -/
theorem optionEquivLeft_map {σ : Type*} (φ : R →+* S) (f : MvPolynomial (Option σ) R) :
    optionEquivLeft S σ (map φ f) = (optionEquivLeft R σ f).map (map φ) := by
  induction f using MvPolynomial.induction_on with
  | C r => simp [optionEquivLeft_C]
  | add f g hf hg => simp only [map_add, Polynomial.map_add, hf, hg]
  | mul_X f i hf =>
    cases i <;> simp [hf, optionEquivLeft_X_none, optionEquivLeft_X_some]

/-- Singling out a variable commutes with mapping the coefficients along `φ`. -/
theorem finSuccEquiv'_map (φ : R →+* S) (p : Fin (n + 1)) (f : MvPolynomial (Fin (n + 1)) R) :
    finSuccEquiv' S p (map φ f) = (finSuccEquiv' R p f).map (map φ) := by
  simp only [finSuccEquiv', AlgEquiv.trans_apply, renameEquiv_apply]
  rw [← map_rename, optionEquivLeft_map]

/-- Mapping the coefficients along `φ` commutes with the inverse of `finSuccEquiv' R p`. -/
theorem finSuccEquiv'_symm_map (φ : R →+* S) (p : Fin (n + 1))
    (f : Polynomial (MvPolynomial (Fin n) R)) :
    (finSuccEquiv' S p).symm (f.map (map φ)) = map φ ((finSuccEquiv' R p).symm f) := by
  rw [AlgEquiv.symm_apply_eq, finSuccEquiv'_map, AlgEquiv.apply_symm_apply]

/-- Singling out the variable `X 0` commutes with mapping the coefficients along `φ`. -/
theorem finSuccEquiv_map (φ : R →+* S) (f : MvPolynomial (Fin (n + 1)) R) :
    finSuccEquiv S n (map φ f) = (finSuccEquiv R n f).map (map φ) := by
  simpa only [finSuccEquiv'_zero] using finSuccEquiv'_map φ 0 f

/-- Specializing the variables other than `X p` along `φ` at the point `s`, and then evaluating
the polynomial variable at `y`, is evaluating along `φ` at the point obtained by inserting `y`
into `s` at position `p`. -/
theorem polynomial_eval_map_finSuccEquiv' (φ : R →+* S) (p : Fin (n + 1)) (s : Fin n → S)
    (y : S) (f : MvPolynomial (Fin (n + 1)) R) :
    ((finSuccEquiv' R p f).map (eval₂Hom φ s)).eval y = eval₂ φ (Fin.insertNth p y s) f := by
  induction f using MvPolynomial.induction_on with
  | C r => simp
  | add f g hf hg => simp only [map_add, Polynomial.map_add, Polynomial.eval_add, hf, hg, eval₂_add]
  | mul_X f i hf =>
    simp only [map_mul, Polynomial.map_mul, Polynomial.eval_mul, hf, eval₂_mul, eval₂_X]
    congr 1
    obtain rfl | ⟨i, rfl⟩ := Fin.eq_self_or_eq_succAbove p i <;> simp

/-- Specializing the variables `X 1, …, X n` along `φ` at the point `s`, and then evaluating the
polynomial variable at `y`, is evaluating along `φ` at the point `Fin.cons y s`. -/
theorem polynomial_eval_map_finSuccEquiv (φ : R →+* S) (s : Fin n → S) (y : S)
    (f : MvPolynomial (Fin (n + 1)) R) :
    ((finSuccEquiv R n f).map (eval₂Hom φ s)).eval y = eval₂ φ (Fin.cons y s) f := by
  simpa only [finSuccEquiv'_zero, Fin.insertNth_zero'] using
    polynomial_eval_map_finSuccEquiv' φ 0 s y f

end Map

/-- Specializing `X₀ = a` via `finSuccEquiv` bounds the degree in `Xⱼ` by `P.degreeOf j.succ`. -/
theorem degreeOf_eval_C_finSuccEquiv_le (a : R) (P : MvPolynomial (Fin (n + 1)) R) (j : Fin n) :
    ((finSuccEquiv R n P).eval (C a)).degreeOf j ≤ P.degreeOf j.succ := by
  rw [Polynomial.eval_eq_sum_range]
  refine (degreeOf_sum_le j _ _).trans (Finset.sup_le fun i _ ↦ ?_)
  rw [← map_pow]
  exact (degreeOf_mul_C_le _ j _).trans (degreeOf_coeff_finSuccEquiv P j i)

/-- Rotating the last variable to coordinate zero before singling it out is the same as
singling out the last variable directly. This identifies the coordinate-zero convention for
polynomial families with the last-coordinate convention for successive base specialization. -/
theorem finSuccEquiv_rename_finRotate (f : MvPolynomial (Fin (n + 1)) R) :
    finSuccEquiv R n (rename (finRotate (n + 1)) f) =
      optionEquivLeft R (Fin n) (rename finSuccEquivLast f) := by
  have h : (finSuccEquiv R n).toAlgHom.comp (rename (finRotate (n + 1))) =
      (optionEquivLeft R (Fin n)).toAlgHom.comp (rename finSuccEquivLast) := by
    apply algHom_ext
    intro i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp [finSuccEquiv_X_zero, optionEquivLeft_X_none]
    · simp [finSuccEquiv_X_succ, optionEquivLeft_X_some]
  exact DFunLike.congr_fun h f

/-- Moving the distinguished variable into the coefficients commutes with renaming the
remaining variables along any map. -/
theorem optionEquivRight_rename {σ τ : Type*} (f : σ → τ) (p : MvPolynomial (Option σ) R) :
    optionEquivRight R τ (rename (Option.map f) p) =
      rename f (optionEquivRight R σ p) := by
  have h : (optionEquivRight R τ).toAlgHom.comp (rename (Option.map f)) =
      ((rename f).restrictScalars R).comp (optionEquivRight R σ).toAlgHom := by
    ext i : 1
    cases i <;> simp
  exact DFunLike.congr_fun h p

/-- Singling out the variable `none`, a polynomial in the variables `some j` becomes a constant
polynomial. -/
@[simp]
theorem optionEquivLeft_rename_some {σ : Type*} (e : MvPolynomial σ R) :
    optionEquivLeft R σ (rename some e) = Polynomial.C e := by
  induction e using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

/-- The monomial `c Xᵏ` comes from the product of `c`, a polynomial in the variables `some j`, and
the `k`-th power of `X none`. -/
@[simp]
theorem optionEquivLeft_symm_monomial {σ : Type*} (k : ℕ) (c : MvPolynomial σ R) :
    (optionEquivLeft R σ).symm (Polynomial.monomial k c) = rename some c * X none ^ k := by
  rw [AlgEquiv.symm_apply_eq, map_mul, map_pow, optionEquivLeft_rename_some,
    optionEquivLeft_X_none, Polynomial.C_mul_X_pow_eq_monomial]

/-- Singling out the variable `none`, the polynomial `X none ^ N - c` becomes `X ^ N - c`. -/
theorem optionEquivLeft_X_none_pow_sub_C {R σ : Type*} [CommRing R] (N : ℕ) (c : R) :
    optionEquivLeft R σ (X none ^ N - C c) = Polynomial.X ^ N - Polynomial.C (C c) := by
  simp [optionEquivLeft_X_none, optionEquivLeft_C]

/-- The degree in `xⱼ` of a coefficient of `p`, regarded as a polynomial in the variable `none`, is
at most the degree of `p` in `x_(some j)`. -/
theorem degreeOf_coeff_optionEquivLeft_le {σ : Type*} (p : MvPolynomial (Option σ) R) (i : ℕ)
    (j : σ) : degreeOf j ((optionEquivLeft R σ p).coeff i) ≤ degreeOf (some j) p :=
  degreeOf_le_iff.2 fun m hm ↦ by
    simpa using degreeOf_le_iff.1 (le_refl (degreeOf (some j) p)) _
      ((mem_support_coeff_optionEquivLeft R).1 hm)

/-- A monomial in the variables `Option σ` whose exponent is `y` at `none` and `f` on the `some`
variables is the monomial with exponent `f` on the `some` variables times `X none ^ y`. -/
theorem monomial_optionElim {σ : Type*} (y : ℕ) (f : σ →₀ ℕ) (r : R) :
    monomial (Finsupp.optionElim y f) r = monomial (Finsupp.optionElim 0 f) r * X none ^ y := by
  rw [← monomial_add_single, ← Finsupp.optionElim_zero, ← Finsupp.optionElim_add, add_zero,
    zero_add]

/-- A monomial in the variables `Option σ` is the renaming along `some` of the monomial of its
restriction to the `some` variables, times the power of `X none` of its exponent at `none`. -/
theorem monomial_eq_rename_some_mul_X_none_pow {σ : Type*} (u : Option σ →₀ ℕ) (r : R) :
    monomial u r = rename some (monomial u.some r) * X none ^ u none := by
  rw [monomial_eq, Finsupp.prod_option_index _ _ (fun _ ↦ pow_zero _) fun _ _ _ ↦ pow_add _ _ _,
    monomial_eq, map_mul, rename_C, mul_assoc, mul_comm (X none ^ u none)]
  simp [Finsupp.prod, map_prod]

section ChartSubstitution

variable {σ τ : Type*}

/-- The substitution `z ↦ e z`, `xⱼ ↦ φ(xⱼ)`, read on the coefficients of `z`: it applies `φ` to
each coefficient and then substitutes `e z` for `z`. -/
theorem optionEquivLeft_aeval_elim (φ : MvPolynomial σ R →ₐ[R] MvPolynomial τ R)
    (e : MvPolynomial τ R) (f : MvPolynomial (Option σ) R) :
    optionEquivLeft R τ
        (aeval (fun x ↦ x.elim (rename some e * X none) fun j ↦ rename some (φ (X j))) f) =
      ((optionEquivLeft R σ f).map (φ : MvPolynomial σ R →+* MvPolynomial τ R)).comp
        (Polynomial.C e * Polynomial.X) := by
  induction f using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq, Polynomial.add_comp]
  | mul_X p i hp => cases i <;> simp [hp, Polynomial.map_mul, Polynomial.mul_comp]

/-- Under the substitution `z ↦ e z`, `xⱼ ↦ φ(xⱼ)`, the coefficient of `zᵠ` is `eᵠ` times the
image of the original coefficient under `φ`. -/
theorem coeff_optionEquivLeft_aeval_elim (φ : MvPolynomial σ R →ₐ[R] MvPolynomial τ R)
    (e : MvPolynomial τ R) (f : MvPolynomial (Option σ) R) (q : ℕ) :
    (optionEquivLeft R τ
        (aeval (fun x ↦ x.elim (rename some e * X none) fun j ↦ rename some (φ (X j))) f)).coeff q =
      e ^ q * φ ((optionEquivLeft R σ f).coeff q) := by
  rw [optionEquivLeft_aeval_elim, Polynomial.comp_C_mul_X_coeff, Polynomial.coeff_map,
    AlgHom.coe_toRingHom, mul_comm]

/-- **Coefficients of a controlled transform.** If the substitution `z ↦ e z`, `xⱼ ↦ φ(xⱼ)`
carries `f` to `e ^ d * f'`, and `e` is left regular, then for `q ≤ d` the coefficient of `zᵠ`
in `f'` is `e ^ (-(d - q))` times the image of the coefficient of `zᵠ` in `f`. -/
theorem pow_sub_mul_coeff_optionEquivLeft_of_aeval_elim_eq
    {φ : MvPolynomial σ R →ₐ[R] MvPolynomial τ R} {e : MvPolynomial τ R} (he : IsLeftRegular e)
    {f : MvPolynomial (Option σ) R} {f' : MvPolynomial (Option τ) R} {d : ℕ}
    (h : aeval (fun x ↦ x.elim (rename some e * X none) fun j ↦ rename some (φ (X j))) f =
      rename some e ^ d * f') {q : ℕ} (hq : q ≤ d) :
    e ^ (d - q) * (optionEquivLeft R τ f').coeff q = φ ((optionEquivLeft R σ f).coeff q) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hq
  have := coeff_optionEquivLeft_aeval_elim φ e f q
  simp only [h, map_mul, map_pow, optionEquivLeft_rename_some] at this
  rw [← Polynomial.C_pow, Polynomial.coeff_C_mul, pow_add, mul_assoc] at this
  rw [add_tsub_cancel_left]
  exact he.pow q this

end ChartSubstitution

/-- Moving the polynomial variable into the coefficient ring maps a constant multivariate
polynomial by the univariate constant-coefficient homomorphism. -/
theorem optionEquivRight_optionEquivLeft_symm_C {σ : Type*} (g : MvPolynomial σ R) :
    ((optionEquivLeft R σ).symm.trans (optionEquivRight R σ)) (Polynomial.C g) =
      map Polynomial.C g := by
  rw [AlgEquiv.trans_apply]
  induction g using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, optionEquivLeft_symm_C_X,
      optionEquivRight_X_some, hp, map_X]

/-- Read a polynomial over `R[σ]` as a polynomial in the variables `τ ≃ Option σ`, the polynomial
variable becoming the variable `e.symm none`, then rename back and move that variable into the
coefficients: the result is the coefficient swap of the two `Option` equivalences. -/
theorem optionEquivRight_rename_rename_symm {σ τ : Type*} (e : τ ≃ Option σ)
    (f : Polynomial (MvPolynomial σ R)) :
    optionEquivRight R σ (rename e (rename e.symm ((optionEquivLeft R σ).symm f))) =
      ((optionEquivLeft R σ).symm.trans (optionEquivRight R σ)) f := by
  rw [rename_rename, Equiv.self_comp_symm, rename_id_apply, AlgEquiv.trans_apply]

/-- Moving the univariate variable into the coefficient ring commutes with specializing the
multivariate variables, while retaining the univariate variable as a polynomial variable. -/
theorem eval₂Hom_optionEquivRight_optionEquivLeft_symm {σ S : Type*} [CommSemiring S]
    (f : R →+* S) (x : σ → S) (p : Polynomial (MvPolynomial σ R)) :
    eval₂Hom (Polynomial.mapRingHom f) (Polynomial.C ∘ x)
        (((optionEquivLeft R σ).symm.trans (optionEquivRight R σ)) p) =
      p.map (eval₂Hom f x) := by
  have hC (g : MvPolynomial σ R) :
      eval₂Hom (Polynomial.mapRingHom f) (Polynomial.C ∘ x)
          (((optionEquivLeft R σ).symm.trans (optionEquivRight R σ)) (Polynomial.C g)) =
        Polynomial.C (eval₂Hom f x g) := by
    rw [optionEquivRight_optionEquivLeft_symm_C, eval₂Hom_map_hom,
      Polynomial.mapRingHom_comp_C]
    exact (map_eval₂Hom f x Polynomial.C g).symm
  have h : (eval₂Hom (Polynomial.mapRingHom f) (Polynomial.C ∘ x)).comp
      ((optionEquivLeft R σ).symm.trans (optionEquivRight R σ)) =
        Polynomial.mapRingHom (eval₂Hom f x) := by
    apply Polynomial.ringHom_ext
    · intro g
      simpa only [RingHom.comp_apply, RingHom.coe_coe, Polynomial.coe_mapRingHom,
        Polynomial.map_C] using hC g
    · simp
  exact RingHom.congr_fun h p

/-- Moving the univariate variable into the coefficient ring and then taking constant
coefficients of all coefficients recovers the constant coefficient in the univariate
variable. -/
theorem map_constantCoeff_optionEquivRight_optionEquivLeft_symm {σ : Type*}
    (p : Polynomial (MvPolynomial σ R)) :
    map Polynomial.constantCoeff (((optionEquivLeft R σ).symm.trans (optionEquivRight R σ)) p) =
      p.coeff 0 := by
  have hC : Polynomial.constantCoeff.comp (Polynomial.C : R →+* Polynomial R) = RingHom.id R := by
    ext
    simp
  have h : (map (Polynomial.constantCoeff (R := R))).comp
      ((optionEquivLeft R σ).symm.trans (optionEquivRight R σ) :
        Polynomial (MvPolynomial σ R) →+* MvPolynomial σ (Polynomial R)) =
        Polynomial.constantCoeff := by
    apply Polynomial.ringHom_ext
    · intro g
      rw [RingHom.comp_apply, RingHom.coe_coe, optionEquivRight_optionEquivLeft_symm_C, map_map,
        hC, map_id, Polynomial.constantCoeff_apply, Polynomial.coeff_C_zero]
    · simp
  exact RingHom.congr_fun h p

/-- Moving the variable `none` into the coefficients with `optionEquivRight` and specializing the
other variables at `x` gives the same univariate polynomial as singling out `none` with
`optionEquivLeft` and specializing the coefficients at `x`. -/
theorem eval_optionEquivRight {σ : Type*} (x : σ → R) (g : MvPolynomial (Option σ) R) :
    eval (Polynomial.C ∘ x) (optionEquivRight R σ g) = (optionEquivLeft R σ g).map (eval x) := by
  have h := eval₂Hom_optionEquivRight_optionEquivLeft_symm (RingHom.id R) x (optionEquivLeft R σ g)
  rwa [AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply, Polynomial.mapRingHom_id] at h

/-- Evaluating the coefficients of `optionEquivLeft R σ f` at `s` in an `R`-algebra `A` and then
the polynomial variable at `y` is evaluating `f` at the point `fun x ↦ Option.elim x y s`. For
`A = R` this is Mathlib's `MvPolynomial.optionEquivLeft_elim_eval`. -/
theorem optionEquivLeft_elim_aeval {σ A : Type*} [CommSemiring A] [Algebra R A] (s : σ → A)
    (y : A) (f : MvPolynomial (Option σ) R) :
    aeval (fun x ↦ Option.elim x y s) f =
      ((optionEquivLeft R σ f).map (aeval (R := R) s).toRingHom).eval y := by
  induction f using MvPolynomial.induction_on with
  | C r => simp [optionEquivLeft_C]
  | add p q hp hq => simp only [map_add, Polynomial.map_add, Polynomial.eval_add, hp, hq]
  | mul_X p i hp => cases i <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some, hp]

/-- Singling out `none` with `optionEquivLeft` and specializing the coefficients at `z`
equals evaluating `f` in `Polynomial R` with `none ↦ X` and `some t ↦ C (z t)`. -/
theorem map_eval_optionEquivLeft {σ : Type*} (z : σ → R) (f : MvPolynomial (Option σ) R) :
    (optionEquivLeft R σ f).map (eval z) =
      aeval (fun o : Option σ ↦ o.elim Polynomial.X (fun t ↦ Polynomial.C (z t))) f := by
  rw [← eval_optionEquivRight]
  have h : (eval (Polynomial.C ∘ z)).comp (optionEquivRight R σ).toRingHom =
      (aeval (fun o : Option σ ↦ o.elim Polynomial.X (fun t ↦ Polynomial.C (z t)))).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp
    · rintro (_ | t) <;> simp
  exact RingHom.congr_fun h f

/-- Singling out `none` with `optionEquivLeft` commutes coefficientwise with partial
differentiation in `some t`. -/
theorem coeff_optionEquivLeft_pderiv_some {σ : Type*} (t : σ)
    (f : MvPolynomial (Option σ) R) (k : ℕ) :
    (optionEquivLeft R σ (pderiv (some t) f)).coeff k =
      pderiv t ((optionEquivLeft R σ f).coeff k) := by
  classical
  induction f using MvPolynomial.induction_on' with
  | monomial m r =>
    simp only [pderiv_monomial, optionEquivLeft_monomial, Polynomial.coeff_monomial,
      Finsupp.single_apply]
    have hnone : (m - Finsupp.single (some t) (1 : ℕ)) none = m none := by
      simp [Finsupp.tsub_apply]
    rw [hnone]
    by_cases h : m none = k
    · subst h
      simp only [↓reduceIte, pderiv_monomial]
      have hsome : (m - Finsupp.single (some t) (1 : ℕ)).some = m.some - Finsupp.single t 1 := by
        ext s
        simp [Finsupp.tsub_apply, Finsupp.single_apply]
      simp [hsome, Finsupp.some_apply]
    · simp [Ne.symm h]
  | add p q ihp ihq =>
    simp [map_add, ihp, ihq]

/-- If `optionEquivLeft R σ f` is monic, then differentiating in any `some t` kills every
coefficient at degree at least `(optionEquivLeft R σ f).natDegree`. -/
theorem coeff_optionEquivLeft_pderiv_some_eq_zero_of_monic {σ : Type*}
    {f : MvPolynomial (Option σ) R} (hmon : (optionEquivLeft R σ f).Monic) (t : σ)
    {m : ℕ} (hm : (optionEquivLeft R σ f).natDegree ≤ m) :
    (optionEquivLeft R σ (pderiv (some t) f)).coeff m = 0 := by
  rw [coeff_optionEquivLeft_pderiv_some]
  rcases eq_or_lt_of_le hm with rfl | hlt
  · rw [hmon.coeff_natDegree, pderiv_one]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, map_zero]

/-- Adding any scalar linear combination of partial derivatives in the `some` variables preserves
monicity under `optionEquivLeft`. -/
theorem monic_optionEquivLeft_add_sum_pderiv {σ ι : Type*} {f : MvPolynomial (Option σ) R}
    (hmon : (optionEquivLeft R σ f).Monic) (s : Finset ι) (c : ι → R) (j : ι → σ) :
    (optionEquivLeft R σ (f + ∑ i ∈ s, C (c i) * pderiv (some (j i)) f)).Monic := by
  set P := optionEquivLeft R σ f
  have hmap : optionEquivLeft R σ (f + ∑ i ∈ s, C (c i) * pderiv (some (j i)) f) =
      P + ∑ i ∈ s, Polynomial.C (C (c i)) * optionEquivLeft R σ (pderiv (some (j i)) f) := by
    simp [P]
  have hsum_zero {m : ℕ} (hm : P.natDegree ≤ m) :
      (∑ i ∈ s, Polynomial.C (C (c i)) * optionEquivLeft R σ (pderiv (some (j i)) f)).coeff m =
        0 := by
    rw [Polynomial.finsetSum_coeff]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [Polynomial.coeff_C_mul, coeff_optionEquivLeft_pderiv_some_eq_zero_of_monic hmon _ hm,
        mul_zero]
  rw [hmap]
  refine Polynomial.monic_of_natDegree_le_of_coeff_eq_one P.natDegree ?_ ?_
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun m hm ↦ ?_
    rw [Polynomial.coeff_add, Polynomial.coeff_eq_zero_of_natDegree_lt hm, hsum_zero hm.le,
      add_zero]
  · rw [Polynomial.coeff_add, hmon.coeff_natDegree, hsum_zero le_rfl, add_zero]

section Last

open Finsupp

/-- Moving the last variable into the coefficients sends the monomial `r • X ^ d` to the monomial
in the first `n` variables with exponent `init d` whose coefficient is `r • Xₙ ^ d (Fin.last n)`. -/
theorem optionEquivRight_rename_finSuccEquivLast_monomial (d : Fin (n + 1) →₀ ℕ) (r : R) :
    optionEquivRight R (Fin n) (rename finSuccEquivLast (monomial d r)) =
      monomial (init d) (Polynomial.monomial (d (Fin.last n)) r) := by
  rw [monomial_eq, monomial_eq, Finsupp.prod_fintype _ _ (by simp),
    Finsupp.prod_fintype _ _ (by simp)]
  simp [Fin.prod_univ_castSucc, Fin.init, ← Polynomial.C_mul_X_pow_eq_monomial]
  ring

/-- After moving the last variable into the coefficients, the coefficient of `Xₙ ^ k` in the
coefficient of `Xᵘ` is the coefficient of `f` at the exponent `Finsupp.snoc u k`. -/
theorem optionEquivRight_rename_finSuccEquivLast_coeff_coeff (f : MvPolynomial (Fin (n + 1)) R)
    (u : Fin n →₀ ℕ) (k : ℕ) :
    ((optionEquivRight R (Fin n) (rename finSuccEquivLast f)).coeff u).coeff k =
      f.coeff (snoc u k) := by
  induction f using MvPolynomial.induction_on' with
  | monomial d r =>
    simp only [optionEquivRight_rename_finSuccEquivLast_monomial, coeff_monomial,
      eq_comm (a := snoc u k), eq_snoc_iff, eq_comm (a := u), ite_and]
    split_ifs <;> simp [Polynomial.coeff_monomial, *]
  | add p q hp hq =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, add_apply, hp, hq]

/-- Singling out the last variable, specializing the variables `X₀, …, Xₙ₋₁` at `α` and then
evaluating the polynomial variable at `β` is evaluating at the point `Fin.snoc α β`. -/
theorem polynomial_eval_map_optionEquivLeft_rename_finSuccEquivLast (α : Fin n → R) (β : R)
    (f : MvPolynomial (Fin (n + 1)) R) :
    ((optionEquivLeft R (Fin n) (rename finSuccEquivLast f)).map (eval α)).eval β =
      eval (Fin.snoc α β) f := by
  rw [← optionEquivLeft_elim_eval, eval_rename]
  congr 2
  funext i
  cases i using Fin.lastCases <;> simp

end Last

section SigmaFinSucc

/-- Extracting nested coefficients of `MvPolynomial.sumAlgEquiv` recovers the coefficient at the
corresponding combined exponent `Finsupp.sumFinsuppAddEquivProdFinsupp.symm (m₁, m₂)`. -/
theorem coeff_coeff_sumAlgEquiv {R S₁ S₂ : Type*} [CommSemiring R]
    (f : MvPolynomial (S₁ ⊕ S₂) R) (m₁ : S₁ →₀ ℕ) (m₂ : S₂ →₀ ℕ) :
    ((sumAlgEquiv R S₁ S₂ f).coeff m₁).coeff m₂ =
      f.coeff (Finsupp.sumFinsuppAddEquivProdFinsupp.symm (m₁, m₂)) := by
  simp only [sumAlgEquiv, AlgEquiv.trans_apply]
  rw [AddMonoidAlgebra.coeff_coeff_curryAlgEquiv, AddMonoidAlgebra.coeff_domCongr]

/-- Splitting `MvPolynomial (Σ i : Fin (k + 1), β i) R` into polynomials in the `0`-th fiber `β 0`
over the polynomial ring in the remaining `k` fibers `Σ i : Fin k, β i.succ`. -/
noncomputable def sigmaFinSuccAlgEquiv (R : Type*) [CommSemiring R] {k : ℕ}
    (β : Fin (k + 1) → Type*) :
    MvPolynomial (Σ i : Fin (k + 1), β i) R ≃ₐ[R]
      MvPolynomial (β 0) (MvPolynomial (Σ i : Fin k, β i.succ) R) :=
  (renameEquiv R (Equiv.sigmaFinSucc β)).trans (sumAlgEquiv R (β 0) (Σ i : Fin k, β i.succ))

/-- Under `MvPolynomial.sigmaFinSuccAlgEquiv`, a variable in the `0`-th fiber maps to `X x`. -/
@[simp]
theorem sigmaFinSuccAlgEquiv_X_zero {R : Type*} [CommSemiring R] {k : ℕ}
    (β : Fin (k + 1) → Type*) (x : β 0) :
    sigmaFinSuccAlgEquiv R β (X ⟨0, x⟩) = X x := by
  simp [sigmaFinSuccAlgEquiv]

/-- Under `MvPolynomial.sigmaFinSuccAlgEquiv`, a variable in the `j.succ`-th fiber maps to
`C (X ⟨j, x⟩)`. -/
@[simp]
theorem sigmaFinSuccAlgEquiv_X_succ {R : Type*} [CommSemiring R] {k : ℕ}
    (β : Fin (k + 1) → Type*) (j : Fin k) (x : β j.succ) :
    sigmaFinSuccAlgEquiv R β (X ⟨j.succ, x⟩) = C (X ⟨j, x⟩) := by
  simp [sigmaFinSuccAlgEquiv]

/-- Under `MvPolynomial.sigmaFinSuccAlgEquiv`, polynomials in the `0`-th fiber map via
`MvPolynomial.map C`. -/
@[simp]
theorem sigmaFinSuccAlgEquiv_rename_zero {R : Type*} [CommSemiring R] {k : ℕ}
    (β : Fin (k + 1) → Type*) (g : MvPolynomial (β 0) R) :
    sigmaFinSuccAlgEquiv R β (rename (Sigma.mk 0) g) = MvPolynomial.map C g := by
  simp only [sigmaFinSuccAlgEquiv, AlgEquiv.trans_apply, renameEquiv_apply, rename_rename]
  have hcomp : Equiv.sigmaFinSucc β ∘ Sigma.mk 0 = Sum.inl :=
    funext fun x ↦ Equiv.sigmaFinSucc_apply_zero β x
  rw [hcomp]
  exact AlgHom.congr_fun (sumAlgEquiv_comp_rename_inl R _ _) g

/-- Under `MvPolynomial.sigmaFinSuccAlgEquiv`, polynomials in the remaining `k` fibers become
constants via `C`. -/
@[simp]
theorem sigmaFinSuccAlgEquiv_rename_succ {R : Type*} [CommSemiring R] {k : ℕ}
    (β : Fin (k + 1) → Type*) (g : MvPolynomial (Σ i : Fin k, β i.succ) R) :
    sigmaFinSuccAlgEquiv R β
        (rename (fun q : Σ i : Fin k, β i.succ ↦ (⟨q.fst.succ, q.snd⟩ : Σ i : Fin (k + 1), β i))
          g) =
      C g := by
  simp only [sigmaFinSuccAlgEquiv, AlgEquiv.trans_apply, renameEquiv_apply, rename_rename]
  have hcomp : Equiv.sigmaFinSucc β ∘
      (fun q : Σ i : Fin k, β i.succ ↦ (⟨q.fst.succ, q.snd⟩ : Σ i : Fin (k + 1), β i)) =
      Sum.inr := funext fun ⟨j, x⟩ ↦ Equiv.sigmaFinSucc_apply_succ β j x
  rw [hcomp]
  exact AlgHom.congr_fun (sumAlgEquiv_comp_rename_inr R _ _) g

/-- Under `MvPolynomial.sigmaFinSuccAlgEquiv`, a product over `Fin (k + 1)` splits into the product
of the `Fin k` tail (as a constant) times the `0`-th factor (mapped via `MvPolynomial.map C`). -/
theorem sigmaFinSuccAlgEquiv_prod_rename {R : Type*} [CommSemiring R] {k : ℕ}
    (β : Fin (k + 1) → Type*) (f : ∀ i : Fin (k + 1), MvPolynomial (β i) R) :
    sigmaFinSuccAlgEquiv R β (∏ i : Fin (k + 1), rename (Sigma.mk i) (f i)) =
      C (∏ i : Fin k, rename (Sigma.mk i) (f i.succ)) * MvPolynomial.map C (f 0) := by
  rw [Fin.prod_univ_succ, map_mul, sigmaFinSuccAlgEquiv_rename_zero]
  have htail : (∏ i : Fin k, rename (Sigma.mk i.succ) (f i.succ)) =
      rename (fun q : Σ i : Fin k, β i.succ ↦ (⟨q.fst.succ, q.snd⟩ : Σ i : Fin (k + 1), β i))
        (∏ i : Fin k, rename (Sigma.mk i) (f i.succ)) := by
    rw [map_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [rename_rename]
    rfl
  rw [htail, sigmaFinSuccAlgEquiv_rename_succ, mul_comm]

/-- Nested coefficients under `MvPolynomial.sigmaFinSuccAlgEquiv` match the coefficient at the
combined exponent pulled back along `(Equiv.sigmaFinSucc β).symm`. -/
theorem coeff_coeff_sigmaFinSuccAlgEquiv {R : Type*} [CommSemiring R] {k : ℕ}
    (β : Fin (k + 1) → Type*) (f : MvPolynomial (Σ i : Fin (k + 1), β i) R)
    (m₁ : β 0 →₀ ℕ) (m₂ : (Σ i : Fin k, β i.succ) →₀ ℕ) :
    ((sigmaFinSuccAlgEquiv R β f).coeff m₁).coeff m₂ =
      f.coeff (Finsupp.equivMapDomain (Equiv.sigmaFinSucc β).symm
        (Finsupp.sumFinsuppAddEquivProdFinsupp.symm (m₁, m₂))) := by
  rw [sigmaFinSuccAlgEquiv, AlgEquiv.trans_apply, renameEquiv_apply, coeff_coeff_sumAlgEquiv]
  have hmap : Finsupp.mapDomain (Equiv.sigmaFinSucc β)
      (Finsupp.equivMapDomain (Equiv.sigmaFinSucc β).symm
        (Finsupp.sumFinsuppAddEquivProdFinsupp.symm (m₁, m₂))) =
      Finsupp.sumFinsuppAddEquivProdFinsupp.symm (m₁, m₂) := by
    rw [← Finsupp.equivMapDomain_eq_mapDomain]
    ext x
    simp [Finsupp.equivMapDomain_apply]
  rw [← hmap, coeff_rename_mapDomain _ (Equiv.sigmaFinSucc β).injective, hmap]

end SigmaFinSucc

end MvPolynomial
