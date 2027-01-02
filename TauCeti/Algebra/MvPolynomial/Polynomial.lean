/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.Polynomial.Div

/-!
# Evaluating a polynomial in a multivariate polynomial

A one-variable polynomial `r : K[X]` can be applied to a multivariate polynomial `p` with
`Polynomial.aeval p r`. Evaluating the result at `f` is `r` evaluated at the value of `p` at `f`.

Conversely, a polynomial `Q(y; T)` with coefficients in `R[y₁, …, y_e]` can be evaluated at
`y = L` for multivariate polynomials `Lᵢ` and `T = xⱼ`. Evaluating the result at a point `a` is
`Q` evaluated at `y = L(a)` and `T = aⱼ`.

A multivariate polynomial `F` with coefficients in `R[t]` agrees with the constant lift of its
specialization at `t = a` up to a multiple of `t - a`.

## Main results

* `MvPolynomial.eval_polynomial_aeval`: `eval f (Polynomial.aeval p r) = r.eval (eval f p)`.
* `MvPolynomial.aeval_polynomial_eval₂_X`: `Q(L; xⱼ)` evaluated at `a` is `Q(L(a); aⱼ)`.
* `MvPolynomial.map_polynomial_eval₂_C_X`: mapping coefficients commutes with evaluation at a
  variable.
* `MvPolynomial.exists_eq_map_C_add_C_X_sub_C_mul`: `F = F(a) + (t - a) F'` for a polynomial `F`
  over `R[t]`.
* `Polynomial.map_aeval_ne_zero`: a polynomial whose leading coefficient is a constant `c` stays
  nonzero after evaluating its coefficients at a point where `c` is nonzero.
-/

public section

namespace MvPolynomial

variable {K σ : Type*} [CommSemiring K]

/-- Evaluating a one-variable polynomial `r` applied to a multivariate polynomial `p` is `r`
evaluated at the value of `p`. -/
@[simp] theorem eval_polynomial_aeval (f : σ → K) (p : MvPolynomial σ K)
    (r : Polynomial K) : eval f (Polynomial.aeval p r) = r.eval (eval f p) := by
  rw [← aeval_eq_eval, ← Polynomial.aeval_algHom_apply, Polynomial.coe_aeval_eq_eval]

/-- Evaluating `Q(L; xⱼ)` at a point `a` evaluates the polynomial `Q(y; T)` at `y = L(a)` and
`T = aⱼ`. -/
theorem aeval_polynomial_eval₂_X {R σ τ S : Type*} [CommSemiring R] [CommSemiring S]
    [Algebra R S] (L : σ → MvPolynomial τ R) (Q : Polynomial (MvPolynomial σ R)) (j : τ)
    (a : τ → S) :
    aeval a (Q.eval₂ (aeval L).toRingHom (X j)) =
      (Q.map (aeval fun i ↦ aeval a (L i)).toRingHom).eval (a j) := by
  simpa [Polynomial.eval_map, ← comp_aeval, AlgHom.comp_toRingHom] using
    Polynomial.hom_eval₂ Q (aeval L).toRingHom (aeval a).toRingHom (X j)

/-- Mapping coefficients commutes with evaluating a polynomial at a multivariate variable. -/
@[simp]
theorem map_polynomial_eval₂_C_X {A B σ : Type*} [CommSemiring A] [CommSemiring B]
    (φ : A →+* B) (i : σ) (p : Polynomial A) :
    map φ (p.eval₂ C (X i)) = (p.map φ).eval₂ C (X i) := by
  rw [Polynomial.hom_eval₂, Polynomial.eval₂_map, map_X, map_comp_C]

/-- A polynomial `F` with coefficients in `R[t]` is the constant lift of its specialization at
`t = a` plus `t - a` times a polynomial. -/
theorem exists_eq_map_C_add_C_X_sub_C_mul {R : Type*} [CommRing R] (a : R)
    (F : MvPolynomial σ (Polynomial R)) :
    ∃ F', F = map Polynomial.C (map (Polynomial.evalRingHom a) F) +
      C (Polynomial.X - Polynomial.C a) * F' := by
  obtain ⟨F', hF'⟩ : C (Polynomial.X - Polynomial.C a) ∣
      F - map Polynomial.C (map (Polynomial.evalRingHom a) F) := by
    rw [C_dvd_iff_dvd_coeff]
    intro s
    simpa [coeff_map] using Polynomial.X_sub_C_dvd_sub_C_eval (a := a) (p := F.coeff s)
  exact ⟨F', by rw [← hF']; ring⟩

end MvPolynomial

namespace Polynomial

/-- A polynomial over `R[σ]` whose leading coefficient is a constant `c` stays nonzero after
evaluating its coefficients at a point `b` of an `R`-algebra in which `c` is nonzero. -/
theorem map_aeval_ne_zero {R σ S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
    {Q : Polynomial (MvPolynomial σ R)} {c : R} (hQ : Q.leadingCoeff = MvPolynomial.C c)
    (b : σ → S) (hc : algebraMap R S c ≠ 0) : Q.map (MvPolynomial.aeval b).toRingHom ≠ 0 := by
  intro h0
  have h := congrArg (fun q ↦ q.coeff Q.natDegree) h0
  rw [coeff_map, coeff_natDegree, hQ, coeff_zero] at h
  exact hc (by simpa using h)

end Polynomial
