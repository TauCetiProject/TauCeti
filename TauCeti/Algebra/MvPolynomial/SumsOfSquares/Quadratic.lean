/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.FieldTheory.IsRealClosed.Basic
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv
import TauCeti.Algebra.MvPolynomial.Degrees
import TauCeti.Algebra.Ring.Semireal
import TauCeti.LinearAlgebra.QuadraticForm.PosDef

/-!
# Nonnegative polynomials of degree at most two are sums of squares

A polynomial of total degree at most `2` over an ordered real closed field `R` that is nonnegative
on `σ → R` is a sum of squares of polynomials (`MvPolynomial.isSumSq_of_totalDegree_le_two`), in
any number of variables. This is Hilbert's positive case of quadratic polynomials, beside the case
of one variable (`Polynomial.exists_eq_sq_add_sq_of_nonneg`); the Motzkin polynomial
(`TauCeti.not_isSumSq_motzkin`), of degree `6`, shows that the bound on the degree matters.

Since `f` involves only finitely many variables, `σ` may be taken finite. The values of `f` are
those of a quadratic form `Q` on `Option σ → R` at the points `v` with `v none = 1`, where
`v (some j) = xⱼ`. So `Q` is nonnegative at these points, hence everywhere
(`QuadraticMap.nonneg_of_forall_apply_eq_one`). Diagonalizing `Q` writes `f` as a sum of squares of
polynomials with nonnegative weights, and these are squares in `R`.

## Main results

* `MvPolynomial.isSumSq_of_totalDegree_le_two`: a nonnegative polynomial of total degree at most `2`
  over an ordered real closed field is a sum of squares.

## References

* J. Bochnak, M. Coste and M.-F. Roy, *Real Algebraic Geometry*, Springer, 1998, Theorem 6.3.7,
  p. 114.
* B. Reznick, *Some concrete aspects of Hilbert's 17th problem*, in *Real algebraic geometry and
  ordered structures*, Contemp. Math. 253 (2000), 251–272, §2 and §3a.
-/

public section

open Finset

namespace MvPolynomial

variable {σ : Type*}

/-- A monomial of degree at most `2` is a multiple of `y_a y_b` for some `a` and `b`, where
`y_none = 1` and `y_(some j) = xⱼ`. -/
private theorem exists_monomial_eq_C_mul_elim_mul_elim {R : Type*} [CommSemiring R] {α : σ →₀ ℕ}
    (hα : α.degree ≤ 2) (c : R) :
    ∃ a b : Option σ, monomial α c = C c * (a.elim 1 X * b.elim 1 X) := by
  classical
  have hcard : Multiset.card (Finsupp.toMultiset α) ≤ 2 := by
    rwa [Finsupp.card_toMultiset]
  have hX (i : σ) : (X i : MvPolynomial σ R) = monomial (Multiset.toFinsupp {i}) 1 := by
    rw [Multiset.toFinsupp_singleton, X]
  rw [← Finsupp.toMultiset_toFinsupp α]
  interval_cases h : Multiset.card (Finsupp.toMultiset α)
  · exact ⟨none, none, by simp [Multiset.card_eq_zero.1 h]⟩
  · obtain ⟨i, hi⟩ := Multiset.card_eq_one.1 h
    exact ⟨some i, none, by simp [hi, hX, C_mul_monomial]⟩
  · obtain ⟨i, j, hij⟩ := Multiset.card_eq_two.1 h
    refine ⟨some i, some j, ?_⟩
    rw [hij, Multiset.insert_eq_cons, ← Multiset.singleton_add, Multiset.toFinsupp_add]
    simp [hX, C_mul_monomial, monomial_mul_monomial]

/-- The values of a polynomial of total degree at most `2` are those of a quadratic form at the
points with coordinate `1` at `none`. -/
private theorem exists_quadraticForm_elim_eq_eval {R : Type*} [CommSemiring R]
    {f : MvPolynomial σ R} (hf : f.totalDegree ≤ 2) :
    ∃ Q : QuadraticForm R (Option σ → R), ∀ x : σ → R, Q (fun a ↦ a.elim 1 x) = eval x f := by
  have h (α : f.support) : ∃ Q : QuadraticForm R (Option σ → R), ∀ x : σ → R,
      Q (fun a ↦ a.elim 1 x) = eval x (monomial α (f.coeff α)) := by
    obtain ⟨a, b, hab⟩ :=
      exists_monomial_eq_C_mul_elim_mul_elim ((le_totalDegree α.property).trans hf) (f.coeff α)
    refine ⟨f.coeff α • QuadraticMap.linMulLin (LinearMap.proj a) (LinearMap.proj b), fun x ↦ ?_⟩
    rw [hab]
    cases a <;> cases b <;> simp
  choose Q hQ using h
  refine ⟨∑ α, Q α, fun x ↦ ?_⟩
  conv_rhs => rw [f.as_sum, ← sum_coe_sort]
  simp only [_root_.sum_apply, hQ, eval_sum]

/-- In finitely many variables, a linear functional restricted to the points with coordinate `1` at
`none` is a polynomial function. -/
private theorem exists_eval_eq_linearMap_elim [Finite σ] {R : Type*} [CommSemiring R]
    (φ : (Option σ → R) →ₗ[R] R) :
    ∃ l : MvPolynomial σ R, ∀ x : σ → R, eval x l = φ fun a ↦ a.elim 1 x := by
  classical
  have := Fintype.ofFinite σ
  refine ⟨∑ a : Option σ, C (φ (Pi.single a 1)) * a.elim 1 X, fun x ↦ ?_⟩
  conv_rhs => rw [pi_eq_sum_univ' fun a : Option σ ↦ a.elim 1 x, map_sum]
  rw [eval_sum]
  refine sum_congr rfl fun a _ ↦ ?_
  cases a <;> simp [mul_comm]

/-- **Nonnegative polynomials of degree at most two are sums of squares** (Reznick 2000, §3a, over
`ℝ`): a polynomial of total degree at most `2` over an ordered real closed field `R` that is
nonnegative on `σ → R` is a sum of squares of polynomials. -/
theorem isSumSq_of_totalDegree_le_two {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [IsRealClosed R] {f : MvPolynomial σ R} (hf : f.totalDegree ≤ 2)
    (hnn : ∀ x : σ → R, 0 ≤ eval x f) : IsSumSq f := by
  classical
  obtain ⟨s, g, rfl⟩ := exists_finset_rename f
  refine IsSumSq.map (rename Subtype.val) ?_
  rw [totalDegree_rename_of_injective Subtype.val_injective] at hf
  obtain ⟨Q, hQ⟩ := exists_quadraticForm_elim_eq_eval hf
  -- `Q` is nonnegative where the coordinate `none` is `1`, since `g` is: a point of `s → R` extends
  -- by zero. Hence `Q` is nonnegative.
  have hQnn := Q.nonneg_of_forall_apply_eq_one (φ := LinearMap.proj none)
    (fun h ↦ one_ne_zero (LinearMap.congr_fun h 1)) fun v hv ↦ by
      have hv' : v = fun a ↦ a.elim 1 (v ∘ some) := by
        ext a
        cases a <;> simp_all
      rw [hv', hQ]
      simpa only [eval_rename, Function.extend_comp Subtype.val_injective] using
        hnn (Function.extend Subtype.val (v ∘ some) 0)
  -- Diagonalize `Q`: `Q v = ∑ i, w i * (e v i) ^ 2` for a linear equivalence `e`.
  let : Invertible (2 : R) := invertibleOfNonzero two_ne_zero
  obtain ⟨w, ⟨e⟩⟩ := Q.equivalent_weightedSumSquares
  have hw i : 0 ≤ w i := by
    -- `w i` is the value of `Q` at the preimage of the `i`-th unit vector.
    have h := hQnn (e.symm (Pi.single i 1))
    rw [e.symm.map_app] at h
    simpa [QuadraticMap.weightedSumSquares_apply, Pi.single_apply] using h
  choose l hl using fun i ↦
    exists_eval_eq_linearMap_elim (LinearMap.proj i ∘ₗ e.toLinearEquiv.toLinearMap)
  have : Infinite R := .of_injective _ Nat.cast_injective
  have hg : g = ∑ i, C (w i) * l i ^ 2 := MvPolynomial.funext fun x ↦ by
    rw [← hQ, ← e.map_app, QuadraticMap.weightedSumSquares_apply]
    simp [hl, sq]
  rw [hg]
  exact IsSumSq.sum_isSquare _ fun i _ ↦
    ((IsRealClosed.nonneg_iff_isSquare.1 (hw i)).map C).mul (.sq _)

end MvPolynomial
