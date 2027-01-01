/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.FieldTheory.IsRealClosed.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.Order.CompleteField
import TauCeti.Algebra.MvPolynomial.Polya.Basic
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Uniform.Transfer

/-!
# Pólya's theorem over Archimedean real closed fields

Let `R` be an Archimedean ordered real closed field, for instance the field of real algebraic
numbers, and let `f` be a form of degree `d` over `R` in finitely many variables. If `f` is positive
on the standard simplex of `R`, then for every large `N` all the coefficients of the monomials of
degree `N + d` in `(∑ x_i)^N f` are positive.

The simplex over `R` need not be compact, so a positive lower bound of `f` on it is not immediate.
Instead, `R` embeds in `ℝ`, being Archimedean, and the image of `f` is positive on the real simplex:
a real point of the simplex at which it is not positive would give such a point over `R`, by the
transfer of polynomial systems between `R` and `ℝ`. Pólya's theorem over `ℝ` then gives the
positivity of the coefficients, which lie in `R`.

Both hypotheses on `R` are needed. Over `ℚ` the form `(x² - 2y²)²` is positive on the simplex, but
it vanishes at a real point with positive coordinates, so every product `(x + y)^N (x² - 2y²)²` has
a coefficient that is not positive. For `ε` positive and infinitesimal, `(x - y)² + ε(x + y)²` is
positive on the simplex, but every `(x + y)^N (x - y)²` has a coefficient at most `-1`, which the
infinitesimal term does not compensate.

## Main results

* `MvPolynomial.IsHomogeneous.eventually_coeff_sum_X_pow_mul_pos_of_isRealClosed`: Pólya's theorem
  over an Archimedean ordered real closed field, for every large `N`.
* `MvPolynomial.IsHomogeneous.exists_coeff_sum_X_pow_mul_pos_of_isRealClosed`:
  the same for some `N`.

## References

* G. Pólya, *Über positive Darstellung von Polynomen*, Vierteljschr. Naturforsch. Ges. Zürich 73
  (1928), 141–145.
* C. Scheiderer, *Positivity and sums of squares: a guide to recent results*, in *Emerging
  Applications of Algebraic Geometry*, IMA Vol. Math. Appl. 149, Springer, 2009, 271–324,
  Theorem 2.2.1, for the theorem over `ℝ`.
* J. Bochnak, M. Coste and M.-F. Roy, *Real Algebraic Geometry*, Springer, 1998, Proposition 4.1.1,
  for the transfer.
-/

public section

open Filter MvPolynomial

variable {σ R : Type*} [Fintype σ] [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [IsRealClosed R] {f : MvPolynomial σ R} {d : ℕ}

/-- Let `f` be a polynomial over an ordered real closed field `R` that is positive on the standard
simplex of `R`, and let `φ` be a ring homomorphism from `R` to an ordered field `K`. Then the image
of `f` is positive on the standard simplex of `K`. -/
theorem MvPolynomial.eval_map_pos_of_forall_pos {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (f : MvPolynomial σ R) (φ : R →+* K)
    (hpos : ∀ x : σ → R, (∀ i, 0 ≤ x i) → ∑ i, x i = 1 → 0 < eval x f)
    {y : σ → K} (hy0 : ∀ i, 0 ≤ y i) (hy1 : ∑ i, y i = 1) : 0 < eval y (f.map φ) := by
  by_contra! hy
  -- The system `x_i ≥ 0`, `∑ x_i - 1 = 0`, `f ≤ 0`, which is solvable over `K`.
  let p : σ ⊕ Bool → MvPolynomial σ R := Sum.elim X fun b ↦ if b then f else ∑ i, X i - 1
  obtain ⟨x, hx0, hx1, hx⟩ := (TauCeti.exists_sign_eval_map_iff φ p fun s ↦
      (∀ i, 0 ≤ s (.inl i)) ∧ s (.inr false) = 0 ∧ s (.inr true) ≤ 0).1
    ⟨y, fun i ↦ by simpa [p] using hy0 i, by simp [p, hy1], by simpa [p] using hy⟩
  refine (hpos x (fun i ↦ by simpa [p] using hx0 i) ?_).not_ge (by simpa [p] using hx)
  simpa [p, sub_eq_zero] using hx1

variable [Archimedean R]

/-- **Pólya's theorem over an Archimedean real closed field.** If a form `f` of degree `d` is
positive on the standard simplex, then for every large `N` all the coefficients of the monomials of
degree `N + d` in `(∑ i, X i) ^ N * f` are positive. -/
theorem MvPolynomial.IsHomogeneous.eventually_coeff_sum_X_pow_mul_pos_of_isRealClosed
    (hf : f.IsHomogeneous d)
    (hpos : ∀ x : σ → R, (∀ i, 0 ≤ x i) → ∑ i, x i = 1 → 0 < eval x f) :
    ∀ᶠ N in atTop, ∀ β : σ →₀ ℕ, β.degree = N + d → 0 < ((∑ i, X i) ^ N * f).coeff β := by
  let φ : R →+*o ℝ := ConditionallyCompleteLinearOrderedField.inducedOrderRingHom R ℝ
  have hφ : StrictMono φ := (φ : R →+* ℝ).strictMono_of_isRealClosed
  filter_upwards [(hf.map (φ : R →+* ℝ)).eventually_coeff_sum_X_pow_mul_pos fun y hy0 hy1 ↦
    f.eval_map_pos_of_forall_pos _ hpos hy0 hy1] with N hN β hβ
  have h : (∑ i, X i) ^ N * f.map (φ : R →+* ℝ) =
      ((∑ i, X i) ^ N * f).map (φ : R →+* ℝ) := by simp
  have := hN β hβ
  rw [h, coeff_map] at this
  exact hφ.lt_iff_lt.1 (by simpa using this)

/-- **Pólya's theorem over an Archimedean real closed field**, for one exponent: if a form `f` of
degree `d` is positive on the standard simplex, then for some `N` every monomial of degree `N + d`
has a positive coefficient in `(∑ i, X i) ^ N * f`. -/
theorem MvPolynomial.IsHomogeneous.exists_coeff_sum_X_pow_mul_pos_of_isRealClosed
    (hf : f.IsHomogeneous d)
    (hpos : ∀ x : σ → R, (∀ i, 0 ≤ x i) → ∑ i, x i = 1 → 0 < eval x f) :
    ∃ N : ℕ, ∀ β : σ →₀ ℕ, β.degree = N + d → 0 < ((∑ i, X i) ^ N * f).coeff β :=
  (hf.eventually_coeff_sum_X_pow_mul_pos_of_isRealClosed hpos).exists
