/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Ring.IsFormallyReal
public import Mathlib.Algebra.Ring.SumsOfSquares
public import Mathlib.Basic.Real.Basic
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.MvPolynomial.AffineMap
import TauCeti.Algebra.MvPolynomial.NewtonPolytope
import TauCeti.Algebra.MvPolynomial.SumsOfSquares.Basic
import TauCeti.Algebra.Ring.IsFormallyReal
import TauCeti.Algebra.Ring.SumsOfSquares
import TauCeti.Data.Finsupp.Weight

/-!
# The number of squares in a sum of squares of real polynomials

A real sum of squares of total degree at most `2d` in `n` variables is a sum of `(n + d).choose d`
squares of polynomials of total degree at most `d` (`IsSumSq.exists_eq_sum_sq_choose`, for any
finite type of `n` variables).

The proof combines the two results on sums of squares proved earlier. By Reznick's theorem on
Newton polytopes, every polynomial being squared in a representation of `f` has total degree at
most `d` (`MvPolynomial.two_mul_totalDegree_le_totalDegree_sum_sq`), so its exponents lie in the
set `M` of exponents of degree at most `d`. By the Gram matrix criterion
(`MvPolynomial.exists_sum_sq_iff_exists_posSemidef`), `f` has a positive semidefinite Gram matrix
`Q` indexed by `M`, and `Q = Bᴴ B` for a *square* matrix `B` indexed by `M`
(`Matrix.posSemidef_iff_eq_conjTranspose_mul_self`); the rows of `B` give a representation of `f`
by `M.card` squares (`MvPolynomial.exists_eq_sum_sq_of_posSemidef`). Finally `M` has
`(n + d).choose d` elements (`Finsupp.card_degree_le_eq_choose`).

Two squares do not suffice in two variables: over a nontrivial formally real commutative ring,
`x² + y² + 1` is not a sum of two squares of polynomials
(`MvPolynomial.X_sq_add_X_sq_add_one_ne_sq_add_sq`). If `x² + y² + 1 = a² + b²`, Reznick's theorem
on Newton polytopes, in the form of its degree bound
(`MvPolynomial.two_mul_totalDegree_le_totalDegree_sum_sq`), makes `a` and `b` affine; the
coefficients of `1, x, y` in `a` and `b` then form three orthonormal vectors `(aᵢ, bᵢ)` of the
plane, and the determinant of their Gram matrix, the identity matrix, would be `0`.

## Main results

* `IsSumSq.exists_eq_sum_sq_choose`: a sum of squares of total degree at most `2d` in `n`
  variables is a sum of `(n + d).choose d` squares of polynomials of total degree at most `d`.
* `MvPolynomial.X_sq_add_X_sq_add_one_ne_sq_add_sq`: `x² + y² + 1` is not a sum of two squares.

## References

* M. D. Choi, T. Y. Lam and B. Reznick, *Sums of squares of real polynomials*, in *K-theory and
  algebraic geometry: connections with quadratic forms and division algebras*, Proc. Sympos. Pure
  Math. 58.2 (1995), 103–126.
* B. Reznick, *Some concrete aspects of Hilbert's 17th problem*, in *Real algebraic geometry and
  ordered structures*, Contemp. Math. 253 (2000), 251–272, §4a, and §5b, statement (2).
-/

public section

open Finset MvPolynomial

/-- **The number of squares.** A sum of squares of total degree at most `2d` in `n` real variables
is a sum of `(n + d).choose d` squares of polynomials of total degree at most `d` (Reznick 2000,
§5b, statement (2)). Here the variables form any finite type `σ`, and `n = Nat.card σ`. -/
theorem IsSumSq.exists_eq_sum_sq_choose {σ : Type*} [Finite σ] {d : ℕ} {f : MvPolynomial σ ℝ}
    (hf : IsSumSq f) (hd : f.totalDegree ≤ 2 * d) :
    ∃ q : Fin ((Nat.card σ + d).choose d) → MvPolynomial σ ℝ,
      (∀ i, (q i).totalDegree ≤ d) ∧ f = ∑ i, q i ^ 2 := by
  classical
  -- `M` is the set of exponents of degree at most `d`.
  have hS := Finsupp.finite_of_degree_le (σ := σ) d
  let M : Finset (σ →₀ ℕ) := hS.toFinset
  -- A polynomial has total degree at most `d` exactly when its exponents lie in `M`.
  have hM (p : MvPolynomial σ ℝ) : p.totalDegree ≤ d ↔ p.support ⊆ M := by
    rw [totalDegree, Finset.sup_le_iff, Finset.subset_iff]
    refine forall₂_congr fun α _ ↦ ?_
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finsupp.degree_apply, Finsupp.sum]
  obtain ⟨m, q, rfl⟩ := TauCeti.isSumSq_iff_exists_eq_sum_sq.1 hf
  -- By Reznick's theorem, every polynomial `q i` being squared has total degree at most `d`.
  have hq (i : Fin m) : (q i).support ⊆ M := (hM _).1 <| by
    have := two_mul_totalDegree_le_totalDegree_sum_sq univ q (mem_univ i)
    omega
  obtain ⟨Q, hQ, hfQ⟩ := (exists_sum_sq_iff_exists_posSemidef _ M).1 ⟨m, q, hq, rfl⟩
  obtain ⟨r, hr, he⟩ := exists_eq_sum_sq_of_posSemidef _ M hQ hfQ
  have : Fintype σ := Fintype.ofFinite σ
  have hcard : Fintype.card M = (Nat.card σ + d).choose d := calc
    Fintype.card M = Nat.card {α : σ →₀ ℕ // α.degree ≤ d} := by
      rw [Fintype.card_coe]
      exact (Nat.card_eq_card_finite_toFinset hS).symm
    _ = (d + Fintype.card σ).choose (Fintype.card σ) := Finsupp.card_degree_le_eq_choose σ d
    _ = (Nat.card σ + d).choose d := by
      rw [Nat.card_eq_fintype_card, add_comm, Nat.choose_symm_add]
  let e := Fintype.equivFinOfCardEq hcard
  refine ⟨fun i ↦ r (e.symm i), fun i ↦ (hM _).2 (hr _), ?_⟩
  exact he.trans (e.symm.sum_comp fun i ↦ r i ^ 2).symm

namespace MvPolynomial

section TwoSquares

variable {R : Type*}

/-- **Two squares do not suffice in two variables**: `x² + y² + 1` is not a sum of two squares of
polynomials over a nontrivial formally real commutative ring, such as `ℤ` or `ℝ`. -/
theorem X_sq_add_X_sq_add_one_ne_sq_add_sq [CommRing R] [Nontrivial R] [IsFormallyReal R]
    (a b : MvPolynomial (Fin 2) R) : X 0 ^ 2 + X 1 ^ 2 + 1 ≠ a ^ 2 + b ^ 2 := by
  intro hab
  have hsum : (X 0 ^ 2 + X 1 ^ 2 + 1 : MvPolynomial (Fin 2) R) = ∑ i, ![a, b] i ^ 2 := by
    simp [Fin.sum_univ_two, hab]
  -- By Reznick's theorem, `a` and `b` have total degree at most `1`.
  have hdeg (i : Fin 2) : (![a, b] i).totalDegree ≤ 1 := by
    have h₂ : (X 0 ^ 2 + X 1 ^ 2 + 1 : MvPolynomial (Fin 2) R).totalDegree ≤ 2 := by
      grw [totalDegree_add, totalDegree_add, totalDegree_X_pow, totalDegree_X_pow]; simp
    have := hsum ▸ two_mul_totalDegree_le_totalDegree_sum_sq univ ![a, b] (mem_univ i)
    omega
  -- `a` and `b` are the polynomials of affine functionals `ℓ` and `m` on `R²`.
  obtain ⟨ℓ, rfl⟩ := AffineMap.exists_toMvPolynomial_eq_of_totalDegree_le_one (hdeg 0)
  obtain ⟨m, rfl⟩ := AffineMap.exists_toMvPolynomial_eq_of_totalDegree_le_one (hdeg 1)
  set a₀ := ℓ 0
  set a₁ := ℓ.linear (Pi.single 0 1)
  set a₂ := ℓ.linear (Pi.single 1 1)
  set b₀ := m 0
  set b₁ := m.linear (Pi.single 0 1)
  set b₂ := m.linear (Pi.single 1 1)
  have hev (x y : R) :
      x ^ 2 + y ^ 2 + 1 = (a₁ * x + a₂ * y + a₀) ^ 2 + (b₁ * x + b₂ * y + b₀) ^ 2 := by
    simpa [AffineMap.toMvPolynomial_eq_sum, Fin.sum_univ_two] using congrArg (eval ![x, y]) hab
  -- A formally real ring has no `2`-torsion, which replaces the divisions by `2`.
  have h₂ (x : R) (hx : 2 * x = 0) : x = 0 :=
    IsFormallyReal.eq_zero_of_nsmul_eq_zero two_ne_zero (by rwa [two_nsmul, ← two_mul])
  -- The values at `(0, 0)`, `(±1, 0)`, `(0, ±1)` and `(1, 1)` show that the Gram matrix of the
  -- three vectors `(aᵢ, bᵢ)` of `R²` is the identity matrix.
  have h₀₀ := hev 0 0
  have h₁₀ := hev 1 0
  have h₁₀' := hev (-1) 0
  have h₀₁ := hev 0 1
  have h₀₁' := hev 0 (-1)
  have g₀₀ : a₀ ^ 2 + b₀ ^ 2 = 1 := by linear_combination -h₀₀
  have g₁₁ : a₁ ^ 2 + b₁ ^ 2 = 1 :=
    sub_eq_zero.mp <| h₂ _ <| by linear_combination -(h₁₀ + h₁₀') + 2 * h₀₀
  have g₂₂ : a₂ ^ 2 + b₂ ^ 2 = 1 :=
    sub_eq_zero.mp <| h₂ _ <| by linear_combination -(h₀₁ + h₀₁') + 2 * h₀₀
  have g₀₁ : a₀ * a₁ + b₀ * b₁ = 0 := h₂ _ <| h₂ _ <| by linear_combination -(h₁₀ - h₁₀')
  have g₀₂ : a₀ * a₂ + b₀ * b₂ = 0 := h₂ _ <| h₂ _ <| by linear_combination -(h₀₁ - h₀₁')
  have g₁₂ : a₁ * a₂ + b₁ * b₂ = 0 := h₂ _ <| by
    linear_combination -hev 1 1 - g₀₀ - g₁₁ - g₂₂ - 2 * g₀₁ - 2 * g₀₂
  -- The Gram matrix of three vectors of `R²` has determinant `0`.
  have hdet : ∀ e₀₀ e₁₁ e₂₂ e₀₁ e₀₂ e₁₂ : R, a₀ ^ 2 + b₀ ^ 2 = e₀₀ → a₁ ^ 2 + b₁ ^ 2 = e₁₁ →
      a₂ ^ 2 + b₂ ^ 2 = e₂₂ → a₀ * a₁ + b₀ * b₁ = e₀₁ → a₀ * a₂ + b₀ * b₂ = e₀₂ →
      a₁ * a₂ + b₁ * b₂ = e₁₂ →
      e₀₀ * (e₁₁ * e₂₂ - e₁₂ ^ 2) - e₀₁ * (e₀₁ * e₂₂ - e₁₂ * e₀₂) +
        e₀₂ * (e₀₁ * e₁₂ - e₁₁ * e₀₂) = 0 := by
    rintro _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl
    ring
  have := hdet 1 1 1 0 0 0 g₀₀ g₁₁ g₂₂ g₀₁ g₀₂ g₁₂
  norm_num at this

end TwoSquares

end MvPolynomial
